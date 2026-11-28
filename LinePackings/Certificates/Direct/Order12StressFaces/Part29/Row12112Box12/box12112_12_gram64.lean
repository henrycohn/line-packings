module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

/-! # Gram checks for row 12112 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_12_gram64_run : box12112_12_gram63_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram63_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram63_left

private def box12112_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram63_left 0 0 2 8 (-159657939421677) false).map Grid.toRows)
private def box12112_12_gram64_left : Option (Grid 12) := box12112_12_gram64_leftRows.map Grid.ofRows
private theorem box12112_12_gram64_left_eq : splitChild? row12112Orientation.signs box12112_12_gram63_left 0 0 2 8 (-159657939421677) false = box12112_12_gram64_left := by decide +kernel

private def box12112_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram63_left 0 0 2 8 (-159657939421677) true).map Grid.toRows)
private def box12112_12_gram64_right : Option (Grid 12) := box12112_12_gram64_rightRows.map Grid.ofRows
private theorem box12112_12_gram64_right_eq : splitChild? row12112Orientation.signs box12112_12_gram63_left 0 0 2 8 (-159657939421677) true = box12112_12_gram64_right := by decide +kernel

private theorem box12112_12_gram65_run : box12112_12_gram64_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram64_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram64_left

private def box12112_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram64_left 0 0 2 3 (47772496462076) false).map Grid.toRows)
private def box12112_12_gram65_left : Option (Grid 12) := box12112_12_gram65_leftRows.map Grid.ofRows
private theorem box12112_12_gram65_left_eq : splitChild? row12112Orientation.signs box12112_12_gram64_left 0 0 2 3 (47772496462076) false = box12112_12_gram65_left := by decide +kernel

private def box12112_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram64_left 0 0 2 3 (47772496462076) true).map Grid.toRows)
private def box12112_12_gram65_right : Option (Grid 12) := box12112_12_gram65_rightRows.map Grid.ofRows
private theorem box12112_12_gram65_right_eq : splitChild? row12112Orientation.signs box12112_12_gram64_left 0 0 2 3 (47772496462076) true = box12112_12_gram65_right := by decide +kernel

private def box12112_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram65_left.bind (run row12112Orientation.signs 4 0x7632728360322130))).map Grid.toRows)
private def box12112_12_gram66_run0 : Option (Grid 12) := box12112_12_gram66_run0Rows.map Grid.ofRows
private theorem box12112_12_gram66_run0_eq : (box12112_12_gram65_left.bind (run row12112Orientation.signs 4 0x7632728360322130)) = box12112_12_gram66_run0 := by decide +kernel

private theorem box12112_12_gram66_run : box12112_12_gram65_left.bind (run row12112Orientation.signs 4 0x7632728360322130) = box12112_12_gram66_run0 :=
  box12112_12_gram66_run0_eq

private def box12112_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram66_run0 0 0 3 6 (-57675963514456) false).map Grid.toRows)
private def box12112_12_gram66_left : Option (Grid 12) := box12112_12_gram66_leftRows.map Grid.ofRows
private theorem box12112_12_gram66_left_eq : splitChild? row12112Orientation.signs box12112_12_gram66_run0 0 0 3 6 (-57675963514456) false = box12112_12_gram66_left := by decide +kernel

private def box12112_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram66_run0 0 0 3 6 (-57675963514456) true).map Grid.toRows)
private def box12112_12_gram66_right : Option (Grid 12) := box12112_12_gram66_rightRows.map Grid.ofRows
private theorem box12112_12_gram66_right_eq : splitChild? row12112Orientation.signs box12112_12_gram66_run0 0 0 3 6 (-57675963514456) true = box12112_12_gram66_right := by decide +kernel

private def box12112_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram66_left.bind (run row12112Orientation.signs 8 0x92769172928676838673827372638632))).map Grid.toRows)
private def box12112_12_gram67_run0 : Option (Grid 12) := box12112_12_gram67_run0Rows.map Grid.ofRows
private theorem box12112_12_gram67_run0_eq : (box12112_12_gram66_left.bind (run row12112Orientation.signs 8 0x92769172928676838673827372638632)) = box12112_12_gram67_run0 := by decide +kernel

private theorem box12112_12_gram67_run : box12112_12_gram66_left.bind (run row12112Orientation.signs 8 0x92769172928676838673827372638632) = box12112_12_gram67_run0 :=
  box12112_12_gram67_run0_eq

private def box12112_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram67_run0 0 0 2 8 (-178721631043730) false).map Grid.toRows)
private def box12112_12_gram67_left : Option (Grid 12) := box12112_12_gram67_leftRows.map Grid.ofRows
private theorem box12112_12_gram67_left_eq : splitChild? row12112Orientation.signs box12112_12_gram67_run0 0 0 2 8 (-178721631043730) false = box12112_12_gram67_left := by decide +kernel

private def box12112_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram67_run0 0 0 2 8 (-178721631043730) true).map Grid.toRows)
private def box12112_12_gram67_right : Option (Grid 12) := box12112_12_gram67_rightRows.map Grid.ofRows
private theorem box12112_12_gram67_right_eq : splitChild? row12112Orientation.signs box12112_12_gram67_run0 0 0 2 8 (-178721631043730) true = box12112_12_gram67_right := by decide +kernel

private def box12112_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram67_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_12_gram68_run0 : Option (Grid 12) := box12112_12_gram68_run0Rows.map Grid.ofRows
private theorem box12112_12_gram68_run0_eq : (box12112_12_gram67_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_12_gram68_run0 := by decide +kernel

private theorem box12112_12_gram68_run : box12112_12_gram67_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_12_gram68_run0 :=
  box12112_12_gram68_run0_eq

def box12112_12_gram68 : Tree 12 := .close 1 0x8120
private theorem box12112_12_gram68_checked : box12112_12_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram67_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram68_run (by decide +kernel)

private def box12112_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram67_right.bind (run row12112Orientation.signs 9 0x329692656593956353969365958265329271))).map Grid.toRows)
private def box12112_12_gram69_run0 : Option (Grid 12) := box12112_12_gram69_run0Rows.map Grid.ofRows
private theorem box12112_12_gram69_run0_eq : (box12112_12_gram67_right.bind (run row12112Orientation.signs 9 0x329692656593956353969365958265329271)) = box12112_12_gram69_run0 := by decide +kernel

private theorem box12112_12_gram69_run : box12112_12_gram67_right.bind (run row12112Orientation.signs 9 0x329692656593956353969365958265329271) = box12112_12_gram69_run0 :=
  box12112_12_gram69_run0_eq

def box12112_12_gram69 : Tree 12 := .close 9 0x329692656593956353969365958265329271
private theorem box12112_12_gram69_checked : box12112_12_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram67_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram69_run (by decide +kernel)

def box12112_12_gram67 : Tree 12 := .split 8 0x92769172928676838673827372638632 2 8 (-178721631043730) box12112_12_gram68 box12112_12_gram69
private theorem box12112_12_gram67_checked : box12112_12_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram66_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram67_run box12112_12_gram67_left_eq box12112_12_gram67_right_eq box12112_12_gram68_checked box12112_12_gram69_checked

private def box12112_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram66_right.bind (run row12112Orientation.signs 4 0x7563726365326130))).map Grid.toRows)
private def box12112_12_gram70_run0 : Option (Grid 12) := box12112_12_gram70_run0Rows.map Grid.ofRows
private theorem box12112_12_gram70_run0_eq : (box12112_12_gram66_right.bind (run row12112Orientation.signs 4 0x7563726365326130)) = box12112_12_gram70_run0 := by decide +kernel

private theorem box12112_12_gram70_run : box12112_12_gram66_right.bind (run row12112Orientation.signs 4 0x7563726365326130) = box12112_12_gram70_run0 :=
  box12112_12_gram70_run0_eq

private def box12112_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram70_run0 0 0 2 8 (-182923577977627) false).map Grid.toRows)
private def box12112_12_gram70_left : Option (Grid 12) := box12112_12_gram70_leftRows.map Grid.ofRows
private theorem box12112_12_gram70_left_eq : splitChild? row12112Orientation.signs box12112_12_gram70_run0 0 0 2 8 (-182923577977627) false = box12112_12_gram70_left := by decide +kernel

private def box12112_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram70_run0 0 0 2 8 (-182923577977627) true).map Grid.toRows)
private def box12112_12_gram70_right : Option (Grid 12) := box12112_12_gram70_rightRows.map Grid.ofRows
private theorem box12112_12_gram70_right_eq : splitChild? row12112Orientation.signs box12112_12_gram70_run0 0 0 2 8 (-182923577977627) true = box12112_12_gram70_right := by decide +kernel

private def box12112_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram70_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_12_gram71_run0 : Option (Grid 12) := box12112_12_gram71_run0Rows.map Grid.ofRows
private theorem box12112_12_gram71_run0_eq : (box12112_12_gram70_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_12_gram71_run0 := by decide +kernel

private theorem box12112_12_gram71_run : box12112_12_gram70_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_12_gram71_run0 :=
  box12112_12_gram71_run0_eq

def box12112_12_gram71 : Tree 12 := .close 1 0x8120
private theorem box12112_12_gram71_checked : box12112_12_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram70_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram71_run (by decide +kernel)

private theorem box12112_12_gram72_run : box12112_12_gram70_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram70_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram70_right

private def box12112_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram70_right 0 0 2 3 (33918302274027) false).map Grid.toRows)
private def box12112_12_gram72_left : Option (Grid 12) := box12112_12_gram72_leftRows.map Grid.ofRows
private theorem box12112_12_gram72_left_eq : splitChild? row12112Orientation.signs box12112_12_gram70_right 0 0 2 3 (33918302274027) false = box12112_12_gram72_left := by decide +kernel

private def box12112_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram70_right 0 0 2 3 (33918302274027) true).map Grid.toRows)
private def box12112_12_gram72_right : Option (Grid 12) := box12112_12_gram72_rightRows.map Grid.ofRows
private theorem box12112_12_gram72_right_eq : splitChild? row12112Orientation.signs box12112_12_gram70_right 0 0 2 3 (33918302274027) true = box12112_12_gram72_right := by decide +kernel

private def box12112_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram72_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_12_gram73_run0 : Option (Grid 12) := box12112_12_gram73_run0Rows.map Grid.ofRows
private theorem box12112_12_gram73_run0_eq : (box12112_12_gram72_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_12_gram73_run0 := by decide +kernel

private theorem box12112_12_gram73_run : box12112_12_gram72_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_12_gram73_run0 :=
  box12112_12_gram73_run0_eq

private def box12112_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram73_run0 0 0 3 6 (-45682091694091) false).map Grid.toRows)
private def box12112_12_gram73_left : Option (Grid 12) := box12112_12_gram73_leftRows.map Grid.ofRows
private theorem box12112_12_gram73_left_eq : splitChild? row12112Orientation.signs box12112_12_gram73_run0 0 0 3 6 (-45682091694091) false = box12112_12_gram73_left := by decide +kernel

private def box12112_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram73_run0 0 0 3 6 (-45682091694091) true).map Grid.toRows)
private def box12112_12_gram73_right : Option (Grid 12) := box12112_12_gram73_rightRows.map Grid.ofRows
private theorem box12112_12_gram73_right_eq : splitChild? row12112Orientation.signs box12112_12_gram73_run0 0 0 3 6 (-45682091694091) true = box12112_12_gram73_right := by decide +kernel

private def box12112_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram73_left.bind (run row12112Orientation.signs 26 0x91636132936121303210619771969163216361979176768386939365958292719276917271329286768386737263863265326132))).map Grid.toRows)
private def box12112_12_gram74_run0 : Option (Grid 12) := box12112_12_gram74_run0Rows.map Grid.ofRows
private theorem box12112_12_gram74_run0_eq : (box12112_12_gram73_left.bind (run row12112Orientation.signs 26 0x91636132936121303210619771969163216361979176768386939365958292719276917271329286768386737263863265326132)) = box12112_12_gram74_run0 := by decide +kernel

private theorem box12112_12_gram74_run : box12112_12_gram73_left.bind (run row12112Orientation.signs 26 0x91636132936121303210619771969163216361979176768386939365958292719276917271329286768386737263863265326132) = box12112_12_gram74_run0 :=
  box12112_12_gram74_run0_eq

def box12112_12_gram74 : Tree 12 := .close 26 0x91636132936121303210619771969163216361979176768386939365958292719276917271329286768386737263863265326132
private theorem box12112_12_gram74_checked : box12112_12_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram73_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram74_run (by decide +kernel)

private def box12112_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram73_right.bind (run row12112Orientation.signs 5 0x93659582927165326132))).map Grid.toRows)
private def box12112_12_gram75_run0 : Option (Grid 12) := box12112_12_gram75_run0Rows.map Grid.ofRows
private theorem box12112_12_gram75_run0_eq : (box12112_12_gram73_right.bind (run row12112Orientation.signs 5 0x93659582927165326132)) = box12112_12_gram75_run0 := by decide +kernel

private theorem box12112_12_gram75_run : box12112_12_gram73_right.bind (run row12112Orientation.signs 5 0x93659582927165326132) = box12112_12_gram75_run0 :=
  box12112_12_gram75_run0_eq

private def box12112_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram75_run0 0 0 2 8 (-171290758699652) false).map Grid.toRows)
private def box12112_12_gram75_left : Option (Grid 12) := box12112_12_gram75_leftRows.map Grid.ofRows
private theorem box12112_12_gram75_left_eq : splitChild? row12112Orientation.signs box12112_12_gram75_run0 0 0 2 8 (-171290758699652) false = box12112_12_gram75_left := by decide +kernel

private def box12112_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram75_run0 0 0 2 8 (-171290758699652) true).map Grid.toRows)
private def box12112_12_gram75_right : Option (Grid 12) := box12112_12_gram75_rightRows.map Grid.ofRows
private theorem box12112_12_gram75_right_eq : splitChild? row12112Orientation.signs box12112_12_gram75_run0 0 0 2 8 (-171290758699652) true = box12112_12_gram75_right := by decide +kernel

private def box12112_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram75_left.bind (run row12112Orientation.signs 22 0x3296936592656593956395829362927197616197719692769176728576837583728391837563538286328132))).map Grid.toRows)
private def box12112_12_gram76_run0 : Option (Grid 12) := box12112_12_gram76_run0Rows.map Grid.ofRows
private theorem box12112_12_gram76_run0_eq : (box12112_12_gram75_left.bind (run row12112Orientation.signs 22 0x3296936592656593956395829362927197616197719692769176728576837583728391837563538286328132)) = box12112_12_gram76_run0 := by decide +kernel

private theorem box12112_12_gram76_run : box12112_12_gram75_left.bind (run row12112Orientation.signs 22 0x3296936592656593956395829362927197616197719692769176728576837583728391837563538286328132) = box12112_12_gram76_run0 :=
  box12112_12_gram76_run0_eq

def box12112_12_gram76 : Tree 12 := .close 22 0x3296936592656593956395829362927197616197719692769176728576837583728391837563538286328132
private theorem box12112_12_gram76_checked : box12112_12_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram75_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram76_run (by decide +kernel)

private def box12112_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram75_right.bind (run row12112Orientation.signs 2 0x72857532))).map Grid.toRows)
private def box12112_12_gram77_run0 : Option (Grid 12) := box12112_12_gram77_run0Rows.map Grid.ofRows
private theorem box12112_12_gram77_run0_eq : (box12112_12_gram75_right.bind (run row12112Orientation.signs 2 0x72857532)) = box12112_12_gram77_run0 := by decide +kernel

private theorem box12112_12_gram77_run : box12112_12_gram75_right.bind (run row12112Orientation.signs 2 0x72857532) = box12112_12_gram77_run0 :=
  box12112_12_gram77_run0_eq

private def box12112_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram77_run0 0 0 2 3 (26991205180002) false).map Grid.toRows)
private def box12112_12_gram77_left : Option (Grid 12) := box12112_12_gram77_leftRows.map Grid.ofRows
private theorem box12112_12_gram77_left_eq : splitChild? row12112Orientation.signs box12112_12_gram77_run0 0 0 2 3 (26991205180002) false = box12112_12_gram77_left := by decide +kernel

private def box12112_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram77_run0 0 0 2 3 (26991205180002) true).map Grid.toRows)
private def box12112_12_gram77_right : Option (Grid 12) := box12112_12_gram77_rightRows.map Grid.ofRows
private theorem box12112_12_gram77_right_eq : splitChild? row12112Orientation.signs box12112_12_gram77_run0 0 0 2 3 (26991205180002) true = box12112_12_gram77_right := by decide +kernel

private def box12112_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram77_left.bind (run row12112Orientation.signs 27 0x312032969286869321639271619793657683958291729286869397839365958271329271928672857283865286327532653271322130))).map Grid.toRows)
private def box12112_12_gram78_run0 : Option (Grid 12) := box12112_12_gram78_run0Rows.map Grid.ofRows
private theorem box12112_12_gram78_run0_eq : (box12112_12_gram77_left.bind (run row12112Orientation.signs 27 0x312032969286869321639271619793657683958291729286869397839365958271329271928672857283865286327532653271322130)) = box12112_12_gram78_run0 := by decide +kernel

private theorem box12112_12_gram78_run : box12112_12_gram77_left.bind (run row12112Orientation.signs 27 0x312032969286869321639271619793657683958291729286869397839365958271329271928672857283865286327532653271322130) = box12112_12_gram78_run0 :=
  box12112_12_gram78_run0_eq

def box12112_12_gram78 : Tree 12 := .close 27 0x312032969286869321639271619793657683958291729286869397839365958271329271928672857283865286327532653271322130
private theorem box12112_12_gram78_checked : box12112_12_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram77_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram78_run (by decide +kernel)

private def box12112_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram77_right.bind (run row12112Orientation.signs 9 0x719676839183936286328132613292712130))).map Grid.toRows)
private def box12112_12_gram79_run0 : Option (Grid 12) := box12112_12_gram79_run0Rows.map Grid.ofRows
private theorem box12112_12_gram79_run0_eq : (box12112_12_gram77_right.bind (run row12112Orientation.signs 9 0x719676839183936286328132613292712130)) = box12112_12_gram79_run0 := by decide +kernel

private theorem box12112_12_gram79_run : box12112_12_gram77_right.bind (run row12112Orientation.signs 9 0x719676839183936286328132613292712130) = box12112_12_gram79_run0 :=
  box12112_12_gram79_run0_eq

def box12112_12_gram79 : Tree 12 := .close 9 0x719676839183936286328132613292712130
private theorem box12112_12_gram79_checked : box12112_12_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram77_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram79_run (by decide +kernel)

def box12112_12_gram77 : Tree 12 := .split 2 0x72857532 2 3 (26991205180002) box12112_12_gram78 box12112_12_gram79
private theorem box12112_12_gram77_checked : box12112_12_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram75_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram77_run box12112_12_gram77_left_eq box12112_12_gram77_right_eq box12112_12_gram78_checked box12112_12_gram79_checked

def box12112_12_gram75 : Tree 12 := .split 5 0x93659582927165326132 2 8 (-171290758699652) box12112_12_gram76 box12112_12_gram77
private theorem box12112_12_gram75_checked : box12112_12_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram73_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram75_run box12112_12_gram75_left_eq box12112_12_gram75_right_eq box12112_12_gram76_checked box12112_12_gram77_checked

def box12112_12_gram73 : Tree 12 := .split 2 0x72832130 3 6 (-45682091694091) box12112_12_gram74 box12112_12_gram75
private theorem box12112_12_gram73_checked : box12112_12_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram72_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram73_run box12112_12_gram73_left_eq box12112_12_gram73_right_eq box12112_12_gram74_checked box12112_12_gram75_checked

private def box12112_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram72_right.bind (run row12112Orientation.signs 9 0x719676839183936286328132613292712130))).map Grid.toRows)
private def box12112_12_gram80_run0 : Option (Grid 12) := box12112_12_gram80_run0Rows.map Grid.ofRows
private theorem box12112_12_gram80_run0_eq : (box12112_12_gram72_right.bind (run row12112Orientation.signs 9 0x719676839183936286328132613292712130)) = box12112_12_gram80_run0 := by decide +kernel

private theorem box12112_12_gram80_run : box12112_12_gram72_right.bind (run row12112Orientation.signs 9 0x719676839183936286328132613292712130) = box12112_12_gram80_run0 :=
  box12112_12_gram80_run0_eq

def box12112_12_gram80 : Tree 12 := .close 9 0x719676839183936286328132613292712130
private theorem box12112_12_gram80_checked : box12112_12_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram72_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram80_run (by decide +kernel)

def box12112_12_gram72 : Tree 12 := .split 0 0x0 2 3 (33918302274027) box12112_12_gram73 box12112_12_gram80
private theorem box12112_12_gram72_checked : box12112_12_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram70_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram72_run box12112_12_gram72_left_eq box12112_12_gram72_right_eq box12112_12_gram73_checked box12112_12_gram80_checked

def box12112_12_gram70 : Tree 12 := .split 4 0x7563726365326130 2 8 (-182923577977627) box12112_12_gram71 box12112_12_gram72
private theorem box12112_12_gram70_checked : box12112_12_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram66_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram70_run box12112_12_gram70_left_eq box12112_12_gram70_right_eq box12112_12_gram71_checked box12112_12_gram72_checked

def box12112_12_gram66 : Tree 12 := .split 4 0x7632728360322130 3 6 (-57675963514456) box12112_12_gram67 box12112_12_gram70
private theorem box12112_12_gram66_checked : box12112_12_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram65_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram66_run box12112_12_gram66_left_eq box12112_12_gram66_right_eq box12112_12_gram67_checked box12112_12_gram70_checked

private def box12112_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram65_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_12_gram81_run0 : Option (Grid 12) := box12112_12_gram81_run0Rows.map Grid.ofRows
private theorem box12112_12_gram81_run0_eq : (box12112_12_gram65_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_12_gram81_run0 := by decide +kernel

private theorem box12112_12_gram81_run : box12112_12_gram65_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_12_gram81_run0 :=
  box12112_12_gram81_run0_eq

def box12112_12_gram81 : Tree 12 := .close 1 0x8032
private theorem box12112_12_gram81_checked : box12112_12_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram65_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram81_run (by decide +kernel)

def box12112_12_gram65 : Tree 12 := .split 0 0x0 2 3 (47772496462076) box12112_12_gram66 box12112_12_gram81
private theorem box12112_12_gram65_checked : box12112_12_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram64_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram65_run box12112_12_gram65_left_eq box12112_12_gram65_right_eq box12112_12_gram66_checked box12112_12_gram81_checked

private theorem box12112_12_gram82_run : box12112_12_gram64_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram64_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram64_right

private def box12112_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram64_right 0 0 2 3 (48864586992275) false).map Grid.toRows)
private def box12112_12_gram82_left : Option (Grid 12) := box12112_12_gram82_leftRows.map Grid.ofRows
private theorem box12112_12_gram82_left_eq : splitChild? row12112Orientation.signs box12112_12_gram64_right 0 0 2 3 (48864586992275) false = box12112_12_gram82_left := by decide +kernel

private def box12112_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram64_right 0 0 2 3 (48864586992275) true).map Grid.toRows)
private def box12112_12_gram82_right : Option (Grid 12) := box12112_12_gram82_rightRows.map Grid.ofRows
private theorem box12112_12_gram82_right_eq : splitChild? row12112Orientation.signs box12112_12_gram64_right 0 0 2 3 (48864586992275) true = box12112_12_gram82_right := by decide +kernel

private def box12112_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram82_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_12_gram83_run0 : Option (Grid 12) := box12112_12_gram83_run0Rows.map Grid.ofRows
private theorem box12112_12_gram83_run0_eq : (box12112_12_gram82_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_12_gram83_run0 := by decide +kernel

private theorem box12112_12_gram83_run : box12112_12_gram82_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_12_gram83_run0 :=
  box12112_12_gram83_run0_eq

private def box12112_12_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram83_run0 0 0 3 6 (-57675963514456) false).map Grid.toRows)
private def box12112_12_gram83_left : Option (Grid 12) := box12112_12_gram83_leftRows.map Grid.ofRows
private theorem box12112_12_gram83_left_eq : splitChild? row12112Orientation.signs box12112_12_gram83_run0 0 0 3 6 (-57675963514456) false = box12112_12_gram83_left := by decide +kernel

private def box12112_12_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram83_run0 0 0 3 6 (-57675963514456) true).map Grid.toRows)
private def box12112_12_gram83_right : Option (Grid 12) := box12112_12_gram83_rightRows.map Grid.ofRows
private theorem box12112_12_gram83_right_eq : splitChild? row12112Orientation.signs box12112_12_gram83_run0 0 0 3 6 (-57675963514456) true = box12112_12_gram83_right := by decide +kernel

private def box12112_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram83_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_12_gram84_run0 : Option (Grid 12) := box12112_12_gram84_run0Rows.map Grid.ofRows
private theorem box12112_12_gram84_run0_eq : (box12112_12_gram83_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_12_gram84_run0 := by decide +kernel

private theorem box12112_12_gram84_run : box12112_12_gram83_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_12_gram84_run0 :=
  box12112_12_gram84_run0_eq

private def box12112_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram84_run0 0 0 2 8 (-136392300865727) false).map Grid.toRows)
private def box12112_12_gram84_left : Option (Grid 12) := box12112_12_gram84_leftRows.map Grid.ofRows
private theorem box12112_12_gram84_left_eq : splitChild? row12112Orientation.signs box12112_12_gram84_run0 0 0 2 8 (-136392300865727) false = box12112_12_gram84_left := by decide +kernel

private def box12112_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram84_run0 0 0 2 8 (-136392300865727) true).map Grid.toRows)
private def box12112_12_gram84_right : Option (Grid 12) := box12112_12_gram84_rightRows.map Grid.ofRows
private theorem box12112_12_gram84_right_eq : splitChild? row12112Orientation.signs box12112_12_gram84_run0 0 0 2 8 (-136392300865727) true = box12112_12_gram84_right := by decide +kernel

private def box12112_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram84_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_12_gram85_run0 : Option (Grid 12) := box12112_12_gram85_run0Rows.map Grid.ofRows
private theorem box12112_12_gram85_run0_eq : (box12112_12_gram84_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_12_gram85_run0 := by decide +kernel

private theorem box12112_12_gram85_run : box12112_12_gram84_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_12_gram85_run0 :=
  box12112_12_gram85_run0_eq

private def box12112_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram85_run0 0 0 2 3 (34464347539126) false).map Grid.toRows)
private def box12112_12_gram85_left : Option (Grid 12) := box12112_12_gram85_leftRows.map Grid.ofRows
private theorem box12112_12_gram85_left_eq : splitChild? row12112Orientation.signs box12112_12_gram85_run0 0 0 2 3 (34464347539126) false = box12112_12_gram85_left := by decide +kernel

private def box12112_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram85_run0 0 0 2 3 (34464347539126) true).map Grid.toRows)
private def box12112_12_gram85_right : Option (Grid 12) := box12112_12_gram85_rightRows.map Grid.ofRows
private theorem box12112_12_gram85_right_eq : splitChild? row12112Orientation.signs box12112_12_gram85_run0 0 0 2 3 (34464347539126) true = box12112_12_gram85_right := by decide +kernel

private def box12112_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram85_left.bind (run row12112Orientation.signs 3 0x958292712130))).map Grid.toRows)
private def box12112_12_gram86_run0 : Option (Grid 12) := box12112_12_gram86_run0Rows.map Grid.ofRows
private theorem box12112_12_gram86_run0_eq : (box12112_12_gram85_left.bind (run row12112Orientation.signs 3 0x958292712130)) = box12112_12_gram86_run0 := by decide +kernel

private theorem box12112_12_gram86_run : box12112_12_gram85_left.bind (run row12112Orientation.signs 3 0x958292712130) = box12112_12_gram86_run0 :=
  box12112_12_gram86_run0_eq

private def box12112_12_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram86_run0 0 0 3 6 (-69669835334821) false).map Grid.toRows)
private def box12112_12_gram86_left : Option (Grid 12) := box12112_12_gram86_leftRows.map Grid.ofRows
private theorem box12112_12_gram86_left_eq : splitChild? row12112Orientation.signs box12112_12_gram86_run0 0 0 3 6 (-69669835334821) false = box12112_12_gram86_left := by decide +kernel

private def box12112_12_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram86_run0 0 0 3 6 (-69669835334821) true).map Grid.toRows)
private def box12112_12_gram86_right : Option (Grid 12) := box12112_12_gram86_rightRows.map Grid.ofRows
private theorem box12112_12_gram86_right_eq : splitChild? row12112Orientation.signs box12112_12_gram86_run0 0 0 3 6 (-69669835334821) true = box12112_12_gram86_right := by decide +kernel

private def box12112_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram86_left.bind (run row12112Orientation.signs 6 0x928686959285956386326532))).map Grid.toRows)
private def box12112_12_gram87_run0 : Option (Grid 12) := box12112_12_gram87_run0Rows.map Grid.ofRows
private theorem box12112_12_gram87_run0_eq : (box12112_12_gram86_left.bind (run row12112Orientation.signs 6 0x928686959285956386326532)) = box12112_12_gram87_run0 := by decide +kernel

private theorem box12112_12_gram87_run : box12112_12_gram86_left.bind (run row12112Orientation.signs 6 0x928686959285956386326532) = box12112_12_gram87_run0 :=
  box12112_12_gram87_run0_eq

def box12112_12_gram87 : Tree 12 := .close 6 0x928686959285956386326532
private theorem box12112_12_gram87_checked : box12112_12_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram86_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram87_run (by decide +kernel)

private def box12112_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram86_right.bind (run row12112Orientation.signs 6 0x829692859563936286526532))).map Grid.toRows)
private def box12112_12_gram88_run0 : Option (Grid 12) := box12112_12_gram88_run0Rows.map Grid.ofRows
private theorem box12112_12_gram88_run0_eq : (box12112_12_gram86_right.bind (run row12112Orientation.signs 6 0x829692859563936286526532)) = box12112_12_gram88_run0 := by decide +kernel

private theorem box12112_12_gram88_run : box12112_12_gram86_right.bind (run row12112Orientation.signs 6 0x829692859563936286526532) = box12112_12_gram88_run0 :=
  box12112_12_gram88_run0_eq

def box12112_12_gram88 : Tree 12 := .close 6 0x829692859563936286526532
private theorem box12112_12_gram88_checked : box12112_12_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram86_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram88_run (by decide +kernel)

def box12112_12_gram86 : Tree 12 := .split 3 0x958292712130 3 6 (-69669835334821) box12112_12_gram87 box12112_12_gram88
private theorem box12112_12_gram86_checked : box12112_12_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram85_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram86_run box12112_12_gram86_left_eq box12112_12_gram86_right_eq box12112_12_gram87_checked box12112_12_gram88_checked

private def box12112_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram85_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130))).map Grid.toRows)
private def box12112_12_gram89_run0 : Option (Grid 12) := box12112_12_gram89_run0Rows.map Grid.ofRows
private theorem box12112_12_gram89_run0_eq : (box12112_12_gram85_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130)) = box12112_12_gram89_run0 := by decide +kernel

private theorem box12112_12_gram89_run : box12112_12_gram85_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130) = box12112_12_gram89_run0 :=
  box12112_12_gram89_run0_eq

def box12112_12_gram89 : Tree 12 := .close 6 0x829692639362863292712130
private theorem box12112_12_gram89_checked : box12112_12_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram85_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram89_run (by decide +kernel)

def box12112_12_gram85 : Tree 12 := .split 1 0x7283 2 3 (34464347539126) box12112_12_gram86 box12112_12_gram89
private theorem box12112_12_gram85_checked : box12112_12_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram84_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram85_run box12112_12_gram85_left_eq box12112_12_gram85_right_eq box12112_12_gram86_checked box12112_12_gram89_checked

private theorem box12112_12_gram90_run : box12112_12_gram84_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram84_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram84_right

private def box12112_12_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram84_right 0 0 2 3 (34464347539126) false).map Grid.toRows)
private def box12112_12_gram90_left : Option (Grid 12) := box12112_12_gram90_leftRows.map Grid.ofRows
private theorem box12112_12_gram90_left_eq : splitChild? row12112Orientation.signs box12112_12_gram84_right 0 0 2 3 (34464347539126) false = box12112_12_gram90_left := by decide +kernel

private def box12112_12_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram84_right 0 0 2 3 (34464347539126) true).map Grid.toRows)
private def box12112_12_gram90_right : Option (Grid 12) := box12112_12_gram90_rightRows.map Grid.ofRows
private theorem box12112_12_gram90_right_eq : splitChild? row12112Orientation.signs box12112_12_gram84_right 0 0 2 3 (34464347539126) true = box12112_12_gram90_right := by decide +kernel

private def box12112_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram90_left.bind (run row12112Orientation.signs 4 0x9271728353822130))).map Grid.toRows)
private def box12112_12_gram91_run0 : Option (Grid 12) := box12112_12_gram91_run0Rows.map Grid.ofRows
private theorem box12112_12_gram91_run0_eq : (box12112_12_gram90_left.bind (run row12112Orientation.signs 4 0x9271728353822130)) = box12112_12_gram91_run0 := by decide +kernel

private theorem box12112_12_gram91_run : box12112_12_gram90_left.bind (run row12112Orientation.signs 4 0x9271728353822130) = box12112_12_gram91_run0 :=
  box12112_12_gram91_run0_eq

private def box12112_12_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram91_run0 0 0 3 6 (-69669835334821) false).map Grid.toRows)
private def box12112_12_gram91_left : Option (Grid 12) := box12112_12_gram91_leftRows.map Grid.ofRows
private theorem box12112_12_gram91_left_eq : splitChild? row12112Orientation.signs box12112_12_gram91_run0 0 0 3 6 (-69669835334821) false = box12112_12_gram91_left := by decide +kernel

private def box12112_12_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram91_run0 0 0 3 6 (-69669835334821) true).map Grid.toRows)
private def box12112_12_gram91_right : Option (Grid 12) := box12112_12_gram91_rightRows.map Grid.ofRows
private theorem box12112_12_gram91_right_eq : splitChild? row12112Orientation.signs box12112_12_gram91_run0 0 0 3 6 (-69669835334821) true = box12112_12_gram91_right := by decide +kernel

private def box12112_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram91_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532))).map Grid.toRows)
private def box12112_12_gram92_run0 : Option (Grid 12) := box12112_12_gram92_run0Rows.map Grid.ofRows
private theorem box12112_12_gram92_run0_eq : (box12112_12_gram91_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532)) = box12112_12_gram92_run0 := by decide +kernel

private theorem box12112_12_gram92_run : box12112_12_gram91_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532) = box12112_12_gram92_run0 :=
  box12112_12_gram92_run0_eq

def box12112_12_gram92 : Tree 12 := .close 6 0x829692859563936286326532
private theorem box12112_12_gram92_checked : box12112_12_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram91_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram92_run (by decide +kernel)

private def box12112_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram91_right.bind (run row12112Orientation.signs 16 0x9286928586939563936286526532659853989586928692859563936286326532))).map Grid.toRows)
private def box12112_12_gram93_run0 : Option (Grid 12) := box12112_12_gram93_run0Rows.map Grid.ofRows
private theorem box12112_12_gram93_run0_eq : (box12112_12_gram91_right.bind (run row12112Orientation.signs 16 0x9286928586939563936286526532659853989586928692859563936286326532)) = box12112_12_gram93_run0 := by decide +kernel

private theorem box12112_12_gram93_run : box12112_12_gram91_right.bind (run row12112Orientation.signs 16 0x9286928586939563936286526532659853989586928692859563936286326532) = box12112_12_gram93_run0 :=
  box12112_12_gram93_run0_eq

def box12112_12_gram93 : Tree 12 := .close 16 0x9286928586939563936286526532659853989586928692859563936286326532
private theorem box12112_12_gram93_checked : box12112_12_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram91_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram93_run (by decide +kernel)

def box12112_12_gram91 : Tree 12 := .split 4 0x9271728353822130 3 6 (-69669835334821) box12112_12_gram92 box12112_12_gram93
private theorem box12112_12_gram91_checked : box12112_12_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram90_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram91_run box12112_12_gram91_left_eq box12112_12_gram91_right_eq box12112_12_gram92_checked box12112_12_gram93_checked

private def box12112_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram90_right.bind (run row12112Orientation.signs 16 0x9862865265988296928595638692958295629263936286526532927172832130))).map Grid.toRows)
private def box12112_12_gram94_run0 : Option (Grid 12) := box12112_12_gram94_run0Rows.map Grid.ofRows
private theorem box12112_12_gram94_run0_eq : (box12112_12_gram90_right.bind (run row12112Orientation.signs 16 0x9862865265988296928595638692958295629263936286526532927172832130)) = box12112_12_gram94_run0 := by decide +kernel

private theorem box12112_12_gram94_run : box12112_12_gram90_right.bind (run row12112Orientation.signs 16 0x9862865265988296928595638692958295629263936286526532927172832130) = box12112_12_gram94_run0 :=
  box12112_12_gram94_run0_eq

def box12112_12_gram94 : Tree 12 := .close 16 0x9862865265988296928595638692958295629263936286526532927172832130
private theorem box12112_12_gram94_checked : box12112_12_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram90_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram94_run (by decide +kernel)

def box12112_12_gram90 : Tree 12 := .split 0 0x0 2 3 (34464347539126) box12112_12_gram91 box12112_12_gram94
private theorem box12112_12_gram90_checked : box12112_12_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram84_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram90_run box12112_12_gram90_left_eq box12112_12_gram90_right_eq box12112_12_gram91_checked box12112_12_gram94_checked

def box12112_12_gram84 : Tree 12 := .split 2 0x86737263 2 8 (-136392300865727) box12112_12_gram85 box12112_12_gram90
private theorem box12112_12_gram84_checked : box12112_12_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram83_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram84_run box12112_12_gram84_left_eq box12112_12_gram84_right_eq box12112_12_gram85_checked box12112_12_gram90_checked

private def box12112_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram83_right.bind (run row12112Orientation.signs 3 0x726365326130))).map Grid.toRows)
private def box12112_12_gram95_run0 : Option (Grid 12) := box12112_12_gram95_run0Rows.map Grid.ofRows
private theorem box12112_12_gram95_run0_eq : (box12112_12_gram83_right.bind (run row12112Orientation.signs 3 0x726365326130)) = box12112_12_gram95_run0 := by decide +kernel

private theorem box12112_12_gram95_run : box12112_12_gram83_right.bind (run row12112Orientation.signs 3 0x726365326130) = box12112_12_gram95_run0 :=
  box12112_12_gram95_run0_eq

private def box12112_12_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram95_run0 0 0 2 8 (-136392300865727) false).map Grid.toRows)
private def box12112_12_gram95_left : Option (Grid 12) := box12112_12_gram95_leftRows.map Grid.ofRows
private theorem box12112_12_gram95_left_eq : splitChild? row12112Orientation.signs box12112_12_gram95_run0 0 0 2 8 (-136392300865727) false = box12112_12_gram95_left := by decide +kernel

private def box12112_12_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram95_run0 0 0 2 8 (-136392300865727) true).map Grid.toRows)
private def box12112_12_gram95_right : Option (Grid 12) := box12112_12_gram95_rightRows.map Grid.ofRows
private theorem box12112_12_gram95_right_eq : splitChild? row12112Orientation.signs box12112_12_gram95_run0 0 0 2 8 (-136392300865727) true = box12112_12_gram95_right := by decide +kernel

private def box12112_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram95_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_12_gram96_run0 : Option (Grid 12) := box12112_12_gram96_run0Rows.map Grid.ofRows
private theorem box12112_12_gram96_run0_eq : (box12112_12_gram95_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_12_gram96_run0 := by decide +kernel

private theorem box12112_12_gram96_run : box12112_12_gram95_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_12_gram96_run0 :=
  box12112_12_gram96_run0_eq

private def box12112_12_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram96_run0 0 0 2 3 (34464347539126) false).map Grid.toRows)
private def box12112_12_gram96_left : Option (Grid 12) := box12112_12_gram96_leftRows.map Grid.ofRows
private theorem box12112_12_gram96_left_eq : splitChild? row12112Orientation.signs box12112_12_gram96_run0 0 0 2 3 (34464347539126) false = box12112_12_gram96_left := by decide +kernel

private def box12112_12_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram96_run0 0 0 2 3 (34464347539126) true).map Grid.toRows)
private def box12112_12_gram96_right : Option (Grid 12) := box12112_12_gram96_rightRows.map Grid.ofRows
private theorem box12112_12_gram96_right_eq : splitChild? row12112Orientation.signs box12112_12_gram96_run0 0 0 2 3 (34464347539126) true = box12112_12_gram96_right := by decide +kernel

private def box12112_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram96_left.bind (run row12112Orientation.signs 5 0x51628652653292712130))).map Grid.toRows)
private def box12112_12_gram97_run0 : Option (Grid 12) := box12112_12_gram97_run0Rows.map Grid.ofRows
private theorem box12112_12_gram97_run0_eq : (box12112_12_gram96_left.bind (run row12112Orientation.signs 5 0x51628652653292712130)) = box12112_12_gram97_run0 := by decide +kernel

private theorem box12112_12_gram97_run : box12112_12_gram96_left.bind (run row12112Orientation.signs 5 0x51628652653292712130) = box12112_12_gram97_run0 :=
  box12112_12_gram97_run0_eq

private def box12112_12_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram97_run0 0 0 3 6 (-45682091694091) false).map Grid.toRows)
private def box12112_12_gram97_left : Option (Grid 12) := box12112_12_gram97_leftRows.map Grid.ofRows
private theorem box12112_12_gram97_left_eq : splitChild? row12112Orientation.signs box12112_12_gram97_run0 0 0 3 6 (-45682091694091) false = box12112_12_gram97_left := by decide +kernel

private def box12112_12_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram97_run0 0 0 3 6 (-45682091694091) true).map Grid.toRows)
private def box12112_12_gram97_right : Option (Grid 12) := box12112_12_gram97_rightRows.map Grid.ofRows
private theorem box12112_12_gram97_right_eq : splitChild? row12112Orientation.signs box12112_12_gram97_run0 0 0 3 6 (-45682091694091) true = box12112_12_gram97_right := by decide +kernel

private def box12112_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram97_left.bind (run row12112Orientation.signs 1 0x9362))).map Grid.toRows)
private def box12112_12_gram98_run0 : Option (Grid 12) := box12112_12_gram98_run0Rows.map Grid.ofRows
private theorem box12112_12_gram98_run0_eq : (box12112_12_gram97_left.bind (run row12112Orientation.signs 1 0x9362)) = box12112_12_gram98_run0 := by decide +kernel

private theorem box12112_12_gram98_run : box12112_12_gram97_left.bind (run row12112Orientation.signs 1 0x9362) = box12112_12_gram98_run0 :=
  box12112_12_gram98_run0_eq

private def box12112_12_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram98_run0 0 0 2 8 (-148025120143702) false).map Grid.toRows)
private def box12112_12_gram98_left : Option (Grid 12) := box12112_12_gram98_leftRows.map Grid.ofRows
private theorem box12112_12_gram98_left_eq : splitChild? row12112Orientation.signs box12112_12_gram98_run0 0 0 2 8 (-148025120143702) false = box12112_12_gram98_left := by decide +kernel

private def box12112_12_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram98_run0 0 0 2 8 (-148025120143702) true).map Grid.toRows)
private def box12112_12_gram98_right : Option (Grid 12) := box12112_12_gram98_rightRows.map Grid.ofRows
private theorem box12112_12_gram98_right_eq : splitChild? row12112Orientation.signs box12112_12_gram98_run0 0 0 2 8 (-148025120143702) true = box12112_12_gram98_right := by decide +kernel

private def box12112_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram98_left.bind (run row12112Orientation.signs 14 0x82969263936592839582927192769365958291729286768372838632))).map Grid.toRows)
private def box12112_12_gram99_run0 : Option (Grid 12) := box12112_12_gram99_run0Rows.map Grid.ofRows
private theorem box12112_12_gram99_run0_eq : (box12112_12_gram98_left.bind (run row12112Orientation.signs 14 0x82969263936592839582927192769365958291729286768372838632)) = box12112_12_gram99_run0 := by decide +kernel

private theorem box12112_12_gram99_run : box12112_12_gram98_left.bind (run row12112Orientation.signs 14 0x82969263936592839582927192769365958291729286768372838632) = box12112_12_gram99_run0 :=
  box12112_12_gram99_run0_eq

def box12112_12_gram99 : Tree 12 := .close 14 0x82969263936592839582927192769365958291729286768372838632
private theorem box12112_12_gram99_checked : box12112_12_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram98_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram99_run (by decide +kernel)

private def box12112_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram98_right.bind (run row12112Orientation.signs 8 0x92869276928576837283956353828632))).map Grid.toRows)
private def box12112_12_gram100_run0 : Option (Grid 12) := box12112_12_gram100_run0Rows.map Grid.ofRows
private theorem box12112_12_gram100_run0_eq : (box12112_12_gram98_right.bind (run row12112Orientation.signs 8 0x92869276928576837283956353828632)) = box12112_12_gram100_run0 := by decide +kernel

private theorem box12112_12_gram100_run : box12112_12_gram98_right.bind (run row12112Orientation.signs 8 0x92869276928576837283956353828632) = box12112_12_gram100_run0 :=
  box12112_12_gram100_run0_eq

def box12112_12_gram100 : Tree 12 := .close 8 0x92869276928576837283956353828632
private theorem box12112_12_gram100_checked : box12112_12_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram98_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram100_run (by decide +kernel)

def box12112_12_gram98 : Tree 12 := .split 1 0x9362 2 8 (-148025120143702) box12112_12_gram99 box12112_12_gram100
private theorem box12112_12_gram98_checked : box12112_12_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram97_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram98_run box12112_12_gram98_left_eq box12112_12_gram98_right_eq box12112_12_gram99_checked box12112_12_gram100_checked

private def box12112_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram97_right.bind (run row12112Orientation.signs 4 0x5163865265326132))).map Grid.toRows)
private def box12112_12_gram101_run0 : Option (Grid 12) := box12112_12_gram101_run0Rows.map Grid.ofRows
private theorem box12112_12_gram101_run0_eq : (box12112_12_gram97_right.bind (run row12112Orientation.signs 4 0x5163865265326132)) = box12112_12_gram101_run0 := by decide +kernel

private theorem box12112_12_gram101_run : box12112_12_gram97_right.bind (run row12112Orientation.signs 4 0x5163865265326132) = box12112_12_gram101_run0 :=
  box12112_12_gram101_run0_eq

private def box12112_12_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram101_run0 0 0 2 8 (-148025120143702) false).map Grid.toRows)
private def box12112_12_gram101_left : Option (Grid 12) := box12112_12_gram101_leftRows.map Grid.ofRows
private theorem box12112_12_gram101_left_eq : splitChild? row12112Orientation.signs box12112_12_gram101_run0 0 0 2 8 (-148025120143702) false = box12112_12_gram101_left := by decide +kernel

private def box12112_12_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram101_run0 0 0 2 8 (-148025120143702) true).map Grid.toRows)
private def box12112_12_gram101_right : Option (Grid 12) := box12112_12_gram101_rightRows.map Grid.ofRows
private theorem box12112_12_gram101_right_eq : splitChild? row12112Orientation.signs box12112_12_gram101_run0 0 0 2 8 (-148025120143702) true = box12112_12_gram101_right := by decide +kernel

private def box12112_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram101_left.bind (run row12112Orientation.signs 14 0xb372b263b372b263b372b263b372b173b263b372b276768372838632))).map Grid.toRows)
private def box12112_12_gram102_run0 : Option (Grid 12) := box12112_12_gram102_run0Rows.map Grid.ofRows
private theorem box12112_12_gram102_run0_eq : (box12112_12_gram101_left.bind (run row12112Orientation.signs 14 0xb372b263b372b263b372b263b372b173b263b372b276768372838632)) = box12112_12_gram102_run0 := by decide +kernel

private theorem box12112_12_gram102_run : box12112_12_gram101_left.bind (run row12112Orientation.signs 14 0xb372b263b372b263b372b263b372b173b263b372b276768372838632) = box12112_12_gram102_run0 :=
  box12112_12_gram102_run0_eq

private def box12112_12_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram102_run0 0 0 2 3 (27264227812552) false).map Grid.toRows)
private def box12112_12_gram102_left : Option (Grid 12) := box12112_12_gram102_leftRows.map Grid.ofRows
private theorem box12112_12_gram102_left_eq : splitChild? row12112Orientation.signs box12112_12_gram102_run0 0 0 2 3 (27264227812552) false = box12112_12_gram102_left := by decide +kernel

private def box12112_12_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram102_run0 0 0 2 3 (27264227812552) true).map Grid.toRows)
private def box12112_12_gram102_right : Option (Grid 12) := box12112_12_gram102_rightRows.map Grid.ofRows
private theorem box12112_12_gram102_right_eq : splitChild? row12112Orientation.signs box12112_12_gram102_run0 0 0 2 3 (27264227812552) true = box12112_12_gram102_right := by decide +kernel

private def box12112_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram102_left.bind (run row12112Orientation.signs 18 0xb1a5a194b563b37291726532b1327132513292867283b26351635382b372863261322130))).map Grid.toRows)
private def box12112_12_gram103_run0 : Option (Grid 12) := box12112_12_gram103_run0Rows.map Grid.ofRows
private theorem box12112_12_gram103_run0_eq : (box12112_12_gram102_left.bind (run row12112Orientation.signs 18 0xb1a5a194b563b37291726532b1327132513292867283b26351635382b372863261322130)) = box12112_12_gram103_run0 := by decide +kernel

private theorem box12112_12_gram103_run : box12112_12_gram102_left.bind (run row12112Orientation.signs 18 0xb1a5a194b563b37291726532b1327132513292867283b26351635382b372863261322130) = box12112_12_gram103_run0 :=
  box12112_12_gram103_run0_eq

def box12112_12_gram103 : Tree 12 := .close 18 0xb1a5a194b563b37291726532b1327132513292867283b26351635382b372863261322130
private theorem box12112_12_gram103_checked : box12112_12_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram102_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram103_run (by decide +kernel)

private def box12112_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram102_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130))).map Grid.toRows)
private def box12112_12_gram104_run0 : Option (Grid 12) := box12112_12_gram104_run0Rows.map Grid.ofRows
private theorem box12112_12_gram104_run0_eq : (box12112_12_gram102_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130)) = box12112_12_gram104_run0 := by decide +kernel

private theorem box12112_12_gram104_run : box12112_12_gram102_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130) = box12112_12_gram104_run0 :=
  box12112_12_gram104_run0_eq

def box12112_12_gram104 : Tree 12 := .close 10 0xb1a5a19491839362b532b1328132513292712130
private theorem box12112_12_gram104_checked : box12112_12_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram102_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram104_run (by decide +kernel)

def box12112_12_gram102 : Tree 12 := .split 14 0xb372b263b372b263b372b263b372b173b263b372b276768372838632 2 3 (27264227812552) box12112_12_gram103 box12112_12_gram104
private theorem box12112_12_gram102_checked : box12112_12_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram101_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram102_run box12112_12_gram102_left_eq box12112_12_gram102_right_eq box12112_12_gram103_checked box12112_12_gram104_checked

private def box12112_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram101_right.bind (run row12112Orientation.signs 22 0xb194b963b972b3729172b962b132729676b3b2639263b3729283b263b163b37293629286b276768372838632))).map Grid.toRows)
private def box12112_12_gram105_run0 : Option (Grid 12) := box12112_12_gram105_run0Rows.map Grid.ofRows
private theorem box12112_12_gram105_run0_eq : (box12112_12_gram101_right.bind (run row12112Orientation.signs 22 0xb194b963b972b3729172b962b132729676b3b2639263b3729283b263b163b37293629286b276768372838632)) = box12112_12_gram105_run0 := by decide +kernel

private theorem box12112_12_gram105_run : box12112_12_gram101_right.bind (run row12112Orientation.signs 22 0xb194b963b972b3729172b962b132729676b3b2639263b3729283b263b163b37293629286b276768372838632) = box12112_12_gram105_run0 :=
  box12112_12_gram105_run0_eq

def box12112_12_gram105 : Tree 12 := .close 22 0xb194b963b972b3729172b962b132729676b3b2639263b3729283b263b163b37293629286b276768372838632
private theorem box12112_12_gram105_checked : box12112_12_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram101_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram105_run (by decide +kernel)

def box12112_12_gram101 : Tree 12 := .split 4 0x5163865265326132 2 8 (-148025120143702) box12112_12_gram102 box12112_12_gram105
private theorem box12112_12_gram101_checked : box12112_12_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram97_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram101_run box12112_12_gram101_left_eq box12112_12_gram101_right_eq box12112_12_gram102_checked box12112_12_gram105_checked

def box12112_12_gram97 : Tree 12 := .split 5 0x51628652653292712130 3 6 (-45682091694091) box12112_12_gram98 box12112_12_gram101
private theorem box12112_12_gram97_checked : box12112_12_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram96_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram97_run box12112_12_gram97_left_eq box12112_12_gram97_right_eq box12112_12_gram98_checked box12112_12_gram101_checked

private def box12112_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram96_right.bind (run row12112Orientation.signs 10 0x9263958292717283726391729362863292712130))).map Grid.toRows)
private def box12112_12_gram106_run0 : Option (Grid 12) := box12112_12_gram106_run0Rows.map Grid.ofRows
private theorem box12112_12_gram106_run0_eq : (box12112_12_gram96_right.bind (run row12112Orientation.signs 10 0x9263958292717283726391729362863292712130)) = box12112_12_gram106_run0 := by decide +kernel

private theorem box12112_12_gram106_run : box12112_12_gram96_right.bind (run row12112Orientation.signs 10 0x9263958292717283726391729362863292712130) = box12112_12_gram106_run0 :=
  box12112_12_gram106_run0_eq

private def box12112_12_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram106_run0 0 0 3 6 (-45682091694091) false).map Grid.toRows)
private def box12112_12_gram106_left : Option (Grid 12) := box12112_12_gram106_leftRows.map Grid.ofRows
private theorem box12112_12_gram106_left_eq : splitChild? row12112Orientation.signs box12112_12_gram106_run0 0 0 3 6 (-45682091694091) false = box12112_12_gram106_left := by decide +kernel

private def box12112_12_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram106_run0 0 0 3 6 (-45682091694091) true).map Grid.toRows)
private def box12112_12_gram106_right : Option (Grid 12) := box12112_12_gram106_rightRows.map Grid.ofRows
private theorem box12112_12_gram106_right_eq : splitChild? row12112Orientation.signs box12112_12_gram106_run0 0 0 3 6 (-45682091694091) true = box12112_12_gram106_right := by decide +kernel

private def box12112_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram106_left.bind (run row12112Orientation.signs 7 0x9286869592859563956286326532))).map Grid.toRows)
private def box12112_12_gram107_run0 : Option (Grid 12) := box12112_12_gram107_run0Rows.map Grid.ofRows
private theorem box12112_12_gram107_run0_eq : (box12112_12_gram106_left.bind (run row12112Orientation.signs 7 0x9286869592859563956286326532)) = box12112_12_gram107_run0 := by decide +kernel

private theorem box12112_12_gram107_run : box12112_12_gram106_left.bind (run row12112Orientation.signs 7 0x9286869592859563956286326532) = box12112_12_gram107_run0 :=
  box12112_12_gram107_run0_eq

def box12112_12_gram107 : Tree 12 := .close 7 0x9286869592859563956286326532
private theorem box12112_12_gram107_checked : box12112_12_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram106_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram107_run (by decide +kernel)

private def box12112_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram106_right.bind (run row12112Orientation.signs 2 0x92636532))).map Grid.toRows)
private def box12112_12_gram108_run0 : Option (Grid 12) := box12112_12_gram108_run0Rows.map Grid.ofRows
private theorem box12112_12_gram108_run0_eq : (box12112_12_gram106_right.bind (run row12112Orientation.signs 2 0x92636532)) = box12112_12_gram108_run0 := by decide +kernel

private theorem box12112_12_gram108_run : box12112_12_gram106_right.bind (run row12112Orientation.signs 2 0x92636532) = box12112_12_gram108_run0 :=
  box12112_12_gram108_run0_eq

private def box12112_12_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram108_run0 0 0 2 8 (-148025120143702) false).map Grid.toRows)
private def box12112_12_gram108_left : Option (Grid 12) := box12112_12_gram108_leftRows.map Grid.ofRows
private theorem box12112_12_gram108_left_eq : splitChild? row12112Orientation.signs box12112_12_gram108_run0 0 0 2 8 (-148025120143702) false = box12112_12_gram108_left := by decide +kernel

private def box12112_12_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram108_run0 0 0 2 8 (-148025120143702) true).map Grid.toRows)
private def box12112_12_gram108_right : Option (Grid 12) := box12112_12_gram108_rightRows.map Grid.ofRows
private theorem box12112_12_gram108_right_eq : splitChild? row12112Orientation.signs box12112_12_gram108_run0 0 0 2 8 (-148025120143702) true = box12112_12_gram108_right := by decide +kernel

private def box12112_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram108_left.bind (run row12112Orientation.signs 3 0x829686928632))).map Grid.toRows)
private def box12112_12_gram109_run0 : Option (Grid 12) := box12112_12_gram109_run0Rows.map Grid.ofRows
private theorem box12112_12_gram109_run0_eq : (box12112_12_gram108_left.bind (run row12112Orientation.signs 3 0x829686928632)) = box12112_12_gram109_run0 := by decide +kernel

private theorem box12112_12_gram109_run : box12112_12_gram108_left.bind (run row12112Orientation.signs 3 0x829686928632) = box12112_12_gram109_run0 :=
  box12112_12_gram109_run0_eq

def box12112_12_gram109 : Tree 12 := .close 3 0x829686928632
private theorem box12112_12_gram109_checked : box12112_12_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram108_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram109_run (by decide +kernel)

private def box12112_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram108_right.bind (run row12112Orientation.signs 7 0x8296928595639562936292868652))).map Grid.toRows)
private def box12112_12_gram110_run0 : Option (Grid 12) := box12112_12_gram110_run0Rows.map Grid.ofRows
private theorem box12112_12_gram110_run0_eq : (box12112_12_gram108_right.bind (run row12112Orientation.signs 7 0x8296928595639562936292868652)) = box12112_12_gram110_run0 := by decide +kernel

private theorem box12112_12_gram110_run : box12112_12_gram108_right.bind (run row12112Orientation.signs 7 0x8296928595639562936292868652) = box12112_12_gram110_run0 :=
  box12112_12_gram110_run0_eq

def box12112_12_gram110 : Tree 12 := .close 7 0x8296928595639562936292868652
private theorem box12112_12_gram110_checked : box12112_12_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram108_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram110_run (by decide +kernel)

def box12112_12_gram108 : Tree 12 := .split 2 0x92636532 2 8 (-148025120143702) box12112_12_gram109 box12112_12_gram110
private theorem box12112_12_gram108_checked : box12112_12_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram106_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram108_run box12112_12_gram108_left_eq box12112_12_gram108_right_eq box12112_12_gram109_checked box12112_12_gram110_checked

def box12112_12_gram106 : Tree 12 := .split 10 0x9263958292717283726391729362863292712130 3 6 (-45682091694091) box12112_12_gram107 box12112_12_gram108
private theorem box12112_12_gram106_checked : box12112_12_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram96_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram106_run box12112_12_gram106_left_eq box12112_12_gram106_right_eq box12112_12_gram107_checked box12112_12_gram108_checked

def box12112_12_gram96 : Tree 12 := .split 1 0x7283 2 3 (34464347539126) box12112_12_gram97 box12112_12_gram106
private theorem box12112_12_gram96_checked : box12112_12_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram95_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram96_run box12112_12_gram96_left_eq box12112_12_gram96_right_eq box12112_12_gram97_checked box12112_12_gram106_checked

private def box12112_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram95_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_12_gram111_run0 : Option (Grid 12) := box12112_12_gram111_run0Rows.map Grid.ofRows
private theorem box12112_12_gram111_run0_eq : (box12112_12_gram95_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_12_gram111_run0 := by decide +kernel

private theorem box12112_12_gram111_run : box12112_12_gram95_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_12_gram111_run0 :=
  box12112_12_gram111_run0_eq

private def box12112_12_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram111_run0 0 0 2 3 (34464347539126) false).map Grid.toRows)
private def box12112_12_gram111_left : Option (Grid 12) := box12112_12_gram111_leftRows.map Grid.ofRows
private theorem box12112_12_gram111_left_eq : splitChild? row12112Orientation.signs box12112_12_gram111_run0 0 0 2 3 (34464347539126) false = box12112_12_gram111_left := by decide +kernel

private def box12112_12_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram111_run0 0 0 2 3 (34464347539126) true).map Grid.toRows)
private def box12112_12_gram111_right : Option (Grid 12) := box12112_12_gram111_rightRows.map Grid.ofRows
private theorem box12112_12_gram111_right_eq : splitChild? row12112Orientation.signs box12112_12_gram111_run0 0 0 2 3 (34464347539126) true = box12112_12_gram111_right := by decide +kernel

private def box12112_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram111_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b873b832b532b432b13254bab3874296b873b263b4536453431054bab387b873b832b532b43240314310b387b873b263b83240314310b387b873b263b372b8324031b2639263b3724381b13042989283b263b063b372936265328132513242109286b276768372838163516353825162863261322130))).map Grid.toRows)
private def box12112_12_gram112_run0 : Option (Grid 12) := box12112_12_gram112_run0Rows.map Grid.ofRows
private theorem box12112_12_gram112_run0_eq : (box12112_12_gram111_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b873b832b532b432b13254bab3874296b873b263b4536453431054bab387b873b832b532b43240314310b387b873b263b83240314310b387b873b263b372b8324031b2639263b3724381b13042989283b263b063b372936265328132513242109286b276768372838163516353825162863261322130)) = box12112_12_gram112_run0 := by decide +kernel

private def box12112_12_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram112_run0.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b873b832b532b432b13254bab3874296b873b263b4536453431054bab387b873b832b532b43240314310b387b873b263b83240314310))).map Grid.toRows)
private def box12112_12_gram112_run32 : Option (Grid 12) := box12112_12_gram112_run32Rows.map Grid.ofRows
private theorem box12112_12_gram112_run32_eq : (box12112_12_gram112_run0.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b873b832b532b432b13254bab3874296b873b263b4536453431054bab387b873b832b532b43240314310b387b873b263b83240314310)) = box12112_12_gram112_run32 := by decide +kernel

private theorem box12112_12_gram112_run : box12112_12_gram111_left.bind (run row12112Orientation.signs 64 0x51baa1b8a8b5b1a4a154b873b832b532b432b13254bab3874296b873b263b4536453431054bab387b873b832b532b43240314310b387b873b263b83240314310b387b873b263b372b8324031b2639263b3724381b13042989283b263b063b372936265328132513242109286b276768372838163516353825162863261322130) = box12112_12_gram112_run32 :=
  run_from_eq row12112Orientation.signs 32 32 0x51baa1b8a8b5b1a4a154b873b832b532b432b13254bab3874296b873b263b4536453431054bab387b873b832b532b43240314310b387b873b263b83240314310b387b873b263b372b8324031b2639263b3724381b13042989283b263b063b372936265328132513242109286b276768372838163516353825162863261322130 box12112_12_gram112_run0_eq (box12112_12_gram112_run32_eq)

def box12112_12_gram112 : Tree 12 := .close 64 0x51baa1b8a8b5b1a4a154b873b832b532b432b13254bab3874296b873b263b4536453431054bab387b873b832b532b43240314310b387b873b263b83240314310b387b873b263b372b8324031b2639263b3724381b13042989283b263b063b372936265328132513242109286b276768372838163516353825162863261322130
private theorem box12112_12_gram112_checked : box12112_12_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram111_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram112_run (by decide +kernel)

private def box12112_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram111_right.bind (run row12112Orientation.signs 7 0x9271728381635162863261322130))).map Grid.toRows)
private def box12112_12_gram113_run0 : Option (Grid 12) := box12112_12_gram113_run0Rows.map Grid.ofRows
private theorem box12112_12_gram113_run0_eq : (box12112_12_gram111_right.bind (run row12112Orientation.signs 7 0x9271728381635162863261322130)) = box12112_12_gram113_run0 := by decide +kernel

private theorem box12112_12_gram113_run : box12112_12_gram111_right.bind (run row12112Orientation.signs 7 0x9271728381635162863261322130) = box12112_12_gram113_run0 :=
  box12112_12_gram113_run0_eq

private def box12112_12_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram113_run0 0 0 3 6 (-45682091694091) false).map Grid.toRows)
private def box12112_12_gram113_left : Option (Grid 12) := box12112_12_gram113_leftRows.map Grid.ofRows
private theorem box12112_12_gram113_left_eq : splitChild? row12112Orientation.signs box12112_12_gram113_run0 0 0 3 6 (-45682091694091) false = box12112_12_gram113_left := by decide +kernel

private def box12112_12_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram113_run0 0 0 3 6 (-45682091694091) true).map Grid.toRows)
private def box12112_12_gram113_right : Option (Grid 12) := box12112_12_gram113_rightRows.map Grid.ofRows
private theorem box12112_12_gram113_right_eq : splitChild? row12112Orientation.signs box12112_12_gram113_run0 0 0 3 6 (-45682091694091) true = box12112_12_gram113_right := by decide +kernel

private def box12112_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram113_left.bind (run row12112Orientation.signs 13 0x8296928692859563865265989563958295629263936286326532))).map Grid.toRows)
private def box12112_12_gram114_run0 : Option (Grid 12) := box12112_12_gram114_run0Rows.map Grid.ofRows
private theorem box12112_12_gram114_run0_eq : (box12112_12_gram113_left.bind (run row12112Orientation.signs 13 0x8296928692859563865265989563958295629263936286326532)) = box12112_12_gram114_run0 := by decide +kernel

private theorem box12112_12_gram114_run : box12112_12_gram113_left.bind (run row12112Orientation.signs 13 0x8296928692859563865265989563958295629263936286326532) = box12112_12_gram114_run0 :=
  box12112_12_gram114_run0_eq

def box12112_12_gram114 : Tree 12 := .close 13 0x8296928692859563865265989563958295629263936286326532
private theorem box12112_12_gram114_checked : box12112_12_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram113_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram114_run (by decide +kernel)

private def box12112_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram113_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b276b1657683))).map Grid.toRows)
private def box12112_12_gram115_run0 : Option (Grid 12) := box12112_12_gram115_run0Rows.map Grid.ofRows
private theorem box12112_12_gram115_run0_eq : (box12112_12_gram113_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b276b1657683)) = box12112_12_gram115_run0 := by decide +kernel

private theorem box12112_12_gram115_run : box12112_12_gram113_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b276b1657683) = box12112_12_gram115_run0 :=
  box12112_12_gram115_run0_eq

private def box12112_12_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram115_run0 0 0 2 8 (-124759481587752) false).map Grid.toRows)
private def box12112_12_gram115_left : Option (Grid 12) := box12112_12_gram115_leftRows.map Grid.ofRows
private theorem box12112_12_gram115_left_eq : splitChild? row12112Orientation.signs box12112_12_gram115_run0 0 0 2 8 (-124759481587752) false = box12112_12_gram115_left := by decide +kernel

private def box12112_12_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram115_run0 0 0 2 8 (-124759481587752) true).map Grid.toRows)
private def box12112_12_gram115_right : Option (Grid 12) := box12112_12_gram115_rightRows.map Grid.ofRows
private theorem box12112_12_gram115_right_eq : splitChild? row12112Orientation.signs box12112_12_gram115_run0 0 0 2 8 (-124759481587752) true = box12112_12_gram115_right := by decide +kernel

private def box12112_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram115_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b37291726532b1325132928672835382b3728632))).map Grid.toRows)
private def box12112_12_gram116_run0 : Option (Grid 12) := box12112_12_gram116_run0Rows.map Grid.ofRows
private theorem box12112_12_gram116_run0_eq : (box12112_12_gram115_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b37291726532b1325132928672835382b3728632)) = box12112_12_gram116_run0 := by decide +kernel

private theorem box12112_12_gram116_run : box12112_12_gram115_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b37291726532b1325132928672835382b3728632) = box12112_12_gram116_run0 :=
  box12112_12_gram116_run0_eq

def box12112_12_gram116 : Tree 12 := .close 13 0xb1a5a194b563b37291726532b1325132928672835382b3728632
private theorem box12112_12_gram116_checked : box12112_12_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram115_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram116_run (by decide +kernel)

private def box12112_12_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram115_right.bind (run row12112Orientation.signs 18 0xb1a5a194b5639182b3726532b1325132b38792867283b873b2635382b372b83286328132))).map Grid.toRows)
private def box12112_12_gram117_run0 : Option (Grid 12) := box12112_12_gram117_run0Rows.map Grid.ofRows
private theorem box12112_12_gram117_run0_eq : (box12112_12_gram115_right.bind (run row12112Orientation.signs 18 0xb1a5a194b5639182b3726532b1325132b38792867283b873b2635382b372b83286328132)) = box12112_12_gram117_run0 := by decide +kernel

private theorem box12112_12_gram117_run : box12112_12_gram115_right.bind (run row12112Orientation.signs 18 0xb1a5a194b5639182b3726532b1325132b38792867283b873b2635382b372b83286328132) = box12112_12_gram117_run0 :=
  box12112_12_gram117_run0_eq

def box12112_12_gram117 : Tree 12 := .close 18 0xb1a5a194b5639182b3726532b1325132b38792867283b873b2635382b372b83286328132
private theorem box12112_12_gram117_checked : box12112_12_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram115_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram117_run (by decide +kernel)

def box12112_12_gram115 : Tree 12 := .split 9 0xb263b372b263b372b263b372b276b1657683 2 8 (-124759481587752) box12112_12_gram116 box12112_12_gram117
private theorem box12112_12_gram115_checked : box12112_12_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram113_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram115_run box12112_12_gram115_left_eq box12112_12_gram115_right_eq box12112_12_gram116_checked box12112_12_gram117_checked

def box12112_12_gram113 : Tree 12 := .split 7 0x9271728381635162863261322130 3 6 (-45682091694091) box12112_12_gram114 box12112_12_gram115
private theorem box12112_12_gram113_checked : box12112_12_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram111_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram113_run box12112_12_gram113_left_eq box12112_12_gram113_right_eq box12112_12_gram114_checked box12112_12_gram115_checked

def box12112_12_gram111 : Tree 12 := .split 1 0x8652 2 3 (34464347539126) box12112_12_gram112 box12112_12_gram113
private theorem box12112_12_gram111_checked : box12112_12_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram95_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram111_run box12112_12_gram111_left_eq box12112_12_gram111_right_eq box12112_12_gram112_checked box12112_12_gram113_checked

def box12112_12_gram95 : Tree 12 := .split 3 0x726365326130 2 8 (-136392300865727) box12112_12_gram96 box12112_12_gram111
private theorem box12112_12_gram95_checked : box12112_12_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram83_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram95_run box12112_12_gram95_left_eq box12112_12_gram95_right_eq box12112_12_gram96_checked box12112_12_gram111_checked

def box12112_12_gram83 : Tree 12 := .split 1 0x6032 3 6 (-57675963514456) box12112_12_gram84 box12112_12_gram95
private theorem box12112_12_gram83_checked : box12112_12_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram82_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram83_run box12112_12_gram83_left_eq box12112_12_gram83_right_eq box12112_12_gram84_checked box12112_12_gram95_checked

private def box12112_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram82_right.bind (run row12112Orientation.signs 5 0x92719172728372632130))).map Grid.toRows)
private def box12112_12_gram118_run0 : Option (Grid 12) := box12112_12_gram118_run0Rows.map Grid.ofRows
private theorem box12112_12_gram118_run0_eq : (box12112_12_gram82_right.bind (run row12112Orientation.signs 5 0x92719172728372632130)) = box12112_12_gram118_run0 := by decide +kernel

private theorem box12112_12_gram118_run : box12112_12_gram82_right.bind (run row12112Orientation.signs 5 0x92719172728372632130) = box12112_12_gram118_run0 :=
  box12112_12_gram118_run0_eq

private def box12112_12_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram118_run0 0 0 3 6 (-57675963514456) false).map Grid.toRows)
private def box12112_12_gram118_left : Option (Grid 12) := box12112_12_gram118_leftRows.map Grid.ofRows
private theorem box12112_12_gram118_left_eq : splitChild? row12112Orientation.signs box12112_12_gram118_run0 0 0 3 6 (-57675963514456) false = box12112_12_gram118_left := by decide +kernel

private def box12112_12_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram118_run0 0 0 3 6 (-57675963514456) true).map Grid.toRows)
private def box12112_12_gram118_right : Option (Grid 12) := box12112_12_gram118_rightRows.map Grid.ofRows
private theorem box12112_12_gram118_right_eq : splitChild? row12112Orientation.signs box12112_12_gram118_run0 0 0 3 6 (-57675963514456) true = box12112_12_gram118_right := by decide +kernel

private def box12112_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram118_left.bind (run row12112Orientation.signs 19 0x9285926595639582658295626598829692869562863292718296728386328296867386326532))).map Grid.toRows)
private def box12112_12_gram119_run0 : Option (Grid 12) := box12112_12_gram119_run0Rows.map Grid.ofRows
private theorem box12112_12_gram119_run0_eq : (box12112_12_gram118_left.bind (run row12112Orientation.signs 19 0x9285926595639582658295626598829692869562863292718296728386328296867386326532)) = box12112_12_gram119_run0 := by decide +kernel

private theorem box12112_12_gram119_run : box12112_12_gram118_left.bind (run row12112Orientation.signs 19 0x9285926595639582658295626598829692869562863292718296728386328296867386326532) = box12112_12_gram119_run0 :=
  box12112_12_gram119_run0_eq

def box12112_12_gram119 : Tree 12 := .close 19 0x9285926595639582658295626598829692869562863292718296728386328296867386326532
private theorem box12112_12_gram119_checked : box12112_12_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram118_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram119_run (by decide +kernel)

private def box12112_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram118_right.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_12_gram120_run0 : Option (Grid 12) := box12112_12_gram120_run0Rows.map Grid.ofRows
private theorem box12112_12_gram120_run0_eq : (box12112_12_gram118_right.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_12_gram120_run0 := by decide +kernel

private theorem box12112_12_gram120_run : box12112_12_gram118_right.bind (run row12112Orientation.signs 2 0x86737263) = box12112_12_gram120_run0 :=
  box12112_12_gram120_run0_eq

private def box12112_12_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram120_run0 0 0 2 8 (-136392300865727) false).map Grid.toRows)
private def box12112_12_gram120_left : Option (Grid 12) := box12112_12_gram120_leftRows.map Grid.ofRows
private theorem box12112_12_gram120_left_eq : splitChild? row12112Orientation.signs box12112_12_gram120_run0 0 0 2 8 (-136392300865727) false = box12112_12_gram120_left := by decide +kernel

private def box12112_12_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram120_run0 0 0 2 8 (-136392300865727) true).map Grid.toRows)
private def box12112_12_gram120_right : Option (Grid 12) := box12112_12_gram120_rightRows.map Grid.ofRows
private theorem box12112_12_gram120_right_eq : splitChild? row12112Orientation.signs box12112_12_gram120_run0 0 0 2 8 (-136392300865727) true = box12112_12_gram120_right := by decide +kernel

private def box12112_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram120_left.bind (run row12112Orientation.signs 8 0x92868692863292718296928672838632))).map Grid.toRows)
private def box12112_12_gram121_run0 : Option (Grid 12) := box12112_12_gram121_run0Rows.map Grid.ofRows
private theorem box12112_12_gram121_run0_eq : (box12112_12_gram120_left.bind (run row12112Orientation.signs 8 0x92868692863292718296928672838632)) = box12112_12_gram121_run0 := by decide +kernel

private theorem box12112_12_gram121_run : box12112_12_gram120_left.bind (run row12112Orientation.signs 8 0x92868692863292718296928672838632) = box12112_12_gram121_run0 :=
  box12112_12_gram121_run0_eq

def box12112_12_gram121 : Tree 12 := .close 8 0x92868692863292718296928672838632
private theorem box12112_12_gram121_checked : box12112_12_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram120_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram121_run (by decide +kernel)

private theorem box12112_12_gram122_run : box12112_12_gram120_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram120_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram120_right

private def box12112_12_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram120_right 0 0 2 3 (63264826445424) false).map Grid.toRows)
private def box12112_12_gram122_left : Option (Grid 12) := box12112_12_gram122_leftRows.map Grid.ofRows
private theorem box12112_12_gram122_left_eq : splitChild? row12112Orientation.signs box12112_12_gram120_right 0 0 2 3 (63264826445424) false = box12112_12_gram122_left := by decide +kernel

private def box12112_12_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram120_right 0 0 2 3 (63264826445424) true).map Grid.toRows)
private def box12112_12_gram122_right : Option (Grid 12) := box12112_12_gram122_rightRows.map Grid.ofRows
private theorem box12112_12_gram122_right_eq : splitChild? row12112Orientation.signs box12112_12_gram120_right 0 0 2 3 (63264826445424) true = box12112_12_gram122_right := by decide +kernel

private def box12112_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram122_left.bind (run row12112Orientation.signs 4 0x9271713272832130))).map Grid.toRows)
private def box12112_12_gram123_run0 : Option (Grid 12) := box12112_12_gram123_run0Rows.map Grid.ofRows
private theorem box12112_12_gram123_run0_eq : (box12112_12_gram122_left.bind (run row12112Orientation.signs 4 0x9271713272832130)) = box12112_12_gram123_run0 := by decide +kernel

private theorem box12112_12_gram123_run : box12112_12_gram122_left.bind (run row12112Orientation.signs 4 0x9271713272832130) = box12112_12_gram123_run0 :=
  box12112_12_gram123_run0_eq

private def box12112_12_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram123_run0 0 0 3 6 (-45682091694091) false).map Grid.toRows)
private def box12112_12_gram123_left : Option (Grid 12) := box12112_12_gram123_leftRows.map Grid.ofRows
private theorem box12112_12_gram123_left_eq : splitChild? row12112Orientation.signs box12112_12_gram123_run0 0 0 3 6 (-45682091694091) false = box12112_12_gram123_left := by decide +kernel

private def box12112_12_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram123_run0 0 0 3 6 (-45682091694091) true).map Grid.toRows)
private def box12112_12_gram123_right : Option (Grid 12) := box12112_12_gram123_rightRows.map Grid.ofRows
private theorem box12112_12_gram123_right_eq : splitChild? row12112Orientation.signs box12112_12_gram123_run0 0 0 3 6 (-45682091694091) true = box12112_12_gram123_right := by decide +kernel

private def box12112_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram123_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532))).map Grid.toRows)
private def box12112_12_gram124_run0 : Option (Grid 12) := box12112_12_gram124_run0Rows.map Grid.ofRows
private theorem box12112_12_gram124_run0_eq : (box12112_12_gram123_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532)) = box12112_12_gram124_run0 := by decide +kernel

private theorem box12112_12_gram124_run : box12112_12_gram123_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532) = box12112_12_gram124_run0 :=
  box12112_12_gram124_run0_eq

def box12112_12_gram124 : Tree 12 := .close 6 0x829692859563956286326532
private theorem box12112_12_gram124_checked : box12112_12_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram123_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram124_run (by decide +kernel)

private def box12112_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram123_right.bind (run row12112Orientation.signs 5 0x95628673936276326532))).map Grid.toRows)
private def box12112_12_gram125_run0 : Option (Grid 12) := box12112_12_gram125_run0Rows.map Grid.ofRows
private theorem box12112_12_gram125_run0_eq : (box12112_12_gram123_right.bind (run row12112Orientation.signs 5 0x95628673936276326532)) = box12112_12_gram125_run0 := by decide +kernel

private theorem box12112_12_gram125_run : box12112_12_gram123_right.bind (run row12112Orientation.signs 5 0x95628673936276326532) = box12112_12_gram125_run0 :=
  box12112_12_gram125_run0_eq

private def box12112_12_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram125_run0 0 0 2 8 (-124759481587752) false).map Grid.toRows)
private def box12112_12_gram125_left : Option (Grid 12) := box12112_12_gram125_leftRows.map Grid.ofRows
private theorem box12112_12_gram125_left_eq : splitChild? row12112Orientation.signs box12112_12_gram125_run0 0 0 2 8 (-124759481587752) false = box12112_12_gram125_left := by decide +kernel

private def box12112_12_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram125_run0 0 0 2 8 (-124759481587752) true).map Grid.toRows)
private def box12112_12_gram125_right : Option (Grid 12) := box12112_12_gram125_rightRows.map Grid.ofRows
private theorem box12112_12_gram125_right_eq : splitChild? row12112Orientation.signs box12112_12_gram125_run0 0 0 2 8 (-124759481587752) true = box12112_12_gram125_right := by decide +kernel

private def box12112_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram125_left.bind (run row12112Orientation.signs 7 0x9862863292718296928672838632))).map Grid.toRows)
private def box12112_12_gram126_run0 : Option (Grid 12) := box12112_12_gram126_run0Rows.map Grid.ofRows
private theorem box12112_12_gram126_run0_eq : (box12112_12_gram125_left.bind (run row12112Orientation.signs 7 0x9862863292718296928672838632)) = box12112_12_gram126_run0 := by decide +kernel

private theorem box12112_12_gram126_run : box12112_12_gram125_left.bind (run row12112Orientation.signs 7 0x9862863292718296928672838632) = box12112_12_gram126_run0 :=
  box12112_12_gram126_run0_eq

def box12112_12_gram126 : Tree 12 := .close 7 0x9862863292718296928672838632
private theorem box12112_12_gram126_checked : box12112_12_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram125_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram126_run (by decide +kernel)

private def box12112_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram125_right.bind (run row12112Orientation.signs 15 0x986286526598829692859563869293626598928692859563658253828632))).map Grid.toRows)
private def box12112_12_gram127_run0 : Option (Grid 12) := box12112_12_gram127_run0Rows.map Grid.ofRows
private theorem box12112_12_gram127_run0_eq : (box12112_12_gram125_right.bind (run row12112Orientation.signs 15 0x986286526598829692859563869293626598928692859563658253828632)) = box12112_12_gram127_run0 := by decide +kernel

private theorem box12112_12_gram127_run : box12112_12_gram125_right.bind (run row12112Orientation.signs 15 0x986286526598829692859563869293626598928692859563658253828632) = box12112_12_gram127_run0 :=
  box12112_12_gram127_run0_eq

def box12112_12_gram127 : Tree 12 := .close 15 0x986286526598829692859563869293626598928692859563658253828632
private theorem box12112_12_gram127_checked : box12112_12_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram125_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram127_run (by decide +kernel)

def box12112_12_gram125 : Tree 12 := .split 5 0x95628673936276326532 2 8 (-124759481587752) box12112_12_gram126 box12112_12_gram127
private theorem box12112_12_gram125_checked : box12112_12_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram123_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram125_run box12112_12_gram125_left_eq box12112_12_gram125_right_eq box12112_12_gram126_checked box12112_12_gram127_checked

def box12112_12_gram123 : Tree 12 := .split 4 0x9271713272832130 3 6 (-45682091694091) box12112_12_gram124 box12112_12_gram125
private theorem box12112_12_gram123_checked : box12112_12_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram122_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram123_run box12112_12_gram123_left_eq box12112_12_gram123_right_eq box12112_12_gram124_checked box12112_12_gram125_checked

private def box12112_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram122_right.bind (run row12112Orientation.signs 12 0x928592659582658295626598829695628632653292712130))).map Grid.toRows)
private def box12112_12_gram128_run0 : Option (Grid 12) := box12112_12_gram128_run0Rows.map Grid.ofRows
private theorem box12112_12_gram128_run0_eq : (box12112_12_gram122_right.bind (run row12112Orientation.signs 12 0x928592659582658295626598829695628632653292712130)) = box12112_12_gram128_run0 := by decide +kernel

private theorem box12112_12_gram128_run : box12112_12_gram122_right.bind (run row12112Orientation.signs 12 0x928592659582658295626598829695628632653292712130) = box12112_12_gram128_run0 :=
  box12112_12_gram128_run0_eq

def box12112_12_gram128 : Tree 12 := .close 12 0x928592659582658295626598829695628632653292712130
private theorem box12112_12_gram128_checked : box12112_12_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram122_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram128_run (by decide +kernel)

def box12112_12_gram122 : Tree 12 := .split 0 0x0 2 3 (63264826445424) box12112_12_gram123 box12112_12_gram128
private theorem box12112_12_gram122_checked : box12112_12_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram120_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram122_run box12112_12_gram122_left_eq box12112_12_gram122_right_eq box12112_12_gram123_checked box12112_12_gram128_checked

def box12112_12_gram120 : Tree 12 := .split 2 0x86737263 2 8 (-136392300865727) box12112_12_gram121 box12112_12_gram122
private theorem box12112_12_gram120_checked : box12112_12_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram118_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram120_run box12112_12_gram120_left_eq box12112_12_gram120_right_eq box12112_12_gram121_checked box12112_12_gram122_checked

def box12112_12_gram118 : Tree 12 := .split 5 0x92719172728372632130 3 6 (-57675963514456) box12112_12_gram119 box12112_12_gram120
private theorem box12112_12_gram118_checked : box12112_12_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram82_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram118_run box12112_12_gram118_left_eq box12112_12_gram118_right_eq box12112_12_gram119_checked box12112_12_gram120_checked

def box12112_12_gram82 : Tree 12 := .split 0 0x0 2 3 (48864586992275) box12112_12_gram83 box12112_12_gram118
private theorem box12112_12_gram82_checked : box12112_12_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram64_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram82_run box12112_12_gram82_left_eq box12112_12_gram82_right_eq box12112_12_gram83_checked box12112_12_gram118_checked

def box12112_12_gram64 : Tree 12 := .split 0 0x0 2 8 (-159657939421677) box12112_12_gram65 box12112_12_gram82
theorem box12112_12_gram64_checked : box12112_12_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram63_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram64_run box12112_12_gram64_left_eq box12112_12_gram64_right_eq box12112_12_gram65_checked box12112_12_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
