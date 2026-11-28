module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

/-! # Gram checks for row 12112 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_11_gram62_run : box12112_11_gram61_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram61_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram61_left

private def box12112_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram61_left 0 0 2 8 (-159384271114962) false).map Grid.toRows)
private def box12112_11_gram62_left : Option (Grid 12) := box12112_11_gram62_leftRows.map Grid.ofRows
private theorem box12112_11_gram62_left_eq : splitChild? row12112Orientation.signs box12112_11_gram61_left 0 0 2 8 (-159384271114962) false = box12112_11_gram62_left := by decide +kernel

private def box12112_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram61_left 0 0 2 8 (-159384271114962) true).map Grid.toRows)
private def box12112_11_gram62_right : Option (Grid 12) := box12112_11_gram62_rightRows.map Grid.ofRows
private theorem box12112_11_gram62_right_eq : splitChild? row12112Orientation.signs box12112_11_gram61_left 0 0 2 8 (-159384271114962) true = box12112_11_gram62_right := by decide +kernel

private theorem box12112_11_gram63_run : box12112_11_gram62_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram62_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram62_left

private def box12112_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram62_left 0 0 2 3 (47795320204573) false).map Grid.toRows)
private def box12112_11_gram63_left : Option (Grid 12) := box12112_11_gram63_leftRows.map Grid.ofRows
private theorem box12112_11_gram63_left_eq : splitChild? row12112Orientation.signs box12112_11_gram62_left 0 0 2 3 (47795320204573) false = box12112_11_gram63_left := by decide +kernel

private def box12112_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram62_left 0 0 2 3 (47795320204573) true).map Grid.toRows)
private def box12112_11_gram63_right : Option (Grid 12) := box12112_11_gram63_rightRows.map Grid.ofRows
private theorem box12112_11_gram63_right_eq : splitChild? row12112Orientation.signs box12112_11_gram62_left 0 0 2 3 (47795320204573) true = box12112_11_gram63_right := by decide +kernel

private def box12112_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram63_left.bind (run row12112Orientation.signs 4 0x7283863260322130))).map Grid.toRows)
private def box12112_11_gram64_run0 : Option (Grid 12) := box12112_11_gram64_run0Rows.map Grid.ofRows
private theorem box12112_11_gram64_run0_eq : (box12112_11_gram63_left.bind (run row12112Orientation.signs 4 0x7283863260322130)) = box12112_11_gram64_run0 := by decide +kernel

private theorem box12112_11_gram64_run : box12112_11_gram63_left.bind (run row12112Orientation.signs 4 0x7283863260322130) = box12112_11_gram64_run0 :=
  box12112_11_gram64_run0_eq

private def box12112_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram64_run0 0 0 3 6 (-58167268498299) false).map Grid.toRows)
private def box12112_11_gram64_left : Option (Grid 12) := box12112_11_gram64_leftRows.map Grid.ofRows
private theorem box12112_11_gram64_left_eq : splitChild? row12112Orientation.signs box12112_11_gram64_run0 0 0 3 6 (-58167268498299) false = box12112_11_gram64_left := by decide +kernel

private def box12112_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram64_run0 0 0 3 6 (-58167268498299) true).map Grid.toRows)
private def box12112_11_gram64_right : Option (Grid 12) := box12112_11_gram64_rightRows.map Grid.ofRows
private theorem box12112_11_gram64_right_eq : splitChild? row12112Orientation.signs box12112_11_gram64_run0 0 0 3 6 (-58167268498299) true = box12112_11_gram64_right := by decide +kernel

private def box12112_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram64_left.bind (run row12112Orientation.signs 24 0x917263989276936576838673653263988673639886736398867395826398927693629271928676838673827372638632))).map Grid.toRows)
private def box12112_11_gram65_run0 : Option (Grid 12) := box12112_11_gram65_run0Rows.map Grid.ofRows
private theorem box12112_11_gram65_run0_eq : (box12112_11_gram64_left.bind (run row12112Orientation.signs 24 0x917263989276936576838673653263988673639886736398867395826398927693629271928676838673827372638632)) = box12112_11_gram65_run0 := by decide +kernel

private theorem box12112_11_gram65_run : box12112_11_gram64_left.bind (run row12112Orientation.signs 24 0x917263989276936576838673653263988673639886736398867395826398927693629271928676838673827372638632) = box12112_11_gram65_run0 :=
  box12112_11_gram65_run0_eq

private def box12112_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram65_run0 0 0 2 8 (-179138751177428) false).map Grid.toRows)
private def box12112_11_gram65_left : Option (Grid 12) := box12112_11_gram65_leftRows.map Grid.ofRows
private theorem box12112_11_gram65_left_eq : splitChild? row12112Orientation.signs box12112_11_gram65_run0 0 0 2 8 (-179138751177428) false = box12112_11_gram65_left := by decide +kernel

private def box12112_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram65_run0 0 0 2 8 (-179138751177428) true).map Grid.toRows)
private def box12112_11_gram65_right : Option (Grid 12) := box12112_11_gram65_rightRows.map Grid.ofRows
private theorem box12112_11_gram65_right_eq : splitChild? row12112Orientation.signs box12112_11_gram65_run0 0 0 2 8 (-179138751177428) true = box12112_11_gram65_right := by decide +kernel

private def box12112_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram65_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_11_gram66_run0 : Option (Grid 12) := box12112_11_gram66_run0Rows.map Grid.ofRows
private theorem box12112_11_gram66_run0_eq : (box12112_11_gram65_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_11_gram66_run0 := by decide +kernel

private theorem box12112_11_gram66_run : box12112_11_gram65_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_11_gram66_run0 :=
  box12112_11_gram66_run0_eq

def box12112_11_gram66 : Tree 12 := .close 1 0x8120
private theorem box12112_11_gram66_checked : box12112_11_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram65_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram66_run (by decide +kernel)

private def box12112_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram65_right.bind (run row12112Orientation.signs 13 0x6395936565939563653263985396936565938673958265329271))).map Grid.toRows)
private def box12112_11_gram67_run0 : Option (Grid 12) := box12112_11_gram67_run0Rows.map Grid.ofRows
private theorem box12112_11_gram67_run0_eq : (box12112_11_gram65_right.bind (run row12112Orientation.signs 13 0x6395936565939563653263985396936565938673958265329271)) = box12112_11_gram67_run0 := by decide +kernel

private theorem box12112_11_gram67_run : box12112_11_gram65_right.bind (run row12112Orientation.signs 13 0x6395936565939563653263985396936565938673958265329271) = box12112_11_gram67_run0 :=
  box12112_11_gram67_run0_eq

def box12112_11_gram67 : Tree 12 := .close 13 0x6395936565939563653263985396936565938673958265329271
private theorem box12112_11_gram67_checked : box12112_11_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram65_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram67_run (by decide +kernel)

def box12112_11_gram65 : Tree 12 := .split 24 0x917263989276936576838673653263988673639886736398867395826398927693629271928676838673827372638632 2 8 (-179138751177428) box12112_11_gram66 box12112_11_gram67
private theorem box12112_11_gram65_checked : box12112_11_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram64_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram65_run box12112_11_gram65_left_eq box12112_11_gram65_right_eq box12112_11_gram66_checked box12112_11_gram67_checked

private def box12112_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram64_right.bind (run row12112Orientation.signs 4 0x7563768365326130))).map Grid.toRows)
private def box12112_11_gram68_run0 : Option (Grid 12) := box12112_11_gram68_run0Rows.map Grid.ofRows
private theorem box12112_11_gram68_run0_eq : (box12112_11_gram64_right.bind (run row12112Orientation.signs 4 0x7563768365326130)) = box12112_11_gram68_run0 := by decide +kernel

private theorem box12112_11_gram68_run : box12112_11_gram64_right.bind (run row12112Orientation.signs 4 0x7563768365326130) = box12112_11_gram68_run0 :=
  box12112_11_gram68_run0_eq

private def box12112_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram68_run0 0 0 2 8 (-182694384847536) false).map Grid.toRows)
private def box12112_11_gram68_left : Option (Grid 12) := box12112_11_gram68_leftRows.map Grid.ofRows
private theorem box12112_11_gram68_left_eq : splitChild? row12112Orientation.signs box12112_11_gram68_run0 0 0 2 8 (-182694384847536) false = box12112_11_gram68_left := by decide +kernel

private def box12112_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram68_run0 0 0 2 8 (-182694384847536) true).map Grid.toRows)
private def box12112_11_gram68_right : Option (Grid 12) := box12112_11_gram68_rightRows.map Grid.ofRows
private theorem box12112_11_gram68_right_eq : splitChild? row12112Orientation.signs box12112_11_gram68_run0 0 0 2 8 (-182694384847536) true = box12112_11_gram68_right := by decide +kernel

private def box12112_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram68_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_11_gram69_run0 : Option (Grid 12) := box12112_11_gram69_run0Rows.map Grid.ofRows
private theorem box12112_11_gram69_run0_eq : (box12112_11_gram68_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_11_gram69_run0 := by decide +kernel

private theorem box12112_11_gram69_run : box12112_11_gram68_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_11_gram69_run0 :=
  box12112_11_gram69_run0_eq

def box12112_11_gram69 : Tree 12 := .close 1 0x8120
private theorem box12112_11_gram69_checked : box12112_11_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram68_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram69_run (by decide +kernel)

private theorem box12112_11_gram70_run : box12112_11_gram68_right.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram68_right :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram68_right

private def box12112_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram68_right 0 0 2 3 (33659454462044) false).map Grid.toRows)
private def box12112_11_gram70_left : Option (Grid 12) := box12112_11_gram70_leftRows.map Grid.ofRows
private theorem box12112_11_gram70_left_eq : splitChild? row12112Orientation.signs box12112_11_gram68_right 0 0 2 3 (33659454462044) false = box12112_11_gram70_left := by decide +kernel

private def box12112_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram68_right 0 0 2 3 (33659454462044) true).map Grid.toRows)
private def box12112_11_gram70_right : Option (Grid 12) := box12112_11_gram70_rightRows.map Grid.ofRows
private theorem box12112_11_gram70_right_eq : splitChild? row12112Orientation.signs box12112_11_gram68_right 0 0 2 3 (33659454462044) true = box12112_11_gram70_right := by decide +kernel

private def box12112_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram70_left.bind (run row12112Orientation.signs 6 0x713272857532728572832130))).map Grid.toRows)
private def box12112_11_gram71_run0 : Option (Grid 12) := box12112_11_gram71_run0Rows.map Grid.ofRows
private theorem box12112_11_gram71_run0_eq : (box12112_11_gram70_left.bind (run row12112Orientation.signs 6 0x713272857532728572832130)) = box12112_11_gram71_run0 := by decide +kernel

private theorem box12112_11_gram71_run : box12112_11_gram70_left.bind (run row12112Orientation.signs 6 0x713272857532728572832130) = box12112_11_gram71_run0 :=
  box12112_11_gram71_run0_eq

private def box12112_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram71_run0 0 0 3 6 (-46159460903826) false).map Grid.toRows)
private def box12112_11_gram71_left : Option (Grid 12) := box12112_11_gram71_leftRows.map Grid.ofRows
private theorem box12112_11_gram71_left_eq : splitChild? row12112Orientation.signs box12112_11_gram71_run0 0 0 3 6 (-46159460903826) false = box12112_11_gram71_left := by decide +kernel

private def box12112_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram71_run0 0 0 3 6 (-46159460903826) true).map Grid.toRows)
private def box12112_11_gram71_right : Option (Grid 12) := box12112_11_gram71_rightRows.map Grid.ofRows
private theorem box12112_11_gram71_right_eq : splitChild? row12112Orientation.signs box12112_11_gram71_run0 0 0 3 6 (-46159460903826) true = box12112_11_gram71_right := by decide +kernel

private def box12112_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram71_left.bind (run row12112Orientation.signs 30 0x312032969286869321639271976161979176936576839582927192869176869397839365958291729271927671329286768386737263863265326132))).map Grid.toRows)
private def box12112_11_gram72_run0 : Option (Grid 12) := box12112_11_gram72_run0Rows.map Grid.ofRows
private theorem box12112_11_gram72_run0_eq : (box12112_11_gram71_left.bind (run row12112Orientation.signs 30 0x312032969286869321639271976161979176936576839582927192869176869397839365958291729271927671329286768386737263863265326132)) = box12112_11_gram72_run0 := by decide +kernel

private theorem box12112_11_gram72_run : box12112_11_gram71_left.bind (run row12112Orientation.signs 30 0x312032969286869321639271976161979176936576839582927192869176869397839365958291729271927671329286768386737263863265326132) = box12112_11_gram72_run0 :=
  box12112_11_gram72_run0_eq

def box12112_11_gram72 : Tree 12 := .close 30 0x312032969286869321639271976161979176936576839582927192869176869397839365958291729271927671329286768386737263863265326132
private theorem box12112_11_gram72_checked : box12112_11_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram71_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram72_run (by decide +kernel)

private def box12112_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram71_right.bind (run row12112Orientation.signs 4 0x9362927165326132))).map Grid.toRows)
private def box12112_11_gram73_run0 : Option (Grid 12) := box12112_11_gram73_run0Rows.map Grid.ofRows
private theorem box12112_11_gram73_run0_eq : (box12112_11_gram71_right.bind (run row12112Orientation.signs 4 0x9362927165326132)) = box12112_11_gram73_run0 := by decide +kernel

private theorem box12112_11_gram73_run : box12112_11_gram71_right.bind (run row12112Orientation.signs 4 0x9362927165326132) = box12112_11_gram73_run0 :=
  box12112_11_gram73_run0_eq

private def box12112_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram73_run0 0 0 2 8 (-171039327981249) false).map Grid.toRows)
private def box12112_11_gram73_left : Option (Grid 12) := box12112_11_gram73_leftRows.map Grid.ofRows
private theorem box12112_11_gram73_left_eq : splitChild? row12112Orientation.signs box12112_11_gram73_run0 0 0 2 8 (-171039327981249) false = box12112_11_gram73_left := by decide +kernel

private def box12112_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram73_run0 0 0 2 8 (-171039327981249) true).map Grid.toRows)
private def box12112_11_gram73_right : Option (Grid 12) := box12112_11_gram73_rightRows.map Grid.ofRows
private theorem box12112_11_gram73_right_eq : splitChild? row12112Orientation.signs box12112_11_gram73_run0 0 0 2 8 (-171039327981249) true = box12112_11_gram73_right := by decide +kernel

private def box12112_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram73_left.bind (run row12112Orientation.signs 22 0x3210329692869365867321639582769192719761619771969276917672857683758372839183538286328132))).map Grid.toRows)
private def box12112_11_gram74_run0 : Option (Grid 12) := box12112_11_gram74_run0Rows.map Grid.ofRows
private theorem box12112_11_gram74_run0_eq : (box12112_11_gram73_left.bind (run row12112Orientation.signs 22 0x3210329692869365867321639582769192719761619771969276917672857683758372839183538286328132)) = box12112_11_gram74_run0 := by decide +kernel

private theorem box12112_11_gram74_run : box12112_11_gram73_left.bind (run row12112Orientation.signs 22 0x3210329692869365867321639582769192719761619771969276917672857683758372839183538286328132) = box12112_11_gram74_run0 :=
  box12112_11_gram74_run0_eq

def box12112_11_gram74 : Tree 12 := .close 22 0x3210329692869365867321639582769192719761619771969276917672857683758372839183538286328132
private theorem box12112_11_gram74_checked : box12112_11_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram73_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram74_run (by decide +kernel)

private def box12112_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram73_right.bind (run row12112Orientation.signs 3 0x928672858652))).map Grid.toRows)
private def box12112_11_gram75_run0 : Option (Grid 12) := box12112_11_gram75_run0Rows.map Grid.ofRows
private theorem box12112_11_gram75_run0_eq : (box12112_11_gram73_right.bind (run row12112Orientation.signs 3 0x928672858652)) = box12112_11_gram75_run0 := by decide +kernel

private theorem box12112_11_gram75_run : box12112_11_gram73_right.bind (run row12112Orientation.signs 3 0x928672858652) = box12112_11_gram75_run0 :=
  box12112_11_gram75_run0_eq

private def box12112_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram75_run0 0 0 2 3 (26591521590780) false).map Grid.toRows)
private def box12112_11_gram75_left : Option (Grid 12) := box12112_11_gram75_leftRows.map Grid.ofRows
private theorem box12112_11_gram75_left_eq : splitChild? row12112Orientation.signs box12112_11_gram75_run0 0 0 2 3 (26591521590780) false = box12112_11_gram75_left := by decide +kernel

private def box12112_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram75_run0 0 0 2 3 (26591521590780) true).map Grid.toRows)
private def box12112_11_gram75_right : Option (Grid 12) := box12112_11_gram75_rightRows.map Grid.ofRows
private theorem box12112_11_gram75_right_eq : splitChild? row12112Orientation.signs box12112_11_gram75_run0 0 0 2 3 (26591521590780) true = box12112_11_gram75_right := by decide +kernel

private def box12112_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram75_left.bind (run row12112Orientation.signs 32 0x918391639362813261329271213032969286917693658693216395829271619791767285936597839582936276327532713292719286917672857283917286528632763275326532713261322130))).map Grid.toRows)
private def box12112_11_gram76_run0 : Option (Grid 12) := box12112_11_gram76_run0Rows.map Grid.ofRows
private theorem box12112_11_gram76_run0_eq : (box12112_11_gram75_left.bind (run row12112Orientation.signs 32 0x918391639362813261329271213032969286917693658693216395829271619791767285936597839582936276327532713292719286917672857283917286528632763275326532713261322130)) = box12112_11_gram76_run0 := by decide +kernel

private def box12112_11_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram76_run0.bind (run row12112Orientation.signs 7 0x9183916393628132613292712130))).map Grid.toRows)
private def box12112_11_gram76_run32 : Option (Grid 12) := box12112_11_gram76_run32Rows.map Grid.ofRows
private theorem box12112_11_gram76_run32_eq : (box12112_11_gram76_run0.bind (run row12112Orientation.signs 7 0x9183916393628132613292712130)) = box12112_11_gram76_run32 := by decide +kernel

private theorem box12112_11_gram76_run : box12112_11_gram75_left.bind (run row12112Orientation.signs 39 0x918391639362813261329271213032969286917693658693216395829271619791767285936597839582936276327532713292719286917672857283917286528632763275326532713261322130) = box12112_11_gram76_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x918391639362813261329271213032969286917693658693216395829271619791767285936597839582936276327532713292719286917672857283917286528632763275326532713261322130 box12112_11_gram76_run0_eq (box12112_11_gram76_run32_eq)

def box12112_11_gram76 : Tree 12 := .close 39 0x918391639362813261329271213032969286917693658693216395829271619791767285936597839582936276327532713292719286917672857283917286528632763275326532713261322130
private theorem box12112_11_gram76_checked : box12112_11_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram75_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram76_run (by decide +kernel)

private def box12112_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram75_right.bind (run row12112Orientation.signs 7 0x7196768391728632713261322130))).map Grid.toRows)
private def box12112_11_gram77_run0 : Option (Grid 12) := box12112_11_gram77_run0Rows.map Grid.ofRows
private theorem box12112_11_gram77_run0_eq : (box12112_11_gram75_right.bind (run row12112Orientation.signs 7 0x7196768391728632713261322130)) = box12112_11_gram77_run0 := by decide +kernel

private theorem box12112_11_gram77_run : box12112_11_gram75_right.bind (run row12112Orientation.signs 7 0x7196768391728632713261322130) = box12112_11_gram77_run0 :=
  box12112_11_gram77_run0_eq

def box12112_11_gram77 : Tree 12 := .close 7 0x7196768391728632713261322130
private theorem box12112_11_gram77_checked : box12112_11_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram75_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram77_run (by decide +kernel)

def box12112_11_gram75 : Tree 12 := .split 3 0x928672858652 2 3 (26591521590780) box12112_11_gram76 box12112_11_gram77
private theorem box12112_11_gram75_checked : box12112_11_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram73_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram75_run box12112_11_gram75_left_eq box12112_11_gram75_right_eq box12112_11_gram76_checked box12112_11_gram77_checked

def box12112_11_gram73 : Tree 12 := .split 4 0x9362927165326132 2 8 (-171039327981249) box12112_11_gram74 box12112_11_gram75
private theorem box12112_11_gram73_checked : box12112_11_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram71_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram73_run box12112_11_gram73_left_eq box12112_11_gram73_right_eq box12112_11_gram74_checked box12112_11_gram75_checked

def box12112_11_gram71 : Tree 12 := .split 6 0x713272857532728572832130 3 6 (-46159460903826) box12112_11_gram72 box12112_11_gram73
private theorem box12112_11_gram71_checked : box12112_11_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram70_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram71_run box12112_11_gram71_left_eq box12112_11_gram71_right_eq box12112_11_gram72_checked box12112_11_gram73_checked

private def box12112_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram70_right.bind (run row12112Orientation.signs 10 0x7196917676839183936286328132613292712130))).map Grid.toRows)
private def box12112_11_gram78_run0 : Option (Grid 12) := box12112_11_gram78_run0Rows.map Grid.ofRows
private theorem box12112_11_gram78_run0_eq : (box12112_11_gram70_right.bind (run row12112Orientation.signs 10 0x7196917676839183936286328132613292712130)) = box12112_11_gram78_run0 := by decide +kernel

private theorem box12112_11_gram78_run : box12112_11_gram70_right.bind (run row12112Orientation.signs 10 0x7196917676839183936286328132613292712130) = box12112_11_gram78_run0 :=
  box12112_11_gram78_run0_eq

def box12112_11_gram78 : Tree 12 := .close 10 0x7196917676839183936286328132613292712130
private theorem box12112_11_gram78_checked : box12112_11_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram70_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram78_run (by decide +kernel)

def box12112_11_gram70 : Tree 12 := .split 0 0x0 2 3 (33659454462044) box12112_11_gram71 box12112_11_gram78
private theorem box12112_11_gram70_checked : box12112_11_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram68_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram70_run box12112_11_gram70_left_eq box12112_11_gram70_right_eq box12112_11_gram71_checked box12112_11_gram78_checked

def box12112_11_gram68 : Tree 12 := .split 4 0x7563768365326130 2 8 (-182694384847536) box12112_11_gram69 box12112_11_gram70
private theorem box12112_11_gram68_checked : box12112_11_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram64_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram68_run box12112_11_gram68_left_eq box12112_11_gram68_right_eq box12112_11_gram69_checked box12112_11_gram70_checked

def box12112_11_gram64 : Tree 12 := .split 4 0x7283863260322130 3 6 (-58167268498299) box12112_11_gram65 box12112_11_gram68
private theorem box12112_11_gram64_checked : box12112_11_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram63_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram64_run box12112_11_gram64_left_eq box12112_11_gram64_right_eq box12112_11_gram65_checked box12112_11_gram68_checked

private def box12112_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram63_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_11_gram79_run0 : Option (Grid 12) := box12112_11_gram79_run0Rows.map Grid.ofRows
private theorem box12112_11_gram79_run0_eq : (box12112_11_gram63_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_11_gram79_run0 := by decide +kernel

private theorem box12112_11_gram79_run : box12112_11_gram63_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_11_gram79_run0 :=
  box12112_11_gram79_run0_eq

def box12112_11_gram79 : Tree 12 := .close 1 0x8032
private theorem box12112_11_gram79_checked : box12112_11_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram63_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram79_run (by decide +kernel)

def box12112_11_gram63 : Tree 12 := .split 0 0x0 2 3 (47795320204573) box12112_11_gram64 box12112_11_gram79
private theorem box12112_11_gram63_checked : box12112_11_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram62_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram63_run box12112_11_gram63_left_eq box12112_11_gram63_right_eq box12112_11_gram64_checked box12112_11_gram79_checked

private theorem box12112_11_gram80_run : box12112_11_gram62_right.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram62_right :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram62_right

private def box12112_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram62_right 0 0 2 3 (48581940485434) false).map Grid.toRows)
private def box12112_11_gram80_left : Option (Grid 12) := box12112_11_gram80_leftRows.map Grid.ofRows
private theorem box12112_11_gram80_left_eq : splitChild? row12112Orientation.signs box12112_11_gram62_right 0 0 2 3 (48581940485434) false = box12112_11_gram80_left := by decide +kernel

private def box12112_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram62_right 0 0 2 3 (48581940485434) true).map Grid.toRows)
private def box12112_11_gram80_right : Option (Grid 12) := box12112_11_gram80_rightRows.map Grid.ofRows
private theorem box12112_11_gram80_right_eq : splitChild? row12112Orientation.signs box12112_11_gram62_right 0 0 2 3 (48581940485434) true = box12112_11_gram80_right := by decide +kernel

private def box12112_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram80_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_11_gram81_run0 : Option (Grid 12) := box12112_11_gram81_run0Rows.map Grid.ofRows
private theorem box12112_11_gram81_run0_eq : (box12112_11_gram80_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_11_gram81_run0 := by decide +kernel

private theorem box12112_11_gram81_run : box12112_11_gram80_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_11_gram81_run0 :=
  box12112_11_gram81_run0_eq

private def box12112_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram81_run0 0 0 3 6 (-58167268498299) false).map Grid.toRows)
private def box12112_11_gram81_left : Option (Grid 12) := box12112_11_gram81_leftRows.map Grid.ofRows
private theorem box12112_11_gram81_left_eq : splitChild? row12112Orientation.signs box12112_11_gram81_run0 0 0 3 6 (-58167268498299) false = box12112_11_gram81_left := by decide +kernel

private def box12112_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram81_run0 0 0 3 6 (-58167268498299) true).map Grid.toRows)
private def box12112_11_gram81_right : Option (Grid 12) := box12112_11_gram81_rightRows.map Grid.ofRows
private theorem box12112_11_gram81_right_eq : splitChild? row12112Orientation.signs box12112_11_gram81_run0 0 0 3 6 (-58167268498299) true = box12112_11_gram81_right := by decide +kernel

private def box12112_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram81_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_11_gram82_run0 : Option (Grid 12) := box12112_11_gram82_run0Rows.map Grid.ofRows
private theorem box12112_11_gram82_run0_eq : (box12112_11_gram81_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_11_gram82_run0 := by decide +kernel

private theorem box12112_11_gram82_run : box12112_11_gram81_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_11_gram82_run0 :=
  box12112_11_gram82_run0_eq

private def box12112_11_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram82_run0 0 0 2 8 (-136074157382388) false).map Grid.toRows)
private def box12112_11_gram82_left : Option (Grid 12) := box12112_11_gram82_leftRows.map Grid.ofRows
private theorem box12112_11_gram82_left_eq : splitChild? row12112Orientation.signs box12112_11_gram82_run0 0 0 2 8 (-136074157382388) false = box12112_11_gram82_left := by decide +kernel

private def box12112_11_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram82_run0 0 0 2 8 (-136074157382388) true).map Grid.toRows)
private def box12112_11_gram82_right : Option (Grid 12) := box12112_11_gram82_rightRows.map Grid.ofRows
private theorem box12112_11_gram82_right_eq : splitChild? row12112Orientation.signs box12112_11_gram82_run0 0 0 2 8 (-136074157382388) true = box12112_11_gram82_right := by decide +kernel

private def box12112_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram82_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_11_gram83_run0 : Option (Grid 12) := box12112_11_gram83_run0Rows.map Grid.ofRows
private theorem box12112_11_gram83_run0_eq : (box12112_11_gram82_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_11_gram83_run0 := by decide +kernel

private theorem box12112_11_gram83_run : box12112_11_gram82_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_11_gram83_run0 :=
  box12112_11_gram83_run0_eq

private def box12112_11_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram83_run0 0 0 2 3 (34052764602475) false).map Grid.toRows)
private def box12112_11_gram83_left : Option (Grid 12) := box12112_11_gram83_leftRows.map Grid.ofRows
private theorem box12112_11_gram83_left_eq : splitChild? row12112Orientation.signs box12112_11_gram83_run0 0 0 2 3 (34052764602475) false = box12112_11_gram83_left := by decide +kernel

private def box12112_11_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram83_run0 0 0 2 3 (34052764602475) true).map Grid.toRows)
private def box12112_11_gram83_right : Option (Grid 12) := box12112_11_gram83_rightRows.map Grid.ofRows
private theorem box12112_11_gram83_right_eq : splitChild? row12112Orientation.signs box12112_11_gram83_run0 0 0 2 3 (34052764602475) true = box12112_11_gram83_right := by decide +kernel

private def box12112_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram83_left.bind (run row12112Orientation.signs 3 0x958292712130))).map Grid.toRows)
private def box12112_11_gram84_run0 : Option (Grid 12) := box12112_11_gram84_run0Rows.map Grid.ofRows
private theorem box12112_11_gram84_run0_eq : (box12112_11_gram83_left.bind (run row12112Orientation.signs 3 0x958292712130)) = box12112_11_gram84_run0 := by decide +kernel

private theorem box12112_11_gram84_run : box12112_11_gram83_left.bind (run row12112Orientation.signs 3 0x958292712130) = box12112_11_gram84_run0 :=
  box12112_11_gram84_run0_eq

private def box12112_11_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram84_run0 0 0 3 6 (-70175076092772) false).map Grid.toRows)
private def box12112_11_gram84_left : Option (Grid 12) := box12112_11_gram84_leftRows.map Grid.ofRows
private theorem box12112_11_gram84_left_eq : splitChild? row12112Orientation.signs box12112_11_gram84_run0 0 0 3 6 (-70175076092772) false = box12112_11_gram84_left := by decide +kernel

private def box12112_11_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram84_run0 0 0 3 6 (-70175076092772) true).map Grid.toRows)
private def box12112_11_gram84_right : Option (Grid 12) := box12112_11_gram84_rightRows.map Grid.ofRows
private theorem box12112_11_gram84_right_eq : splitChild? row12112Orientation.signs box12112_11_gram84_run0 0 0 3 6 (-70175076092772) true = box12112_11_gram84_right := by decide +kernel

private def box12112_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram84_left.bind (run row12112Orientation.signs 6 0x928686959285956386326532))).map Grid.toRows)
private def box12112_11_gram85_run0 : Option (Grid 12) := box12112_11_gram85_run0Rows.map Grid.ofRows
private theorem box12112_11_gram85_run0_eq : (box12112_11_gram84_left.bind (run row12112Orientation.signs 6 0x928686959285956386326532)) = box12112_11_gram85_run0 := by decide +kernel

private theorem box12112_11_gram85_run : box12112_11_gram84_left.bind (run row12112Orientation.signs 6 0x928686959285956386326532) = box12112_11_gram85_run0 :=
  box12112_11_gram85_run0_eq

def box12112_11_gram85 : Tree 12 := .close 6 0x928686959285956386326532
private theorem box12112_11_gram85_checked : box12112_11_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram84_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram85_run (by decide +kernel)

private def box12112_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram84_right.bind (run row12112Orientation.signs 6 0x829692859563936286526532))).map Grid.toRows)
private def box12112_11_gram86_run0 : Option (Grid 12) := box12112_11_gram86_run0Rows.map Grid.ofRows
private theorem box12112_11_gram86_run0_eq : (box12112_11_gram84_right.bind (run row12112Orientation.signs 6 0x829692859563936286526532)) = box12112_11_gram86_run0 := by decide +kernel

private theorem box12112_11_gram86_run : box12112_11_gram84_right.bind (run row12112Orientation.signs 6 0x829692859563936286526532) = box12112_11_gram86_run0 :=
  box12112_11_gram86_run0_eq

def box12112_11_gram86 : Tree 12 := .close 6 0x829692859563936286526532
private theorem box12112_11_gram86_checked : box12112_11_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram84_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram86_run (by decide +kernel)

def box12112_11_gram84 : Tree 12 := .split 3 0x958292712130 3 6 (-70175076092772) box12112_11_gram85 box12112_11_gram86
private theorem box12112_11_gram84_checked : box12112_11_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram83_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram84_run box12112_11_gram84_left_eq box12112_11_gram84_right_eq box12112_11_gram85_checked box12112_11_gram86_checked

private def box12112_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram83_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130))).map Grid.toRows)
private def box12112_11_gram87_run0 : Option (Grid 12) := box12112_11_gram87_run0Rows.map Grid.ofRows
private theorem box12112_11_gram87_run0_eq : (box12112_11_gram83_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130)) = box12112_11_gram87_run0 := by decide +kernel

private theorem box12112_11_gram87_run : box12112_11_gram83_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130) = box12112_11_gram87_run0 :=
  box12112_11_gram87_run0_eq

def box12112_11_gram87 : Tree 12 := .close 6 0x829692639362863292712130
private theorem box12112_11_gram87_checked : box12112_11_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram83_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram87_run (by decide +kernel)

def box12112_11_gram83 : Tree 12 := .split 1 0x7283 2 3 (34052764602475) box12112_11_gram84 box12112_11_gram87
private theorem box12112_11_gram83_checked : box12112_11_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram82_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram83_run box12112_11_gram83_left_eq box12112_11_gram83_right_eq box12112_11_gram84_checked box12112_11_gram87_checked

private theorem box12112_11_gram88_run : box12112_11_gram82_right.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram82_right :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram82_right

private def box12112_11_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram82_right 0 0 2 3 (34052764602475) false).map Grid.toRows)
private def box12112_11_gram88_left : Option (Grid 12) := box12112_11_gram88_leftRows.map Grid.ofRows
private theorem box12112_11_gram88_left_eq : splitChild? row12112Orientation.signs box12112_11_gram82_right 0 0 2 3 (34052764602475) false = box12112_11_gram88_left := by decide +kernel

private def box12112_11_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram82_right 0 0 2 3 (34052764602475) true).map Grid.toRows)
private def box12112_11_gram88_right : Option (Grid 12) := box12112_11_gram88_rightRows.map Grid.ofRows
private theorem box12112_11_gram88_right_eq : splitChild? row12112Orientation.signs box12112_11_gram82_right 0 0 2 3 (34052764602475) true = box12112_11_gram88_right := by decide +kernel

private def box12112_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram88_left.bind (run row12112Orientation.signs 25 0x9286928586929562865265989285956386526598956365326598539895639582936292859563936265329287728353828632))).map Grid.toRows)
private def box12112_11_gram89_run0 : Option (Grid 12) := box12112_11_gram89_run0Rows.map Grid.ofRows
private theorem box12112_11_gram89_run0_eq : (box12112_11_gram88_left.bind (run row12112Orientation.signs 25 0x9286928586929562865265989285956386526598956365326598539895639582936292859563936265329287728353828632)) = box12112_11_gram89_run0 := by decide +kernel

private theorem box12112_11_gram89_run : box12112_11_gram88_left.bind (run row12112Orientation.signs 25 0x9286928586929562865265989285956386526598956365326598539895639582936292859563936265329287728353828632) = box12112_11_gram89_run0 :=
  box12112_11_gram89_run0_eq

def box12112_11_gram89 : Tree 12 := .close 25 0x9286928586929562865265989285956386526598956365326598539895639582936292859563936265329287728353828632
private theorem box12112_11_gram89_checked : box12112_11_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram88_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram89_run (by decide +kernel)

private def box12112_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram88_right.bind (run row12112Orientation.signs 13 0x8296928595639582956292639362863265329271728353822130))).map Grid.toRows)
private def box12112_11_gram90_run0 : Option (Grid 12) := box12112_11_gram90_run0Rows.map Grid.ofRows
private theorem box12112_11_gram90_run0_eq : (box12112_11_gram88_right.bind (run row12112Orientation.signs 13 0x8296928595639582956292639362863265329271728353822130)) = box12112_11_gram90_run0 := by decide +kernel

private theorem box12112_11_gram90_run : box12112_11_gram88_right.bind (run row12112Orientation.signs 13 0x8296928595639582956292639362863265329271728353822130) = box12112_11_gram90_run0 :=
  box12112_11_gram90_run0_eq

def box12112_11_gram90 : Tree 12 := .close 13 0x8296928595639582956292639362863265329271728353822130
private theorem box12112_11_gram90_checked : box12112_11_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram88_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram90_run (by decide +kernel)

def box12112_11_gram88 : Tree 12 := .split 0 0x0 2 3 (34052764602475) box12112_11_gram89 box12112_11_gram90
private theorem box12112_11_gram88_checked : box12112_11_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram82_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram88_run box12112_11_gram88_left_eq box12112_11_gram88_right_eq box12112_11_gram89_checked box12112_11_gram90_checked

def box12112_11_gram82 : Tree 12 := .split 2 0x86737263 2 8 (-136074157382388) box12112_11_gram83 box12112_11_gram88
private theorem box12112_11_gram82_checked : box12112_11_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram81_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram82_run box12112_11_gram82_left_eq box12112_11_gram82_right_eq box12112_11_gram83_checked box12112_11_gram88_checked

private def box12112_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram81_right.bind (run row12112Orientation.signs 3 0x726365326130))).map Grid.toRows)
private def box12112_11_gram91_run0 : Option (Grid 12) := box12112_11_gram91_run0Rows.map Grid.ofRows
private theorem box12112_11_gram91_run0_eq : (box12112_11_gram81_right.bind (run row12112Orientation.signs 3 0x726365326130)) = box12112_11_gram91_run0 := by decide +kernel

private theorem box12112_11_gram91_run : box12112_11_gram81_right.bind (run row12112Orientation.signs 3 0x726365326130) = box12112_11_gram91_run0 :=
  box12112_11_gram91_run0_eq

private def box12112_11_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram91_run0 0 0 2 8 (-136074157382388) false).map Grid.toRows)
private def box12112_11_gram91_left : Option (Grid 12) := box12112_11_gram91_leftRows.map Grid.ofRows
private theorem box12112_11_gram91_left_eq : splitChild? row12112Orientation.signs box12112_11_gram91_run0 0 0 2 8 (-136074157382388) false = box12112_11_gram91_left := by decide +kernel

private def box12112_11_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram91_run0 0 0 2 8 (-136074157382388) true).map Grid.toRows)
private def box12112_11_gram91_right : Option (Grid 12) := box12112_11_gram91_rightRows.map Grid.ofRows
private theorem box12112_11_gram91_right_eq : splitChild? row12112Orientation.signs box12112_11_gram91_run0 0 0 2 8 (-136074157382388) true = box12112_11_gram91_right := by decide +kernel

private def box12112_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram91_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_11_gram92_run0 : Option (Grid 12) := box12112_11_gram92_run0Rows.map Grid.ofRows
private theorem box12112_11_gram92_run0_eq : (box12112_11_gram91_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_11_gram92_run0 := by decide +kernel

private theorem box12112_11_gram92_run : box12112_11_gram91_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_11_gram92_run0 :=
  box12112_11_gram92_run0_eq

private def box12112_11_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram92_run0 0 0 2 3 (34052764602475) false).map Grid.toRows)
private def box12112_11_gram92_left : Option (Grid 12) := box12112_11_gram92_leftRows.map Grid.ofRows
private theorem box12112_11_gram92_left_eq : splitChild? row12112Orientation.signs box12112_11_gram92_run0 0 0 2 3 (34052764602475) false = box12112_11_gram92_left := by decide +kernel

private def box12112_11_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram92_run0 0 0 2 3 (34052764602475) true).map Grid.toRows)
private def box12112_11_gram92_right : Option (Grid 12) := box12112_11_gram92_rightRows.map Grid.ofRows
private theorem box12112_11_gram92_right_eq : splitChild? row12112Orientation.signs box12112_11_gram92_run0 0 0 2 3 (34052764602475) true = box12112_11_gram92_right := by decide +kernel

private def box12112_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram92_left.bind (run row12112Orientation.signs 4 0x5162865265322130))).map Grid.toRows)
private def box12112_11_gram93_run0 : Option (Grid 12) := box12112_11_gram93_run0Rows.map Grid.ofRows
private theorem box12112_11_gram93_run0_eq : (box12112_11_gram92_left.bind (run row12112Orientation.signs 4 0x5162865265322130)) = box12112_11_gram93_run0 := by decide +kernel

private theorem box12112_11_gram93_run : box12112_11_gram92_left.bind (run row12112Orientation.signs 4 0x5162865265322130) = box12112_11_gram93_run0 :=
  box12112_11_gram93_run0_eq

private def box12112_11_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram93_run0 0 0 3 6 (-46159460903826) false).map Grid.toRows)
private def box12112_11_gram93_left : Option (Grid 12) := box12112_11_gram93_leftRows.map Grid.ofRows
private theorem box12112_11_gram93_left_eq : splitChild? row12112Orientation.signs box12112_11_gram93_run0 0 0 3 6 (-46159460903826) false = box12112_11_gram93_left := by decide +kernel

private def box12112_11_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram93_run0 0 0 3 6 (-46159460903826) true).map Grid.toRows)
private def box12112_11_gram93_right : Option (Grid 12) := box12112_11_gram93_rightRows.map Grid.ofRows
private theorem box12112_11_gram93_right_eq : splitChild? row12112Orientation.signs box12112_11_gram93_run0 0 0 3 6 (-46159460903826) true = box12112_11_gram93_right := by decide +kernel

private def box12112_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram93_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_11_gram94_run0 : Option (Grid 12) := box12112_11_gram94_run0Rows.map Grid.ofRows
private theorem box12112_11_gram94_run0_eq : (box12112_11_gram93_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_11_gram94_run0 := by decide +kernel

private theorem box12112_11_gram94_run : box12112_11_gram93_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_11_gram94_run0 :=
  box12112_11_gram94_run0_eq

private def box12112_11_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram94_run0 0 0 2 8 (-147729214248675) false).map Grid.toRows)
private def box12112_11_gram94_left : Option (Grid 12) := box12112_11_gram94_leftRows.map Grid.ofRows
private theorem box12112_11_gram94_left_eq : splitChild? row12112Orientation.signs box12112_11_gram94_run0 0 0 2 8 (-147729214248675) false = box12112_11_gram94_left := by decide +kernel

private def box12112_11_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram94_run0 0 0 2 8 (-147729214248675) true).map Grid.toRows)
private def box12112_11_gram94_right : Option (Grid 12) := box12112_11_gram94_rightRows.map Grid.ofRows
private theorem box12112_11_gram94_right_eq : splitChild? row12112Orientation.signs box12112_11_gram94_run0 0 0 2 8 (-147729214248675) true = box12112_11_gram94_right := by decide +kernel

private def box12112_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram94_left.bind (run row12112Orientation.signs 14 0x92868693926393659283958292769365958292719286768372838632))).map Grid.toRows)
private def box12112_11_gram95_run0 : Option (Grid 12) := box12112_11_gram95_run0Rows.map Grid.ofRows
private theorem box12112_11_gram95_run0_eq : (box12112_11_gram94_left.bind (run row12112Orientation.signs 14 0x92868693926393659283958292769365958292719286768372838632)) = box12112_11_gram95_run0 := by decide +kernel

private theorem box12112_11_gram95_run : box12112_11_gram94_left.bind (run row12112Orientation.signs 14 0x92868693926393659283958292769365958292719286768372838632) = box12112_11_gram95_run0 :=
  box12112_11_gram95_run0_eq

def box12112_11_gram95 : Tree 12 := .close 14 0x92868693926393659283958292769365958292719286768372838632
private theorem box12112_11_gram95_checked : box12112_11_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram94_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram95_run (by decide +kernel)

private def box12112_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram94_right.bind (run row12112Orientation.signs 8 0x92869276928576837283956353828632))).map Grid.toRows)
private def box12112_11_gram96_run0 : Option (Grid 12) := box12112_11_gram96_run0Rows.map Grid.ofRows
private theorem box12112_11_gram96_run0_eq : (box12112_11_gram94_right.bind (run row12112Orientation.signs 8 0x92869276928576837283956353828632)) = box12112_11_gram96_run0 := by decide +kernel

private theorem box12112_11_gram96_run : box12112_11_gram94_right.bind (run row12112Orientation.signs 8 0x92869276928576837283956353828632) = box12112_11_gram96_run0 :=
  box12112_11_gram96_run0_eq

def box12112_11_gram96 : Tree 12 := .close 8 0x92869276928576837283956353828632
private theorem box12112_11_gram96_checked : box12112_11_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram94_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram96_run (by decide +kernel)

def box12112_11_gram94 : Tree 12 := .split 1 0x6532 2 8 (-147729214248675) box12112_11_gram95 box12112_11_gram96
private theorem box12112_11_gram94_checked : box12112_11_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram93_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram94_run box12112_11_gram94_left_eq box12112_11_gram94_right_eq box12112_11_gram95_checked box12112_11_gram96_checked

private def box12112_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram93_right.bind (run row12112Orientation.signs 2 0x51636132))).map Grid.toRows)
private def box12112_11_gram97_run0 : Option (Grid 12) := box12112_11_gram97_run0Rows.map Grid.ofRows
private theorem box12112_11_gram97_run0_eq : (box12112_11_gram93_right.bind (run row12112Orientation.signs 2 0x51636132)) = box12112_11_gram97_run0 := by decide +kernel

private theorem box12112_11_gram97_run : box12112_11_gram93_right.bind (run row12112Orientation.signs 2 0x51636132) = box12112_11_gram97_run0 :=
  box12112_11_gram97_run0_eq

private def box12112_11_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram97_run0 0 0 2 8 (-147729214248675) false).map Grid.toRows)
private def box12112_11_gram97_left : Option (Grid 12) := box12112_11_gram97_leftRows.map Grid.ofRows
private theorem box12112_11_gram97_left_eq : splitChild? row12112Orientation.signs box12112_11_gram97_run0 0 0 2 8 (-147729214248675) false = box12112_11_gram97_left := by decide +kernel

private def box12112_11_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram97_run0 0 0 2 8 (-147729214248675) true).map Grid.toRows)
private def box12112_11_gram97_right : Option (Grid 12) := box12112_11_gram97_rightRows.map Grid.ofRows
private theorem box12112_11_gram97_right_eq : splitChild? row12112Orientation.signs box12112_11_gram97_run0 0 0 2 8 (-147729214248675) true = box12112_11_gram97_right := by decide +kernel

private def box12112_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram97_left.bind (run row12112Orientation.signs 11 0xb263b372b263b163b372b263b372b276768372838632))).map Grid.toRows)
private def box12112_11_gram98_run0 : Option (Grid 12) := box12112_11_gram98_run0Rows.map Grid.ofRows
private theorem box12112_11_gram98_run0_eq : (box12112_11_gram97_left.bind (run row12112Orientation.signs 11 0xb263b372b263b163b372b263b372b276768372838632)) = box12112_11_gram98_run0 := by decide +kernel

private theorem box12112_11_gram98_run : box12112_11_gram97_left.bind (run row12112Orientation.signs 11 0xb263b372b263b163b372b263b372b276768372838632) = box12112_11_gram98_run0 :=
  box12112_11_gram98_run0_eq

private def box12112_11_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram98_run0 0 0 2 3 (26788176660995) false).map Grid.toRows)
private def box12112_11_gram98_left : Option (Grid 12) := box12112_11_gram98_leftRows.map Grid.ofRows
private theorem box12112_11_gram98_left_eq : splitChild? row12112Orientation.signs box12112_11_gram98_run0 0 0 2 3 (26788176660995) false = box12112_11_gram98_left := by decide +kernel

private def box12112_11_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram98_run0 0 0 2 3 (26788176660995) true).map Grid.toRows)
private def box12112_11_gram98_right : Option (Grid 12) := box12112_11_gram98_rightRows.map Grid.ofRows
private theorem box12112_11_gram98_right_eq : splitChild? row12112Orientation.signs box12112_11_gram98_run0 0 0 2 3 (26788176660995) true = box12112_11_gram98_right := by decide +kernel

private def box12112_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram98_left.bind (run row12112Orientation.signs 17 0xb1a5a194b5635163b37291726532b13292867283b2635382b3728632713261322130))).map Grid.toRows)
private def box12112_11_gram99_run0 : Option (Grid 12) := box12112_11_gram99_run0Rows.map Grid.ofRows
private theorem box12112_11_gram99_run0_eq : (box12112_11_gram98_left.bind (run row12112Orientation.signs 17 0xb1a5a194b5635163b37291726532b13292867283b2635382b3728632713261322130)) = box12112_11_gram99_run0 := by decide +kernel

private theorem box12112_11_gram99_run : box12112_11_gram98_left.bind (run row12112Orientation.signs 17 0xb1a5a194b5635163b37291726532b13292867283b2635382b3728632713261322130) = box12112_11_gram99_run0 :=
  box12112_11_gram99_run0_eq

def box12112_11_gram99 : Tree 12 := .close 17 0xb1a5a194b5635163b37291726532b13292867283b2635382b3728632713261322130
private theorem box12112_11_gram99_checked : box12112_11_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram98_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram99_run (by decide +kernel)

private def box12112_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram98_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130))).map Grid.toRows)
private def box12112_11_gram100_run0 : Option (Grid 12) := box12112_11_gram100_run0Rows.map Grid.ofRows
private theorem box12112_11_gram100_run0_eq : (box12112_11_gram98_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130)) = box12112_11_gram100_run0 := by decide +kernel

private theorem box12112_11_gram100_run : box12112_11_gram98_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130) = box12112_11_gram100_run0 :=
  box12112_11_gram100_run0_eq

def box12112_11_gram100 : Tree 12 := .close 10 0xb1a5a19491839362b532b1328132513292712130
private theorem box12112_11_gram100_checked : box12112_11_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram98_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram100_run (by decide +kernel)

def box12112_11_gram98 : Tree 12 := .split 11 0xb263b372b263b163b372b263b372b276768372838632 2 3 (26788176660995) box12112_11_gram99 box12112_11_gram100
private theorem box12112_11_gram98_checked : box12112_11_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram97_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram98_run box12112_11_gram98_left_eq box12112_11_gram98_right_eq box12112_11_gram99_checked box12112_11_gram100_checked

private def box12112_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram97_right.bind (run row12112Orientation.signs 22 0xb194b963b972b372b1729172b9627132729676b39263b3729283b263b163b37293629286b276768372838632))).map Grid.toRows)
private def box12112_11_gram101_run0 : Option (Grid 12) := box12112_11_gram101_run0Rows.map Grid.ofRows
private theorem box12112_11_gram101_run0_eq : (box12112_11_gram97_right.bind (run row12112Orientation.signs 22 0xb194b963b972b372b1729172b9627132729676b39263b3729283b263b163b37293629286b276768372838632)) = box12112_11_gram101_run0 := by decide +kernel

private theorem box12112_11_gram101_run : box12112_11_gram97_right.bind (run row12112Orientation.signs 22 0xb194b963b972b372b1729172b9627132729676b39263b3729283b263b163b37293629286b276768372838632) = box12112_11_gram101_run0 :=
  box12112_11_gram101_run0_eq

def box12112_11_gram101 : Tree 12 := .close 22 0xb194b963b972b372b1729172b9627132729676b39263b3729283b263b163b37293629286b276768372838632
private theorem box12112_11_gram101_checked : box12112_11_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram97_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram101_run (by decide +kernel)

def box12112_11_gram97 : Tree 12 := .split 2 0x51636132 2 8 (-147729214248675) box12112_11_gram98 box12112_11_gram101
private theorem box12112_11_gram97_checked : box12112_11_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram93_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram97_run box12112_11_gram97_left_eq box12112_11_gram97_right_eq box12112_11_gram98_checked box12112_11_gram101_checked

def box12112_11_gram93 : Tree 12 := .split 4 0x5162865265322130 3 6 (-46159460903826) box12112_11_gram94 box12112_11_gram97
private theorem box12112_11_gram93_checked : box12112_11_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram92_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram93_run box12112_11_gram93_left_eq box12112_11_gram93_right_eq box12112_11_gram94_checked box12112_11_gram97_checked

private def box12112_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram92_right.bind (run row12112Orientation.signs 8 0x92717283726395829172863292712130))).map Grid.toRows)
private def box12112_11_gram102_run0 : Option (Grid 12) := box12112_11_gram102_run0Rows.map Grid.ofRows
private theorem box12112_11_gram102_run0_eq : (box12112_11_gram92_right.bind (run row12112Orientation.signs 8 0x92717283726395829172863292712130)) = box12112_11_gram102_run0 := by decide +kernel

private theorem box12112_11_gram102_run : box12112_11_gram92_right.bind (run row12112Orientation.signs 8 0x92717283726395829172863292712130) = box12112_11_gram102_run0 :=
  box12112_11_gram102_run0_eq

private def box12112_11_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram102_run0 0 0 3 6 (-46159460903826) false).map Grid.toRows)
private def box12112_11_gram102_left : Option (Grid 12) := box12112_11_gram102_leftRows.map Grid.ofRows
private theorem box12112_11_gram102_left_eq : splitChild? row12112Orientation.signs box12112_11_gram102_run0 0 0 3 6 (-46159460903826) false = box12112_11_gram102_left := by decide +kernel

private def box12112_11_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram102_run0 0 0 3 6 (-46159460903826) true).map Grid.toRows)
private def box12112_11_gram102_right : Option (Grid 12) := box12112_11_gram102_rightRows.map Grid.ofRows
private theorem box12112_11_gram102_right_eq : splitChild? row12112Orientation.signs box12112_11_gram102_run0 0 0 3 6 (-46159460903826) true = box12112_11_gram102_right := by decide +kernel

private def box12112_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram102_left.bind (run row12112Orientation.signs 8 0x92868695928595639562936286326532))).map Grid.toRows)
private def box12112_11_gram103_run0 : Option (Grid 12) := box12112_11_gram103_run0Rows.map Grid.ofRows
private theorem box12112_11_gram103_run0_eq : (box12112_11_gram102_left.bind (run row12112Orientation.signs 8 0x92868695928595639562936286326532)) = box12112_11_gram103_run0 := by decide +kernel

private theorem box12112_11_gram103_run : box12112_11_gram102_left.bind (run row12112Orientation.signs 8 0x92868695928595639562936286326532) = box12112_11_gram103_run0 :=
  box12112_11_gram103_run0_eq

def box12112_11_gram103 : Tree 12 := .close 8 0x92868695928595639562936286326532
private theorem box12112_11_gram103_checked : box12112_11_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram102_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram103_run (by decide +kernel)

private def box12112_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram102_right.bind (run row12112Orientation.signs 10 0x9862865286328296928595639562926393626532))).map Grid.toRows)
private def box12112_11_gram104_run0 : Option (Grid 12) := box12112_11_gram104_run0Rows.map Grid.ofRows
private theorem box12112_11_gram104_run0_eq : (box12112_11_gram102_right.bind (run row12112Orientation.signs 10 0x9862865286328296928595639562926393626532)) = box12112_11_gram104_run0 := by decide +kernel

private theorem box12112_11_gram104_run : box12112_11_gram102_right.bind (run row12112Orientation.signs 10 0x9862865286328296928595639562926393626532) = box12112_11_gram104_run0 :=
  box12112_11_gram104_run0_eq

def box12112_11_gram104 : Tree 12 := .close 10 0x9862865286328296928595639562926393626532
private theorem box12112_11_gram104_checked : box12112_11_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram102_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram104_run (by decide +kernel)

def box12112_11_gram102 : Tree 12 := .split 8 0x92717283726395829172863292712130 3 6 (-46159460903826) box12112_11_gram103 box12112_11_gram104
private theorem box12112_11_gram102_checked : box12112_11_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram92_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram102_run box12112_11_gram102_left_eq box12112_11_gram102_right_eq box12112_11_gram103_checked box12112_11_gram104_checked

def box12112_11_gram92 : Tree 12 := .split 1 0x7283 2 3 (34052764602475) box12112_11_gram93 box12112_11_gram102
private theorem box12112_11_gram92_checked : box12112_11_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram91_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram92_run box12112_11_gram92_left_eq box12112_11_gram92_right_eq box12112_11_gram93_checked box12112_11_gram102_checked

private def box12112_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram91_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_11_gram105_run0 : Option (Grid 12) := box12112_11_gram105_run0Rows.map Grid.ofRows
private theorem box12112_11_gram105_run0_eq : (box12112_11_gram91_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_11_gram105_run0 := by decide +kernel

private theorem box12112_11_gram105_run : box12112_11_gram91_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_11_gram105_run0 :=
  box12112_11_gram105_run0_eq

private def box12112_11_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram105_run0 0 0 2 3 (34052764602475) false).map Grid.toRows)
private def box12112_11_gram105_left : Option (Grid 12) := box12112_11_gram105_leftRows.map Grid.ofRows
private theorem box12112_11_gram105_left_eq : splitChild? row12112Orientation.signs box12112_11_gram105_run0 0 0 2 3 (34052764602475) false = box12112_11_gram105_left := by decide +kernel

private def box12112_11_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram105_run0 0 0 2 3 (34052764602475) true).map Grid.toRows)
private def box12112_11_gram105_right : Option (Grid 12) := box12112_11_gram105_rightRows.map Grid.ofRows
private theorem box12112_11_gram105_right_eq : splitChild? row12112Orientation.signs box12112_11_gram105_run0 0 0 2 3 (34052764602475) true = box12112_11_gram105_right := by decide +kernel

private def box12112_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram105_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b873b45354bab387b832b532b432b1324251431054bab387b873b263b832b532b43240314310b387b873b263b372b83240314296b2639263b3724381b1309283b263b063b37293628132513242109286b276768372838163516353825162863261322130))).map Grid.toRows)
private def box12112_11_gram106_run0 : Option (Grid 12) := box12112_11_gram106_run0Rows.map Grid.ofRows
private theorem box12112_11_gram106_run0_eq : (box12112_11_gram105_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b873b45354bab387b832b532b432b1324251431054bab387b873b263b832b532b43240314310b387b873b263b372b83240314296b2639263b3724381b1309283b263b063b37293628132513242109286b276768372838163516353825162863261322130)) = box12112_11_gram106_run0 := by decide +kernel

private def box12112_11_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram106_run0.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a4a154b873b45354bab387b832b532b432b1324251431054bab387b873b263b832b532b4324031))).map Grid.toRows)
private def box12112_11_gram106_run32 : Option (Grid 12) := box12112_11_gram106_run32Rows.map Grid.ofRows
private theorem box12112_11_gram106_run32_eq : (box12112_11_gram106_run0.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a4a154b873b45354bab387b832b532b432b1324251431054bab387b873b263b832b532b4324031)) = box12112_11_gram106_run32 := by decide +kernel

private theorem box12112_11_gram106_run : box12112_11_gram105_left.bind (run row12112Orientation.signs 55 0x51baa1b8a8b5b1a4a154b873b45354bab387b832b532b432b1324251431054bab387b873b263b832b532b43240314310b387b873b263b372b83240314296b2639263b3724381b1309283b263b063b37293628132513242109286b276768372838163516353825162863261322130) = box12112_11_gram106_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0x51baa1b8a8b5b1a4a154b873b45354bab387b832b532b432b1324251431054bab387b873b263b832b532b43240314310b387b873b263b372b83240314296b2639263b3724381b1309283b263b063b37293628132513242109286b276768372838163516353825162863261322130 box12112_11_gram106_run0_eq (box12112_11_gram106_run32_eq)

def box12112_11_gram106 : Tree 12 := .close 55 0x51baa1b8a8b5b1a4a154b873b45354bab387b832b532b432b1324251431054bab387b873b263b832b532b43240314310b387b873b263b372b83240314296b2639263b3724381b1309283b263b063b37293628132513242109286b276768372838163516353825162863261322130
private theorem box12112_11_gram106_checked : box12112_11_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram105_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram106_run (by decide +kernel)

private def box12112_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram105_right.bind (run row12112Orientation.signs 9 0x927191727283816353825162863261322130))).map Grid.toRows)
private def box12112_11_gram107_run0 : Option (Grid 12) := box12112_11_gram107_run0Rows.map Grid.ofRows
private theorem box12112_11_gram107_run0_eq : (box12112_11_gram105_right.bind (run row12112Orientation.signs 9 0x927191727283816353825162863261322130)) = box12112_11_gram107_run0 := by decide +kernel

private theorem box12112_11_gram107_run : box12112_11_gram105_right.bind (run row12112Orientation.signs 9 0x927191727283816353825162863261322130) = box12112_11_gram107_run0 :=
  box12112_11_gram107_run0_eq

private def box12112_11_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram107_run0 0 0 3 6 (-46159460903826) false).map Grid.toRows)
private def box12112_11_gram107_left : Option (Grid 12) := box12112_11_gram107_leftRows.map Grid.ofRows
private theorem box12112_11_gram107_left_eq : splitChild? row12112Orientation.signs box12112_11_gram107_run0 0 0 3 6 (-46159460903826) false = box12112_11_gram107_left := by decide +kernel

private def box12112_11_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram107_run0 0 0 3 6 (-46159460903826) true).map Grid.toRows)
private def box12112_11_gram107_right : Option (Grid 12) := box12112_11_gram107_rightRows.map Grid.ofRows
private theorem box12112_11_gram107_right_eq : splitChild? row12112Orientation.signs box12112_11_gram107_run0 0 0 3 6 (-46159460903826) true = box12112_11_gram107_right := by decide +kernel

private def box12112_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram107_left.bind (run row12112Orientation.signs 17 0x72969286928576838692956286526598928595639582936292869263936286326532))).map Grid.toRows)
private def box12112_11_gram108_run0 : Option (Grid 12) := box12112_11_gram108_run0Rows.map Grid.ofRows
private theorem box12112_11_gram108_run0_eq : (box12112_11_gram107_left.bind (run row12112Orientation.signs 17 0x72969286928576838692956286526598928595639582936292869263936286326532)) = box12112_11_gram108_run0 := by decide +kernel

private theorem box12112_11_gram108_run : box12112_11_gram107_left.bind (run row12112Orientation.signs 17 0x72969286928576838692956286526598928595639582936292869263936286326532) = box12112_11_gram108_run0 :=
  box12112_11_gram108_run0_eq

def box12112_11_gram108 : Tree 12 := .close 17 0x72969286928576838692956286526598928595639582936292869263936286326532
private theorem box12112_11_gram108_checked : box12112_11_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram107_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram108_run (by decide +kernel)

private def box12112_11_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram107_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b276b16576839263936286326532))).map Grid.toRows)
private def box12112_11_gram109_run0 : Option (Grid 12) := box12112_11_gram109_run0Rows.map Grid.ofRows
private theorem box12112_11_gram109_run0_eq : (box12112_11_gram107_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b276b16576839263936286326532)) = box12112_11_gram109_run0 := by decide +kernel

private theorem box12112_11_gram109_run : box12112_11_gram107_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b276b16576839263936286326532) = box12112_11_gram109_run0 :=
  box12112_11_gram109_run0_eq

private def box12112_11_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram109_run0 0 0 2 8 (-124419100516101) false).map Grid.toRows)
private def box12112_11_gram109_left : Option (Grid 12) := box12112_11_gram109_leftRows.map Grid.ofRows
private theorem box12112_11_gram109_left_eq : splitChild? row12112Orientation.signs box12112_11_gram109_run0 0 0 2 8 (-124419100516101) false = box12112_11_gram109_left := by decide +kernel

private def box12112_11_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram109_run0 0 0 2 8 (-124419100516101) true).map Grid.toRows)
private def box12112_11_gram109_right : Option (Grid 12) := box12112_11_gram109_rightRows.map Grid.ofRows
private theorem box12112_11_gram109_right_eq : splitChild? row12112Orientation.signs box12112_11_gram109_run0 0 0 2 8 (-124419100516101) true = box12112_11_gram109_right := by decide +kernel

private def box12112_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram109_left.bind (run row12112Orientation.signs 18 0xb194b963b972b372b1729172b96272969286928576b372839563958265825382b3728632))).map Grid.toRows)
private def box12112_11_gram110_run0 : Option (Grid 12) := box12112_11_gram110_run0Rows.map Grid.ofRows
private theorem box12112_11_gram110_run0_eq : (box12112_11_gram109_left.bind (run row12112Orientation.signs 18 0xb194b963b972b372b1729172b96272969286928576b372839563958265825382b3728632)) = box12112_11_gram110_run0 := by decide +kernel

private theorem box12112_11_gram110_run : box12112_11_gram109_left.bind (run row12112Orientation.signs 18 0xb194b963b972b372b1729172b96272969286928576b372839563958265825382b3728632) = box12112_11_gram110_run0 :=
  box12112_11_gram110_run0_eq

def box12112_11_gram110 : Tree 12 := .close 18 0xb194b963b972b372b1729172b96272969286928576b372839563958265825382b3728632
private theorem box12112_11_gram110_checked : box12112_11_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram109_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram110_run (by decide +kernel)

private def box12112_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram109_right.bind (run row12112Orientation.signs 11 0xb1a5a194b56391826532b13251329286538286328132))).map Grid.toRows)
private def box12112_11_gram111_run0 : Option (Grid 12) := box12112_11_gram111_run0Rows.map Grid.ofRows
private theorem box12112_11_gram111_run0_eq : (box12112_11_gram109_right.bind (run row12112Orientation.signs 11 0xb1a5a194b56391826532b13251329286538286328132)) = box12112_11_gram111_run0 := by decide +kernel

private theorem box12112_11_gram111_run : box12112_11_gram109_right.bind (run row12112Orientation.signs 11 0xb1a5a194b56391826532b13251329286538286328132) = box12112_11_gram111_run0 :=
  box12112_11_gram111_run0_eq

def box12112_11_gram111 : Tree 12 := .close 11 0xb1a5a194b56391826532b13251329286538286328132
private theorem box12112_11_gram111_checked : box12112_11_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram109_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram111_run (by decide +kernel)

def box12112_11_gram109 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372b276b16576839263936286326532 2 8 (-124419100516101) box12112_11_gram110 box12112_11_gram111
private theorem box12112_11_gram109_checked : box12112_11_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram107_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram109_run box12112_11_gram109_left_eq box12112_11_gram109_right_eq box12112_11_gram110_checked box12112_11_gram111_checked

def box12112_11_gram107 : Tree 12 := .split 9 0x927191727283816353825162863261322130 3 6 (-46159460903826) box12112_11_gram108 box12112_11_gram109
private theorem box12112_11_gram107_checked : box12112_11_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram105_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram107_run box12112_11_gram107_left_eq box12112_11_gram107_right_eq box12112_11_gram108_checked box12112_11_gram109_checked

def box12112_11_gram105 : Tree 12 := .split 1 0x8652 2 3 (34052764602475) box12112_11_gram106 box12112_11_gram107
private theorem box12112_11_gram105_checked : box12112_11_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram91_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram105_run box12112_11_gram105_left_eq box12112_11_gram105_right_eq box12112_11_gram106_checked box12112_11_gram107_checked

def box12112_11_gram91 : Tree 12 := .split 3 0x726365326130 2 8 (-136074157382388) box12112_11_gram92 box12112_11_gram105
private theorem box12112_11_gram91_checked : box12112_11_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram81_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram91_run box12112_11_gram91_left_eq box12112_11_gram91_right_eq box12112_11_gram92_checked box12112_11_gram105_checked

def box12112_11_gram81 : Tree 12 := .split 1 0x6032 3 6 (-58167268498299) box12112_11_gram82 box12112_11_gram91
private theorem box12112_11_gram81_checked : box12112_11_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram80_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram81_run box12112_11_gram81_left_eq box12112_11_gram81_right_eq box12112_11_gram82_checked box12112_11_gram91_checked

private def box12112_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram80_right.bind (run row12112Orientation.signs 5 0x92719172728372632130))).map Grid.toRows)
private def box12112_11_gram112_run0 : Option (Grid 12) := box12112_11_gram112_run0Rows.map Grid.ofRows
private theorem box12112_11_gram112_run0_eq : (box12112_11_gram80_right.bind (run row12112Orientation.signs 5 0x92719172728372632130)) = box12112_11_gram112_run0 := by decide +kernel

private theorem box12112_11_gram112_run : box12112_11_gram80_right.bind (run row12112Orientation.signs 5 0x92719172728372632130) = box12112_11_gram112_run0 :=
  box12112_11_gram112_run0_eq

private def box12112_11_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram112_run0 0 0 3 6 (-58167268498299) false).map Grid.toRows)
private def box12112_11_gram112_left : Option (Grid 12) := box12112_11_gram112_leftRows.map Grid.ofRows
private theorem box12112_11_gram112_left_eq : splitChild? row12112Orientation.signs box12112_11_gram112_run0 0 0 3 6 (-58167268498299) false = box12112_11_gram112_left := by decide +kernel

private def box12112_11_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram112_run0 0 0 3 6 (-58167268498299) true).map Grid.toRows)
private def box12112_11_gram112_right : Option (Grid 12) := box12112_11_gram112_rightRows.map Grid.ofRows
private theorem box12112_11_gram112_right_eq : splitChild? row12112Orientation.signs box12112_11_gram112_run0 0 0 3 6 (-58167268498299) true = box12112_11_gram112_right := by decide +kernel

private def box12112_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram112_left.bind (run row12112Orientation.signs 19 0x9285926595639582658265988296928695628632927182967283863282968673936286326532))).map Grid.toRows)
private def box12112_11_gram113_run0 : Option (Grid 12) := box12112_11_gram113_run0Rows.map Grid.ofRows
private theorem box12112_11_gram113_run0_eq : (box12112_11_gram112_left.bind (run row12112Orientation.signs 19 0x9285926595639582658265988296928695628632927182967283863282968673936286326532)) = box12112_11_gram113_run0 := by decide +kernel

private theorem box12112_11_gram113_run : box12112_11_gram112_left.bind (run row12112Orientation.signs 19 0x9285926595639582658265988296928695628632927182967283863282968673936286326532) = box12112_11_gram113_run0 :=
  box12112_11_gram113_run0_eq

def box12112_11_gram113 : Tree 12 := .close 19 0x9285926595639582658265988296928695628632927182967283863282968673936286326532
private theorem box12112_11_gram113_checked : box12112_11_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram112_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram113_run (by decide +kernel)

private def box12112_11_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram112_right.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_11_gram114_run0 : Option (Grid 12) := box12112_11_gram114_run0Rows.map Grid.ofRows
private theorem box12112_11_gram114_run0_eq : (box12112_11_gram112_right.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_11_gram114_run0 := by decide +kernel

private theorem box12112_11_gram114_run : box12112_11_gram112_right.bind (run row12112Orientation.signs 2 0x86737263) = box12112_11_gram114_run0 :=
  box12112_11_gram114_run0_eq

private def box12112_11_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram114_run0 0 0 2 8 (-136074157382388) false).map Grid.toRows)
private def box12112_11_gram114_left : Option (Grid 12) := box12112_11_gram114_leftRows.map Grid.ofRows
private theorem box12112_11_gram114_left_eq : splitChild? row12112Orientation.signs box12112_11_gram114_run0 0 0 2 8 (-136074157382388) false = box12112_11_gram114_left := by decide +kernel

private def box12112_11_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram114_run0 0 0 2 8 (-136074157382388) true).map Grid.toRows)
private def box12112_11_gram114_right : Option (Grid 12) := box12112_11_gram114_rightRows.map Grid.ofRows
private theorem box12112_11_gram114_right_eq : splitChild? row12112Orientation.signs box12112_11_gram114_run0 0 0 2 8 (-136074157382388) true = box12112_11_gram114_right := by decide +kernel

private def box12112_11_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram114_left.bind (run row12112Orientation.signs 8 0x92868692863292718296928672838632))).map Grid.toRows)
private def box12112_11_gram115_run0 : Option (Grid 12) := box12112_11_gram115_run0Rows.map Grid.ofRows
private theorem box12112_11_gram115_run0_eq : (box12112_11_gram114_left.bind (run row12112Orientation.signs 8 0x92868692863292718296928672838632)) = box12112_11_gram115_run0 := by decide +kernel

private theorem box12112_11_gram115_run : box12112_11_gram114_left.bind (run row12112Orientation.signs 8 0x92868692863292718296928672838632) = box12112_11_gram115_run0 :=
  box12112_11_gram115_run0_eq

def box12112_11_gram115 : Tree 12 := .close 8 0x92868692863292718296928672838632
private theorem box12112_11_gram115_checked : box12112_11_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram114_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram115_run (by decide +kernel)

private theorem box12112_11_gram116_run : box12112_11_gram114_right.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram114_right :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram114_right

private def box12112_11_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram114_right 0 0 2 3 (63111116368393) false).map Grid.toRows)
private def box12112_11_gram116_left : Option (Grid 12) := box12112_11_gram116_leftRows.map Grid.ofRows
private theorem box12112_11_gram116_left_eq : splitChild? row12112Orientation.signs box12112_11_gram114_right 0 0 2 3 (63111116368393) false = box12112_11_gram116_left := by decide +kernel

private def box12112_11_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram114_right 0 0 2 3 (63111116368393) true).map Grid.toRows)
private def box12112_11_gram116_right : Option (Grid 12) := box12112_11_gram116_rightRows.map Grid.ofRows
private theorem box12112_11_gram116_right_eq : splitChild? row12112Orientation.signs box12112_11_gram114_right 0 0 2 3 (63111116368393) true = box12112_11_gram116_right := by decide +kernel

private def box12112_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram116_left.bind (run row12112Orientation.signs 4 0x7132927172832130))).map Grid.toRows)
private def box12112_11_gram117_run0 : Option (Grid 12) := box12112_11_gram117_run0Rows.map Grid.ofRows
private theorem box12112_11_gram117_run0_eq : (box12112_11_gram116_left.bind (run row12112Orientation.signs 4 0x7132927172832130)) = box12112_11_gram117_run0 := by decide +kernel

private theorem box12112_11_gram117_run : box12112_11_gram116_left.bind (run row12112Orientation.signs 4 0x7132927172832130) = box12112_11_gram117_run0 :=
  box12112_11_gram117_run0_eq

private def box12112_11_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram117_run0 0 0 3 6 (-46159460903826) false).map Grid.toRows)
private def box12112_11_gram117_left : Option (Grid 12) := box12112_11_gram117_leftRows.map Grid.ofRows
private theorem box12112_11_gram117_left_eq : splitChild? row12112Orientation.signs box12112_11_gram117_run0 0 0 3 6 (-46159460903826) false = box12112_11_gram117_left := by decide +kernel

private def box12112_11_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram117_run0 0 0 3 6 (-46159460903826) true).map Grid.toRows)
private def box12112_11_gram117_right : Option (Grid 12) := box12112_11_gram117_rightRows.map Grid.ofRows
private theorem box12112_11_gram117_right_eq : splitChild? row12112Orientation.signs box12112_11_gram117_run0 0 0 3 6 (-46159460903826) true = box12112_11_gram117_right := by decide +kernel

private def box12112_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram117_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532))).map Grid.toRows)
private def box12112_11_gram118_run0 : Option (Grid 12) := box12112_11_gram118_run0Rows.map Grid.ofRows
private theorem box12112_11_gram118_run0_eq : (box12112_11_gram117_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532)) = box12112_11_gram118_run0 := by decide +kernel

private theorem box12112_11_gram118_run : box12112_11_gram117_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532) = box12112_11_gram118_run0 :=
  box12112_11_gram118_run0_eq

def box12112_11_gram118 : Tree 12 := .close 6 0x829692859563956286326532
private theorem box12112_11_gram118_checked : box12112_11_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram117_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram118_run (by decide +kernel)

private def box12112_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram117_right.bind (run row12112Orientation.signs 6 0x956292718673936276326532))).map Grid.toRows)
private def box12112_11_gram119_run0 : Option (Grid 12) := box12112_11_gram119_run0Rows.map Grid.ofRows
private theorem box12112_11_gram119_run0_eq : (box12112_11_gram117_right.bind (run row12112Orientation.signs 6 0x956292718673936276326532)) = box12112_11_gram119_run0 := by decide +kernel

private theorem box12112_11_gram119_run : box12112_11_gram117_right.bind (run row12112Orientation.signs 6 0x956292718673936276326532) = box12112_11_gram119_run0 :=
  box12112_11_gram119_run0_eq

private def box12112_11_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram119_run0 0 0 2 8 (-124419100516101) false).map Grid.toRows)
private def box12112_11_gram119_left : Option (Grid 12) := box12112_11_gram119_leftRows.map Grid.ofRows
private theorem box12112_11_gram119_left_eq : splitChild? row12112Orientation.signs box12112_11_gram119_run0 0 0 2 8 (-124419100516101) false = box12112_11_gram119_left := by decide +kernel

private def box12112_11_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram119_run0 0 0 2 8 (-124419100516101) true).map Grid.toRows)
private def box12112_11_gram119_right : Option (Grid 12) := box12112_11_gram119_rightRows.map Grid.ofRows
private theorem box12112_11_gram119_right_eq : splitChild? row12112Orientation.signs box12112_11_gram119_run0 0 0 2 8 (-124419100516101) true = box12112_11_gram119_right := by decide +kernel

private def box12112_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram119_left.bind (run row12112Orientation.signs 7 0x9862863292718296928672838632))).map Grid.toRows)
private def box12112_11_gram120_run0 : Option (Grid 12) := box12112_11_gram120_run0Rows.map Grid.ofRows
private theorem box12112_11_gram120_run0_eq : (box12112_11_gram119_left.bind (run row12112Orientation.signs 7 0x9862863292718296928672838632)) = box12112_11_gram120_run0 := by decide +kernel

private theorem box12112_11_gram120_run : box12112_11_gram119_left.bind (run row12112Orientation.signs 7 0x9862863292718296928672838632) = box12112_11_gram120_run0 :=
  box12112_11_gram120_run0_eq

def box12112_11_gram120 : Tree 12 := .close 7 0x9862863292718296928672838632
private theorem box12112_11_gram120_checked : box12112_11_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram119_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram120_run (by decide +kernel)

private def box12112_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram119_right.bind (run row12112Orientation.signs 15 0x529882969286928595638692936286526598928692859563658253828632))).map Grid.toRows)
private def box12112_11_gram121_run0 : Option (Grid 12) := box12112_11_gram121_run0Rows.map Grid.ofRows
private theorem box12112_11_gram121_run0_eq : (box12112_11_gram119_right.bind (run row12112Orientation.signs 15 0x529882969286928595638692936286526598928692859563658253828632)) = box12112_11_gram121_run0 := by decide +kernel

private theorem box12112_11_gram121_run : box12112_11_gram119_right.bind (run row12112Orientation.signs 15 0x529882969286928595638692936286526598928692859563658253828632) = box12112_11_gram121_run0 :=
  box12112_11_gram121_run0_eq

def box12112_11_gram121 : Tree 12 := .close 15 0x529882969286928595638692936286526598928692859563658253828632
private theorem box12112_11_gram121_checked : box12112_11_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram119_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram121_run (by decide +kernel)

def box12112_11_gram119 : Tree 12 := .split 6 0x956292718673936276326532 2 8 (-124419100516101) box12112_11_gram120 box12112_11_gram121
private theorem box12112_11_gram119_checked : box12112_11_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram117_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram119_run box12112_11_gram119_left_eq box12112_11_gram119_right_eq box12112_11_gram120_checked box12112_11_gram121_checked

def box12112_11_gram117 : Tree 12 := .split 4 0x7132927172832130 3 6 (-46159460903826) box12112_11_gram118 box12112_11_gram119
private theorem box12112_11_gram117_checked : box12112_11_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram116_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram117_run box12112_11_gram117_left_eq box12112_11_gram117_right_eq box12112_11_gram118_checked box12112_11_gram119_checked

private def box12112_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram116_right.bind (run row12112Orientation.signs 12 0x928592659582658295626598829695628632653292712130))).map Grid.toRows)
private def box12112_11_gram122_run0 : Option (Grid 12) := box12112_11_gram122_run0Rows.map Grid.ofRows
private theorem box12112_11_gram122_run0_eq : (box12112_11_gram116_right.bind (run row12112Orientation.signs 12 0x928592659582658295626598829695628632653292712130)) = box12112_11_gram122_run0 := by decide +kernel

private theorem box12112_11_gram122_run : box12112_11_gram116_right.bind (run row12112Orientation.signs 12 0x928592659582658295626598829695628632653292712130) = box12112_11_gram122_run0 :=
  box12112_11_gram122_run0_eq

def box12112_11_gram122 : Tree 12 := .close 12 0x928592659582658295626598829695628632653292712130
private theorem box12112_11_gram122_checked : box12112_11_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram116_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram122_run (by decide +kernel)

def box12112_11_gram116 : Tree 12 := .split 0 0x0 2 3 (63111116368393) box12112_11_gram117 box12112_11_gram122
private theorem box12112_11_gram116_checked : box12112_11_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram114_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram116_run box12112_11_gram116_left_eq box12112_11_gram116_right_eq box12112_11_gram117_checked box12112_11_gram122_checked

def box12112_11_gram114 : Tree 12 := .split 2 0x86737263 2 8 (-136074157382388) box12112_11_gram115 box12112_11_gram116
private theorem box12112_11_gram114_checked : box12112_11_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram112_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram114_run box12112_11_gram114_left_eq box12112_11_gram114_right_eq box12112_11_gram115_checked box12112_11_gram116_checked

def box12112_11_gram112 : Tree 12 := .split 5 0x92719172728372632130 3 6 (-58167268498299) box12112_11_gram113 box12112_11_gram114
private theorem box12112_11_gram112_checked : box12112_11_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram80_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram112_run box12112_11_gram112_left_eq box12112_11_gram112_right_eq box12112_11_gram113_checked box12112_11_gram114_checked

def box12112_11_gram80 : Tree 12 := .split 0 0x0 2 3 (48581940485434) box12112_11_gram81 box12112_11_gram112
private theorem box12112_11_gram80_checked : box12112_11_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram62_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram80_run box12112_11_gram80_left_eq box12112_11_gram80_right_eq box12112_11_gram81_checked box12112_11_gram112_checked

def box12112_11_gram62 : Tree 12 := .split 0 0x0 2 8 (-159384271114962) box12112_11_gram63 box12112_11_gram80
theorem box12112_11_gram62_checked : box12112_11_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram61_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram62_run box12112_11_gram62_left_eq box12112_11_gram62_right_eq box12112_11_gram63_checked box12112_11_gram80_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
