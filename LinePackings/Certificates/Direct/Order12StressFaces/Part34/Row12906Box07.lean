module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12906 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12906_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12906Pattern row12906Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12906_7_start : Option (Grid 12) := box12906_7_startRows.map Grid.ofRows
private theorem box12906_7_start_eq : (some (angleStart row12906Pattern row12906Cuts (206373934487043, 206743370393976))) = box12906_7_start := by decide +kernel

private def box12906_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_7_start.bind (run row12906Orientation.signs 6 0x213032102130321061a4a564))).map Grid.toRows)
private def box12906_7_gram0_run0 : Option (Grid 12) := box12906_7_gram0_run0Rows.map Grid.ofRows
private theorem box12906_7_gram0_run0_eq : (box12906_7_start.bind (run row12906Orientation.signs 6 0x213032102130321061a4a564)) = box12906_7_gram0_run0 := by decide +kernel

private theorem box12906_7_gram0_run : box12906_7_start.bind (run row12906Orientation.signs 6 0x213032102130321061a4a564) = box12906_7_gram0_run0 :=
  box12906_7_gram0_run0_eq

private def box12906_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_7_gram0_run0 0 0 0 6 (113944985933378) false).map Grid.toRows)
private def box12906_7_gram0_left : Option (Grid 12) := box12906_7_gram0_leftRows.map Grid.ofRows
private theorem box12906_7_gram0_left_eq : splitChild? row12906Orientation.signs box12906_7_gram0_run0 0 0 0 6 (113944985933378) false = box12906_7_gram0_left := by decide +kernel

private def box12906_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_7_gram0_run0 0 0 0 6 (113944985933378) true).map Grid.toRows)
private def box12906_7_gram0_right : Option (Grid 12) := box12906_7_gram0_rightRows.map Grid.ofRows
private theorem box12906_7_gram0_right_eq : splitChild? row12906Orientation.signs box12906_7_gram0_run0 0 0 0 6 (113944985933378) true = box12906_7_gram0_right := by decide +kernel

private theorem box12906_7_gram1_run : box12906_7_gram0_left.bind (run row12906Orientation.signs 0 0x0) = box12906_7_gram0_left :=
  run_from_zero row12906Orientation.signs 0 box12906_7_gram0_left

private def box12906_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_7_gram0_left 0 0 0 4 (98029018911451) false).map Grid.toRows)
private def box12906_7_gram1_left : Option (Grid 12) := box12906_7_gram1_leftRows.map Grid.ofRows
private theorem box12906_7_gram1_left_eq : splitChild? row12906Orientation.signs box12906_7_gram0_left 0 0 0 4 (98029018911451) false = box12906_7_gram1_left := by decide +kernel

private def box12906_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_7_gram0_left 0 0 0 4 (98029018911451) true).map Grid.toRows)
private def box12906_7_gram1_right : Option (Grid 12) := box12906_7_gram1_rightRows.map Grid.ofRows
private theorem box12906_7_gram1_right_eq : splitChild? row12906Orientation.signs box12906_7_gram0_left 0 0 0 4 (98029018911451) true = box12906_7_gram1_right := by decide +kernel

private def box12906_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_7_gram1_left.bind (run row12906Orientation.signs 15 0x3160613063206310638460848460864061208496608484a6864084a68640))).map Grid.toRows)
private def box12906_7_gram2_run0 : Option (Grid 12) := box12906_7_gram2_run0Rows.map Grid.ofRows
private theorem box12906_7_gram2_run0_eq : (box12906_7_gram1_left.bind (run row12906Orientation.signs 15 0x3160613063206310638460848460864061208496608484a6864084a68640)) = box12906_7_gram2_run0 := by decide +kernel

private theorem box12906_7_gram2_run : box12906_7_gram1_left.bind (run row12906Orientation.signs 15 0x3160613063206310638460848460864061208496608484a6864084a68640) = box12906_7_gram2_run0 :=
  box12906_7_gram2_run0_eq

def box12906_7_gram2 : Tree 12 := .close 15 0x3160613063206310638460848460864061208496608484a6864084a68640
private theorem box12906_7_gram2_checked : box12906_7_gram2.checkToFrom row12906Orientation.signs (fun _ => false) box12906_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box12906_7_gram2_run (by decide +kernel)

private def box12906_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_7_gram1_right.bind (run row12906Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12906_7_gram3_run0 : Option (Grid 12) := box12906_7_gram3_run0Rows.map Grid.ofRows
private theorem box12906_7_gram3_run0_eq : (box12906_7_gram1_right.bind (run row12906Orientation.signs 1 0x3041)) = box12906_7_gram3_run0 := by decide +kernel

private theorem box12906_7_gram3_run : box12906_7_gram1_right.bind (run row12906Orientation.signs 1 0x3041) = box12906_7_gram3_run0 :=
  box12906_7_gram3_run0_eq

def box12906_7_gram3 : Tree 12 := .close 1 0x3041
private theorem box12906_7_gram3_checked : box12906_7_gram3.checkToFrom row12906Orientation.signs (fun _ => false) box12906_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box12906_7_gram3_run (by decide +kernel)

def box12906_7_gram1 : Tree 12 := .split 0 0x0 0 4 (98029018911451) box12906_7_gram2 box12906_7_gram3
private theorem box12906_7_gram1_checked : box12906_7_gram1.checkToFrom row12906Orientation.signs (fun _ => false) box12906_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12906_7_gram1_run box12906_7_gram1_left_eq box12906_7_gram1_right_eq box12906_7_gram2_checked box12906_7_gram3_checked

private def box12906_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_7_gram0_right.bind (run row12906Orientation.signs 1 0x6320))).map Grid.toRows)
private def box12906_7_gram4_run0 : Option (Grid 12) := box12906_7_gram4_run0Rows.map Grid.ofRows
private theorem box12906_7_gram4_run0_eq : (box12906_7_gram0_right.bind (run row12906Orientation.signs 1 0x6320)) = box12906_7_gram4_run0 := by decide +kernel

private theorem box12906_7_gram4_run : box12906_7_gram0_right.bind (run row12906Orientation.signs 1 0x6320) = box12906_7_gram4_run0 :=
  box12906_7_gram4_run0_eq

private def box12906_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_7_gram4_run0 0 0 0 4 (98029018911451) false).map Grid.toRows)
private def box12906_7_gram4_left : Option (Grid 12) := box12906_7_gram4_leftRows.map Grid.ofRows
private theorem box12906_7_gram4_left_eq : splitChild? row12906Orientation.signs box12906_7_gram4_run0 0 0 0 4 (98029018911451) false = box12906_7_gram4_left := by decide +kernel

private def box12906_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_7_gram4_run0 0 0 0 4 (98029018911451) true).map Grid.toRows)
private def box12906_7_gram4_right : Option (Grid 12) := box12906_7_gram4_rightRows.map Grid.ofRows
private theorem box12906_7_gram4_right_eq : splitChild? row12906Orientation.signs box12906_7_gram4_run0 0 0 0 4 (98029018911451) true = box12906_7_gram4_right := by decide +kernel

private theorem box12906_7_gram5_run : box12906_7_gram4_left.bind (run row12906Orientation.signs 0 0x0) = box12906_7_gram4_left :=
  run_from_zero row12906Orientation.signs 0 box12906_7_gram4_left

private def box12906_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_7_gram4_left 0 0 0 6 (160344178163677) false).map Grid.toRows)
private def box12906_7_gram5_left : Option (Grid 12) := box12906_7_gram5_leftRows.map Grid.ofRows
private theorem box12906_7_gram5_left_eq : splitChild? row12906Orientation.signs box12906_7_gram4_left 0 0 0 6 (160344178163677) false = box12906_7_gram5_left := by decide +kernel

private def box12906_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_7_gram4_left 0 0 0 6 (160344178163677) true).map Grid.toRows)
private def box12906_7_gram5_right : Option (Grid 12) := box12906_7_gram5_rightRows.map Grid.ofRows
private theorem box12906_7_gram5_right_eq : splitChild? row12906Orientation.signs box12906_7_gram4_left 0 0 0 6 (160344178163677) true = box12906_7_gram5_right := by decide +kernel

private def box12906_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_7_gram5_left.bind (run row12906Orientation.signs 2 0x63808640))).map Grid.toRows)
private def box12906_7_gram6_run0 : Option (Grid 12) := box12906_7_gram6_run0Rows.map Grid.ofRows
private theorem box12906_7_gram6_run0_eq : (box12906_7_gram5_left.bind (run row12906Orientation.signs 2 0x63808640)) = box12906_7_gram6_run0 := by decide +kernel

private theorem box12906_7_gram6_run : box12906_7_gram5_left.bind (run row12906Orientation.signs 2 0x63808640) = box12906_7_gram6_run0 :=
  box12906_7_gram6_run0_eq

private def box12906_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_7_gram6_run0 0 0 0 4 (59587810192115) false).map Grid.toRows)
private def box12906_7_gram6_left : Option (Grid 12) := box12906_7_gram6_leftRows.map Grid.ofRows
private theorem box12906_7_gram6_left_eq : splitChild? row12906Orientation.signs box12906_7_gram6_run0 0 0 0 4 (59587810192115) false = box12906_7_gram6_left := by decide +kernel

private def box12906_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_7_gram6_run0 0 0 0 4 (59587810192115) true).map Grid.toRows)
private def box12906_7_gram6_right : Option (Grid 12) := box12906_7_gram6_rightRows.map Grid.ofRows
private theorem box12906_7_gram6_right_eq : splitChild? row12906Orientation.signs box12906_7_gram6_run0 0 0 0 4 (59587810192115) true = box12906_7_gram6_right := by decide +kernel

private def box12906_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_7_gram6_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210))).map Grid.toRows)
private def box12906_7_gram7_run0 : Option (Grid 12) := box12906_7_gram7_run0Rows.map Grid.ofRows
private theorem box12906_7_gram7_run0_eq : (box12906_7_gram6_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210)) = box12906_7_gram7_run0 := by decide +kernel

private theorem box12906_7_gram7_run : box12906_7_gram6_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210) = box12906_7_gram7_run0 :=
  box12906_7_gram7_run0_eq

def box12906_7_gram7 : Tree 12 := .close 8 0x43203210426363403240214043204210
private theorem box12906_7_gram7_checked : box12906_7_gram7.checkToFrom row12906Orientation.signs (fun _ => false) box12906_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box12906_7_gram7_run (by decide +kernel)

private def box12906_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_7_gram6_right.bind (run row12906Orientation.signs 17 0x31202163326163212140213061203210426332402140213042636340324043104210))).map Grid.toRows)
private def box12906_7_gram8_run0 : Option (Grid 12) := box12906_7_gram8_run0Rows.map Grid.ofRows
private theorem box12906_7_gram8_run0_eq : (box12906_7_gram6_right.bind (run row12906Orientation.signs 17 0x31202163326163212140213061203210426332402140213042636340324043104210)) = box12906_7_gram8_run0 := by decide +kernel

private theorem box12906_7_gram8_run : box12906_7_gram6_right.bind (run row12906Orientation.signs 17 0x31202163326163212140213061203210426332402140213042636340324043104210) = box12906_7_gram8_run0 :=
  box12906_7_gram8_run0_eq

def box12906_7_gram8 : Tree 12 := .close 17 0x31202163326163212140213061203210426332402140213042636340324043104210
private theorem box12906_7_gram8_checked : box12906_7_gram8.checkToFrom row12906Orientation.signs (fun _ => false) box12906_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box12906_7_gram8_run (by decide +kernel)

def box12906_7_gram6 : Tree 12 := .split 2 0x63808640 0 4 (59587810192115) box12906_7_gram7 box12906_7_gram8
private theorem box12906_7_gram6_checked : box12906_7_gram6.checkToFrom row12906Orientation.signs (fun _ => false) box12906_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box12906_7_gram6_run box12906_7_gram6_left_eq box12906_7_gram6_right_eq box12906_7_gram7_checked box12906_7_gram8_checked

private def box12906_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_7_gram5_right.bind (run row12906Orientation.signs 2 0x50626320))).map Grid.toRows)
private def box12906_7_gram9_run0 : Option (Grid 12) := box12906_7_gram9_run0Rows.map Grid.ofRows
private theorem box12906_7_gram9_run0_eq : (box12906_7_gram5_right.bind (run row12906Orientation.signs 2 0x50626320)) = box12906_7_gram9_run0 := by decide +kernel

private theorem box12906_7_gram9_run : box12906_7_gram5_right.bind (run row12906Orientation.signs 2 0x50626320) = box12906_7_gram9_run0 :=
  box12906_7_gram9_run0_eq

private def box12906_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_7_gram9_run0 0 0 0 4 (59587810192115) false).map Grid.toRows)
private def box12906_7_gram9_left : Option (Grid 12) := box12906_7_gram9_leftRows.map Grid.ofRows
private theorem box12906_7_gram9_left_eq : splitChild? row12906Orientation.signs box12906_7_gram9_run0 0 0 0 4 (59587810192115) false = box12906_7_gram9_left := by decide +kernel

private def box12906_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_7_gram9_run0 0 0 0 4 (59587810192115) true).map Grid.toRows)
private def box12906_7_gram9_right : Option (Grid 12) := box12906_7_gram9_rightRows.map Grid.ofRows
private theorem box12906_7_gram9_right_eq : splitChild? row12906Orientation.signs box12906_7_gram9_run0 0 0 0 4 (59587810192115) true = box12906_7_gram9_right := by decide +kernel

private def box12906_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_7_gram9_left.bind (run row12906Orientation.signs 8 0x42104263634021303210639421404320))).map Grid.toRows)
private def box12906_7_gram10_run0 : Option (Grid 12) := box12906_7_gram10_run0Rows.map Grid.ofRows
private theorem box12906_7_gram10_run0_eq : (box12906_7_gram9_left.bind (run row12906Orientation.signs 8 0x42104263634021303210639421404320)) = box12906_7_gram10_run0 := by decide +kernel

private theorem box12906_7_gram10_run : box12906_7_gram9_left.bind (run row12906Orientation.signs 8 0x42104263634021303210639421404320) = box12906_7_gram10_run0 :=
  box12906_7_gram10_run0_eq

def box12906_7_gram10 : Tree 12 := .close 8 0x42104263634021303210639421404320
private theorem box12906_7_gram10_checked : box12906_7_gram10.checkToFrom row12906Orientation.signs (fun _ => false) box12906_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box12906_7_gram10_run (by decide +kernel)

private def box12906_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_7_gram9_right.bind (run row12906Orientation.signs 21 0x213061949164321091a66120214021305320321042633240214042104263634021306394324043104210))).map Grid.toRows)
private def box12906_7_gram11_run0 : Option (Grid 12) := box12906_7_gram11_run0Rows.map Grid.ofRows
private theorem box12906_7_gram11_run0_eq : (box12906_7_gram9_right.bind (run row12906Orientation.signs 21 0x213061949164321091a66120214021305320321042633240214042104263634021306394324043104210)) = box12906_7_gram11_run0 := by decide +kernel

private theorem box12906_7_gram11_run : box12906_7_gram9_right.bind (run row12906Orientation.signs 21 0x213061949164321091a66120214021305320321042633240214042104263634021306394324043104210) = box12906_7_gram11_run0 :=
  box12906_7_gram11_run0_eq

private def box12906_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_7_gram11_run0 0 0 0 6 (183543774278826) false).map Grid.toRows)
private def box12906_7_gram11_left : Option (Grid 12) := box12906_7_gram11_leftRows.map Grid.ofRows
private theorem box12906_7_gram11_left_eq : splitChild? row12906Orientation.signs box12906_7_gram11_run0 0 0 0 6 (183543774278826) false = box12906_7_gram11_left := by decide +kernel

private def box12906_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_7_gram11_run0 0 0 0 6 (183543774278826) true).map Grid.toRows)
private def box12906_7_gram11_right : Option (Grid 12) := box12906_7_gram11_rightRows.map Grid.ofRows
private theorem box12906_7_gram11_right_eq : splitChild? row12906Orientation.signs box12906_7_gram11_run0 0 0 0 6 (183543774278826) true = box12906_7_gram11_right := by decide +kernel

private def box12906_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_7_gram11_left.bind (run row12906Orientation.signs 32 0x7452756174617261762165217230213042103210519770959064756342637163534251425042613276a1904165214021759053402140213043204210321090a642637163216370636592a06251425042613276a1436163402130612042103210))).map Grid.toRows)
private def box12906_7_gram12_run0 : Option (Grid 12) := box12906_7_gram12_run0Rows.map Grid.ofRows
private theorem box12906_7_gram12_run0_eq : (box12906_7_gram11_left.bind (run row12906Orientation.signs 32 0x7452756174617261762165217230213042103210519770959064756342637163534251425042613276a1904165214021759053402140213043204210321090a642637163216370636592a06251425042613276a1436163402130612042103210)) = box12906_7_gram12_run0 := by decide +kernel

private def box12906_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_7_gram12_run0.bind (run row12906Orientation.signs 16 0x7452756174617261762165217230213042103210519770959064756342637163))).map Grid.toRows)
private def box12906_7_gram12_run32 : Option (Grid 12) := box12906_7_gram12_run32Rows.map Grid.ofRows
private theorem box12906_7_gram12_run32_eq : (box12906_7_gram12_run0.bind (run row12906Orientation.signs 16 0x7452756174617261762165217230213042103210519770959064756342637163)) = box12906_7_gram12_run32 := by decide +kernel

private theorem box12906_7_gram12_run : box12906_7_gram11_left.bind (run row12906Orientation.signs 48 0x7452756174617261762165217230213042103210519770959064756342637163534251425042613276a1904165214021759053402140213043204210321090a642637163216370636592a06251425042613276a1436163402130612042103210) = box12906_7_gram12_run32 :=
  run_from_eq row12906Orientation.signs 32 16 0x7452756174617261762165217230213042103210519770959064756342637163534251425042613276a1904165214021759053402140213043204210321090a642637163216370636592a06251425042613276a1436163402130612042103210 box12906_7_gram12_run0_eq (box12906_7_gram12_run32_eq)

def box12906_7_gram12 : Tree 12 := .close 48 0x7452756174617261762165217230213042103210519770959064756342637163534251425042613276a1904165214021759053402140213043204210321090a642637163216370636592a06251425042613276a1436163402130612042103210
private theorem box12906_7_gram12_checked : box12906_7_gram12.checkToFrom row12906Orientation.signs (fun _ => false) box12906_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box12906_7_gram12_run (by decide +kernel)

private def box12906_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_7_gram11_right.bind (run row12906Orientation.signs 18 0x7590906470636543504276a19041421091642130612032102140a3644263213063203210))).map Grid.toRows)
private def box12906_7_gram13_run0 : Option (Grid 12) := box12906_7_gram13_run0Rows.map Grid.ofRows
private theorem box12906_7_gram13_run0_eq : (box12906_7_gram11_right.bind (run row12906Orientation.signs 18 0x7590906470636543504276a19041421091642130612032102140a3644263213063203210)) = box12906_7_gram13_run0 := by decide +kernel

private theorem box12906_7_gram13_run : box12906_7_gram11_right.bind (run row12906Orientation.signs 18 0x7590906470636543504276a19041421091642130612032102140a3644263213063203210) = box12906_7_gram13_run0 :=
  box12906_7_gram13_run0_eq

private def box12906_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_7_gram13_run0 0 0 0 4 (78808414551783) false).map Grid.toRows)
private def box12906_7_gram13_left : Option (Grid 12) := box12906_7_gram13_leftRows.map Grid.ofRows
private theorem box12906_7_gram13_left_eq : splitChild? row12906Orientation.signs box12906_7_gram13_run0 0 0 0 4 (78808414551783) false = box12906_7_gram13_left := by decide +kernel

private def box12906_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_7_gram13_run0 0 0 0 4 (78808414551783) true).map Grid.toRows)
private def box12906_7_gram13_right : Option (Grid 12) := box12906_7_gram13_rightRows.map Grid.ofRows
private theorem box12906_7_gram13_right_eq : splitChild? row12906Orientation.signs box12906_7_gram13_run0 0 0 0 4 (78808414551783) true = box12906_7_gram13_right := by decide +kernel

private def box12906_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_7_gram13_left.bind (run row12906Orientation.signs 5 0x40626032634032404210))).map Grid.toRows)
private def box12906_7_gram14_run0 : Option (Grid 12) := box12906_7_gram14_run0Rows.map Grid.ofRows
private theorem box12906_7_gram14_run0_eq : (box12906_7_gram13_left.bind (run row12906Orientation.signs 5 0x40626032634032404210)) = box12906_7_gram14_run0 := by decide +kernel

private theorem box12906_7_gram14_run : box12906_7_gram13_left.bind (run row12906Orientation.signs 5 0x40626032634032404210) = box12906_7_gram14_run0 :=
  box12906_7_gram14_run0_eq

def box12906_7_gram14 : Tree 12 := .close 5 0x40626032634032404210
private theorem box12906_7_gram14_checked : box12906_7_gram14.checkToFrom row12906Orientation.signs (fun _ => false) box12906_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box12906_7_gram14_run (by decide +kernel)

private def box12906_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_7_gram13_right.bind (run row12906Orientation.signs 20 0x4352321053a775a4a564a543653232402140213053a7a3644263a543746163405340324061404310))).map Grid.toRows)
private def box12906_7_gram15_run0 : Option (Grid 12) := box12906_7_gram15_run0Rows.map Grid.ofRows
private theorem box12906_7_gram15_run0_eq : (box12906_7_gram13_right.bind (run row12906Orientation.signs 20 0x4352321053a775a4a564a543653232402140213053a7a3644263a543746163405340324061404310)) = box12906_7_gram15_run0 := by decide +kernel

private theorem box12906_7_gram15_run : box12906_7_gram13_right.bind (run row12906Orientation.signs 20 0x4352321053a775a4a564a543653232402140213053a7a3644263a543746163405340324061404310) = box12906_7_gram15_run0 :=
  box12906_7_gram15_run0_eq

def box12906_7_gram15 : Tree 12 := .close 20 0x4352321053a775a4a564a543653232402140213053a7a3644263a543746163405340324061404310
private theorem box12906_7_gram15_checked : box12906_7_gram15.checkToFrom row12906Orientation.signs (fun _ => false) box12906_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box12906_7_gram15_run (by decide +kernel)

def box12906_7_gram13 : Tree 12 := .split 18 0x7590906470636543504276a19041421091642130612032102140a3644263213063203210 0 4 (78808414551783) box12906_7_gram14 box12906_7_gram15
private theorem box12906_7_gram13_checked : box12906_7_gram13.checkToFrom row12906Orientation.signs (fun _ => false) box12906_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box12906_7_gram13_run box12906_7_gram13_left_eq box12906_7_gram13_right_eq box12906_7_gram14_checked box12906_7_gram15_checked

def box12906_7_gram11 : Tree 12 := .split 21 0x213061949164321091a66120214021305320321042633240214042104263634021306394324043104210 0 6 (183543774278826) box12906_7_gram12 box12906_7_gram13
private theorem box12906_7_gram11_checked : box12906_7_gram11.checkToFrom row12906Orientation.signs (fun _ => false) box12906_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box12906_7_gram11_run box12906_7_gram11_left_eq box12906_7_gram11_right_eq box12906_7_gram12_checked box12906_7_gram13_checked

def box12906_7_gram9 : Tree 12 := .split 2 0x50626320 0 4 (59587810192115) box12906_7_gram10 box12906_7_gram11
private theorem box12906_7_gram9_checked : box12906_7_gram9.checkToFrom row12906Orientation.signs (fun _ => false) box12906_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box12906_7_gram9_run box12906_7_gram9_left_eq box12906_7_gram9_right_eq box12906_7_gram10_checked box12906_7_gram11_checked

def box12906_7_gram5 : Tree 12 := .split 0 0x0 0 6 (160344178163677) box12906_7_gram6 box12906_7_gram9
private theorem box12906_7_gram5_checked : box12906_7_gram5.checkToFrom row12906Orientation.signs (fun _ => false) box12906_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box12906_7_gram5_run box12906_7_gram5_left_eq box12906_7_gram5_right_eq box12906_7_gram6_checked box12906_7_gram9_checked

private def box12906_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_7_gram4_right.bind (run row12906Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12906_7_gram16_run0 : Option (Grid 12) := box12906_7_gram16_run0Rows.map Grid.ofRows
private theorem box12906_7_gram16_run0_eq : (box12906_7_gram4_right.bind (run row12906Orientation.signs 1 0x3041)) = box12906_7_gram16_run0 := by decide +kernel

private theorem box12906_7_gram16_run : box12906_7_gram4_right.bind (run row12906Orientation.signs 1 0x3041) = box12906_7_gram16_run0 :=
  box12906_7_gram16_run0_eq

def box12906_7_gram16 : Tree 12 := .close 1 0x3041
private theorem box12906_7_gram16_checked : box12906_7_gram16.checkToFrom row12906Orientation.signs (fun _ => false) box12906_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box12906_7_gram16_run (by decide +kernel)

def box12906_7_gram4 : Tree 12 := .split 1 0x6320 0 4 (98029018911451) box12906_7_gram5 box12906_7_gram16
private theorem box12906_7_gram4_checked : box12906_7_gram4.checkToFrom row12906Orientation.signs (fun _ => false) box12906_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12906_7_gram4_run box12906_7_gram4_left_eq box12906_7_gram4_right_eq box12906_7_gram5_checked box12906_7_gram16_checked

def box12906_7_gram0 : Tree 12 := .split 6 0x213032102130321061a4a564 0 6 (113944985933378) box12906_7_gram1 box12906_7_gram4
private theorem box12906_7_gram0_checked : box12906_7_gram0.checkToFrom row12906Orientation.signs (fun _ => false) box12906_7_start = true :=
  Tree.checkToFrom_split_eq box12906_7_gram0_run box12906_7_gram0_left_eq box12906_7_gram0_right_eq box12906_7_gram1_checked box12906_7_gram4_checked

def box12906_7 : CoherenceTree 12 := .box box12906_7_gram0

theorem box12906_7_checked : box12906_7.withAngles row12906Pattern row12906Orientation.signs row12906Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12906Pattern) (s := row12906Orientation.signs) (cuts := row12906Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12906_7_gram0)
    box12906_7_start_eq box12906_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
