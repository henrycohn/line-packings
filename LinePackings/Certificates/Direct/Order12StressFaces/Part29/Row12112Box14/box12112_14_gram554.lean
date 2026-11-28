module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

/-! # Gram checks for row 12112 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_14_gram554_run : box12112_14_gram553_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram553_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram553_left

private def box12112_14_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram553_left 0 0 3 6 (62969043803326) false).map Grid.toRows)
private def box12112_14_gram554_left : Option (Grid 12) := box12112_14_gram554_leftRows.map Grid.ofRows
private theorem box12112_14_gram554_left_eq : splitChild? row12112Orientation.signs box12112_14_gram553_left 0 0 3 6 (62969043803326) false = box12112_14_gram554_left := by decide +kernel

private def box12112_14_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram553_left 0 0 3 6 (62969043803326) true).map Grid.toRows)
private def box12112_14_gram554_right : Option (Grid 12) := box12112_14_gram554_rightRows.map Grid.ofRows
private theorem box12112_14_gram554_right_eq : splitChild? row12112Orientation.signs box12112_14_gram553_left 0 0 3 6 (62969043803326) true = box12112_14_gram554_right := by decide +kernel

private def box12112_14_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram554_left.bind (run row12112Orientation.signs 3 0x613065326032))).map Grid.toRows)
private def box12112_14_gram555_run0 : Option (Grid 12) := box12112_14_gram555_run0Rows.map Grid.ofRows
private theorem box12112_14_gram555_run0_eq : (box12112_14_gram554_left.bind (run row12112Orientation.signs 3 0x613065326032)) = box12112_14_gram555_run0 := by decide +kernel

private theorem box12112_14_gram555_run : box12112_14_gram554_left.bind (run row12112Orientation.signs 3 0x613065326032) = box12112_14_gram555_run0 :=
  box12112_14_gram555_run0_eq

private def box12112_14_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram555_run0 0 0 2 8 (-67499614214713) false).map Grid.toRows)
private def box12112_14_gram555_left : Option (Grid 12) := box12112_14_gram555_leftRows.map Grid.ofRows
private theorem box12112_14_gram555_left_eq : splitChild? row12112Orientation.signs box12112_14_gram555_run0 0 0 2 8 (-67499614214713) false = box12112_14_gram555_left := by decide +kernel

private def box12112_14_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram555_run0 0 0 2 8 (-67499614214713) true).map Grid.toRows)
private def box12112_14_gram555_right : Option (Grid 12) := box12112_14_gram555_rightRows.map Grid.ofRows
private theorem box12112_14_gram555_right_eq : splitChild? row12112Orientation.signs box12112_14_gram555_run0 0 0 2 8 (-67499614214713) true = box12112_14_gram555_right := by decide +kernel

private theorem box12112_14_gram556_run : box12112_14_gram555_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram555_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram555_left

private def box12112_14_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram555_left 0 0 2 3 (53805537306233) false).map Grid.toRows)
private def box12112_14_gram556_left : Option (Grid 12) := box12112_14_gram556_leftRows.map Grid.ofRows
private theorem box12112_14_gram556_left_eq : splitChild? row12112Orientation.signs box12112_14_gram555_left 0 0 2 3 (53805537306233) false = box12112_14_gram556_left := by decide +kernel

private def box12112_14_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram555_left 0 0 2 3 (53805537306233) true).map Grid.toRows)
private def box12112_14_gram556_right : Option (Grid 12) := box12112_14_gram556_rightRows.map Grid.ofRows
private theorem box12112_14_gram556_right_eq : splitChild? row12112Orientation.signs box12112_14_gram555_left 0 0 2 3 (53805537306233) true = box12112_14_gram556_right := by decide +kernel

private def box12112_14_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram556_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_14_gram557_run0 : Option (Grid 12) := box12112_14_gram557_run0Rows.map Grid.ofRows
private theorem box12112_14_gram557_run0_eq : (box12112_14_gram556_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_14_gram557_run0 := by decide +kernel

private theorem box12112_14_gram557_run : box12112_14_gram556_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_14_gram557_run0 :=
  box12112_14_gram557_run0_eq

private def box12112_14_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram557_run0 0 0 3 6 (39037442363796) false).map Grid.toRows)
private def box12112_14_gram557_left : Option (Grid 12) := box12112_14_gram557_leftRows.map Grid.ofRows
private theorem box12112_14_gram557_left_eq : splitChild? row12112Orientation.signs box12112_14_gram557_run0 0 0 3 6 (39037442363796) false = box12112_14_gram557_left := by decide +kernel

private def box12112_14_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram557_run0 0 0 3 6 (39037442363796) true).map Grid.toRows)
private def box12112_14_gram557_right : Option (Grid 12) := box12112_14_gram557_rightRows.map Grid.ofRows
private theorem box12112_14_gram557_right_eq : splitChild? row12112Orientation.signs box12112_14_gram557_run0 0 0 3 6 (39037442363796) true = box12112_14_gram557_right := by decide +kernel

private def box12112_14_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram557_left.bind (run row12112Orientation.signs 24 0xb1a5a194b563916393626532b13261325132b130213063b7538692863286b376b2767683b06363826082516286326132))).map Grid.toRows)
private def box12112_14_gram558_run0 : Option (Grid 12) := box12112_14_gram558_run0Rows.map Grid.ofRows
private theorem box12112_14_gram558_run0_eq : (box12112_14_gram557_left.bind (run row12112Orientation.signs 24 0xb1a5a194b563916393626532b13261325132b130213063b7538692863286b376b2767683b06363826082516286326132)) = box12112_14_gram558_run0 := by decide +kernel

private theorem box12112_14_gram558_run : box12112_14_gram557_left.bind (run row12112Orientation.signs 24 0xb1a5a194b563916393626532b13261325132b130213063b7538692863286b376b2767683b06363826082516286326132) = box12112_14_gram558_run0 :=
  box12112_14_gram558_run0_eq

def box12112_14_gram558 : Tree 12 := .close 24 0xb1a5a194b563916393626532b13261325132b130213063b7538692863286b376b2767683b06363826082516286326132
private theorem box12112_14_gram558_checked : box12112_14_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram557_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram558_run (by decide +kernel)

private def box12112_14_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram557_right.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_14_gram559_run0 : Option (Grid 12) := box12112_14_gram559_run0Rows.map Grid.ofRows
private theorem box12112_14_gram559_run0_eq : (box12112_14_gram557_right.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_14_gram559_run0 := by decide +kernel

private theorem box12112_14_gram559_run : box12112_14_gram557_right.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_14_gram559_run0 :=
  box12112_14_gram559_run0_eq

def box12112_14_gram559 : Tree 12 := .close 3 0x865286326532
private theorem box12112_14_gram559_checked : box12112_14_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram557_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram559_run (by decide +kernel)

def box12112_14_gram557 : Tree 12 := .split 3 0x865265322130 3 6 (39037442363796) box12112_14_gram558 box12112_14_gram559
private theorem box12112_14_gram557_checked : box12112_14_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram556_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram557_run box12112_14_gram557_left_eq box12112_14_gram557_right_eq box12112_14_gram558_checked box12112_14_gram559_checked

private theorem box12112_14_gram560_run : box12112_14_gram556_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram556_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram556_right

private def box12112_14_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram556_right 0 0 3 6 (39037442363796) false).map Grid.toRows)
private def box12112_14_gram560_left : Option (Grid 12) := box12112_14_gram560_leftRows.map Grid.ofRows
private theorem box12112_14_gram560_left_eq : splitChild? row12112Orientation.signs box12112_14_gram556_right 0 0 3 6 (39037442363796) false = box12112_14_gram560_left := by decide +kernel

private def box12112_14_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram556_right 0 0 3 6 (39037442363796) true).map Grid.toRows)
private def box12112_14_gram560_right : Option (Grid 12) := box12112_14_gram560_rightRows.map Grid.ofRows
private theorem box12112_14_gram560_right_eq : splitChild? row12112Orientation.signs box12112_14_gram556_right 0 0 3 6 (39037442363796) true = box12112_14_gram560_right := by decide +kernel

private def box12112_14_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram560_left.bind (run row12112Orientation.signs 3 0x512050636032))).map Grid.toRows)
private def box12112_14_gram561_run0 : Option (Grid 12) := box12112_14_gram561_run0Rows.map Grid.ofRows
private theorem box12112_14_gram561_run0_eq : (box12112_14_gram560_left.bind (run row12112Orientation.signs 3 0x512050636032)) = box12112_14_gram561_run0 := by decide +kernel

private theorem box12112_14_gram561_run : box12112_14_gram560_left.bind (run row12112Orientation.signs 3 0x512050636032) = box12112_14_gram561_run0 :=
  box12112_14_gram561_run0_eq

private def box12112_14_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram561_run0 0 0 2 8 (-90676120585679) false).map Grid.toRows)
private def box12112_14_gram561_left : Option (Grid 12) := box12112_14_gram561_leftRows.map Grid.ofRows
private theorem box12112_14_gram561_left_eq : splitChild? row12112Orientation.signs box12112_14_gram561_run0 0 0 2 8 (-90676120585679) false = box12112_14_gram561_left := by decide +kernel

private def box12112_14_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram561_run0 0 0 2 8 (-90676120585679) true).map Grid.toRows)
private def box12112_14_gram561_right : Option (Grid 12) := box12112_14_gram561_rightRows.map Grid.ofRows
private theorem box12112_14_gram561_right_eq : splitChild? row12112Orientation.signs box12112_14_gram561_run0 0 0 2 8 (-90676120585679) true = box12112_14_gram561_right := by decide +kernel

private theorem box12112_14_gram562_run : box12112_14_gram561_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram561_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram561_left

private def box12112_14_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram561_left 0 0 2 3 (70135005222959) false).map Grid.toRows)
private def box12112_14_gram562_left : Option (Grid 12) := box12112_14_gram562_leftRows.map Grid.ofRows
private theorem box12112_14_gram562_left_eq : splitChild? row12112Orientation.signs box12112_14_gram561_left 0 0 2 3 (70135005222959) false = box12112_14_gram562_left := by decide +kernel

private def box12112_14_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram561_left 0 0 2 3 (70135005222959) true).map Grid.toRows)
private def box12112_14_gram562_right : Option (Grid 12) := box12112_14_gram562_rightRows.map Grid.ofRows
private theorem box12112_14_gram562_right_eq : splitChild? row12112Orientation.signs box12112_14_gram561_left 0 0 2 3 (70135005222959) true = box12112_14_gram562_right := by decide +kernel

private def box12112_14_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram562_left.bind (run row12112Orientation.signs 32 0xb231b387b1a5b873b563b263b832b321b387b1a5b873b863b563b263b3726532b13251325386b263b37265325386b27676837283726386327683b1628652653261322130))).map Grid.toRows)
private def box12112_14_gram563_run0 : Option (Grid 12) := box12112_14_gram563_run0Rows.map Grid.ofRows
private theorem box12112_14_gram563_run0_eq : (box12112_14_gram562_left.bind (run row12112Orientation.signs 32 0xb231b387b1a5b873b563b263b832b321b387b1a5b873b863b563b263b3726532b13251325386b263b37265325386b27676837283726386327683b1628652653261322130)) = box12112_14_gram563_run0 := by decide +kernel

private def box12112_14_gram563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram563_run0.bind (run row12112Orientation.signs 2 0xb231b387))).map Grid.toRows)
private def box12112_14_gram563_run32 : Option (Grid 12) := box12112_14_gram563_run32Rows.map Grid.ofRows
private theorem box12112_14_gram563_run32_eq : (box12112_14_gram563_run0.bind (run row12112Orientation.signs 2 0xb231b387)) = box12112_14_gram563_run32 := by decide +kernel

private theorem box12112_14_gram563_run : box12112_14_gram562_left.bind (run row12112Orientation.signs 34 0xb231b387b1a5b873b563b263b832b321b387b1a5b873b863b563b263b3726532b13251325386b263b37265325386b27676837283726386327683b1628652653261322130) = box12112_14_gram563_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb231b387b1a5b873b563b263b832b321b387b1a5b873b863b563b263b3726532b13251325386b263b37265325386b27676837283726386327683b1628652653261322130 box12112_14_gram563_run0_eq (box12112_14_gram563_run32_eq)

def box12112_14_gram563 : Tree 12 := .close 34 0xb231b387b1a5b873b563b263b832b321b387b1a5b873b863b563b263b3726532b13251325386b263b37265325386b27676837283726386327683b1628652653261322130
private theorem box12112_14_gram563_checked : box12112_14_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram562_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram563_run (by decide +kernel)

private def box12112_14_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram562_right.bind (run row12112Orientation.signs 9 0x92717283b162865281326132513272302130))).map Grid.toRows)
private def box12112_14_gram564_run0 : Option (Grid 12) := box12112_14_gram564_run0Rows.map Grid.ofRows
private theorem box12112_14_gram564_run0_eq : (box12112_14_gram562_right.bind (run row12112Orientation.signs 9 0x92717283b162865281326132513272302130)) = box12112_14_gram564_run0 := by decide +kernel

private theorem box12112_14_gram564_run : box12112_14_gram562_right.bind (run row12112Orientation.signs 9 0x92717283b162865281326132513272302130) = box12112_14_gram564_run0 :=
  box12112_14_gram564_run0_eq

private def box12112_14_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram564_run0 0 0 3 6 (27071641644031) false).map Grid.toRows)
private def box12112_14_gram564_left : Option (Grid 12) := box12112_14_gram564_leftRows.map Grid.ofRows
private theorem box12112_14_gram564_left_eq : splitChild? row12112Orientation.signs box12112_14_gram564_run0 0 0 3 6 (27071641644031) false = box12112_14_gram564_left := by decide +kernel

private def box12112_14_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram564_run0 0 0 3 6 (27071641644031) true).map Grid.toRows)
private def box12112_14_gram564_right : Option (Grid 12) := box12112_14_gram564_rightRows.map Grid.ofRows
private theorem box12112_14_gram564_right_eq : splitChild? row12112Orientation.signs box12112_14_gram564_run0 0 0 3 6 (27071641644031) true = box12112_14_gram564_right := by decide +kernel

private def box12112_14_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram564_left.bind (run row12112Orientation.signs 10 0x7263768386909071706376839183936290626032))).map Grid.toRows)
private def box12112_14_gram565_run0 : Option (Grid 12) := box12112_14_gram565_run0Rows.map Grid.ofRows
private theorem box12112_14_gram565_run0_eq : (box12112_14_gram564_left.bind (run row12112Orientation.signs 10 0x7263768386909071706376839183936290626032)) = box12112_14_gram565_run0 := by decide +kernel

private theorem box12112_14_gram565_run : box12112_14_gram564_left.bind (run row12112Orientation.signs 10 0x7263768386909071706376839183936290626032) = box12112_14_gram565_run0 :=
  box12112_14_gram565_run0_eq

private def box12112_14_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram565_run0 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram565_left : Option (Grid 12) := box12112_14_gram565_leftRows.map Grid.ofRows
private theorem box12112_14_gram565_left_eq : splitChild? row12112Orientation.signs box12112_14_gram565_run0 0 0 2 8 (-102264373771162) false = box12112_14_gram565_left := by decide +kernel

private def box12112_14_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram565_run0 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram565_right : Option (Grid 12) := box12112_14_gram565_rightRows.map Grid.ofRows
private theorem box12112_14_gram565_right_eq : splitChild? row12112Orientation.signs box12112_14_gram565_run0 0 0 2 8 (-102264373771162) true = box12112_14_gram565_right := by decide +kernel

private def box12112_14_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram565_left.bind (run row12112Orientation.signs 14 0x76838690907191837063936281525132927176837283538286328132))).map Grid.toRows)
private def box12112_14_gram566_run0 : Option (Grid 12) := box12112_14_gram566_run0Rows.map Grid.ofRows
private theorem box12112_14_gram566_run0_eq : (box12112_14_gram565_left.bind (run row12112Orientation.signs 14 0x76838690907191837063936281525132927176837283538286328132)) = box12112_14_gram566_run0 := by decide +kernel

private theorem box12112_14_gram566_run : box12112_14_gram565_left.bind (run row12112Orientation.signs 14 0x76838690907191837063936281525132927176837283538286328132) = box12112_14_gram566_run0 :=
  box12112_14_gram566_run0_eq

private def box12112_14_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram566_run0 0 0 2 3 (78299739181322) false).map Grid.toRows)
private def box12112_14_gram566_left : Option (Grid 12) := box12112_14_gram566_leftRows.map Grid.ofRows
private theorem box12112_14_gram566_left_eq : splitChild? row12112Orientation.signs box12112_14_gram566_run0 0 0 2 3 (78299739181322) false = box12112_14_gram566_left := by decide +kernel

private def box12112_14_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram566_run0 0 0 2 3 (78299739181322) true).map Grid.toRows)
private def box12112_14_gram566_right : Option (Grid 12) := box12112_14_gram566_rightRows.map Grid.ofRows
private theorem box12112_14_gram566_right_eq : splitChild? row12112Orientation.signs box12112_14_gram566_run0 0 0 2 3 (78299739181322) true = box12112_14_gram566_right := by decide +kernel

private def box12112_14_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram566_left.bind (run row12112Orientation.signs 18 0x615464835483653284914391438184615461918365825382936286328132613251322130))).map Grid.toRows)
private def box12112_14_gram567_run0 : Option (Grid 12) := box12112_14_gram567_run0Rows.map Grid.ofRows
private theorem box12112_14_gram567_run0_eq : (box12112_14_gram566_left.bind (run row12112Orientation.signs 18 0x615464835483653284914391438184615461918365825382936286328132613251322130)) = box12112_14_gram567_run0 := by decide +kernel

private theorem box12112_14_gram567_run : box12112_14_gram566_left.bind (run row12112Orientation.signs 18 0x615464835483653284914391438184615461918365825382936286328132613251322130) = box12112_14_gram567_run0 :=
  box12112_14_gram567_run0_eq

def box12112_14_gram567 : Tree 12 := .close 18 0x615464835483653284914391438184615461918365825382936286328132613251322130
private theorem box12112_14_gram567_checked : box12112_14_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram566_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram567_run (by decide +kernel)

private def box12112_14_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram566_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a194b563b263a982b37265329271a251b276a1947683728391837183726353825182863281322130))).map Grid.toRows)
private def box12112_14_gram568_run0 : Option (Grid 12) := box12112_14_gram568_run0Rows.map Grid.ofRows
private theorem box12112_14_gram568_run0_eq : (box12112_14_gram566_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a194b563b263a982b37265329271a251b276a1947683728391837183726353825182863281322130)) = box12112_14_gram568_run0 := by decide +kernel

private theorem box12112_14_gram568_run : box12112_14_gram566_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a194b563b263a982b37265329271a251b276a1947683728391837183726353825182863281322130) = box12112_14_gram568_run0 :=
  box12112_14_gram568_run0_eq

def box12112_14_gram568 : Tree 12 := .close 22 0x21b7b1a5a194b563b263a982b37265329271a251b276a1947683728391837183726353825182863281322130
private theorem box12112_14_gram568_checked : box12112_14_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram566_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram568_run (by decide +kernel)

def box12112_14_gram566 : Tree 12 := .split 14 0x76838690907191837063936281525132927176837283538286328132 2 3 (78299739181322) box12112_14_gram567 box12112_14_gram568
private theorem box12112_14_gram566_checked : box12112_14_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram565_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram566_run box12112_14_gram566_left_eq box12112_14_gram566_right_eq box12112_14_gram567_checked box12112_14_gram568_checked

private def box12112_14_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram565_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372b276a194768372837183658253829182518286328132))).map Grid.toRows)
private def box12112_14_gram569_run0 : Option (Grid 12) := box12112_14_gram569_run0Rows.map Grid.ofRows
private theorem box12112_14_gram569_run0_eq : (box12112_14_gram565_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372b276a194768372837183658253829182518286328132)) = box12112_14_gram569_run0 := by decide +kernel

private theorem box12112_14_gram569_run : box12112_14_gram565_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372b276a194768372837183658253829182518286328132) = box12112_14_gram569_run0 :=
  box12112_14_gram569_run0_eq

def box12112_14_gram569 : Tree 12 := .close 16 0x21b7b1a5b563b263b372b276a194768372837183658253829182518286328132
private theorem box12112_14_gram569_checked : box12112_14_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram565_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram569_run (by decide +kernel)

def box12112_14_gram565 : Tree 12 := .split 10 0x7263768386909071706376839183936290626032 2 8 (-102264373771162) box12112_14_gram566 box12112_14_gram569
private theorem box12112_14_gram565_checked : box12112_14_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram564_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram565_run box12112_14_gram565_left_eq box12112_14_gram565_right_eq box12112_14_gram566_checked box12112_14_gram569_checked

private def box12112_14_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram564_right.bind (run row12112Orientation.signs 5 0x72637683b26386526532))).map Grid.toRows)
private def box12112_14_gram570_run0 : Option (Grid 12) := box12112_14_gram570_run0Rows.map Grid.ofRows
private theorem box12112_14_gram570_run0_eq : (box12112_14_gram564_right.bind (run row12112Orientation.signs 5 0x72637683b26386526532)) = box12112_14_gram570_run0 := by decide +kernel

private theorem box12112_14_gram570_run : box12112_14_gram564_right.bind (run row12112Orientation.signs 5 0x72637683b26386526532) = box12112_14_gram570_run0 :=
  box12112_14_gram570_run0_eq

private def box12112_14_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram570_run0 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram570_left : Option (Grid 12) := box12112_14_gram570_leftRows.map Grid.ofRows
private theorem box12112_14_gram570_left_eq : splitChild? row12112Orientation.signs box12112_14_gram570_run0 0 0 2 8 (-102264373771162) false = box12112_14_gram570_left := by decide +kernel

private def box12112_14_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram570_run0 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram570_right : Option (Grid 12) := box12112_14_gram570_rightRows.map Grid.ofRows
private theorem box12112_14_gram570_right_eq : splitChild? row12112Orientation.signs box12112_14_gram570_run0 0 0 2 8 (-102264373771162) true = box12112_14_gram570_right := by decide +kernel

private def box12112_14_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram570_left.bind (run row12112Orientation.signs 3 0x815251325382))).map Grid.toRows)
private def box12112_14_gram571_run0 : Option (Grid 12) := box12112_14_gram571_run0Rows.map Grid.ofRows
private theorem box12112_14_gram571_run0_eq : (box12112_14_gram570_left.bind (run row12112Orientation.signs 3 0x815251325382)) = box12112_14_gram571_run0 := by decide +kernel

private theorem box12112_14_gram571_run : box12112_14_gram570_left.bind (run row12112Orientation.signs 3 0x815251325382) = box12112_14_gram571_run0 :=
  box12112_14_gram571_run0_eq

private def box12112_14_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram571_run0 0 0 2 3 (78299739181322) false).map Grid.toRows)
private def box12112_14_gram571_left : Option (Grid 12) := box12112_14_gram571_leftRows.map Grid.ofRows
private theorem box12112_14_gram571_left_eq : splitChild? row12112Orientation.signs box12112_14_gram571_run0 0 0 2 3 (78299739181322) false = box12112_14_gram571_left := by decide +kernel

private def box12112_14_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram571_run0 0 0 2 3 (78299739181322) true).map Grid.toRows)
private def box12112_14_gram571_right : Option (Grid 12) := box12112_14_gram571_rightRows.map Grid.ofRows
private theorem box12112_14_gram571_right_eq : splitChild? row12112Orientation.signs box12112_14_gram571_run0 0 0 2 3 (78299739181322) true = box12112_14_gram571_right := by decide +kernel

private def box12112_14_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram571_left.bind (run row12112Orientation.signs 10 0x8054846154616582518286328132613251322130))).map Grid.toRows)
private def box12112_14_gram572_run0 : Option (Grid 12) := box12112_14_gram572_run0Rows.map Grid.ofRows
private theorem box12112_14_gram572_run0_eq : (box12112_14_gram571_left.bind (run row12112Orientation.signs 10 0x8054846154616582518286328132613251322130)) = box12112_14_gram572_run0 := by decide +kernel

private theorem box12112_14_gram572_run : box12112_14_gram571_left.bind (run row12112Orientation.signs 10 0x8054846154616582518286328132613251322130) = box12112_14_gram572_run0 :=
  box12112_14_gram572_run0_eq

def box12112_14_gram572 : Tree 12 := .close 10 0x8054846154616582518286328132613251322130
private theorem box12112_14_gram572_checked : box12112_14_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram571_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram572_run (by decide +kernel)

private def box12112_14_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram571_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a1947283b563b263a982b372653272819271a251a194728391837183538251829362813251322130))).map Grid.toRows)
private def box12112_14_gram573_run0 : Option (Grid 12) := box12112_14_gram573_run0Rows.map Grid.ofRows
private theorem box12112_14_gram573_run0_eq : (box12112_14_gram571_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a1947283b563b263a982b372653272819271a251a194728391837183538251829362813251322130)) = box12112_14_gram573_run0 := by decide +kernel

private theorem box12112_14_gram573_run : box12112_14_gram571_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a1947283b563b263a982b372653272819271a251a194728391837183538251829362813251322130) = box12112_14_gram573_run0 :=
  box12112_14_gram573_run0_eq

def box12112_14_gram573 : Tree 12 := .close 22 0x21b7b1a5a1947283b563b263a982b372653272819271a251a194728391837183538251829362813251322130
private theorem box12112_14_gram573_checked : box12112_14_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram571_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram573_run (by decide +kernel)

def box12112_14_gram571 : Tree 12 := .split 3 0x815251325382 2 3 (78299739181322) box12112_14_gram572 box12112_14_gram573
private theorem box12112_14_gram571_checked : box12112_14_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram570_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram571_run box12112_14_gram571_left_eq box12112_14_gram571_right_eq box12112_14_gram572_checked box12112_14_gram573_checked

private def box12112_14_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram570_right.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b3726532a194728371835382918251828132))).map Grid.toRows)
private def box12112_14_gram574_run0 : Option (Grid 12) := box12112_14_gram574_run0Rows.map Grid.ofRows
private theorem box12112_14_gram574_run0_eq : (box12112_14_gram570_right.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b3726532a194728371835382918251828132)) = box12112_14_gram574_run0 := by decide +kernel

private theorem box12112_14_gram574_run : box12112_14_gram570_right.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b3726532a194728371835382918251828132) = box12112_14_gram574_run0 :=
  box12112_14_gram574_run0_eq

def box12112_14_gram574 : Tree 12 := .close 13 0x21b7b1a5b563b263b3726532a194728371835382918251828132
private theorem box12112_14_gram574_checked : box12112_14_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram570_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram574_run (by decide +kernel)

def box12112_14_gram570 : Tree 12 := .split 5 0x72637683b26386526532 2 8 (-102264373771162) box12112_14_gram571 box12112_14_gram574
private theorem box12112_14_gram570_checked : box12112_14_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram564_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram570_run box12112_14_gram570_left_eq box12112_14_gram570_right_eq box12112_14_gram571_checked box12112_14_gram574_checked

def box12112_14_gram564 : Tree 12 := .split 9 0x92717283b162865281326132513272302130 3 6 (27071641644031) box12112_14_gram565 box12112_14_gram570
private theorem box12112_14_gram564_checked : box12112_14_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram562_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram564_run box12112_14_gram564_left_eq box12112_14_gram564_right_eq box12112_14_gram565_checked box12112_14_gram570_checked

def box12112_14_gram562 : Tree 12 := .split 0 0x0 2 3 (70135005222959) box12112_14_gram563 box12112_14_gram564
private theorem box12112_14_gram562_checked : box12112_14_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram561_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram562_run box12112_14_gram562_left_eq box12112_14_gram562_right_eq box12112_14_gram563_checked box12112_14_gram564_checked

private def box12112_14_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram561_right.bind (run row12112Orientation.signs 32 0x513050baa086a865a6b3b563b0636082a310a0b8b3875386a8b5a3b5a385b873b073b863b563b06380635063a6536082a152a2b8b387a086a8b5b873b863b563b2638063658260826532513260327081b3875386b873b8638163806361826082863265328132213053863286b3767683806365826082a05286328652))).map Grid.toRows)
private def box12112_14_gram575_run0 : Option (Grid 12) := box12112_14_gram575_run0Rows.map Grid.ofRows
private theorem box12112_14_gram575_run0_eq : (box12112_14_gram561_right.bind (run row12112Orientation.signs 32 0x513050baa086a865a6b3b563b0636082a310a0b8b3875386a8b5a3b5a385b873b073b863b563b06380635063a6536082a152a2b8b387a086a8b5b873b863b563b2638063658260826532513260327081b3875386b873b8638163806361826082863265328132213053863286b3767683806365826082a05286328652)) = box12112_14_gram575_run0 := by decide +kernel

private def box12112_14_gram575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram575_run0.bind (run row12112Orientation.signs 30 0x513050baa086a865a6b3b563b0636082a310a0b8b3875386a8b5a3b5a385b873b073b863b563b06380635063a6536082a152a2b8b387a086a8b5b873))).map Grid.toRows)
private def box12112_14_gram575_run32 : Option (Grid 12) := box12112_14_gram575_run32Rows.map Grid.ofRows
private theorem box12112_14_gram575_run32_eq : (box12112_14_gram575_run0.bind (run row12112Orientation.signs 30 0x513050baa086a865a6b3b563b0636082a310a0b8b3875386a8b5a3b5a385b873b073b863b563b06380635063a6536082a152a2b8b387a086a8b5b873)) = box12112_14_gram575_run32 := by decide +kernel

private theorem box12112_14_gram575_run : box12112_14_gram561_right.bind (run row12112Orientation.signs 62 0x513050baa086a865a6b3b563b0636082a310a0b8b3875386a8b5a3b5a385b873b073b863b563b06380635063a6536082a152a2b8b387a086a8b5b873b863b563b2638063658260826532513260327081b3875386b873b8638163806361826082863265328132213053863286b3767683806365826082a05286328652) = box12112_14_gram575_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x513050baa086a865a6b3b563b0636082a310a0b8b3875386a8b5a3b5a385b873b073b863b563b06380635063a6536082a152a2b8b387a086a8b5b873b863b563b2638063658260826532513260327081b3875386b873b8638163806361826082863265328132213053863286b3767683806365826082a05286328652 box12112_14_gram575_run0_eq (box12112_14_gram575_run32_eq)

def box12112_14_gram575 : Tree 12 := .close 62 0x513050baa086a865a6b3b563b0636082a310a0b8b3875386a8b5a3b5a385b873b073b863b563b06380635063a6536082a152a2b8b387a086a8b5b873b863b563b2638063658260826532513260327081b3875386b873b8638163806361826082863265328132213053863286b3767683806365826082a05286328652
private theorem box12112_14_gram575_checked : box12112_14_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram561_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram575_run (by decide +kernel)

def box12112_14_gram561 : Tree 12 := .split 3 0x512050636032 2 8 (-90676120585679) box12112_14_gram562 box12112_14_gram575
private theorem box12112_14_gram561_checked : box12112_14_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram560_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram561_run box12112_14_gram561_left_eq box12112_14_gram561_right_eq box12112_14_gram562_checked box12112_14_gram575_checked

private def box12112_14_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram560_right.bind (run row12112Orientation.signs 7 0x7563726351207683506365326032))).map Grid.toRows)
private def box12112_14_gram576_run0 : Option (Grid 12) := box12112_14_gram576_run0Rows.map Grid.ofRows
private theorem box12112_14_gram576_run0_eq : (box12112_14_gram560_right.bind (run row12112Orientation.signs 7 0x7563726351207683506365326032)) = box12112_14_gram576_run0 := by decide +kernel

private theorem box12112_14_gram576_run : box12112_14_gram560_right.bind (run row12112Orientation.signs 7 0x7563726351207683506365326032) = box12112_14_gram576_run0 :=
  box12112_14_gram576_run0_eq

private def box12112_14_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram576_run0 0 0 2 8 (-90676120585679) false).map Grid.toRows)
private def box12112_14_gram576_left : Option (Grid 12) := box12112_14_gram576_leftRows.map Grid.ofRows
private theorem box12112_14_gram576_left_eq : splitChild? row12112Orientation.signs box12112_14_gram576_run0 0 0 2 8 (-90676120585679) false = box12112_14_gram576_left := by decide +kernel

private def box12112_14_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram576_run0 0 0 2 8 (-90676120585679) true).map Grid.toRows)
private def box12112_14_gram576_right : Option (Grid 12) := box12112_14_gram576_rightRows.map Grid.ofRows
private theorem box12112_14_gram576_right_eq : splitChild? row12112Orientation.signs box12112_14_gram576_run0 0 0 2 8 (-90676120585679) true = box12112_14_gram576_right := by decide +kernel

private def box12112_14_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram576_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_14_gram577_run0 : Option (Grid 12) := box12112_14_gram577_run0Rows.map Grid.ofRows
private theorem box12112_14_gram577_run0_eq : (box12112_14_gram576_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_14_gram577_run0 := by decide +kernel

private theorem box12112_14_gram577_run : box12112_14_gram576_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_14_gram577_run0 :=
  box12112_14_gram577_run0_eq

private def box12112_14_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram577_run0 0 0 2 3 (70135005222959) false).map Grid.toRows)
private def box12112_14_gram577_left : Option (Grid 12) := box12112_14_gram577_leftRows.map Grid.ofRows
private theorem box12112_14_gram577_left_eq : splitChild? row12112Orientation.signs box12112_14_gram577_run0 0 0 2 3 (70135005222959) false = box12112_14_gram577_left := by decide +kernel

private def box12112_14_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram577_run0 0 0 2 3 (70135005222959) true).map Grid.toRows)
private def box12112_14_gram577_right : Option (Grid 12) := box12112_14_gram577_rightRows.map Grid.ofRows
private theorem box12112_14_gram577_right_eq : splitChild? row12112Orientation.signs box12112_14_gram577_run0 0 0 2 3 (70135005222959) true = box12112_14_gram577_right := by decide +kernel

private def box12112_14_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram577_left.bind (run row12112Orientation.signs 17 0x81948461916286328132613292717263916381636382936286526532613292712130))).map Grid.toRows)
private def box12112_14_gram578_run0 : Option (Grid 12) := box12112_14_gram578_run0Rows.map Grid.ofRows
private theorem box12112_14_gram578_run0_eq : (box12112_14_gram577_left.bind (run row12112Orientation.signs 17 0x81948461916286328132613292717263916381636382936286526532613292712130)) = box12112_14_gram578_run0 := by decide +kernel

private theorem box12112_14_gram578_run : box12112_14_gram577_left.bind (run row12112Orientation.signs 17 0x81948461916286328132613292717263916381636382936286526532613292712130) = box12112_14_gram578_run0 :=
  box12112_14_gram578_run0_eq

def box12112_14_gram578 : Tree 12 := .close 17 0x81948461916286328132613292717263916381636382936286526532613292712130
private theorem box12112_14_gram578_checked : box12112_14_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram577_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram578_run (by decide +kernel)

private def box12112_14_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram577_right.bind (run row12112Orientation.signs 10 0x927191639362b162865265326132513292712130))).map Grid.toRows)
private def box12112_14_gram579_run0 : Option (Grid 12) := box12112_14_gram579_run0Rows.map Grid.ofRows
private theorem box12112_14_gram579_run0_eq : (box12112_14_gram577_right.bind (run row12112Orientation.signs 10 0x927191639362b162865265326132513292712130)) = box12112_14_gram579_run0 := by decide +kernel

private theorem box12112_14_gram579_run : box12112_14_gram577_right.bind (run row12112Orientation.signs 10 0x927191639362b162865265326132513292712130) = box12112_14_gram579_run0 :=
  box12112_14_gram579_run0_eq

private def box12112_14_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram579_run0 0 0 3 6 (51003243083561) false).map Grid.toRows)
private def box12112_14_gram579_left : Option (Grid 12) := box12112_14_gram579_leftRows.map Grid.ofRows
private theorem box12112_14_gram579_left_eq : splitChild? row12112Orientation.signs box12112_14_gram579_run0 0 0 3 6 (51003243083561) false = box12112_14_gram579_left := by decide +kernel

private def box12112_14_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram579_run0 0 0 3 6 (51003243083561) true).map Grid.toRows)
private def box12112_14_gram579_right : Option (Grid 12) := box12112_14_gram579_rightRows.map Grid.ofRows
private theorem box12112_14_gram579_right_eq : splitChild? row12112Orientation.signs box12112_14_gram579_run0 0 0 3 6 (51003243083561) true = box12112_14_gram579_right := by decide +kernel

private def box12112_14_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram579_left.bind (run row12112Orientation.signs 2 0x72637683))).map Grid.toRows)
private def box12112_14_gram580_run0 : Option (Grid 12) := box12112_14_gram580_run0Rows.map Grid.ofRows
private theorem box12112_14_gram580_run0_eq : (box12112_14_gram579_left.bind (run row12112Orientation.signs 2 0x72637683)) = box12112_14_gram580_run0 := by decide +kernel

private theorem box12112_14_gram580_run : box12112_14_gram579_left.bind (run row12112Orientation.signs 2 0x72637683) = box12112_14_gram580_run0 :=
  box12112_14_gram580_run0_eq

private def box12112_14_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram580_run0 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram580_left : Option (Grid 12) := box12112_14_gram580_leftRows.map Grid.ofRows
private theorem box12112_14_gram580_left_eq : splitChild? row12112Orientation.signs box12112_14_gram580_run0 0 0 2 8 (-102264373771162) false = box12112_14_gram580_left := by decide +kernel

private def box12112_14_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram580_run0 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram580_right : Option (Grid 12) := box12112_14_gram580_rightRows.map Grid.ofRows
private theorem box12112_14_gram580_right_eq : splitChild? row12112Orientation.signs box12112_14_gram580_run0 0 0 2 8 (-102264373771162) true = box12112_14_gram580_right := by decide +kernel

private def box12112_14_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram580_left.bind (run row12112Orientation.signs 3 0x815251325382))).map Grid.toRows)
private def box12112_14_gram581_run0 : Option (Grid 12) := box12112_14_gram581_run0Rows.map Grid.ofRows
private theorem box12112_14_gram581_run0_eq : (box12112_14_gram580_left.bind (run row12112Orientation.signs 3 0x815251325382)) = box12112_14_gram581_run0 := by decide +kernel

private theorem box12112_14_gram581_run : box12112_14_gram580_left.bind (run row12112Orientation.signs 3 0x815251325382) = box12112_14_gram581_run0 :=
  box12112_14_gram581_run0_eq

private def box12112_14_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram581_run0 0 0 2 3 (78299739181322) false).map Grid.toRows)
private def box12112_14_gram581_left : Option (Grid 12) := box12112_14_gram581_leftRows.map Grid.ofRows
private theorem box12112_14_gram581_left_eq : splitChild? row12112Orientation.signs box12112_14_gram581_run0 0 0 2 3 (78299739181322) false = box12112_14_gram581_left := by decide +kernel

private def box12112_14_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram581_run0 0 0 2 3 (78299739181322) true).map Grid.toRows)
private def box12112_14_gram581_right : Option (Grid 12) := box12112_14_gram581_rightRows.map Grid.ofRows
private theorem box12112_14_gram581_right_eq : splitChild? row12112Orientation.signs box12112_14_gram581_run0 0 0 2 3 (78299739181322) true = box12112_14_gram581_right := by decide +kernel

private def box12112_14_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram581_left.bind (run row12112Orientation.signs 9 0x805484615461518286326532813261322130))).map Grid.toRows)
private def box12112_14_gram582_run0 : Option (Grid 12) := box12112_14_gram582_run0Rows.map Grid.ofRows
private theorem box12112_14_gram582_run0_eq : (box12112_14_gram581_left.bind (run row12112Orientation.signs 9 0x805484615461518286326532813261322130)) = box12112_14_gram582_run0 := by decide +kernel

private theorem box12112_14_gram582_run : box12112_14_gram581_left.bind (run row12112Orientation.signs 9 0x805484615461518286326532813261322130) = box12112_14_gram582_run0 :=
  box12112_14_gram582_run0_eq

def box12112_14_gram582 : Tree 12 := .close 9 0x805484615461518286326532813261322130
private theorem box12112_14_gram582_checked : box12112_14_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram581_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram582_run (by decide +kernel)

private def box12112_14_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram581_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b263b37265327281728391837183b26353825182936281322130))).map Grid.toRows)
private def box12112_14_gram583_run0 : Option (Grid 12) := box12112_14_gram583_run0Rows.map Grid.ofRows
private theorem box12112_14_gram583_run0_eq : (box12112_14_gram581_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b263b37265327281728391837183b26353825182936281322130)) = box12112_14_gram583_run0 := by decide +kernel

private theorem box12112_14_gram583_run : box12112_14_gram581_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b263b37265327281728391837183b26353825182936281322130) = box12112_14_gram583_run0 :=
  box12112_14_gram583_run0_eq

def box12112_14_gram583 : Tree 12 := .close 17 0x21b7b1a5a194b563b263b37265327281728391837183b26353825182936281322130
private theorem box12112_14_gram583_checked : box12112_14_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram581_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram583_run (by decide +kernel)

def box12112_14_gram581 : Tree 12 := .split 3 0x815251325382 2 3 (78299739181322) box12112_14_gram582 box12112_14_gram583
private theorem box12112_14_gram581_checked : box12112_14_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram580_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram581_run box12112_14_gram581_left_eq box12112_14_gram581_right_eq box12112_14_gram582_checked box12112_14_gram583_checked

private def box12112_14_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram580_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372b172653271325386b276a194768372839182518286328132))).map Grid.toRows)
private def box12112_14_gram584_run0 : Option (Grid 12) := box12112_14_gram584_run0Rows.map Grid.ofRows
private theorem box12112_14_gram584_run0_eq : (box12112_14_gram580_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372b172653271325386b276a194768372839182518286328132)) = box12112_14_gram584_run0 := by decide +kernel

private theorem box12112_14_gram584_run : box12112_14_gram580_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372b172653271325386b276a194768372839182518286328132) = box12112_14_gram584_run0 :=
  box12112_14_gram584_run0_eq

def box12112_14_gram584 : Tree 12 := .close 15 0xb1a5b563b372b172653271325386b276a194768372839182518286328132
private theorem box12112_14_gram584_checked : box12112_14_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram580_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram584_run (by decide +kernel)

def box12112_14_gram580 : Tree 12 := .split 2 0x72637683 2 8 (-102264373771162) box12112_14_gram581 box12112_14_gram584
private theorem box12112_14_gram580_checked : box12112_14_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram579_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram580_run box12112_14_gram580_left_eq box12112_14_gram580_right_eq box12112_14_gram581_checked box12112_14_gram584_checked

private def box12112_14_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram579_right.bind (run row12112Orientation.signs 8 0x7263a1947683b2639162865265326132))).map Grid.toRows)
private def box12112_14_gram585_run0 : Option (Grid 12) := box12112_14_gram585_run0Rows.map Grid.ofRows
private theorem box12112_14_gram585_run0_eq : (box12112_14_gram579_right.bind (run row12112Orientation.signs 8 0x7263a1947683b2639162865265326132)) = box12112_14_gram585_run0 := by decide +kernel

private theorem box12112_14_gram585_run : box12112_14_gram579_right.bind (run row12112Orientation.signs 8 0x7263a1947683b2639162865265326132) = box12112_14_gram585_run0 :=
  box12112_14_gram585_run0_eq

private def box12112_14_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram585_run0 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram585_left : Option (Grid 12) := box12112_14_gram585_leftRows.map Grid.ofRows
private theorem box12112_14_gram585_left_eq : splitChild? row12112Orientation.signs box12112_14_gram585_run0 0 0 2 8 (-102264373771162) false = box12112_14_gram585_left := by decide +kernel

private def box12112_14_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram585_run0 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram585_right : Option (Grid 12) := box12112_14_gram585_rightRows.map Grid.ofRows
private theorem box12112_14_gram585_right_eq : splitChild? row12112Orientation.signs box12112_14_gram585_run0 0 0 2 8 (-102264373771162) true = box12112_14_gram585_right := by decide +kernel

private def box12112_14_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram585_left.bind (run row12112Orientation.signs 19 0x312021b7b1a5b563b2635182b37281328173b263b37271327283b263b3726532728575635382))).map Grid.toRows)
private def box12112_14_gram586_run0 : Option (Grid 12) := box12112_14_gram586_run0Rows.map Grid.ofRows
private theorem box12112_14_gram586_run0_eq : (box12112_14_gram585_left.bind (run row12112Orientation.signs 19 0x312021b7b1a5b563b2635182b37281328173b263b37271327283b263b3726532728575635382)) = box12112_14_gram586_run0 := by decide +kernel

private theorem box12112_14_gram586_run : box12112_14_gram585_left.bind (run row12112Orientation.signs 19 0x312021b7b1a5b563b2635182b37281328173b263b37271327283b263b3726532728575635382) = box12112_14_gram586_run0 :=
  box12112_14_gram586_run0_eq

def box12112_14_gram586 : Tree 12 := .close 19 0x312021b7b1a5b563b2635182b37281328173b263b37271327283b263b3726532728575635382
private theorem box12112_14_gram586_checked : box12112_14_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram585_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram586_run (by decide +kernel)

private def box12112_14_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram585_right.bind (run row12112Orientation.signs 14 0x85424281846154614251549695868465816365826182518286328132))).map Grid.toRows)
private def box12112_14_gram587_run0 : Option (Grid 12) := box12112_14_gram587_run0Rows.map Grid.ofRows
private theorem box12112_14_gram587_run0_eq : (box12112_14_gram585_right.bind (run row12112Orientation.signs 14 0x85424281846154614251549695868465816365826182518286328132)) = box12112_14_gram587_run0 := by decide +kernel

private theorem box12112_14_gram587_run : box12112_14_gram585_right.bind (run row12112Orientation.signs 14 0x85424281846154614251549695868465816365826182518286328132) = box12112_14_gram587_run0 :=
  box12112_14_gram587_run0_eq

def box12112_14_gram587 : Tree 12 := .close 14 0x85424281846154614251549695868465816365826182518286328132
private theorem box12112_14_gram587_checked : box12112_14_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram585_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram587_run (by decide +kernel)

def box12112_14_gram585 : Tree 12 := .split 8 0x7263a1947683b2639162865265326132 2 8 (-102264373771162) box12112_14_gram586 box12112_14_gram587
private theorem box12112_14_gram585_checked : box12112_14_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram579_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram585_run box12112_14_gram585_left_eq box12112_14_gram585_right_eq box12112_14_gram586_checked box12112_14_gram587_checked

def box12112_14_gram579 : Tree 12 := .split 10 0x927191639362b162865265326132513292712130 3 6 (51003243083561) box12112_14_gram580 box12112_14_gram585
private theorem box12112_14_gram579_checked : box12112_14_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram577_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram579_run box12112_14_gram579_left_eq box12112_14_gram579_right_eq box12112_14_gram580_checked box12112_14_gram585_checked

def box12112_14_gram577 : Tree 12 := .split 1 0x7285 2 3 (70135005222959) box12112_14_gram578 box12112_14_gram579
private theorem box12112_14_gram577_checked : box12112_14_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram576_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram577_run box12112_14_gram577_left_eq box12112_14_gram577_right_eq box12112_14_gram578_checked box12112_14_gram579_checked

private def box12112_14_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram576_right.bind (run row12112Orientation.signs 5 0x63b77683638286328652))).map Grid.toRows)
private def box12112_14_gram588_run0 : Option (Grid 12) := box12112_14_gram588_run0Rows.map Grid.ofRows
private theorem box12112_14_gram588_run0_eq : (box12112_14_gram576_right.bind (run row12112Orientation.signs 5 0x63b77683638286328652)) = box12112_14_gram588_run0 := by decide +kernel

private theorem box12112_14_gram588_run : box12112_14_gram576_right.bind (run row12112Orientation.signs 5 0x63b77683638286328652) = box12112_14_gram588_run0 :=
  box12112_14_gram588_run0_eq

def box12112_14_gram588 : Tree 12 := .close 5 0x63b77683638286328652
private theorem box12112_14_gram588_checked : box12112_14_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram576_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram588_run (by decide +kernel)

def box12112_14_gram576 : Tree 12 := .split 7 0x7563726351207683506365326032 2 8 (-90676120585679) box12112_14_gram577 box12112_14_gram588
private theorem box12112_14_gram576_checked : box12112_14_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram560_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram576_run box12112_14_gram576_left_eq box12112_14_gram576_right_eq box12112_14_gram577_checked box12112_14_gram588_checked

def box12112_14_gram560 : Tree 12 := .split 0 0x0 3 6 (39037442363796) box12112_14_gram561 box12112_14_gram576
private theorem box12112_14_gram560_checked : box12112_14_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram556_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram560_run box12112_14_gram560_left_eq box12112_14_gram560_right_eq box12112_14_gram561_checked box12112_14_gram576_checked

def box12112_14_gram556 : Tree 12 := .split 0 0x0 2 3 (53805537306233) box12112_14_gram557 box12112_14_gram560
private theorem box12112_14_gram556_checked : box12112_14_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram555_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram556_run box12112_14_gram556_left_eq box12112_14_gram556_right_eq box12112_14_gram557_checked box12112_14_gram560_checked

private def box12112_14_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram555_right.bind (run row12112Orientation.signs 3 0x826363828652))).map Grid.toRows)
private def box12112_14_gram589_run0 : Option (Grid 12) := box12112_14_gram589_run0Rows.map Grid.ofRows
private theorem box12112_14_gram589_run0_eq : (box12112_14_gram555_right.bind (run row12112Orientation.signs 3 0x826363828652)) = box12112_14_gram589_run0 := by decide +kernel

private theorem box12112_14_gram589_run : box12112_14_gram555_right.bind (run row12112Orientation.signs 3 0x826363828652) = box12112_14_gram589_run0 :=
  box12112_14_gram589_run0_eq

def box12112_14_gram589 : Tree 12 := .close 3 0x826363828652
private theorem box12112_14_gram589_checked : box12112_14_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram555_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram589_run (by decide +kernel)

def box12112_14_gram555 : Tree 12 := .split 3 0x613065326032 2 8 (-67499614214713) box12112_14_gram556 box12112_14_gram589
private theorem box12112_14_gram555_checked : box12112_14_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram554_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram555_run box12112_14_gram555_left_eq box12112_14_gram555_right_eq box12112_14_gram556_checked box12112_14_gram589_checked

private def box12112_14_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram554_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_14_gram590_run0 : Option (Grid 12) := box12112_14_gram590_run0Rows.map Grid.ofRows
private theorem box12112_14_gram590_run0_eq : (box12112_14_gram554_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_14_gram590_run0 := by decide +kernel

private theorem box12112_14_gram590_run : box12112_14_gram554_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_14_gram590_run0 :=
  box12112_14_gram590_run0_eq

private def box12112_14_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram590_run0 0 0 2 8 (-67499614214713) false).map Grid.toRows)
private def box12112_14_gram590_left : Option (Grid 12) := box12112_14_gram590_leftRows.map Grid.ofRows
private theorem box12112_14_gram590_left_eq : splitChild? row12112Orientation.signs box12112_14_gram590_run0 0 0 2 8 (-67499614214713) false = box12112_14_gram590_left := by decide +kernel

private def box12112_14_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram590_run0 0 0 2 8 (-67499614214713) true).map Grid.toRows)
private def box12112_14_gram590_right : Option (Grid 12) := box12112_14_gram590_rightRows.map Grid.ofRows
private theorem box12112_14_gram590_right_eq : splitChild? row12112Orientation.signs box12112_14_gram590_run0 0 0 2 8 (-67499614214713) true = box12112_14_gram590_right := by decide +kernel

private def box12112_14_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram590_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_14_gram591_run0 : Option (Grid 12) := box12112_14_gram591_run0Rows.map Grid.ofRows
private theorem box12112_14_gram591_run0_eq : (box12112_14_gram590_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_14_gram591_run0 := by decide +kernel

private theorem box12112_14_gram591_run : box12112_14_gram590_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_14_gram591_run0 :=
  box12112_14_gram591_run0_eq

private def box12112_14_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram591_run0 0 0 2 3 (53805537306233) false).map Grid.toRows)
private def box12112_14_gram591_left : Option (Grid 12) := box12112_14_gram591_leftRows.map Grid.ofRows
private theorem box12112_14_gram591_left_eq : splitChild? row12112Orientation.signs box12112_14_gram591_run0 0 0 2 3 (53805537306233) false = box12112_14_gram591_left := by decide +kernel

private def box12112_14_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram591_run0 0 0 2 3 (53805537306233) true).map Grid.toRows)
private def box12112_14_gram591_right : Option (Grid 12) := box12112_14_gram591_rightRows.map Grid.ofRows
private theorem box12112_14_gram591_right_eq : splitChild? row12112Orientation.signs box12112_14_gram591_run0 0 0 2 3 (53805537306233) true = box12112_14_gram591_right := by decide +kernel

private def box12112_14_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram591_left.bind (run row12112Orientation.signs 12 0x32b6b273b372b362728372857563b2637263768386326532))).map Grid.toRows)
private def box12112_14_gram592_run0 : Option (Grid 12) := box12112_14_gram592_run0Rows.map Grid.ofRows
private theorem box12112_14_gram592_run0_eq : (box12112_14_gram591_left.bind (run row12112Orientation.signs 12 0x32b6b273b372b362728372857563b2637263768386326532)) = box12112_14_gram592_run0 := by decide +kernel

private theorem box12112_14_gram592_run : box12112_14_gram591_left.bind (run row12112Orientation.signs 12 0x32b6b273b372b362728372857563b2637263768386326532) = box12112_14_gram592_run0 :=
  box12112_14_gram592_run0_eq

def box12112_14_gram592 : Tree 12 := .close 12 0x32b6b273b372b362728372857563b2637263768386326532
private theorem box12112_14_gram592_checked : box12112_14_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram591_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram592_run (by decide +kernel)

private def box12112_14_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram591_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_14_gram593_run0 : Option (Grid 12) := box12112_14_gram593_run0Rows.map Grid.ofRows
private theorem box12112_14_gram593_run0_eq : (box12112_14_gram591_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_14_gram593_run0 := by decide +kernel

private theorem box12112_14_gram593_run : box12112_14_gram591_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_14_gram593_run0 :=
  box12112_14_gram593_run0_eq

private def box12112_14_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram593_run0 0 0 3 6 (86900645242856) false).map Grid.toRows)
private def box12112_14_gram593_left : Option (Grid 12) := box12112_14_gram593_leftRows.map Grid.ofRows
private theorem box12112_14_gram593_left_eq : splitChild? row12112Orientation.signs box12112_14_gram593_run0 0 0 3 6 (86900645242856) false = box12112_14_gram593_left := by decide +kernel

private def box12112_14_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram593_run0 0 0 3 6 (86900645242856) true).map Grid.toRows)
private def box12112_14_gram593_right : Option (Grid 12) := box12112_14_gram593_rightRows.map Grid.ofRows
private theorem box12112_14_gram593_right_eq : splitChild? row12112Orientation.signs box12112_14_gram593_run0 0 0 3 6 (86900645242856) true = box12112_14_gram593_right := by decide +kernel

private def box12112_14_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram593_left.bind (run row12112Orientation.signs 5 0x72637683516265326132))).map Grid.toRows)
private def box12112_14_gram594_run0 : Option (Grid 12) := box12112_14_gram594_run0Rows.map Grid.ofRows
private theorem box12112_14_gram594_run0_eq : (box12112_14_gram593_left.bind (run row12112Orientation.signs 5 0x72637683516265326132)) = box12112_14_gram594_run0 := by decide +kernel

private theorem box12112_14_gram594_run : box12112_14_gram593_left.bind (run row12112Orientation.signs 5 0x72637683516265326132) = box12112_14_gram594_run0 :=
  box12112_14_gram594_run0_eq

private def box12112_14_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram594_run0 0 0 2 8 (-90676120585679) false).map Grid.toRows)
private def box12112_14_gram594_left : Option (Grid 12) := box12112_14_gram594_leftRows.map Grid.ofRows
private theorem box12112_14_gram594_left_eq : splitChild? row12112Orientation.signs box12112_14_gram594_run0 0 0 2 8 (-90676120585679) false = box12112_14_gram594_left := by decide +kernel

private def box12112_14_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram594_run0 0 0 2 8 (-90676120585679) true).map Grid.toRows)
private def box12112_14_gram594_right : Option (Grid 12) := box12112_14_gram594_rightRows.map Grid.ofRows
private theorem box12112_14_gram594_right_eq : splitChild? row12112Orientation.signs box12112_14_gram594_run0 0 0 2 8 (-90676120585679) true = box12112_14_gram594_right := by decide +kernel

private def box12112_14_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram594_left.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_14_gram595_run0 : Option (Grid 12) := box12112_14_gram595_run0Rows.map Grid.ofRows
private theorem box12112_14_gram595_run0_eq : (box12112_14_gram594_left.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_14_gram595_run0 := by decide +kernel

private theorem box12112_14_gram595_run : box12112_14_gram594_left.bind (run row12112Orientation.signs 2 0x91727285) = box12112_14_gram595_run0 :=
  box12112_14_gram595_run0_eq

private def box12112_14_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram595_run0 0 0 2 3 (70135005222959) false).map Grid.toRows)
private def box12112_14_gram595_left : Option (Grid 12) := box12112_14_gram595_leftRows.map Grid.ofRows
private theorem box12112_14_gram595_left_eq : splitChild? row12112Orientation.signs box12112_14_gram595_run0 0 0 2 3 (70135005222959) false = box12112_14_gram595_left := by decide +kernel

private def box12112_14_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram595_run0 0 0 2 3 (70135005222959) true).map Grid.toRows)
private def box12112_14_gram595_right : Option (Grid 12) := box12112_14_gram595_rightRows.map Grid.ofRows
private theorem box12112_14_gram595_right_eq : splitChild? row12112Orientation.signs box12112_14_gram595_run0 0 0 2 3 (70135005222959) true = box12112_14_gram595_right := by decide +kernel

private def box12112_14_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram595_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_14_gram596_run0 : Option (Grid 12) := box12112_14_gram596_run0Rows.map Grid.ofRows
private theorem box12112_14_gram596_run0_eq : (box12112_14_gram595_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_14_gram596_run0 := by decide +kernel

private theorem box12112_14_gram596_run : box12112_14_gram595_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_14_gram596_run0 :=
  box12112_14_gram596_run0_eq

def box12112_14_gram596 : Tree 12 := .close 3 0x865286326532
private theorem box12112_14_gram596_checked : box12112_14_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram595_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram596_run (by decide +kernel)

private def box12112_14_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram595_right.bind (run row12112Orientation.signs 14 0x4210403143919271b16072857563b063936291626132603292712130))).map Grid.toRows)
private def box12112_14_gram597_run0 : Option (Grid 12) := box12112_14_gram597_run0Rows.map Grid.ofRows
private theorem box12112_14_gram597_run0_eq : (box12112_14_gram595_right.bind (run row12112Orientation.signs 14 0x4210403143919271b16072857563b063936291626132603292712130)) = box12112_14_gram597_run0 := by decide +kernel

private theorem box12112_14_gram597_run : box12112_14_gram595_right.bind (run row12112Orientation.signs 14 0x4210403143919271b16072857563b063936291626132603292712130) = box12112_14_gram597_run0 :=
  box12112_14_gram597_run0_eq

private def box12112_14_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram597_run0 0 0 3 6 (74934844523091) false).map Grid.toRows)
private def box12112_14_gram597_left : Option (Grid 12) := box12112_14_gram597_leftRows.map Grid.ofRows
private theorem box12112_14_gram597_left_eq : splitChild? row12112Orientation.signs box12112_14_gram597_run0 0 0 3 6 (74934844523091) false = box12112_14_gram597_left := by decide +kernel

private def box12112_14_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram597_run0 0 0 3 6 (74934844523091) true).map Grid.toRows)
private def box12112_14_gram597_right : Option (Grid 12) := box12112_14_gram597_rightRows.map Grid.ofRows
private theorem box12112_14_gram597_right_eq : splitChild? row12112Orientation.signs box12112_14_gram597_run0 0 0 3 6 (74934844523091) true = box12112_14_gram597_right := by decide +kernel

private def box12112_14_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram597_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b37272857563b2637263a1947683916265326132))).map Grid.toRows)
private def box12112_14_gram598_run0 : Option (Grid 12) := box12112_14_gram598_run0Rows.map Grid.ofRows
private theorem box12112_14_gram598_run0_eq : (box12112_14_gram597_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b37272857563b2637263a1947683916265326132)) = box12112_14_gram598_run0 := by decide +kernel

private theorem box12112_14_gram598_run : box12112_14_gram597_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b37272857563b2637263a1947683916265326132) = box12112_14_gram598_run0 :=
  box12112_14_gram598_run0_eq

private def box12112_14_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram598_run0 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram598_left : Option (Grid 12) := box12112_14_gram598_leftRows.map Grid.ofRows
private theorem box12112_14_gram598_left_eq : splitChild? row12112Orientation.signs box12112_14_gram598_run0 0 0 2 8 (-102264373771162) false = box12112_14_gram598_left := by decide +kernel

private def box12112_14_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram598_run0 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram598_right : Option (Grid 12) := box12112_14_gram598_rightRows.map Grid.ofRows
private theorem box12112_14_gram598_right_eq : splitChild? row12112Orientation.signs box12112_14_gram598_run0 0 0 2 8 (-102264373771162) true = box12112_14_gram598_right := by decide +kernel

private def box12112_14_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram598_left.bind (run row12112Orientation.signs 13 0x321021b7b1a5b563b263b3726532713251327283b2635382b372))).map Grid.toRows)
private def box12112_14_gram599_run0 : Option (Grid 12) := box12112_14_gram599_run0Rows.map Grid.ofRows
private theorem box12112_14_gram599_run0_eq : (box12112_14_gram598_left.bind (run row12112Orientation.signs 13 0x321021b7b1a5b563b263b3726532713251327283b2635382b372)) = box12112_14_gram599_run0 := by decide +kernel

private theorem box12112_14_gram599_run : box12112_14_gram598_left.bind (run row12112Orientation.signs 13 0x321021b7b1a5b563b263b3726532713251327283b2635382b372) = box12112_14_gram599_run0 :=
  box12112_14_gram599_run0_eq

def box12112_14_gram599 : Tree 12 := .close 13 0x321021b7b1a5b563b263b3726532713251327283b2635382b372
private theorem box12112_14_gram599_checked : box12112_14_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram598_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram599_run (by decide +kernel)

private def box12112_14_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram598_right.bind (run row12112Orientation.signs 15 0x71b6b1a5768371836183b5638163538261825182b372b172816286528132))).map Grid.toRows)
private def box12112_14_gram600_run0 : Option (Grid 12) := box12112_14_gram600_run0Rows.map Grid.ofRows
private theorem box12112_14_gram600_run0_eq : (box12112_14_gram598_right.bind (run row12112Orientation.signs 15 0x71b6b1a5768371836183b5638163538261825182b372b172816286528132)) = box12112_14_gram600_run0 := by decide +kernel

private theorem box12112_14_gram600_run : box12112_14_gram598_right.bind (run row12112Orientation.signs 15 0x71b6b1a5768371836183b5638163538261825182b372b172816286528132) = box12112_14_gram600_run0 :=
  box12112_14_gram600_run0_eq

def box12112_14_gram600 : Tree 12 := .close 15 0x71b6b1a5768371836183b5638163538261825182b372b172816286528132
private theorem box12112_14_gram600_checked : box12112_14_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram598_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram600_run (by decide +kernel)

def box12112_14_gram598 : Tree 12 := .split 15 0xb263b372b263b372b263b37272857563b2637263a1947683916265326132 2 8 (-102264373771162) box12112_14_gram599 box12112_14_gram600
private theorem box12112_14_gram598_checked : box12112_14_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram597_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram598_run box12112_14_gram598_left_eq box12112_14_gram598_right_eq box12112_14_gram599_checked box12112_14_gram600_checked

private def box12112_14_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram597_right.bind (run row12112Orientation.signs 32 0xb241b421423042636453b172b4324321421054ba4296b4324031432164304210b563b263b3724031432172857563b2637263b3724391728576837563b263726393629162653261326032))).map Grid.toRows)
private def box12112_14_gram601_run0 : Option (Grid 12) := box12112_14_gram601_run0Rows.map Grid.ofRows
private theorem box12112_14_gram601_run0_eq : (box12112_14_gram597_right.bind (run row12112Orientation.signs 32 0xb241b421423042636453b172b4324321421054ba4296b4324031432164304210b563b263b3724031432172857563b2637263b3724391728576837563b263726393629162653261326032)) = box12112_14_gram601_run0 := by decide +kernel

private def box12112_14_gram601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram601_run0.bind (run row12112Orientation.signs 5 0xb241b421423042636453))).map Grid.toRows)
private def box12112_14_gram601_run32 : Option (Grid 12) := box12112_14_gram601_run32Rows.map Grid.ofRows
private theorem box12112_14_gram601_run32_eq : (box12112_14_gram601_run0.bind (run row12112Orientation.signs 5 0xb241b421423042636453)) = box12112_14_gram601_run32 := by decide +kernel

private theorem box12112_14_gram601_run : box12112_14_gram597_right.bind (run row12112Orientation.signs 37 0xb241b421423042636453b172b4324321421054ba4296b4324031432164304210b563b263b3724031432172857563b2637263b3724391728576837563b263726393629162653261326032) = box12112_14_gram601_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb241b421423042636453b172b4324321421054ba4296b4324031432164304210b563b263b3724031432172857563b2637263b3724391728576837563b263726393629162653261326032 box12112_14_gram601_run0_eq (box12112_14_gram601_run32_eq)

def box12112_14_gram601 : Tree 12 := .close 37 0xb241b421423042636453b172b4324321421054ba4296b4324031432164304210b563b263b3724031432172857563b2637263b3724391728576837563b263726393629162653261326032
private theorem box12112_14_gram601_checked : box12112_14_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram597_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram601_run (by decide +kernel)

def box12112_14_gram597 : Tree 12 := .split 14 0x4210403143919271b16072857563b063936291626132603292712130 3 6 (74934844523091) box12112_14_gram598 box12112_14_gram601
private theorem box12112_14_gram597_checked : box12112_14_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram595_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram597_run box12112_14_gram597_left_eq box12112_14_gram597_right_eq box12112_14_gram598_checked box12112_14_gram601_checked

def box12112_14_gram595 : Tree 12 := .split 2 0x91727285 2 3 (70135005222959) box12112_14_gram596 box12112_14_gram597
private theorem box12112_14_gram595_checked : box12112_14_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram594_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram595_run box12112_14_gram595_left_eq box12112_14_gram595_right_eq box12112_14_gram596_checked box12112_14_gram597_checked

private def box12112_14_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram594_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_14_gram602_run0 : Option (Grid 12) := box12112_14_gram602_run0Rows.map Grid.ofRows
private theorem box12112_14_gram602_run0_eq : (box12112_14_gram594_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_14_gram602_run0 := by decide +kernel

private theorem box12112_14_gram602_run : box12112_14_gram594_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_14_gram602_run0 :=
  box12112_14_gram602_run0_eq

def box12112_14_gram602 : Tree 12 := .close 2 0x86528632
private theorem box12112_14_gram602_checked : box12112_14_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram594_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram602_run (by decide +kernel)

def box12112_14_gram594 : Tree 12 := .split 5 0x72637683516265326132 2 8 (-90676120585679) box12112_14_gram595 box12112_14_gram602
private theorem box12112_14_gram594_checked : box12112_14_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram593_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram594_run box12112_14_gram594_left_eq box12112_14_gram594_right_eq box12112_14_gram595_checked box12112_14_gram602_checked

private def box12112_14_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram593_right.bind (run row12112Orientation.signs 9 0xb120512076837263b0635063653261326032))).map Grid.toRows)
private def box12112_14_gram603_run0 : Option (Grid 12) := box12112_14_gram603_run0Rows.map Grid.ofRows
private theorem box12112_14_gram603_run0_eq : (box12112_14_gram593_right.bind (run row12112Orientation.signs 9 0xb120512076837263b0635063653261326032)) = box12112_14_gram603_run0 := by decide +kernel

private theorem box12112_14_gram603_run : box12112_14_gram593_right.bind (run row12112Orientation.signs 9 0xb120512076837263b0635063653261326032) = box12112_14_gram603_run0 :=
  box12112_14_gram603_run0_eq

private def box12112_14_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram603_run0 0 0 2 8 (-90676120585679) false).map Grid.toRows)
private def box12112_14_gram603_left : Option (Grid 12) := box12112_14_gram603_leftRows.map Grid.ofRows
private theorem box12112_14_gram603_left_eq : splitChild? row12112Orientation.signs box12112_14_gram603_run0 0 0 2 8 (-90676120585679) false = box12112_14_gram603_left := by decide +kernel

private def box12112_14_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram603_run0 0 0 2 8 (-90676120585679) true).map Grid.toRows)
private def box12112_14_gram603_right : Option (Grid 12) := box12112_14_gram603_rightRows.map Grid.ofRows
private theorem box12112_14_gram603_right_eq : splitChild? row12112Orientation.signs box12112_14_gram603_run0 0 0 2 8 (-90676120585679) true = box12112_14_gram603_right := by decide +kernel

private def box12112_14_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram603_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_14_gram604_run0 : Option (Grid 12) := box12112_14_gram604_run0Rows.map Grid.ofRows
private theorem box12112_14_gram604_run0_eq : (box12112_14_gram603_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_14_gram604_run0 := by decide +kernel

private theorem box12112_14_gram604_run : box12112_14_gram603_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_14_gram604_run0 :=
  box12112_14_gram604_run0_eq

private def box12112_14_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram604_run0 0 0 2 3 (70135005222959) false).map Grid.toRows)
private def box12112_14_gram604_left : Option (Grid 12) := box12112_14_gram604_leftRows.map Grid.ofRows
private theorem box12112_14_gram604_left_eq : splitChild? row12112Orientation.signs box12112_14_gram604_run0 0 0 2 3 (70135005222959) false = box12112_14_gram604_left := by decide +kernel

private def box12112_14_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram604_run0 0 0 2 3 (70135005222959) true).map Grid.toRows)
private def box12112_14_gram604_right : Option (Grid 12) := box12112_14_gram604_rightRows.map Grid.ofRows
private theorem box12112_14_gram604_right_eq : splitChild? row12112Orientation.signs box12112_14_gram604_run0 0 0 2 3 (70135005222959) true = box12112_14_gram604_right := by decide +kernel

private def box12112_14_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram604_left.bind (run row12112Orientation.signs 5 0x80628652863280326032))).map Grid.toRows)
private def box12112_14_gram605_run0 : Option (Grid 12) := box12112_14_gram605_run0Rows.map Grid.ofRows
private theorem box12112_14_gram605_run0_eq : (box12112_14_gram604_left.bind (run row12112Orientation.signs 5 0x80628652863280326032)) = box12112_14_gram605_run0 := by decide +kernel

private theorem box12112_14_gram605_run : box12112_14_gram604_left.bind (run row12112Orientation.signs 5 0x80628652863280326032) = box12112_14_gram605_run0 :=
  box12112_14_gram605_run0_eq

def box12112_14_gram605 : Tree 12 := .close 5 0x80628652863280326032
private theorem box12112_14_gram605_checked : box12112_14_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram604_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram605_run (by decide +kernel)

private def box12112_14_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram604_right.bind (run row12112Orientation.signs 29 0xb263b372b3624210b263b372b36240317285b263b372439175217285a19471837563b26372639362916281628652815265326132513292712130))).map Grid.toRows)
private def box12112_14_gram606_run0 : Option (Grid 12) := box12112_14_gram606_run0Rows.map Grid.ofRows
private theorem box12112_14_gram606_run0_eq : (box12112_14_gram604_right.bind (run row12112Orientation.signs 29 0xb263b372b3624210b263b372b36240317285b263b372439175217285a19471837563b26372639362916281628652815265326132513292712130)) = box12112_14_gram606_run0 := by decide +kernel

private theorem box12112_14_gram606_run : box12112_14_gram604_right.bind (run row12112Orientation.signs 29 0xb263b372b3624210b263b372b36240317285b263b372439175217285a19471837563b26372639362916281628652815265326132513292712130) = box12112_14_gram606_run0 :=
  box12112_14_gram606_run0_eq

private def box12112_14_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram606_run0 0 0 3 6 (98866445962621) false).map Grid.toRows)
private def box12112_14_gram606_left : Option (Grid 12) := box12112_14_gram606_leftRows.map Grid.ofRows
private theorem box12112_14_gram606_left_eq : splitChild? row12112Orientation.signs box12112_14_gram606_run0 0 0 3 6 (98866445962621) false = box12112_14_gram606_left := by decide +kernel

private def box12112_14_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram606_run0 0 0 3 6 (98866445962621) true).map Grid.toRows)
private def box12112_14_gram606_right : Option (Grid 12) := box12112_14_gram606_rightRows.map Grid.ofRows
private theorem box12112_14_gram606_right_eq : splitChild? row12112Orientation.signs box12112_14_gram606_run0 0 0 3 6 (98866445962621) true = box12112_14_gram606_right := by decide +kernel

private def box12112_14_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram606_left.bind (run row12112Orientation.signs 32 0xb172b142b432713242b14351425154ba51bab1a47283b563b263b372b172a152b432a2b14321b1a57285b5637563b2637263b372b172b3624391728576837563b2637263b372b3629362916265326132))).map Grid.toRows)
private def box12112_14_gram607_run0 : Option (Grid 12) := box12112_14_gram607_run0Rows.map Grid.ofRows
private theorem box12112_14_gram607_run0_eq : (box12112_14_gram606_left.bind (run row12112Orientation.signs 32 0xb172b142b432713242b14351425154ba51bab1a47283b563b263b372b172a152b432a2b14321b1a57285b5637563b2637263b372b172b3624391728576837563b2637263b372b3629362916265326132)) = box12112_14_gram607_run0 := by decide +kernel

private def box12112_14_gram607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram607_run0.bind (run row12112Orientation.signs 8 0xb172b142b432713242b14351425154ba))).map Grid.toRows)
private def box12112_14_gram607_run32 : Option (Grid 12) := box12112_14_gram607_run32Rows.map Grid.ofRows
private theorem box12112_14_gram607_run32_eq : (box12112_14_gram607_run0.bind (run row12112Orientation.signs 8 0xb172b142b432713242b14351425154ba)) = box12112_14_gram607_run32 := by decide +kernel

private theorem box12112_14_gram607_run : box12112_14_gram606_left.bind (run row12112Orientation.signs 40 0xb172b142b432713242b14351425154ba51bab1a47283b563b263b372b172a152b432a2b14321b1a57285b5637563b2637263b372b172b3624391728576837563b2637263b372b3629362916265326132) = box12112_14_gram607_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb172b142b432713242b14351425154ba51bab1a47283b563b263b372b172a152b432a2b14321b1a57285b5637563b2637263b372b172b3624391728576837563b2637263b372b3629362916265326132 box12112_14_gram607_run0_eq (box12112_14_gram607_run32_eq)

def box12112_14_gram607 : Tree 12 := .close 40 0xb172b142b432713242b14351425154ba51bab1a47283b563b263b372b172a152b432a2b14321b1a57285b5637563b2637263b372b172b3624391728576837563b2637263b372b3629362916265326132
private theorem box12112_14_gram607_checked : box12112_14_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram606_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram607_run (by decide +kernel)

private def box12112_14_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram606_right.bind (run row12112Orientation.signs 8 0x32b772b37283b263b372b36272857563))).map Grid.toRows)
private def box12112_14_gram608_run0 : Option (Grid 12) := box12112_14_gram608_run0Rows.map Grid.ofRows
private theorem box12112_14_gram608_run0_eq : (box12112_14_gram606_right.bind (run row12112Orientation.signs 8 0x32b772b37283b263b372b36272857563)) = box12112_14_gram608_run0 := by decide +kernel

private theorem box12112_14_gram608_run : box12112_14_gram606_right.bind (run row12112Orientation.signs 8 0x32b772b37283b263b372b36272857563) = box12112_14_gram608_run0 :=
  box12112_14_gram608_run0_eq

def box12112_14_gram608 : Tree 12 := .close 8 0x32b772b37283b263b372b36272857563
private theorem box12112_14_gram608_checked : box12112_14_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram606_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram608_run (by decide +kernel)

def box12112_14_gram606 : Tree 12 := .split 29 0xb263b372b3624210b263b372b36240317285b263b372439175217285a19471837563b26372639362916281628652815265326132513292712130 3 6 (98866445962621) box12112_14_gram607 box12112_14_gram608
private theorem box12112_14_gram606_checked : box12112_14_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram604_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram606_run box12112_14_gram606_left_eq box12112_14_gram606_right_eq box12112_14_gram607_checked box12112_14_gram608_checked

def box12112_14_gram604 : Tree 12 := .split 1 0x7285 2 3 (70135005222959) box12112_14_gram605 box12112_14_gram606
private theorem box12112_14_gram604_checked : box12112_14_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram603_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram604_run box12112_14_gram604_left_eq box12112_14_gram604_right_eq box12112_14_gram605_checked box12112_14_gram606_checked

private def box12112_14_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram603_right.bind (run row12112Orientation.signs 3 0x218381628632))).map Grid.toRows)
private def box12112_14_gram609_run0 : Option (Grid 12) := box12112_14_gram609_run0Rows.map Grid.ofRows
private theorem box12112_14_gram609_run0_eq : (box12112_14_gram603_right.bind (run row12112Orientation.signs 3 0x218381628632)) = box12112_14_gram609_run0 := by decide +kernel

private theorem box12112_14_gram609_run : box12112_14_gram603_right.bind (run row12112Orientation.signs 3 0x218381628632) = box12112_14_gram609_run0 :=
  box12112_14_gram609_run0_eq

def box12112_14_gram609 : Tree 12 := .close 3 0x218381628632
private theorem box12112_14_gram609_checked : box12112_14_gram609.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram603_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram609_run (by decide +kernel)

def box12112_14_gram603 : Tree 12 := .split 9 0xb120512076837263b0635063653261326032 2 8 (-90676120585679) box12112_14_gram604 box12112_14_gram609
private theorem box12112_14_gram603_checked : box12112_14_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram593_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram603_run box12112_14_gram603_left_eq box12112_14_gram603_right_eq box12112_14_gram604_checked box12112_14_gram609_checked

def box12112_14_gram593 : Tree 12 := .split 1 0x2130 3 6 (86900645242856) box12112_14_gram594 box12112_14_gram603
private theorem box12112_14_gram593_checked : box12112_14_gram593.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram591_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram593_run box12112_14_gram593_left_eq box12112_14_gram593_right_eq box12112_14_gram594_checked box12112_14_gram603_checked

def box12112_14_gram591 : Tree 12 := .split 1 0x6582 2 3 (53805537306233) box12112_14_gram592 box12112_14_gram593
private theorem box12112_14_gram591_checked : box12112_14_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram590_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram591_run box12112_14_gram591_left_eq box12112_14_gram591_right_eq box12112_14_gram592_checked box12112_14_gram593_checked

private def box12112_14_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram590_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_14_gram610_run0 : Option (Grid 12) := box12112_14_gram610_run0Rows.map Grid.ofRows
private theorem box12112_14_gram610_run0_eq : (box12112_14_gram590_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_14_gram610_run0 := by decide +kernel

private theorem box12112_14_gram610_run : box12112_14_gram590_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_14_gram610_run0 :=
  box12112_14_gram610_run0_eq

private def box12112_14_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram610_run0 0 0 2 3 (53805537306233) false).map Grid.toRows)
private def box12112_14_gram610_left : Option (Grid 12) := box12112_14_gram610_leftRows.map Grid.ofRows
private theorem box12112_14_gram610_left_eq : splitChild? row12112Orientation.signs box12112_14_gram610_run0 0 0 2 3 (53805537306233) false = box12112_14_gram610_left := by decide +kernel

private def box12112_14_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram610_run0 0 0 2 3 (53805537306233) true).map Grid.toRows)
private def box12112_14_gram610_right : Option (Grid 12) := box12112_14_gram610_rightRows.map Grid.ofRows
private theorem box12112_14_gram610_right_eq : splitChild? row12112Orientation.signs box12112_14_gram610_run0 0 0 2 3 (53805537306233) true = box12112_14_gram610_right := by decide +kernel

private def box12112_14_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram610_left.bind (run row12112Orientation.signs 9 0x605265326582608253625062635286326032))).map Grid.toRows)
private def box12112_14_gram611_run0 : Option (Grid 12) := box12112_14_gram611_run0Rows.map Grid.ofRows
private theorem box12112_14_gram611_run0_eq : (box12112_14_gram610_left.bind (run row12112Orientation.signs 9 0x605265326582608253625062635286326032)) = box12112_14_gram611_run0 := by decide +kernel

private theorem box12112_14_gram611_run : box12112_14_gram610_left.bind (run row12112Orientation.signs 9 0x605265326582608253625062635286326032) = box12112_14_gram611_run0 :=
  box12112_14_gram611_run0_eq

def box12112_14_gram611 : Tree 12 := .close 9 0x605265326582608253625062635286326032
private theorem box12112_14_gram611_checked : box12112_14_gram611.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram610_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram611_run (by decide +kernel)

private def box12112_14_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram610_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130))).map Grid.toRows)
private def box12112_14_gram612_run0 : Option (Grid 12) := box12112_14_gram612_run0Rows.map Grid.ofRows
private theorem box12112_14_gram612_run0_eq : (box12112_14_gram610_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130)) = box12112_14_gram612_run0 := by decide +kernel

private theorem box12112_14_gram612_run : box12112_14_gram610_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130) = box12112_14_gram612_run0 :=
  box12112_14_gram612_run0_eq

def box12112_14_gram612 : Tree 12 := .close 8 0x10838163618280628132613260322130
private theorem box12112_14_gram612_checked : box12112_14_gram612.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram610_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram612_run (by decide +kernel)

def box12112_14_gram610 : Tree 12 := .split 1 0x6582 2 3 (53805537306233) box12112_14_gram611 box12112_14_gram612
private theorem box12112_14_gram610_checked : box12112_14_gram610.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram590_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram610_run box12112_14_gram610_left_eq box12112_14_gram610_right_eq box12112_14_gram611_checked box12112_14_gram612_checked

def box12112_14_gram590 : Tree 12 := .split 2 0x61308673 2 8 (-67499614214713) box12112_14_gram591 box12112_14_gram610
private theorem box12112_14_gram590_checked : box12112_14_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram554_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram590_run box12112_14_gram590_left_eq box12112_14_gram590_right_eq box12112_14_gram591_checked box12112_14_gram610_checked

def box12112_14_gram554 : Tree 12 := .split 0 0x0 3 6 (62969043803326) box12112_14_gram555 box12112_14_gram590
theorem box12112_14_gram554_checked : box12112_14_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram553_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram554_run box12112_14_gram554_left_eq box12112_14_gram554_right_eq box12112_14_gram555_checked box12112_14_gram590_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
