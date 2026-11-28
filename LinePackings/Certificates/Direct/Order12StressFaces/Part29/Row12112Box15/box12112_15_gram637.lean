module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_15_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram575_right.bind (run row12112Orientation.signs 18 0x927132107283213042103210213032102130321021303210213061203210425372302130))).map Grid.toRows)
private def box12112_15_gram637_run0 : Option (Grid 12) := box12112_15_gram637_run0Rows.map Grid.ofRows
private theorem box12112_15_gram637_run0_eq : (box12112_15_gram575_right.bind (run row12112Orientation.signs 18 0x927132107283213042103210213032102130321021303210213061203210425372302130)) = box12112_15_gram637_run0 := by decide +kernel

private theorem box12112_15_gram637_run : box12112_15_gram575_right.bind (run row12112Orientation.signs 18 0x927132107283213042103210213032102130321021303210213061203210425372302130) = box12112_15_gram637_run0 :=
  box12112_15_gram637_run0_eq

private def box12112_15_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram637_run0 0 0 3 6 (63323387106319) false).map Grid.toRows)
private def box12112_15_gram637_left : Option (Grid 12) := box12112_15_gram637_leftRows.map Grid.ofRows
private theorem box12112_15_gram637_left_eq : splitChild? row12112Orientation.signs box12112_15_gram637_run0 0 0 3 6 (63323387106319) false = box12112_15_gram637_left := by decide +kernel

private def box12112_15_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram637_run0 0 0 3 6 (63323387106319) true).map Grid.toRows)
private def box12112_15_gram637_right : Option (Grid 12) := box12112_15_gram637_rightRows.map Grid.ofRows
private theorem box12112_15_gram637_right_eq : splitChild? row12112Orientation.signs box12112_15_gram637_run0 0 0 3 6 (63323387106319) true = box12112_15_gram637_right := by decide +kernel

private def box12112_15_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram637_left.bind (run row12112Orientation.signs 6 0x513251205063936265326032))).map Grid.toRows)
private def box12112_15_gram638_run0 : Option (Grid 12) := box12112_15_gram638_run0Rows.map Grid.ofRows
private theorem box12112_15_gram638_run0_eq : (box12112_15_gram637_left.bind (run row12112Orientation.signs 6 0x513251205063936265326032)) = box12112_15_gram638_run0 := by decide +kernel

private theorem box12112_15_gram638_run : box12112_15_gram637_left.bind (run row12112Orientation.signs 6 0x513251205063936265326032) = box12112_15_gram638_run0 :=
  box12112_15_gram638_run0_eq

private def box12112_15_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram638_run0 0 0 2 8 (-67952274218334) false).map Grid.toRows)
private def box12112_15_gram638_left : Option (Grid 12) := box12112_15_gram638_leftRows.map Grid.ofRows
private theorem box12112_15_gram638_left_eq : splitChild? row12112Orientation.signs box12112_15_gram638_run0 0 0 2 8 (-67952274218334) false = box12112_15_gram638_left := by decide +kernel

private def box12112_15_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram638_run0 0 0 2 8 (-67952274218334) true).map Grid.toRows)
private def box12112_15_gram638_right : Option (Grid 12) := box12112_15_gram638_rightRows.map Grid.ofRows
private theorem box12112_15_gram638_right_eq : splitChild? row12112Orientation.signs box12112_15_gram638_run0 0 0 2 8 (-67952274218334) true = box12112_15_gram638_right := by decide +kernel

private def box12112_15_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram638_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_15_gram639_run0 : Option (Grid 12) := box12112_15_gram639_run0Rows.map Grid.ofRows
private theorem box12112_15_gram639_run0_eq : (box12112_15_gram638_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_15_gram639_run0 := by decide +kernel

private theorem box12112_15_gram639_run : box12112_15_gram638_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_15_gram639_run0 :=
  box12112_15_gram639_run0_eq

private def box12112_15_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram639_run0 0 0 3 6 (39420056558376) false).map Grid.toRows)
private def box12112_15_gram639_left : Option (Grid 12) := box12112_15_gram639_leftRows.map Grid.ofRows
private theorem box12112_15_gram639_left_eq : splitChild? row12112Orientation.signs box12112_15_gram639_run0 0 0 3 6 (39420056558376) false = box12112_15_gram639_left := by decide +kernel

private def box12112_15_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram639_run0 0 0 3 6 (39420056558376) true).map Grid.toRows)
private def box12112_15_gram639_right : Option (Grid 12) := box12112_15_gram639_rightRows.map Grid.ofRows
private theorem box12112_15_gram639_right_eq : splitChild? row12112Orientation.signs box12112_15_gram639_run0 0 0 3 6 (39420056558376) true = box12112_15_gram639_right := by decide +kernel

private def box12112_15_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram639_left.bind (run row12112Orientation.signs 4 0x9163b16261326130))).map Grid.toRows)
private def box12112_15_gram640_run0 : Option (Grid 12) := box12112_15_gram640_run0Rows.map Grid.ofRows
private theorem box12112_15_gram640_run0_eq : (box12112_15_gram639_left.bind (run row12112Orientation.signs 4 0x9163b16261326130)) = box12112_15_gram640_run0 := by decide +kernel

private theorem box12112_15_gram640_run : box12112_15_gram639_left.bind (run row12112Orientation.signs 4 0x9163b16261326130) = box12112_15_gram640_run0 :=
  box12112_15_gram640_run0_eq

private def box12112_15_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram640_run0 0 0 2 8 (-91084123580941) false).map Grid.toRows)
private def box12112_15_gram640_left : Option (Grid 12) := box12112_15_gram640_leftRows.map Grid.ofRows
private theorem box12112_15_gram640_left_eq : splitChild? row12112Orientation.signs box12112_15_gram640_run0 0 0 2 8 (-91084123580941) false = box12112_15_gram640_left := by decide +kernel

private def box12112_15_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram640_run0 0 0 2 8 (-91084123580941) true).map Grid.toRows)
private def box12112_15_gram640_right : Option (Grid 12) := box12112_15_gram640_rightRows.map Grid.ofRows
private theorem box12112_15_gram640_right_eq : splitChild? row12112Orientation.signs box12112_15_gram640_run0 0 0 2 8 (-91084123580941) true = box12112_15_gram640_right := by decide +kernel

private def box12112_15_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram640_left.bind (run row12112Orientation.signs 2 0x72838132))).map Grid.toRows)
private def box12112_15_gram641_run0 : Option (Grid 12) := box12112_15_gram641_run0Rows.map Grid.ofRows
private theorem box12112_15_gram641_run0_eq : (box12112_15_gram640_left.bind (run row12112Orientation.signs 2 0x72838132)) = box12112_15_gram641_run0 := by decide +kernel

private theorem box12112_15_gram641_run : box12112_15_gram640_left.bind (run row12112Orientation.signs 2 0x72838132) = box12112_15_gram641_run0 :=
  box12112_15_gram641_run0_eq

private def box12112_15_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram641_run0 0 0 3 6 (27468391284405) false).map Grid.toRows)
private def box12112_15_gram641_left : Option (Grid 12) := box12112_15_gram641_leftRows.map Grid.ofRows
private theorem box12112_15_gram641_left_eq : splitChild? row12112Orientation.signs box12112_15_gram641_run0 0 0 3 6 (27468391284405) false = box12112_15_gram641_left := by decide +kernel

private def box12112_15_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram641_run0 0 0 3 6 (27468391284405) true).map Grid.toRows)
private def box12112_15_gram641_right : Option (Grid 12) := box12112_15_gram641_rightRows.map Grid.ofRows
private theorem box12112_15_gram641_right_eq : splitChild? row12112Orientation.signs box12112_15_gram641_run0 0 0 3 6 (27468391284405) true = box12112_15_gram641_right := by decide +kernel

private def box12112_15_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram641_left.bind (run row12112Orientation.signs 10 0x9071706376839183867393629062863261326032))).map Grid.toRows)
private def box12112_15_gram642_run0 : Option (Grid 12) := box12112_15_gram642_run0Rows.map Grid.ofRows
private theorem box12112_15_gram642_run0_eq : (box12112_15_gram641_left.bind (run row12112Orientation.signs 10 0x9071706376839183867393629062863261326032)) = box12112_15_gram642_run0 := by decide +kernel

private theorem box12112_15_gram642_run : box12112_15_gram641_left.bind (run row12112Orientation.signs 10 0x9071706376839183867393629062863261326032) = box12112_15_gram642_run0 :=
  box12112_15_gram642_run0_eq

private def box12112_15_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram642_run0 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram642_left : Option (Grid 12) := box12112_15_gram642_leftRows.map Grid.ofRows
private theorem box12112_15_gram642_left_eq : splitChild? row12112Orientation.signs box12112_15_gram642_run0 0 0 2 8 (-102650048262245) false = box12112_15_gram642_left := by decide +kernel

private def box12112_15_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram642_run0 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram642_right : Option (Grid 12) := box12112_15_gram642_rightRows.map Grid.ofRows
private theorem box12112_15_gram642_right_eq : splitChild? row12112Orientation.signs box12112_15_gram642_run0 0 0 2 8 (-102650048262245) true = box12112_15_gram642_right := by decide +kernel

private def box12112_15_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram642_left.bind (run row12112Orientation.signs 13 0x8196819391838163869293829362927192867283863281328690))).map Grid.toRows)
private def box12112_15_gram643_run0 : Option (Grid 12) := box12112_15_gram643_run0Rows.map Grid.ofRows
private theorem box12112_15_gram643_run0_eq : (box12112_15_gram642_left.bind (run row12112Orientation.signs 13 0x8196819391838163869293829362927192867283863281328690)) = box12112_15_gram643_run0 := by decide +kernel

private theorem box12112_15_gram643_run : box12112_15_gram642_left.bind (run row12112Orientation.signs 13 0x8196819391838163869293829362927192867283863281328690) = box12112_15_gram643_run0 :=
  box12112_15_gram643_run0_eq

def box12112_15_gram643 : Tree 12 := .close 13 0x8196819391838163869293829362927192867283863281328690
private theorem box12112_15_gram643_checked : box12112_15_gram643.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram642_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram643_run (by decide +kernel)

private def box12112_15_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram642_right.bind (run row12112Orientation.signs 2 0x76838690))).map Grid.toRows)
private def box12112_15_gram644_run0 : Option (Grid 12) := box12112_15_gram644_run0Rows.map Grid.ofRows
private theorem box12112_15_gram644_run0_eq : (box12112_15_gram642_right.bind (run row12112Orientation.signs 2 0x76838690)) = box12112_15_gram644_run0 := by decide +kernel

private theorem box12112_15_gram644_run : box12112_15_gram642_right.bind (run row12112Orientation.signs 2 0x76838690) = box12112_15_gram644_run0 :=
  box12112_15_gram644_run0_eq

private def box12112_15_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram644_run0 0 0 2 3 (93534028819316) false).map Grid.toRows)
private def box12112_15_gram644_left : Option (Grid 12) := box12112_15_gram644_leftRows.map Grid.ofRows
private theorem box12112_15_gram644_left_eq : splitChild? row12112Orientation.signs box12112_15_gram644_run0 0 0 2 3 (93534028819316) false = box12112_15_gram644_left := by decide +kernel

private def box12112_15_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram644_run0 0 0 2 3 (93534028819316) true).map Grid.toRows)
private def box12112_15_gram644_right : Option (Grid 12) := box12112_15_gram644_rightRows.map Grid.ofRows
private theorem box12112_15_gram644_right_eq : splitChild? row12112Orientation.signs box12112_15_gram644_run0 0 0 2 3 (93534028819316) true = box12112_15_gram644_right := by decide +kernel

private def box12112_15_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram644_left.bind (run row12112Orientation.signs 21 0xb1a5a194b563a982b372b17271329271a251b276a1947683728391837263658253825182936286328132))).map Grid.toRows)
private def box12112_15_gram645_run0 : Option (Grid 12) := box12112_15_gram645_run0Rows.map Grid.ofRows
private theorem box12112_15_gram645_run0_eq : (box12112_15_gram644_left.bind (run row12112Orientation.signs 21 0xb1a5a194b563a982b372b17271329271a251b276a1947683728391837263658253825182936286328132)) = box12112_15_gram645_run0 := by decide +kernel

private theorem box12112_15_gram645_run : box12112_15_gram644_left.bind (run row12112Orientation.signs 21 0xb1a5a194b563a982b372b17271329271a251b276a1947683728391837263658253825182936286328132) = box12112_15_gram645_run0 :=
  box12112_15_gram645_run0_eq

def box12112_15_gram645 : Tree 12 := .close 21 0xb1a5a194b563a982b372b17271329271a251b276a1947683728391837263658253825182936286328132
private theorem box12112_15_gram645_checked : box12112_15_gram645.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram644_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram645_run (by decide +kernel)

private def box12112_15_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram644_right.bind (run row12112Orientation.signs 18 0x619881969183936281326132927186902130321092868163806390628632613260322130))).map Grid.toRows)
private def box12112_15_gram646_run0 : Option (Grid 12) := box12112_15_gram646_run0Rows.map Grid.ofRows
private theorem box12112_15_gram646_run0_eq : (box12112_15_gram644_right.bind (run row12112Orientation.signs 18 0x619881969183936281326132927186902130321092868163806390628632613260322130)) = box12112_15_gram646_run0 := by decide +kernel

private theorem box12112_15_gram646_run : box12112_15_gram644_right.bind (run row12112Orientation.signs 18 0x619881969183936281326132927186902130321092868163806390628632613260322130) = box12112_15_gram646_run0 :=
  box12112_15_gram646_run0_eq

def box12112_15_gram646 : Tree 12 := .close 18 0x619881969183936281326132927186902130321092868163806390628632613260322130
private theorem box12112_15_gram646_checked : box12112_15_gram646.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram644_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram646_run (by decide +kernel)

def box12112_15_gram644 : Tree 12 := .split 2 0x76838690 2 3 (93534028819316) box12112_15_gram645 box12112_15_gram646
private theorem box12112_15_gram644_checked : box12112_15_gram644.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram642_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram644_run box12112_15_gram644_left_eq box12112_15_gram644_right_eq box12112_15_gram645_checked box12112_15_gram646_checked

def box12112_15_gram642 : Tree 12 := .split 10 0x9071706376839183867393629062863261326032 2 8 (-102650048262245) box12112_15_gram643 box12112_15_gram644
private theorem box12112_15_gram642_checked : box12112_15_gram642.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram641_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram642_run box12112_15_gram642_left_eq box12112_15_gram642_right_eq box12112_15_gram643_checked box12112_15_gram644_checked

private def box12112_15_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram641_right.bind (run row12112Orientation.signs 11 0x86909071706393629271768391839362906286526032))).map Grid.toRows)
private def box12112_15_gram647_run0 : Option (Grid 12) := box12112_15_gram647_run0Rows.map Grid.ofRows
private theorem box12112_15_gram647_run0_eq : (box12112_15_gram641_right.bind (run row12112Orientation.signs 11 0x86909071706393629271768391839362906286526032)) = box12112_15_gram647_run0 := by decide +kernel

private theorem box12112_15_gram647_run : box12112_15_gram641_right.bind (run row12112Orientation.signs 11 0x86909071706393629271768391839362906286526032) = box12112_15_gram647_run0 :=
  box12112_15_gram647_run0_eq

private def box12112_15_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram647_run0 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram647_left : Option (Grid 12) := box12112_15_gram647_leftRows.map Grid.ofRows
private theorem box12112_15_gram647_left_eq : splitChild? row12112Orientation.signs box12112_15_gram647_run0 0 0 2 8 (-102650048262245) false = box12112_15_gram647_left := by decide +kernel

private def box12112_15_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram647_run0 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram647_right : Option (Grid 12) := box12112_15_gram647_rightRows.map Grid.ofRows
private theorem box12112_15_gram647_right_eq : splitChild? row12112Orientation.signs box12112_15_gram647_run0 0 0 2 8 (-102650048262245) true = box12112_15_gram647_right := by decide +kernel

private def box12112_15_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram647_left.bind (run row12112Orientation.signs 13 0x6194643043914031918393624391927192867283918386328132))).map Grid.toRows)
private def box12112_15_gram648_run0 : Option (Grid 12) := box12112_15_gram648_run0Rows.map Grid.ofRows
private theorem box12112_15_gram648_run0_eq : (box12112_15_gram647_left.bind (run row12112Orientation.signs 13 0x6194643043914031918393624391927192867283918386328132)) = box12112_15_gram648_run0 := by decide +kernel

private theorem box12112_15_gram648_run : box12112_15_gram647_left.bind (run row12112Orientation.signs 13 0x6194643043914031918393624391927192867283918386328132) = box12112_15_gram648_run0 :=
  box12112_15_gram648_run0_eq

def box12112_15_gram648 : Tree 12 := .close 13 0x6194643043914031918393624391927192867283918386328132
private theorem box12112_15_gram648_checked : box12112_15_gram648.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram647_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram648_run (by decide +kernel)

private def box12112_15_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram647_right.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_15_gram649_run0 : Option (Grid 12) := box12112_15_gram649_run0Rows.map Grid.ofRows
private theorem box12112_15_gram649_run0_eq : (box12112_15_gram647_right.bind (run row12112Orientation.signs 1 0x7683)) = box12112_15_gram649_run0 := by decide +kernel

private theorem box12112_15_gram649_run : box12112_15_gram647_right.bind (run row12112Orientation.signs 1 0x7683) = box12112_15_gram649_run0 :=
  box12112_15_gram649_run0_eq

private def box12112_15_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram649_run0 0 0 2 3 (93534028819316) false).map Grid.toRows)
private def box12112_15_gram649_left : Option (Grid 12) := box12112_15_gram649_leftRows.map Grid.ofRows
private theorem box12112_15_gram649_left_eq : splitChild? row12112Orientation.signs box12112_15_gram649_run0 0 0 2 3 (93534028819316) false = box12112_15_gram649_left := by decide +kernel

private def box12112_15_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram649_run0 0 0 2 3 (93534028819316) true).map Grid.toRows)
private def box12112_15_gram649_right : Option (Grid 12) := box12112_15_gram649_rightRows.map Grid.ofRows
private theorem box12112_15_gram649_right_eq : splitChild? row12112Orientation.signs box12112_15_gram649_run0 0 0 2 3 (93534028819316) true = box12112_15_gram649_right := by decide +kernel

private def box12112_15_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram649_left.bind (run row12112Orientation.signs 19 0xb1a5a194b563b372b172b2767683728391837183726365825382518293628632653281325132))).map Grid.toRows)
private def box12112_15_gram650_run0 : Option (Grid 12) := box12112_15_gram650_run0Rows.map Grid.ofRows
private theorem box12112_15_gram650_run0_eq : (box12112_15_gram649_left.bind (run row12112Orientation.signs 19 0xb1a5a194b563b372b172b2767683728391837183726365825382518293628632653281325132)) = box12112_15_gram650_run0 := by decide +kernel

private theorem box12112_15_gram650_run : box12112_15_gram649_left.bind (run row12112Orientation.signs 19 0xb1a5a194b563b372b172b2767683728391837183726365825382518293628632653281325132) = box12112_15_gram650_run0 :=
  box12112_15_gram650_run0_eq

def box12112_15_gram650 : Tree 12 := .close 19 0xb1a5a194b563b372b172b2767683728391837183726365825382518293628632653281325132
private theorem box12112_15_gram650_checked : box12112_15_gram650.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram649_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram650_run (by decide +kernel)

private def box12112_15_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram649_right.bind (run row12112Orientation.signs 32 0xb241b4214210b1a5b563b263406365825182b372b17286326532b432813251326032425140314321213042103210b37676837283b263726381638632763251324391425121303210b376a19476837283918386328132613251322130))).map Grid.toRows)
private def box12112_15_gram651_run0 : Option (Grid 12) := box12112_15_gram651_run0Rows.map Grid.ofRows
private theorem box12112_15_gram651_run0_eq : (box12112_15_gram649_right.bind (run row12112Orientation.signs 32 0xb241b4214210b1a5b563b263406365825182b372b17286326532b432813251326032425140314321213042103210b37676837283b263726381638632763251324391425121303210b376a19476837283918386328132613251322130)) = box12112_15_gram651_run0 := by decide +kernel

private def box12112_15_gram651_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram651_run0.bind (run row12112Orientation.signs 14 0xb241b4214210b1a5b563b263406365825182b372b17286326532b432))).map Grid.toRows)
private def box12112_15_gram651_run32 : Option (Grid 12) := box12112_15_gram651_run32Rows.map Grid.ofRows
private theorem box12112_15_gram651_run32_eq : (box12112_15_gram651_run0.bind (run row12112Orientation.signs 14 0xb241b4214210b1a5b563b263406365825182b372b17286326532b432)) = box12112_15_gram651_run32 := by decide +kernel

private theorem box12112_15_gram651_run : box12112_15_gram649_right.bind (run row12112Orientation.signs 46 0xb241b4214210b1a5b563b263406365825182b372b17286326532b432813251326032425140314321213042103210b37676837283b263726381638632763251324391425121303210b376a19476837283918386328132613251322130) = box12112_15_gram651_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb241b4214210b1a5b563b263406365825182b372b17286326532b432813251326032425140314321213042103210b37676837283b263726381638632763251324391425121303210b376a19476837283918386328132613251322130 box12112_15_gram651_run0_eq (box12112_15_gram651_run32_eq)

def box12112_15_gram651 : Tree 12 := .close 46 0xb241b4214210b1a5b563b263406365825182b372b17286326532b432813251326032425140314321213042103210b37676837283b263726381638632763251324391425121303210b376a19476837283918386328132613251322130
private theorem box12112_15_gram651_checked : box12112_15_gram651.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram649_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram651_run (by decide +kernel)

def box12112_15_gram649 : Tree 12 := .split 1 0x7683 2 3 (93534028819316) box12112_15_gram650 box12112_15_gram651
private theorem box12112_15_gram649_checked : box12112_15_gram649.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram647_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram649_run box12112_15_gram649_left_eq box12112_15_gram649_right_eq box12112_15_gram650_checked box12112_15_gram651_checked

def box12112_15_gram647 : Tree 12 := .split 11 0x86909071706393629271768391839362906286526032 2 8 (-102650048262245) box12112_15_gram648 box12112_15_gram649
private theorem box12112_15_gram647_checked : box12112_15_gram647.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram641_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram647_run box12112_15_gram647_left_eq box12112_15_gram647_right_eq box12112_15_gram648_checked box12112_15_gram649_checked

def box12112_15_gram641 : Tree 12 := .split 2 0x72838132 3 6 (27468391284405) box12112_15_gram642 box12112_15_gram647
private theorem box12112_15_gram641_checked : box12112_15_gram641.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram640_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram641_run box12112_15_gram641_left_eq box12112_15_gram641_right_eq box12112_15_gram642_checked box12112_15_gram647_checked

private def box12112_15_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram640_right.bind (run row12112Orientation.signs 12 0xb263b37286328673b2637632728372314285718391828132))).map Grid.toRows)
private def box12112_15_gram652_run0 : Option (Grid 12) := box12112_15_gram652_run0Rows.map Grid.ofRows
private theorem box12112_15_gram652_run0_eq : (box12112_15_gram640_right.bind (run row12112Orientation.signs 12 0xb263b37286328673b2637632728372314285718391828132)) = box12112_15_gram652_run0 := by decide +kernel

private theorem box12112_15_gram652_run : box12112_15_gram640_right.bind (run row12112Orientation.signs 12 0xb263b37286328673b2637632728372314285718391828132) = box12112_15_gram652_run0 :=
  box12112_15_gram652_run0_eq

private def box12112_15_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram652_run0 0 0 3 6 (27468391284405) false).map Grid.toRows)
private def box12112_15_gram652_left : Option (Grid 12) := box12112_15_gram652_leftRows.map Grid.ofRows
private theorem box12112_15_gram652_left_eq : splitChild? row12112Orientation.signs box12112_15_gram652_run0 0 0 3 6 (27468391284405) false = box12112_15_gram652_left := by decide +kernel

private def box12112_15_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram652_run0 0 0 3 6 (27468391284405) true).map Grid.toRows)
private def box12112_15_gram652_right : Option (Grid 12) := box12112_15_gram652_rightRows.map Grid.ofRows
private theorem box12112_15_gram652_right_eq : splitChild? row12112Orientation.signs box12112_15_gram652_run0 0 0 3 6 (27468391284405) true = box12112_15_gram652_right := by decide +kernel

private def box12112_15_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram652_left.bind (run row12112Orientation.signs 32 0xb387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37265326132))).map Grid.toRows)
private def box12112_15_gram653_run0 : Option (Grid 12) := box12112_15_gram653_run0Rows.map Grid.ofRows
private theorem box12112_15_gram653_run0_eq : (box12112_15_gram652_left.bind (run row12112Orientation.signs 32 0xb387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37265326132)) = box12112_15_gram653_run0 := by decide +kernel

private def box12112_15_gram653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram653_run0.bind (run row12112Orientation.signs 2 0xb387b873))).map Grid.toRows)
private def box12112_15_gram653_run32 : Option (Grid 12) := box12112_15_gram653_run32Rows.map Grid.ofRows
private theorem box12112_15_gram653_run32_eq : (box12112_15_gram653_run0.bind (run row12112Orientation.signs 2 0xb387b873)) = box12112_15_gram653_run32 := by decide +kernel

private theorem box12112_15_gram653_run : box12112_15_gram652_left.bind (run row12112Orientation.signs 34 0xb387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37265326132) = box12112_15_gram653_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37265326132 box12112_15_gram653_run0_eq (box12112_15_gram653_run32_eq)

private def box12112_15_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram653_run32 0 0 2 8 (-79518198899638) false).map Grid.toRows)
private def box12112_15_gram653_left : Option (Grid 12) := box12112_15_gram653_leftRows.map Grid.ofRows
private theorem box12112_15_gram653_left_eq : splitChild? row12112Orientation.signs box12112_15_gram653_run32 0 0 2 8 (-79518198899638) false = box12112_15_gram653_left := by decide +kernel

private def box12112_15_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram653_run32 0 0 2 8 (-79518198899638) true).map Grid.toRows)
private def box12112_15_gram653_right : Option (Grid 12) := box12112_15_gram653_rightRows.map Grid.ofRows
private theorem box12112_15_gram653_right_eq : splitChild? row12112Orientation.signs box12112_15_gram653_run32 0 0 2 8 (-79518198899638) true = box12112_15_gram653_right := by decide +kernel

private def box12112_15_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram653_left.bind (run row12112Orientation.signs 16 0xb273b263b37272b1b321b1a5a19472837183b5636582538291825182b1328132))).map Grid.toRows)
private def box12112_15_gram654_run0 : Option (Grid 12) := box12112_15_gram654_run0Rows.map Grid.ofRows
private theorem box12112_15_gram654_run0_eq : (box12112_15_gram653_left.bind (run row12112Orientation.signs 16 0xb273b263b37272b1b321b1a5a19472837183b5636582538291825182b1328132)) = box12112_15_gram654_run0 := by decide +kernel

private theorem box12112_15_gram654_run : box12112_15_gram653_left.bind (run row12112Orientation.signs 16 0xb273b263b37272b1b321b1a5a19472837183b5636582538291825182b1328132) = box12112_15_gram654_run0 :=
  box12112_15_gram654_run0_eq

def box12112_15_gram654 : Tree 12 := .close 16 0xb273b263b37272b1b321b1a5a19472837183b5636582538291825182b1328132
private theorem box12112_15_gram654_checked : box12112_15_gram654.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram653_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram654_run (by decide +kernel)

private def box12112_15_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram653_right.bind (run row12112Orientation.signs 22 0x845242b184615461425151ba54969586a186a8b5b1a5a194b863b563a65365825382918251828632b1328132))).map Grid.toRows)
private def box12112_15_gram655_run0 : Option (Grid 12) := box12112_15_gram655_run0Rows.map Grid.ofRows
private theorem box12112_15_gram655_run0_eq : (box12112_15_gram653_right.bind (run row12112Orientation.signs 22 0x845242b184615461425151ba54969586a186a8b5b1a5a194b863b563a65365825382918251828632b1328132)) = box12112_15_gram655_run0 := by decide +kernel

private theorem box12112_15_gram655_run : box12112_15_gram653_right.bind (run row12112Orientation.signs 22 0x845242b184615461425151ba54969586a186a8b5b1a5a194b863b563a65365825382918251828632b1328132) = box12112_15_gram655_run0 :=
  box12112_15_gram655_run0_eq

def box12112_15_gram655 : Tree 12 := .close 22 0x845242b184615461425151ba54969586a186a8b5b1a5a194b863b563a65365825382918251828632b1328132
private theorem box12112_15_gram655_checked : box12112_15_gram655.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram653_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram655_run (by decide +kernel)

def box12112_15_gram653 : Tree 12 := .split 34 0xb387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37265326132 2 8 (-79518198899638) box12112_15_gram654 box12112_15_gram655
private theorem box12112_15_gram653_checked : box12112_15_gram653.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram652_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram653_run box12112_15_gram653_left_eq box12112_15_gram653_right_eq box12112_15_gram654_checked box12112_15_gram655_checked

private def box12112_15_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram652_right.bind (run row12112Orientation.signs 31 0x619464816480403143b24210403143b2b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8638063b37286326132))).map Grid.toRows)
private def box12112_15_gram656_run0 : Option (Grid 12) := box12112_15_gram656_run0Rows.map Grid.ofRows
private theorem box12112_15_gram656_run0_eq : (box12112_15_gram652_right.bind (run row12112Orientation.signs 31 0x619464816480403143b24210403143b2b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8638063b37286326132)) = box12112_15_gram656_run0 := by decide +kernel

private theorem box12112_15_gram656_run : box12112_15_gram652_right.bind (run row12112Orientation.signs 31 0x619464816480403143b24210403143b2b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8638063b37286326132) = box12112_15_gram656_run0 :=
  box12112_15_gram656_run0_eq

def box12112_15_gram656 : Tree 12 := .close 31 0x619464816480403143b24210403143b2b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8638063b37286326132
private theorem box12112_15_gram656_checked : box12112_15_gram656.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram652_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram656_run (by decide +kernel)

def box12112_15_gram652 : Tree 12 := .split 12 0xb263b37286328673b2637632728372314285718391828132 3 6 (27468391284405) box12112_15_gram653 box12112_15_gram656
private theorem box12112_15_gram652_checked : box12112_15_gram652.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram640_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram652_run box12112_15_gram652_left_eq box12112_15_gram652_right_eq box12112_15_gram653_checked box12112_15_gram656_checked

def box12112_15_gram640 : Tree 12 := .split 4 0x9163b16261326130 2 8 (-91084123580941) box12112_15_gram641 box12112_15_gram652
private theorem box12112_15_gram640_checked : box12112_15_gram640.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram639_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram640_run box12112_15_gram640_left_eq box12112_15_gram640_right_eq box12112_15_gram641_checked box12112_15_gram652_checked

private def box12112_15_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram639_right.bind (run row12112Orientation.signs 7 0xb1609163b0639362865261326130))).map Grid.toRows)
private def box12112_15_gram657_run0 : Option (Grid 12) := box12112_15_gram657_run0Rows.map Grid.ofRows
private theorem box12112_15_gram657_run0_eq : (box12112_15_gram639_right.bind (run row12112Orientation.signs 7 0xb1609163b0639362865261326130)) = box12112_15_gram657_run0 := by decide +kernel

private theorem box12112_15_gram657_run : box12112_15_gram639_right.bind (run row12112Orientation.signs 7 0xb1609163b0639362865261326130) = box12112_15_gram657_run0 :=
  box12112_15_gram657_run0_eq

private def box12112_15_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram657_run0 0 0 2 8 (-91084123580941) false).map Grid.toRows)
private def box12112_15_gram657_left : Option (Grid 12) := box12112_15_gram657_leftRows.map Grid.ofRows
private theorem box12112_15_gram657_left_eq : splitChild? row12112Orientation.signs box12112_15_gram657_run0 0 0 2 8 (-91084123580941) false = box12112_15_gram657_left := by decide +kernel

private def box12112_15_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram657_run0 0 0 2 8 (-91084123580941) true).map Grid.toRows)
private def box12112_15_gram657_right : Option (Grid 12) := box12112_15_gram657_rightRows.map Grid.ofRows
private theorem box12112_15_gram657_right_eq : splitChild? row12112Orientation.signs box12112_15_gram657_run0 0 0 2 8 (-91084123580941) true = box12112_15_gram657_right := by decide +kernel

private def box12112_15_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram657_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_15_gram658_run0 : Option (Grid 12) := box12112_15_gram658_run0Rows.map Grid.ofRows
private theorem box12112_15_gram658_run0_eq : (box12112_15_gram657_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_15_gram658_run0 := by decide +kernel

private theorem box12112_15_gram658_run : box12112_15_gram657_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_15_gram658_run0 :=
  box12112_15_gram658_run0_eq

private def box12112_15_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram658_run0 0 0 3 6 (51371721832347) false).map Grid.toRows)
private def box12112_15_gram658_left : Option (Grid 12) := box12112_15_gram658_leftRows.map Grid.ofRows
private theorem box12112_15_gram658_left_eq : splitChild? row12112Orientation.signs box12112_15_gram658_run0 0 0 3 6 (51371721832347) false = box12112_15_gram658_left := by decide +kernel

private def box12112_15_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram658_run0 0 0 3 6 (51371721832347) true).map Grid.toRows)
private def box12112_15_gram658_right : Option (Grid 12) := box12112_15_gram658_rightRows.map Grid.ofRows
private theorem box12112_15_gram658_right_eq : splitChild? row12112Orientation.signs box12112_15_gram658_run0 0 0 3 6 (51371721832347) true = box12112_15_gram658_right := by decide +kernel

private def box12112_15_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram658_left.bind (run row12112Orientation.signs 5 0x70637683936290626032))).map Grid.toRows)
private def box12112_15_gram659_run0 : Option (Grid 12) := box12112_15_gram659_run0Rows.map Grid.ofRows
private theorem box12112_15_gram659_run0_eq : (box12112_15_gram658_left.bind (run row12112Orientation.signs 5 0x70637683936290626032)) = box12112_15_gram659_run0 := by decide +kernel

private theorem box12112_15_gram659_run : box12112_15_gram658_left.bind (run row12112Orientation.signs 5 0x70637683936290626032) = box12112_15_gram659_run0 :=
  box12112_15_gram659_run0_eq

private def box12112_15_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram659_run0 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram659_left : Option (Grid 12) := box12112_15_gram659_leftRows.map Grid.ofRows
private theorem box12112_15_gram659_left_eq : splitChild? row12112Orientation.signs box12112_15_gram659_run0 0 0 2 8 (-102650048262245) false = box12112_15_gram659_left := by decide +kernel

private def box12112_15_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram659_run0 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram659_right : Option (Grid 12) := box12112_15_gram659_rightRows.map Grid.ofRows
private theorem box12112_15_gram659_right_eq : splitChild? row12112Orientation.signs box12112_15_gram659_run0 0 0 2 8 (-102650048262245) true = box12112_15_gram659_right := by decide +kernel

private def box12112_15_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram659_left.bind (run row12112Orientation.signs 10 0x6194643040314321439193629271728391838132))).map Grid.toRows)
private def box12112_15_gram660_run0 : Option (Grid 12) := box12112_15_gram660_run0Rows.map Grid.ofRows
private theorem box12112_15_gram660_run0_eq : (box12112_15_gram659_left.bind (run row12112Orientation.signs 10 0x6194643040314321439193629271728391838132)) = box12112_15_gram660_run0 := by decide +kernel

private theorem box12112_15_gram660_run : box12112_15_gram659_left.bind (run row12112Orientation.signs 10 0x6194643040314321439193629271728391838132) = box12112_15_gram660_run0 :=
  box12112_15_gram660_run0_eq

def box12112_15_gram660 : Tree 12 := .close 10 0x6194643040314321439193629271728391838132
private theorem box12112_15_gram660_checked : box12112_15_gram660.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram659_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram660_run (by decide +kernel)

private def box12112_15_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram659_right.bind (run row12112Orientation.signs 3 0x768386909071))).map Grid.toRows)
private def box12112_15_gram661_run0 : Option (Grid 12) := box12112_15_gram661_run0Rows.map Grid.ofRows
private theorem box12112_15_gram661_run0_eq : (box12112_15_gram659_right.bind (run row12112Orientation.signs 3 0x768386909071)) = box12112_15_gram661_run0 := by decide +kernel

private theorem box12112_15_gram661_run : box12112_15_gram659_right.bind (run row12112Orientation.signs 3 0x768386909071) = box12112_15_gram661_run0 :=
  box12112_15_gram661_run0_eq

private def box12112_15_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram661_run0 0 0 2 3 (93534028819316) false).map Grid.toRows)
private def box12112_15_gram661_left : Option (Grid 12) := box12112_15_gram661_leftRows.map Grid.ofRows
private theorem box12112_15_gram661_left_eq : splitChild? row12112Orientation.signs box12112_15_gram661_run0 0 0 2 3 (93534028819316) false = box12112_15_gram661_left := by decide +kernel

private def box12112_15_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram661_run0 0 0 2 3 (93534028819316) true).map Grid.toRows)
private def box12112_15_gram661_right : Option (Grid 12) := box12112_15_gram661_rightRows.map Grid.ofRows
private theorem box12112_15_gram661_right_eq : splitChild? row12112Orientation.signs box12112_15_gram661_run0 0 0 2 3 (93534028819316) true = box12112_15_gram661_right := by decide +kernel

private def box12112_15_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram661_left.bind (run row12112Orientation.signs 17 0xb1a5a194b563b372b17265327132b276768372837263538251829162863281326132))).map Grid.toRows)
private def box12112_15_gram662_run0 : Option (Grid 12) := box12112_15_gram662_run0Rows.map Grid.ofRows
private theorem box12112_15_gram662_run0_eq : (box12112_15_gram661_left.bind (run row12112Orientation.signs 17 0xb1a5a194b563b372b17265327132b276768372837263538251829162863281326132)) = box12112_15_gram662_run0 := by decide +kernel

private theorem box12112_15_gram662_run : box12112_15_gram661_left.bind (run row12112Orientation.signs 17 0xb1a5a194b563b372b17265327132b276768372837263538251829162863281326132) = box12112_15_gram662_run0 :=
  box12112_15_gram662_run0_eq

def box12112_15_gram662 : Tree 12 := .close 17 0xb1a5a194b563b372b17265327132b276768372837263538251829162863281326132
private theorem box12112_15_gram662_checked : box12112_15_gram662.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram661_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram662_run (by decide +kernel)

private def box12112_15_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram661_right.bind (run row12112Orientation.signs 28 0x9641643043106194918340639362643281326132425140314321421081638632513260324391425121303210936291626132513292712130))).map Grid.toRows)
private def box12112_15_gram663_run0 : Option (Grid 12) := box12112_15_gram663_run0Rows.map Grid.ofRows
private theorem box12112_15_gram663_run0_eq : (box12112_15_gram661_right.bind (run row12112Orientation.signs 28 0x9641643043106194918340639362643281326132425140314321421081638632513260324391425121303210936291626132513292712130)) = box12112_15_gram663_run0 := by decide +kernel

private theorem box12112_15_gram663_run : box12112_15_gram661_right.bind (run row12112Orientation.signs 28 0x9641643043106194918340639362643281326132425140314321421081638632513260324391425121303210936291626132513292712130) = box12112_15_gram663_run0 :=
  box12112_15_gram663_run0_eq

def box12112_15_gram663 : Tree 12 := .close 28 0x9641643043106194918340639362643281326132425140314321421081638632513260324391425121303210936291626132513292712130
private theorem box12112_15_gram663_checked : box12112_15_gram663.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram661_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram663_run (by decide +kernel)

def box12112_15_gram661 : Tree 12 := .split 3 0x768386909071 2 3 (93534028819316) box12112_15_gram662 box12112_15_gram663
private theorem box12112_15_gram661_checked : box12112_15_gram661.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram659_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram661_run box12112_15_gram661_left_eq box12112_15_gram661_right_eq box12112_15_gram662_checked box12112_15_gram663_checked

def box12112_15_gram659 : Tree 12 := .split 5 0x70637683936290626032 2 8 (-102650048262245) box12112_15_gram660 box12112_15_gram661
private theorem box12112_15_gram659_checked : box12112_15_gram659.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram658_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram659_run box12112_15_gram659_left_eq box12112_15_gram659_right_eq box12112_15_gram660_checked box12112_15_gram661_checked

private def box12112_15_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram658_right.bind (run row12112Orientation.signs 12 0x403186904391907170639362927176839162906261326032))).map Grid.toRows)
private def box12112_15_gram664_run0 : Option (Grid 12) := box12112_15_gram664_run0Rows.map Grid.ofRows
private theorem box12112_15_gram664_run0_eq : (box12112_15_gram658_right.bind (run row12112Orientation.signs 12 0x403186904391907170639362927176839162906261326032)) = box12112_15_gram664_run0 := by decide +kernel

private theorem box12112_15_gram664_run : box12112_15_gram658_right.bind (run row12112Orientation.signs 12 0x403186904391907170639362927176839162906261326032) = box12112_15_gram664_run0 :=
  box12112_15_gram664_run0_eq

private def box12112_15_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram664_run0 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram664_left : Option (Grid 12) := box12112_15_gram664_leftRows.map Grid.ofRows
private theorem box12112_15_gram664_left_eq : splitChild? row12112Orientation.signs box12112_15_gram664_run0 0 0 2 8 (-102650048262245) false = box12112_15_gram664_left := by decide +kernel

private def box12112_15_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram664_run0 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram664_right : Option (Grid 12) := box12112_15_gram664_rightRows.map Grid.ofRows
private theorem box12112_15_gram664_right_eq : splitChild? row12112Orientation.signs box12112_15_gram664_run0 0 0 2 8 (-102650048262245) true = box12112_15_gram664_right := by decide +kernel

private def box12112_15_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram664_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132))).map Grid.toRows)
private def box12112_15_gram665_run0 : Option (Grid 12) := box12112_15_gram665_run0Rows.map Grid.ofRows
private theorem box12112_15_gram665_run0_eq : (box12112_15_gram664_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132)) = box12112_15_gram665_run0 := by decide +kernel

private theorem box12112_15_gram665_run : box12112_15_gram664_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132) = box12112_15_gram665_run0 :=
  box12112_15_gram665_run0_eq

def box12112_15_gram665 : Tree 12 := .close 7 0x6194643040314321439191838132
private theorem box12112_15_gram665_checked : box12112_15_gram665.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram664_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram665_run (by decide +kernel)

private theorem box12112_15_gram666_run : box12112_15_gram664_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram664_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram664_right

private def box12112_15_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram664_right 0 0 2 3 (93534028819316) false).map Grid.toRows)
private def box12112_15_gram666_left : Option (Grid 12) := box12112_15_gram666_leftRows.map Grid.ofRows
private theorem box12112_15_gram666_left_eq : splitChild? row12112Orientation.signs box12112_15_gram664_right 0 0 2 3 (93534028819316) false = box12112_15_gram666_left := by decide +kernel

private def box12112_15_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram664_right 0 0 2 3 (93534028819316) true).map Grid.toRows)
private def box12112_15_gram666_right : Option (Grid 12) := box12112_15_gram666_rightRows.map Grid.ofRows
private theorem box12112_15_gram666_right_eq : splitChild? row12112Orientation.signs box12112_15_gram664_right 0 0 2 3 (93534028819316) true = box12112_15_gram666_right := by decide +kernel

private def box12112_15_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram666_left.bind (run row12112Orientation.signs 20 0x54324381428184615461645184314321648042105496425395826582538251828632813261322130))).map Grid.toRows)
private def box12112_15_gram667_run0 : Option (Grid 12) := box12112_15_gram667_run0Rows.map Grid.ofRows
private theorem box12112_15_gram667_run0_eq : (box12112_15_gram666_left.bind (run row12112Orientation.signs 20 0x54324381428184615461645184314321648042105496425395826582538251828632813261322130)) = box12112_15_gram667_run0 := by decide +kernel

private theorem box12112_15_gram667_run : box12112_15_gram666_left.bind (run row12112Orientation.signs 20 0x54324381428184615461645184314321648042105496425395826582538251828632813261322130) = box12112_15_gram667_run0 :=
  box12112_15_gram667_run0_eq

def box12112_15_gram667 : Tree 12 := .close 20 0x54324381428184615461645184314321648042105496425395826582538251828632813261322130
private theorem box12112_15_gram667_checked : box12112_15_gram667.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram666_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram667_run (by decide +kernel)

private def box12112_15_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram666_right.bind (run row12112Orientation.signs 18 0x946164304310619440639162643261326032425140314321213042103210425351322130))).map Grid.toRows)
private def box12112_15_gram668_run0 : Option (Grid 12) := box12112_15_gram668_run0Rows.map Grid.ofRows
private theorem box12112_15_gram668_run0_eq : (box12112_15_gram666_right.bind (run row12112Orientation.signs 18 0x946164304310619440639162643261326032425140314321213042103210425351322130)) = box12112_15_gram668_run0 := by decide +kernel

private theorem box12112_15_gram668_run : box12112_15_gram666_right.bind (run row12112Orientation.signs 18 0x946164304310619440639162643261326032425140314321213042103210425351322130) = box12112_15_gram668_run0 :=
  box12112_15_gram668_run0_eq

def box12112_15_gram668 : Tree 12 := .close 18 0x946164304310619440639162643261326032425140314321213042103210425351322130
private theorem box12112_15_gram668_checked : box12112_15_gram668.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram666_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram668_run (by decide +kernel)

def box12112_15_gram666 : Tree 12 := .split 0 0x0 2 3 (93534028819316) box12112_15_gram667 box12112_15_gram668
private theorem box12112_15_gram666_checked : box12112_15_gram666.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram664_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram666_run box12112_15_gram666_left_eq box12112_15_gram666_right_eq box12112_15_gram667_checked box12112_15_gram668_checked

def box12112_15_gram664 : Tree 12 := .split 12 0x403186904391907170639362927176839162906261326032 2 8 (-102650048262245) box12112_15_gram665 box12112_15_gram666
private theorem box12112_15_gram664_checked : box12112_15_gram664.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram658_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram664_run box12112_15_gram664_left_eq box12112_15_gram664_right_eq box12112_15_gram665_checked box12112_15_gram666_checked

def box12112_15_gram658 : Tree 12 := .split 1 0x7283 3 6 (51371721832347) box12112_15_gram659 box12112_15_gram664
private theorem box12112_15_gram658_checked : box12112_15_gram658.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram657_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram658_run box12112_15_gram658_left_eq box12112_15_gram658_right_eq box12112_15_gram659_checked box12112_15_gram664_checked

private def box12112_15_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram657_right.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b263b832b3875386b873b263b8326532b3875386b873b2636532b3875386b873b863b387b873b863b387b873b863b37292867283b263b3728632653272818621b26365825382518286528132))).map Grid.toRows)
private def box12112_15_gram669_run0 : Option (Grid 12) := box12112_15_gram669_run0Rows.map Grid.ofRows
private theorem box12112_15_gram669_run0_eq : (box12112_15_gram657_right.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b263b832b3875386b873b263b8326532b3875386b873b2636532b3875386b873b863b387b873b863b387b873b863b37292867283b263b3728632653272818621b26365825382518286528132)) = box12112_15_gram669_run0 := by decide +kernel

private def box12112_15_gram669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram669_run0.bind (run row12112Orientation.signs 11 0xb387b873b263b832b387b263b832b3875386b873b263))).map Grid.toRows)
private def box12112_15_gram669_run32 : Option (Grid 12) := box12112_15_gram669_run32Rows.map Grid.ofRows
private theorem box12112_15_gram669_run32_eq : (box12112_15_gram669_run0.bind (run row12112Orientation.signs 11 0xb387b873b263b832b387b263b832b3875386b873b263)) = box12112_15_gram669_run32 := by decide +kernel

private theorem box12112_15_gram669_run : box12112_15_gram657_right.bind (run row12112Orientation.signs 43 0xb387b873b263b832b387b263b832b3875386b873b263b8326532b3875386b873b2636532b3875386b873b863b387b873b863b387b873b863b37292867283b263b3728632653272818621b26365825382518286528132) = box12112_15_gram669_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb387b873b263b832b387b263b832b3875386b873b263b8326532b3875386b873b2636532b3875386b873b863b387b873b863b387b873b863b37292867283b263b3728632653272818621b26365825382518286528132 box12112_15_gram669_run0_eq (box12112_15_gram669_run32_eq)

private def box12112_15_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram669_run32 0 0 3 6 (51371721832347) false).map Grid.toRows)
private def box12112_15_gram669_left : Option (Grid 12) := box12112_15_gram669_leftRows.map Grid.ofRows
private theorem box12112_15_gram669_left_eq : splitChild? row12112Orientation.signs box12112_15_gram669_run32 0 0 3 6 (51371721832347) false = box12112_15_gram669_left := by decide +kernel

private def box12112_15_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram669_run32 0 0 3 6 (51371721832347) true).map Grid.toRows)
private def box12112_15_gram669_right : Option (Grid 12) := box12112_15_gram669_rightRows.map Grid.ofRows
private theorem box12112_15_gram669_right_eq : splitChild? row12112Orientation.signs box12112_15_gram669_run32 0 0 3 6 (51371721832347) true = box12112_15_gram669_right := by decide +kernel

private def box12112_15_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram669_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a251512051ba50baa0b8a8b5b1a5b873b863b563b263b063a1526532b1325132a2b8b3875386a086a8b5b873b863b563b2636532b387a0b653865086a685a194b8638063916265326132b0326032))).map Grid.toRows)
private def box12112_15_gram670_run0 : Option (Grid 12) := box12112_15_gram670_run0Rows.map Grid.ofRows
private theorem box12112_15_gram670_run0_eq : (box12112_15_gram669_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a251512051ba50baa0b8a8b5b1a5b873b863b563b263b063a1526532b1325132a2b8b3875386a086a8b5b873b863b563b2636532b387a0b653865086a685a194b8638063916265326132b0326032)) = box12112_15_gram670_run0 := by decide +kernel

private def box12112_15_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram670_run0.bind (run row12112Orientation.signs 11 0xa1b2b1a2a152a2b1a251512051ba50baa0b8a8b5b1a5))).map Grid.toRows)
private def box12112_15_gram670_run32 : Option (Grid 12) := box12112_15_gram670_run32Rows.map Grid.ofRows
private theorem box12112_15_gram670_run32_eq : (box12112_15_gram670_run0.bind (run row12112Orientation.signs 11 0xa1b2b1a2a152a2b1a251512051ba50baa0b8a8b5b1a5)) = box12112_15_gram670_run32 := by decide +kernel

private theorem box12112_15_gram670_run : box12112_15_gram669_left.bind (run row12112Orientation.signs 43 0xa1b2b1a2a152a2b1a251512051ba50baa0b8a8b5b1a5b873b863b563b263b063a1526532b1325132a2b8b3875386a086a8b5b873b863b563b2636532b387a0b653865086a685a194b8638063916265326132b0326032) = box12112_15_gram670_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xa1b2b1a2a152a2b1a251512051ba50baa0b8a8b5b1a5b873b863b563b263b063a1526532b1325132a2b8b3875386a086a8b5b873b863b563b2636532b387a0b653865086a685a194b8638063916265326132b0326032 box12112_15_gram670_run0_eq (box12112_15_gram670_run32_eq)

def box12112_15_gram670 : Tree 12 := .close 43 0xa1b2b1a2a152a2b1a251512051ba50baa0b8a8b5b1a5b873b863b563b263b063a1526532b1325132a2b8b3875386a086a8b5b873b863b563b2636532b387a0b653865086a685a194b8638063916265326132b0326032
private theorem box12112_15_gram670_checked : box12112_15_gram670.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram669_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram670_run (by decide +kernel)

private def box12112_15_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram669_right.bind (run row12112Orientation.signs 19 0x619464816451648051ba54969586b1a58465a194b56381638063916286326532b13261326032))).map Grid.toRows)
private def box12112_15_gram671_run0 : Option (Grid 12) := box12112_15_gram671_run0Rows.map Grid.ofRows
private theorem box12112_15_gram671_run0_eq : (box12112_15_gram669_right.bind (run row12112Orientation.signs 19 0x619464816451648051ba54969586b1a58465a194b56381638063916286326532b13261326032)) = box12112_15_gram671_run0 := by decide +kernel

private theorem box12112_15_gram671_run : box12112_15_gram669_right.bind (run row12112Orientation.signs 19 0x619464816451648051ba54969586b1a58465a194b56381638063916286326532b13261326032) = box12112_15_gram671_run0 :=
  box12112_15_gram671_run0_eq

def box12112_15_gram671 : Tree 12 := .close 19 0x619464816451648051ba54969586b1a58465a194b56381638063916286326532b13261326032
private theorem box12112_15_gram671_checked : box12112_15_gram671.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram669_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram671_run (by decide +kernel)

def box12112_15_gram669 : Tree 12 := .split 43 0xb387b873b263b832b387b263b832b3875386b873b263b8326532b3875386b873b2636532b3875386b873b863b387b873b863b387b873b863b37292867283b263b3728632653272818621b26365825382518286528132 3 6 (51371721832347) box12112_15_gram670 box12112_15_gram671
private theorem box12112_15_gram669_checked : box12112_15_gram669.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram657_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram669_run box12112_15_gram669_left_eq box12112_15_gram669_right_eq box12112_15_gram670_checked box12112_15_gram671_checked

def box12112_15_gram657 : Tree 12 := .split 7 0xb1609163b0639362865261326130 2 8 (-91084123580941) box12112_15_gram658 box12112_15_gram669
private theorem box12112_15_gram657_checked : box12112_15_gram657.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram639_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram657_run box12112_15_gram657_left_eq box12112_15_gram657_right_eq box12112_15_gram658_checked box12112_15_gram669_checked

def box12112_15_gram639 : Tree 12 := .split 2 0x92717283 3 6 (39420056558376) box12112_15_gram640 box12112_15_gram657
private theorem box12112_15_gram639_checked : box12112_15_gram639.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram638_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram639_run box12112_15_gram639_left_eq box12112_15_gram639_right_eq box12112_15_gram640_checked box12112_15_gram657_checked

private def box12112_15_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram638_right.bind (run row12112Orientation.signs 14 0x61949184648386324381862184214285618391638163618286528132))).map Grid.toRows)
private def box12112_15_gram672_run0 : Option (Grid 12) := box12112_15_gram672_run0Rows.map Grid.ofRows
private theorem box12112_15_gram672_run0_eq : (box12112_15_gram638_right.bind (run row12112Orientation.signs 14 0x61949184648386324381862184214285618391638163618286528132)) = box12112_15_gram672_run0 := by decide +kernel

private theorem box12112_15_gram672_run : box12112_15_gram638_right.bind (run row12112Orientation.signs 14 0x61949184648386324381862184214285618391638163618286528132) = box12112_15_gram672_run0 :=
  box12112_15_gram672_run0_eq

def box12112_15_gram672 : Tree 12 := .close 14 0x61949184648386324381862184214285618391638163618286528132
private theorem box12112_15_gram672_checked : box12112_15_gram672.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram638_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram672_run (by decide +kernel)

def box12112_15_gram638 : Tree 12 := .split 6 0x513251205063936265326032 2 8 (-67952274218334) box12112_15_gram639 box12112_15_gram672
private theorem box12112_15_gram638_checked : box12112_15_gram638.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram637_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram638_run box12112_15_gram638_left_eq box12112_15_gram638_right_eq box12112_15_gram639_checked box12112_15_gram672_checked

private def box12112_15_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram637_right.bind (run row12112Orientation.signs 2 0x86736132))).map Grid.toRows)
private def box12112_15_gram673_run0 : Option (Grid 12) := box12112_15_gram673_run0Rows.map Grid.ofRows
private theorem box12112_15_gram673_run0_eq : (box12112_15_gram637_right.bind (run row12112Orientation.signs 2 0x86736132)) = box12112_15_gram673_run0 := by decide +kernel

private theorem box12112_15_gram673_run : box12112_15_gram637_right.bind (run row12112Orientation.signs 2 0x86736132) = box12112_15_gram673_run0 :=
  box12112_15_gram673_run0_eq

private def box12112_15_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram673_run0 0 0 2 8 (-67952274218334) false).map Grid.toRows)
private def box12112_15_gram673_left : Option (Grid 12) := box12112_15_gram673_leftRows.map Grid.ofRows
private theorem box12112_15_gram673_left_eq : splitChild? row12112Orientation.signs box12112_15_gram673_run0 0 0 2 8 (-67952274218334) false = box12112_15_gram673_left := by decide +kernel

private def box12112_15_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram673_run0 0 0 2 8 (-67952274218334) true).map Grid.toRows)
private def box12112_15_gram673_right : Option (Grid 12) := box12112_15_gram673_rightRows.map Grid.ofRows
private theorem box12112_15_gram673_right_eq : splitChild? row12112Orientation.signs box12112_15_gram673_run0 0 0 2 8 (-67952274218334) true = box12112_15_gram673_right := by decide +kernel

private def box12112_15_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram673_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_15_gram674_run0 : Option (Grid 12) := box12112_15_gram674_run0Rows.map Grid.ofRows
private theorem box12112_15_gram674_run0_eq : (box12112_15_gram673_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_15_gram674_run0 := by decide +kernel

private theorem box12112_15_gram674_run : box12112_15_gram673_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_15_gram674_run0 :=
  box12112_15_gram674_run0_eq

private def box12112_15_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram674_run0 0 0 3 6 (87226717654262) false).map Grid.toRows)
private def box12112_15_gram674_left : Option (Grid 12) := box12112_15_gram674_leftRows.map Grid.ofRows
private theorem box12112_15_gram674_left_eq : splitChild? row12112Orientation.signs box12112_15_gram674_run0 0 0 3 6 (87226717654262) false = box12112_15_gram674_left := by decide +kernel

private def box12112_15_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram674_run0 0 0 3 6 (87226717654262) true).map Grid.toRows)
private def box12112_15_gram674_right : Option (Grid 12) := box12112_15_gram674_rightRows.map Grid.ofRows
private theorem box12112_15_gram674_right_eq : splitChild? row12112Orientation.signs box12112_15_gram674_run0 0 0 3 6 (87226717654262) true = box12112_15_gram674_right := by decide +kernel

private def box12112_15_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram674_left.bind (run row12112Orientation.signs 28 0x3061619464324321423042964063403143216430423040314321421043914031936243919271726393629162927176839163936261326032))).map Grid.toRows)
private def box12112_15_gram675_run0 : Option (Grid 12) := box12112_15_gram675_run0Rows.map Grid.ofRows
private theorem box12112_15_gram675_run0_eq : (box12112_15_gram674_left.bind (run row12112Orientation.signs 28 0x3061619464324321423042964063403143216430423040314321421043914031936243919271726393629162927176839163936261326032)) = box12112_15_gram675_run0 := by decide +kernel

private theorem box12112_15_gram675_run : box12112_15_gram674_left.bind (run row12112Orientation.signs 28 0x3061619464324321423042964063403143216430423040314321421043914031936243919271726393629162927176839163936261326032) = box12112_15_gram675_run0 :=
  box12112_15_gram675_run0_eq

def box12112_15_gram675 : Tree 12 := .close 28 0x3061619464324321423042964063403143216430423040314321421043914031936243919271726393629162927176839163936261326032
private theorem box12112_15_gram675_checked : box12112_15_gram675.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram674_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram675_run (by decide +kernel)

private def box12112_15_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram674_right.bind (run row12112Orientation.signs 32 0x61b771b2b172b142b432b26143214230b3874296b1a46194b873b172b342a142b43264324031432142304296b2634031432164304230b387b863403143214210b387b863439140317621b387b8637263936243919271b120b387a1947683b863b0639362916261326032))).map Grid.toRows)
private def box12112_15_gram676_run0 : Option (Grid 12) := box12112_15_gram676_run0Rows.map Grid.ofRows
private theorem box12112_15_gram676_run0_eq : (box12112_15_gram674_right.bind (run row12112Orientation.signs 32 0x61b771b2b172b142b432b26143214230b3874296b1a46194b873b172b342a142b43264324031432142304296b2634031432164304230b387b863403143214210b387b863439140317621b387b8637263936243919271b120b387a1947683b863b0639362916261326032)) = box12112_15_gram676_run0 := by decide +kernel

private def box12112_15_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram676_run0.bind (run row12112Orientation.signs 21 0x61b771b2b172b142b432b26143214230b3874296b1a46194b873b172b342a142b4326432403143214230))).map Grid.toRows)
private def box12112_15_gram676_run32 : Option (Grid 12) := box12112_15_gram676_run32Rows.map Grid.ofRows
private theorem box12112_15_gram676_run32_eq : (box12112_15_gram676_run0.bind (run row12112Orientation.signs 21 0x61b771b2b172b142b432b26143214230b3874296b1a46194b873b172b342a142b4326432403143214230)) = box12112_15_gram676_run32 := by decide +kernel

private theorem box12112_15_gram676_run : box12112_15_gram674_right.bind (run row12112Orientation.signs 53 0x61b771b2b172b142b432b26143214230b3874296b1a46194b873b172b342a142b43264324031432142304296b2634031432164304230b387b863403143214210b387b863439140317621b387b8637263936243919271b120b387a1947683b863b0639362916261326032) = box12112_15_gram676_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x61b771b2b172b142b432b26143214230b3874296b1a46194b873b172b342a142b43264324031432142304296b2634031432164304230b387b863403143214210b387b863439140317621b387b8637263936243919271b120b387a1947683b863b0639362916261326032 box12112_15_gram676_run0_eq (box12112_15_gram676_run32_eq)

def box12112_15_gram676 : Tree 12 := .close 53 0x61b771b2b172b142b432b26143214230b3874296b1a46194b873b172b342a142b43264324031432142304296b2634031432164304230b387b863403143214210b387b863439140317621b387b8637263936243919271b120b387a1947683b863b0639362916261326032
private theorem box12112_15_gram676_checked : box12112_15_gram676.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram674_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram676_run (by decide +kernel)

def box12112_15_gram674 : Tree 12 := .split 2 0x92717283 3 6 (87226717654262) box12112_15_gram675 box12112_15_gram676
private theorem box12112_15_gram674_checked : box12112_15_gram674.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram673_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram674_run box12112_15_gram674_left_eq box12112_15_gram674_right_eq box12112_15_gram675_checked box12112_15_gram676_checked

private def box12112_15_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram673_right.bind (run row12112Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12112_15_gram677_run0 : Option (Grid 12) := box12112_15_gram677_run0Rows.map Grid.ofRows
private theorem box12112_15_gram677_run0_eq : (box12112_15_gram673_right.bind (run row12112Orientation.signs 3 0x816286328132)) = box12112_15_gram677_run0 := by decide +kernel

private theorem box12112_15_gram677_run : box12112_15_gram673_right.bind (run row12112Orientation.signs 3 0x816286328132) = box12112_15_gram677_run0 :=
  box12112_15_gram677_run0_eq

def box12112_15_gram677 : Tree 12 := .close 3 0x816286328132
private theorem box12112_15_gram677_checked : box12112_15_gram677.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram673_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram677_run (by decide +kernel)

def box12112_15_gram673 : Tree 12 := .split 2 0x86736132 2 8 (-67952274218334) box12112_15_gram674 box12112_15_gram677
private theorem box12112_15_gram673_checked : box12112_15_gram673.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram637_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram673_run box12112_15_gram673_left_eq box12112_15_gram673_right_eq box12112_15_gram674_checked box12112_15_gram677_checked

def box12112_15_gram637 : Tree 12 := .split 18 0x927132107283213042103210213032102130321021303210213061203210425372302130 3 6 (63323387106319) box12112_15_gram638 box12112_15_gram673
theorem box12112_15_gram637_checked : box12112_15_gram637.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram575_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram637_run box12112_15_gram637_left_eq box12112_15_gram637_right_eq box12112_15_gram638_checked box12112_15_gram673_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
