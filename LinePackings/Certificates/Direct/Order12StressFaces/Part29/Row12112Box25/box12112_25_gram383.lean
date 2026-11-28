module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram382_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_25_gram383_run0 : Option (Grid 12) := box12112_25_gram383_run0Rows.map Grid.ofRows
private theorem box12112_25_gram383_run0_eq : (box12112_25_gram382_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_25_gram383_run0 := by decide +kernel

private theorem box12112_25_gram383_run : box12112_25_gram382_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_25_gram383_run0 :=
  box12112_25_gram383_run0_eq

private def box12112_25_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram383_run0 0 0 3 6 (-51155392891709) false).map Grid.toRows)
private def box12112_25_gram383_left : Option (Grid 12) := box12112_25_gram383_leftRows.map Grid.ofRows
private theorem box12112_25_gram383_left_eq : splitChild? row12112Orientation.signs box12112_25_gram383_run0 0 0 3 6 (-51155392891709) false = box12112_25_gram383_left := by decide +kernel

private def box12112_25_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram383_run0 0 0 3 6 (-51155392891709) true).map Grid.toRows)
private def box12112_25_gram383_right : Option (Grid 12) := box12112_25_gram383_rightRows.map Grid.ofRows
private theorem box12112_25_gram383_right_eq : splitChild? row12112Orientation.signs box12112_25_gram383_run0 0 0 3 6 (-51155392891709) true = box12112_25_gram383_right := by decide +kernel

private def box12112_25_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram383_left.bind (run row12112Orientation.signs 3 0x6130b2636032))).map Grid.toRows)
private def box12112_25_gram384_run0 : Option (Grid 12) := box12112_25_gram384_run0Rows.map Grid.ofRows
private theorem box12112_25_gram384_run0_eq : (box12112_25_gram383_left.bind (run row12112Orientation.signs 3 0x6130b2636032)) = box12112_25_gram384_run0 := by decide +kernel

private theorem box12112_25_gram384_run : box12112_25_gram383_left.bind (run row12112Orientation.signs 3 0x6130b2636032) = box12112_25_gram384_run0 :=
  box12112_25_gram384_run0_eq

private def box12112_25_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram384_run0 0 0 2 8 (-95180821442664) false).map Grid.toRows)
private def box12112_25_gram384_left : Option (Grid 12) := box12112_25_gram384_leftRows.map Grid.ofRows
private theorem box12112_25_gram384_left_eq : splitChild? row12112Orientation.signs box12112_25_gram384_run0 0 0 2 8 (-95180821442664) false = box12112_25_gram384_left := by decide +kernel

private def box12112_25_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram384_run0 0 0 2 8 (-95180821442664) true).map Grid.toRows)
private def box12112_25_gram384_right : Option (Grid 12) := box12112_25_gram384_rightRows.map Grid.ofRows
private theorem box12112_25_gram384_right_eq : splitChild? row12112Orientation.signs box12112_25_gram384_run0 0 0 2 8 (-95180821442664) true = box12112_25_gram384_right := by decide +kernel

private theorem box12112_25_gram385_run : box12112_25_gram384_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram384_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram384_left

private def box12112_25_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram384_left 0 0 2 3 (43048320462682) false).map Grid.toRows)
private def box12112_25_gram385_left : Option (Grid 12) := box12112_25_gram385_leftRows.map Grid.ofRows
private theorem box12112_25_gram385_left_eq : splitChild? row12112Orientation.signs box12112_25_gram384_left 0 0 2 3 (43048320462682) false = box12112_25_gram385_left := by decide +kernel

private def box12112_25_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram384_left 0 0 2 3 (43048320462682) true).map Grid.toRows)
private def box12112_25_gram385_right : Option (Grid 12) := box12112_25_gram385_rightRows.map Grid.ofRows
private theorem box12112_25_gram385_right_eq : splitChild? row12112Orientation.signs box12112_25_gram384_left 0 0 2 3 (43048320462682) true = box12112_25_gram385_right := by decide +kernel

private def box12112_25_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram385_left.bind (run row12112Orientation.signs 10 0x4031431040314381813272838163863261322130))).map Grid.toRows)
private def box12112_25_gram386_run0 : Option (Grid 12) := box12112_25_gram386_run0Rows.map Grid.ofRows
private theorem box12112_25_gram386_run0_eq : (box12112_25_gram385_left.bind (run row12112Orientation.signs 10 0x4031431040314381813272838163863261322130)) = box12112_25_gram386_run0 := by decide +kernel

private theorem box12112_25_gram386_run : box12112_25_gram385_left.bind (run row12112Orientation.signs 10 0x4031431040314381813272838163863261322130) = box12112_25_gram386_run0 :=
  box12112_25_gram386_run0_eq

private def box12112_25_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram386_run0 0 0 3 6 (-62962026656270) false).map Grid.toRows)
private def box12112_25_gram386_left : Option (Grid 12) := box12112_25_gram386_leftRows.map Grid.ofRows
private theorem box12112_25_gram386_left_eq : splitChild? row12112Orientation.signs box12112_25_gram386_run0 0 0 3 6 (-62962026656270) false = box12112_25_gram386_left := by decide +kernel

private def box12112_25_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram386_run0 0 0 3 6 (-62962026656270) true).map Grid.toRows)
private def box12112_25_gram386_right : Option (Grid 12) := box12112_25_gram386_rightRows.map Grid.ofRows
private theorem box12112_25_gram386_right_eq : splitChild? row12112Orientation.signs box12112_25_gram386_run0 0 0 3 6 (-62962026656270) true = box12112_25_gram386_right := by decide +kernel

private def box12112_25_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram386_left.bind (run row12112Orientation.signs 11 0x40314310403143109362403143109286653261326032))).map Grid.toRows)
private def box12112_25_gram387_run0 : Option (Grid 12) := box12112_25_gram387_run0Rows.map Grid.ofRows
private theorem box12112_25_gram387_run0_eq : (box12112_25_gram386_left.bind (run row12112Orientation.signs 11 0x40314310403143109362403143109286653261326032)) = box12112_25_gram387_run0 := by decide +kernel

private theorem box12112_25_gram387_run : box12112_25_gram386_left.bind (run row12112Orientation.signs 11 0x40314310403143109362403143109286653261326032) = box12112_25_gram387_run0 :=
  box12112_25_gram387_run0_eq

private def box12112_25_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram387_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram387_left : Option (Grid 12) := box12112_25_gram387_leftRows.map Grid.ofRows
private theorem box12112_25_gram387_left_eq : splitChild? row12112Orientation.signs box12112_25_gram387_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram387_left := by decide +kernel

private def box12112_25_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram387_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram387_right : Option (Grid 12) := box12112_25_gram387_rightRows.map Grid.ofRows
private theorem box12112_25_gram387_right_eq : splitChild? row12112Orientation.signs box12112_25_gram387_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram387_right := by decide +kernel

private def box12112_25_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram387_left.bind (run row12112Orientation.signs 9 0x829692769285768372839563658253828632))).map Grid.toRows)
private def box12112_25_gram388_run0 : Option (Grid 12) := box12112_25_gram388_run0Rows.map Grid.ofRows
private theorem box12112_25_gram388_run0_eq : (box12112_25_gram387_left.bind (run row12112Orientation.signs 9 0x829692769285768372839563658253828632)) = box12112_25_gram388_run0 := by decide +kernel

private theorem box12112_25_gram388_run : box12112_25_gram387_left.bind (run row12112Orientation.signs 9 0x829692769285768372839563658253828632) = box12112_25_gram388_run0 :=
  box12112_25_gram388_run0_eq

def box12112_25_gram388 : Tree 12 := .close 9 0x829692769285768372839563658253828632
private theorem box12112_25_gram388_checked : box12112_25_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram387_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram388_run (by decide +kernel)

private def box12112_25_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram387_right.bind (run row12112Orientation.signs 24 0x816464838463864343826481428143618431423143214296928561949563918243816480958692868453538286328132))).map Grid.toRows)
private def box12112_25_gram389_run0 : Option (Grid 12) := box12112_25_gram389_run0Rows.map Grid.ofRows
private theorem box12112_25_gram389_run0_eq : (box12112_25_gram387_right.bind (run row12112Orientation.signs 24 0x816464838463864343826481428143618431423143214296928561949563918243816480958692868453538286328132)) = box12112_25_gram389_run0 := by decide +kernel

private theorem box12112_25_gram389_run : box12112_25_gram387_right.bind (run row12112Orientation.signs 24 0x816464838463864343826481428143618431423143214296928561949563918243816480958692868453538286328132) = box12112_25_gram389_run0 :=
  box12112_25_gram389_run0_eq

def box12112_25_gram389 : Tree 12 := .close 24 0x816464838463864343826481428143618431423143214296928561949563918243816480958692868453538286328132
private theorem box12112_25_gram389_checked : box12112_25_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram387_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram389_run (by decide +kernel)

def box12112_25_gram387 : Tree 12 := .split 11 0x40314310403143109362403143109286653261326032 2 8 (-106521794291262) box12112_25_gram388 box12112_25_gram389
private theorem box12112_25_gram387_checked : box12112_25_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram386_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram387_run box12112_25_gram387_left_eq box12112_25_gram387_right_eq box12112_25_gram388_checked box12112_25_gram389_checked

private def box12112_25_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram386_right.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b8326480b263b37284314310b263b37240314310b263b372b263b3724231403143104296b2639263b3724031648043109283b263b37293628431403143109286b276768386326132603240314310))).map Grid.toRows)
private def box12112_25_gram390_run0 : Option (Grid 12) := box12112_25_gram390_run0Rows.map Grid.ofRows
private theorem box12112_25_gram390_run0_eq : (box12112_25_gram386_right.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b8326480b263b37284314310b263b37240314310b263b372b263b3724231403143104296b2639263b3724031648043109283b263b37293628431403143109286b276768386326132603240314310)) = box12112_25_gram390_run0 := by decide +kernel

private def box12112_25_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram390_run0.bind (run row12112Orientation.signs 27 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b8326480b263b37284314310b263))).map Grid.toRows)
private def box12112_25_gram390_run32 : Option (Grid 12) := box12112_25_gram390_run32Rows.map Grid.ofRows
private theorem box12112_25_gram390_run32_eq : (box12112_25_gram390_run0.bind (run row12112Orientation.signs 27 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b8326480b263b37284314310b263)) = box12112_25_gram390_run32 := by decide +kernel

private theorem box12112_25_gram390_run : box12112_25_gram386_right.bind (run row12112Orientation.signs 59 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b8326480b263b37284314310b263b37240314310b263b372b263b3724231403143104296b2639263b3724031648043109283b263b37293628431403143109286b276768386326132603240314310) = box12112_25_gram390_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b8326480b263b37284314310b263b37240314310b263b372b263b3724231403143104296b2639263b3724031648043109283b263b37293628431403143109286b276768386326132603240314310 box12112_25_gram390_run0_eq (box12112_25_gram390_run32_eq)

private def box12112_25_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram390_run32 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram390_left : Option (Grid 12) := box12112_25_gram390_leftRows.map Grid.ofRows
private theorem box12112_25_gram390_left_eq : splitChild? row12112Orientation.signs box12112_25_gram390_run32 0 0 2 8 (-106521794291262) false = box12112_25_gram390_left := by decide +kernel

private def box12112_25_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram390_run32 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram390_right : Option (Grid 12) := box12112_25_gram390_rightRows.map Grid.ofRows
private theorem box12112_25_gram390_right_eq : splitChild? row12112Orientation.signs box12112_25_gram390_run32 0 0 2 8 (-106521794291262) true = box12112_25_gram390_right := by decide +kernel

private def box12112_25_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram390_left.bind (run row12112Orientation.signs 32 0x84324281843143964263645343b2b3724361432154ba42966194b563b26364534253b372b432423154bab38742969183b873b863b563b263b37293626532b43243816480b387429692867283b873b26384535382b83286328132))).map Grid.toRows)
private def box12112_25_gram391_run0 : Option (Grid 12) := box12112_25_gram391_run0Rows.map Grid.ofRows
private theorem box12112_25_gram391_run0_eq : (box12112_25_gram390_left.bind (run row12112Orientation.signs 32 0x84324281843143964263645343b2b3724361432154ba42966194b563b26364534253b372b432423154bab38742969183b873b863b563b263b37293626532b43243816480b387429692867283b873b26384535382b83286328132)) = box12112_25_gram391_run0 := by decide +kernel

private def box12112_25_gram391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram391_run0.bind (run row12112Orientation.signs 13 0x84324281843143964263645343b2b3724361432154ba42966194))).map Grid.toRows)
private def box12112_25_gram391_run32 : Option (Grid 12) := box12112_25_gram391_run32Rows.map Grid.ofRows
private theorem box12112_25_gram391_run32_eq : (box12112_25_gram391_run0.bind (run row12112Orientation.signs 13 0x84324281843143964263645343b2b3724361432154ba42966194)) = box12112_25_gram391_run32 := by decide +kernel

private theorem box12112_25_gram391_run : box12112_25_gram390_left.bind (run row12112Orientation.signs 45 0x84324281843143964263645343b2b3724361432154ba42966194b563b26364534253b372b432423154bab38742969183b873b863b563b263b37293626532b43243816480b387429692867283b873b26384535382b83286328132) = box12112_25_gram391_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x84324281843143964263645343b2b3724361432154ba42966194b563b26364534253b372b432423154bab38742969183b873b863b563b263b37293626532b43243816480b387429692867283b873b26384535382b83286328132 box12112_25_gram391_run0_eq (box12112_25_gram391_run32_eq)

def box12112_25_gram391 : Tree 12 := .close 45 0x84324281843143964263645343b2b3724361432154ba42966194b563b26364534253b372b432423154bab38742969183b873b863b563b263b37293626532b43243816480b387429692867283b873b26384535382b83286328132
private theorem box12112_25_gram391_checked : box12112_25_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram390_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram391_run (by decide +kernel)

private def box12112_25_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram390_right.bind (run row12112Orientation.signs 12 0x82969286927686b376b3b873b387b873b863b387b8328632))).map Grid.toRows)
private def box12112_25_gram392_run0 : Option (Grid 12) := box12112_25_gram392_run0Rows.map Grid.ofRows
private theorem box12112_25_gram392_run0_eq : (box12112_25_gram390_right.bind (run row12112Orientation.signs 12 0x82969286927686b376b3b873b387b873b863b387b8328632)) = box12112_25_gram392_run0 := by decide +kernel

private theorem box12112_25_gram392_run : box12112_25_gram390_right.bind (run row12112Orientation.signs 12 0x82969286927686b376b3b873b387b873b863b387b8328632) = box12112_25_gram392_run0 :=
  box12112_25_gram392_run0_eq

def box12112_25_gram392 : Tree 12 := .close 12 0x82969286927686b376b3b873b387b873b863b387b8328632
private theorem box12112_25_gram392_checked : box12112_25_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram390_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram392_run (by decide +kernel)

def box12112_25_gram390 : Tree 12 := .split 59 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b8326480b263b37284314310b263b37240314310b263b372b263b3724231403143104296b2639263b3724031648043109283b263b37293628431403143109286b276768386326132603240314310 2 8 (-106521794291262) box12112_25_gram391 box12112_25_gram392
private theorem box12112_25_gram390_checked : box12112_25_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram386_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram390_run box12112_25_gram390_left_eq box12112_25_gram390_right_eq box12112_25_gram391_checked box12112_25_gram392_checked

def box12112_25_gram386 : Tree 12 := .split 10 0x4031431040314381813272838163863261322130 3 6 (-62962026656270) box12112_25_gram387 box12112_25_gram390
private theorem box12112_25_gram386_checked : box12112_25_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram385_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram386_run box12112_25_gram386_left_eq box12112_25_gram386_right_eq box12112_25_gram387_checked box12112_25_gram390_checked

private def box12112_25_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram385_right.bind (run row12112Orientation.signs 10 0x9283936292718152713251327283516261322130))).map Grid.toRows)
private def box12112_25_gram393_run0 : Option (Grid 12) := box12112_25_gram393_run0Rows.map Grid.ofRows
private theorem box12112_25_gram393_run0_eq : (box12112_25_gram385_right.bind (run row12112Orientation.signs 10 0x9283936292718152713251327283516261322130)) = box12112_25_gram393_run0 := by decide +kernel

private theorem box12112_25_gram393_run : box12112_25_gram385_right.bind (run row12112Orientation.signs 10 0x9283936292718152713251327283516261322130) = box12112_25_gram393_run0 :=
  box12112_25_gram393_run0_eq

private def box12112_25_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram393_run0 0 0 3 6 (-62962026656270) false).map Grid.toRows)
private def box12112_25_gram393_left : Option (Grid 12) := box12112_25_gram393_leftRows.map Grid.ofRows
private theorem box12112_25_gram393_left_eq : splitChild? row12112Orientation.signs box12112_25_gram393_run0 0 0 3 6 (-62962026656270) false = box12112_25_gram393_left := by decide +kernel

private def box12112_25_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram393_run0 0 0 3 6 (-62962026656270) true).map Grid.toRows)
private def box12112_25_gram393_right : Option (Grid 12) := box12112_25_gram393_rightRows.map Grid.ofRows
private theorem box12112_25_gram393_right_eq : splitChild? row12112Orientation.signs box12112_25_gram393_run0 0 0 3 6 (-62962026656270) true = box12112_25_gram393_right := by decide +kernel

private def box12112_25_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram393_left.bind (run row12112Orientation.signs 14 0x92869276928576839563869295826582863282969263936292868632))).map Grid.toRows)
private def box12112_25_gram394_run0 : Option (Grid 12) := box12112_25_gram394_run0Rows.map Grid.ofRows
private theorem box12112_25_gram394_run0_eq : (box12112_25_gram393_left.bind (run row12112Orientation.signs 14 0x92869276928576839563869295826582863282969263936292868632)) = box12112_25_gram394_run0 := by decide +kernel

private theorem box12112_25_gram394_run : box12112_25_gram393_left.bind (run row12112Orientation.signs 14 0x92869276928576839563869295826582863282969263936292868632) = box12112_25_gram394_run0 :=
  box12112_25_gram394_run0_eq

def box12112_25_gram394 : Tree 12 := .close 14 0x92869276928576839563869295826582863282969263936292868632
private theorem box12112_25_gram394_checked : box12112_25_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram393_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram394_run (by decide +kernel)

private def box12112_25_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram393_right.bind (run row12112Orientation.signs 2 0x65326032))).map Grid.toRows)
private def box12112_25_gram395_run0 : Option (Grid 12) := box12112_25_gram395_run0Rows.map Grid.ofRows
private theorem box12112_25_gram395_run0_eq : (box12112_25_gram393_right.bind (run row12112Orientation.signs 2 0x65326032)) = box12112_25_gram395_run0 := by decide +kernel

private theorem box12112_25_gram395_run : box12112_25_gram393_right.bind (run row12112Orientation.signs 2 0x65326032) = box12112_25_gram395_run0 :=
  box12112_25_gram395_run0_eq

private def box12112_25_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram395_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram395_left : Option (Grid 12) := box12112_25_gram395_leftRows.map Grid.ofRows
private theorem box12112_25_gram395_left_eq : splitChild? row12112Orientation.signs box12112_25_gram395_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram395_left := by decide +kernel

private def box12112_25_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram395_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram395_right : Option (Grid 12) := box12112_25_gram395_rightRows.map Grid.ofRows
private theorem box12112_25_gram395_right_eq : splitChild? row12112Orientation.signs box12112_25_gram395_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram395_right := by decide +kernel

private def box12112_25_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram395_left.bind (run row12112Orientation.signs 10 0x8296928692859563958295629283658253828632))).map Grid.toRows)
private def box12112_25_gram396_run0 : Option (Grid 12) := box12112_25_gram396_run0Rows.map Grid.ofRows
private theorem box12112_25_gram396_run0_eq : (box12112_25_gram395_left.bind (run row12112Orientation.signs 10 0x8296928692859563958295629283658253828632)) = box12112_25_gram396_run0 := by decide +kernel

private theorem box12112_25_gram396_run : box12112_25_gram395_left.bind (run row12112Orientation.signs 10 0x8296928692859563958295629283658253828632) = box12112_25_gram396_run0 :=
  box12112_25_gram396_run0_eq

def box12112_25_gram396 : Tree 12 := .close 10 0x8296928692859563958295629283658253828632
private theorem box12112_25_gram396_checked : box12112_25_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram395_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram396_run (by decide +kernel)

private def box12112_25_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram395_right.bind (run row12112Orientation.signs 31 0x8431842143214296928686926480928595639362403143105398928595639582936243814051549692869285956395826582538251825082863281328032))).map Grid.toRows)
private def box12112_25_gram397_run0 : Option (Grid 12) := box12112_25_gram397_run0Rows.map Grid.ofRows
private theorem box12112_25_gram397_run0_eq : (box12112_25_gram395_right.bind (run row12112Orientation.signs 31 0x8431842143214296928686926480928595639362403143105398928595639582936243814051549692869285956395826582538251825082863281328032)) = box12112_25_gram397_run0 := by decide +kernel

private theorem box12112_25_gram397_run : box12112_25_gram395_right.bind (run row12112Orientation.signs 31 0x8431842143214296928686926480928595639362403143105398928595639582936243814051549692869285956395826582538251825082863281328032) = box12112_25_gram397_run0 :=
  box12112_25_gram397_run0_eq

def box12112_25_gram397 : Tree 12 := .close 31 0x8431842143214296928686926480928595639362403143105398928595639582936243814051549692869285956395826582538251825082863281328032
private theorem box12112_25_gram397_checked : box12112_25_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram395_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram397_run (by decide +kernel)

def box12112_25_gram395 : Tree 12 := .split 2 0x65326032 2 8 (-106521794291262) box12112_25_gram396 box12112_25_gram397
private theorem box12112_25_gram395_checked : box12112_25_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram393_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram395_run box12112_25_gram395_left_eq box12112_25_gram395_right_eq box12112_25_gram396_checked box12112_25_gram397_checked

def box12112_25_gram393 : Tree 12 := .split 10 0x9283936292718152713251327283516261322130 3 6 (-62962026656270) box12112_25_gram394 box12112_25_gram395
private theorem box12112_25_gram393_checked : box12112_25_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram385_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram393_run box12112_25_gram393_left_eq box12112_25_gram393_right_eq box12112_25_gram394_checked box12112_25_gram395_checked

def box12112_25_gram385 : Tree 12 := .split 0 0x0 2 3 (43048320462682) box12112_25_gram386 box12112_25_gram393
private theorem box12112_25_gram385_checked : box12112_25_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram384_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram385_run box12112_25_gram385_left_eq box12112_25_gram385_right_eq box12112_25_gram386_checked box12112_25_gram393_checked

private def box12112_25_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram384_right.bind (run row12112Orientation.signs 3 0x863242858652))).map Grid.toRows)
private def box12112_25_gram398_run0 : Option (Grid 12) := box12112_25_gram398_run0Rows.map Grid.ofRows
private theorem box12112_25_gram398_run0_eq : (box12112_25_gram384_right.bind (run row12112Orientation.signs 3 0x863242858652)) = box12112_25_gram398_run0 := by decide +kernel

private theorem box12112_25_gram398_run : box12112_25_gram384_right.bind (run row12112Orientation.signs 3 0x863242858652) = box12112_25_gram398_run0 :=
  box12112_25_gram398_run0_eq

private def box12112_25_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram398_run0 0 0 2 3 (43048320462682) false).map Grid.toRows)
private def box12112_25_gram398_left : Option (Grid 12) := box12112_25_gram398_leftRows.map Grid.ofRows
private theorem box12112_25_gram398_left_eq : splitChild? row12112Orientation.signs box12112_25_gram398_run0 0 0 2 3 (43048320462682) false = box12112_25_gram398_left := by decide +kernel

private def box12112_25_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram398_run0 0 0 2 3 (43048320462682) true).map Grid.toRows)
private def box12112_25_gram398_right : Option (Grid 12) := box12112_25_gram398_rightRows.map Grid.ofRows
private theorem box12112_25_gram398_right_eq : splitChild? row12112Orientation.signs box12112_25_gram398_run0 0 0 2 3 (43048320462682) true = box12112_25_gram398_right := by decide +kernel

private def box12112_25_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram398_left.bind (run row12112Orientation.signs 20 0x81646483843242818431423143104210403143106132438140318132438121808163863261322130))).map Grid.toRows)
private def box12112_25_gram399_run0 : Option (Grid 12) := box12112_25_gram399_run0Rows.map Grid.ofRows
private theorem box12112_25_gram399_run0_eq : (box12112_25_gram398_left.bind (run row12112Orientation.signs 20 0x81646483843242818431423143104210403143106132438140318132438121808163863261322130)) = box12112_25_gram399_run0 := by decide +kernel

private theorem box12112_25_gram399_run : box12112_25_gram398_left.bind (run row12112Orientation.signs 20 0x81646483843242818431423143104210403143106132438140318132438121808163863261322130) = box12112_25_gram399_run0 :=
  box12112_25_gram399_run0_eq

def box12112_25_gram399 : Tree 12 := .close 20 0x81646483843242818431423143104210403143106132438140318132438121808163863261322130
private theorem box12112_25_gram399_checked : box12112_25_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram398_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram399_run (by decide +kernel)

private def box12112_25_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram398_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_25_gram400_run0 : Option (Grid 12) := box12112_25_gram400_run0Rows.map Grid.ofRows
private theorem box12112_25_gram400_run0_eq : (box12112_25_gram398_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130)) = box12112_25_gram400_run0 := by decide +kernel

private theorem box12112_25_gram400_run : box12112_25_gram398_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130) = box12112_25_gram400_run0 :=
  box12112_25_gram400_run0_eq

def box12112_25_gram400 : Tree 12 := .close 11 0x86428432428184314321431042104031438181322130
private theorem box12112_25_gram400_checked : box12112_25_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram398_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram400_run (by decide +kernel)

def box12112_25_gram398 : Tree 12 := .split 3 0x863242858652 2 3 (43048320462682) box12112_25_gram399 box12112_25_gram400
private theorem box12112_25_gram398_checked : box12112_25_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram384_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram398_run box12112_25_gram398_left_eq box12112_25_gram398_right_eq box12112_25_gram399_checked box12112_25_gram400_checked

def box12112_25_gram384 : Tree 12 := .split 3 0x6130b2636032 2 8 (-95180821442664) box12112_25_gram385 box12112_25_gram398
private theorem box12112_25_gram384_checked : box12112_25_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram383_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram384_run box12112_25_gram384_left_eq box12112_25_gram384_right_eq box12112_25_gram385_checked box12112_25_gram398_checked

private def box12112_25_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram383_right.bind (run row12112Orientation.signs 3 0x865265326130))).map Grid.toRows)
private def box12112_25_gram401_run0 : Option (Grid 12) := box12112_25_gram401_run0Rows.map Grid.ofRows
private theorem box12112_25_gram401_run0_eq : (box12112_25_gram383_right.bind (run row12112Orientation.signs 3 0x865265326130)) = box12112_25_gram401_run0 := by decide +kernel

private theorem box12112_25_gram401_run : box12112_25_gram383_right.bind (run row12112Orientation.signs 3 0x865265326130) = box12112_25_gram401_run0 :=
  box12112_25_gram401_run0_eq

private def box12112_25_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram401_run0 0 0 2 8 (-95180821442664) false).map Grid.toRows)
private def box12112_25_gram401_left : Option (Grid 12) := box12112_25_gram401_leftRows.map Grid.ofRows
private theorem box12112_25_gram401_left_eq : splitChild? row12112Orientation.signs box12112_25_gram401_run0 0 0 2 8 (-95180821442664) false = box12112_25_gram401_left := by decide +kernel

private def box12112_25_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram401_run0 0 0 2 8 (-95180821442664) true).map Grid.toRows)
private def box12112_25_gram401_right : Option (Grid 12) := box12112_25_gram401_rightRows.map Grid.ofRows
private theorem box12112_25_gram401_right_eq : splitChild? row12112Orientation.signs box12112_25_gram401_run0 0 0 2 8 (-95180821442664) true = box12112_25_gram401_right := by decide +kernel

private theorem box12112_25_gram402_run : box12112_25_gram401_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram401_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram401_left

private def box12112_25_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram401_left 0 0 2 3 (43048320462682) false).map Grid.toRows)
private def box12112_25_gram402_left : Option (Grid 12) := box12112_25_gram402_leftRows.map Grid.ofRows
private theorem box12112_25_gram402_left_eq : splitChild? row12112Orientation.signs box12112_25_gram401_left 0 0 2 3 (43048320462682) false = box12112_25_gram402_left := by decide +kernel

private def box12112_25_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram401_left 0 0 2 3 (43048320462682) true).map Grid.toRows)
private def box12112_25_gram402_right : Option (Grid 12) := box12112_25_gram402_rightRows.map Grid.ofRows
private theorem box12112_25_gram402_right_eq : splitChild? row12112Orientation.signs box12112_25_gram401_left 0 0 2 3 (43048320462682) true = box12112_25_gram402_right := by decide +kernel

private def box12112_25_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram402_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b263b4536453425343b2b832b5326532431054bab3874296538686b3b873b26364534253b832b532b43242514031431054bab3874296b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b832843140314310b387b873b263b372b8324031b387b873b863b263b37243819283b2635163b37293626532813251329286b276b1657683728381635163538251628632613260322130))).map Grid.toRows)
private def box12112_25_gram403_run0 : Option (Grid 12) := box12112_25_gram403_run0Rows.map Grid.ofRows
private theorem box12112_25_gram403_run0_eq : (box12112_25_gram402_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b263b4536453425343b2b832b5326532431054bab3874296538686b3b873b26364534253b832b532b43242514031431054bab3874296b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b832843140314310b387b873b263b372b8324031b387b873b863b263b37243819283b2635163b37293626532813251329286b276b1657683728381635163538251628632613260322130)) = box12112_25_gram403_run0 := by decide +kernel

private def box12112_25_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram403_run0.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b263b4536453425343b2b832b5326532431054bab3874296538686b3b873b26364534253b832b532b43242514031431054bab3874296b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b832843140314310b387))).map Grid.toRows)
private def box12112_25_gram403_run32 : Option (Grid 12) := box12112_25_gram403_run32Rows.map Grid.ofRows
private theorem box12112_25_gram403_run32_eq : (box12112_25_gram403_run0.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b263b4536453425343b2b832b5326532431054bab3874296538686b3b873b26364534253b832b532b43242514031431054bab3874296b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b832843140314310b387)) = box12112_25_gram403_run32 := by decide +kernel

private def box12112_25_gram403_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram403_run32.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b263b4536453425343b2b832b5326532431054bab3874296538686b3b873b26364534253b832b532))).map Grid.toRows)
private def box12112_25_gram403_run64 : Option (Grid 12) := box12112_25_gram403_run64Rows.map Grid.ofRows
private theorem box12112_25_gram403_run64_eq : (box12112_25_gram403_run32.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b263b4536453425343b2b832b5326532431054bab3874296538686b3b873b26364534253b832b532)) = box12112_25_gram403_run64 := by decide +kernel

private def box12112_25_gram403_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram403_run64.bind (run row12112Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box12112_25_gram403_run96 : Option (Grid 12) := box12112_25_gram403_run96Rows.map Grid.ofRows
private theorem box12112_25_gram403_run96_eq : (box12112_25_gram403_run64.bind (run row12112Orientation.signs 1 0xb1a4)) = box12112_25_gram403_run96 := by decide +kernel

private theorem box12112_25_gram403_run : box12112_25_gram402_left.bind (run row12112Orientation.signs 97 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b263b4536453425343b2b832b5326532431054bab3874296538686b3b873b26364534253b832b532b43242514031431054bab3874296b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b832843140314310b387b873b263b372b8324031b387b873b863b263b37243819283b2635163b37293626532813251329286b276b1657683728381635163538251628632613260322130) = box12112_25_gram403_run96 :=
  run_from_eq row12112Orientation.signs 32 65 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b263b4536453425343b2b832b5326532431054bab3874296538686b3b873b26364534253b832b532b43242514031431054bab3874296b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b832843140314310b387b873b263b372b8324031b387b873b863b263b37243819283b2635163b37293626532813251329286b276b1657683728381635163538251628632613260322130 box12112_25_gram403_run0_eq (run_from_eq row12112Orientation.signs 32 33 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b263b4536453425343b2b832b5326532431054bab3874296538686b3b873b26364534253b832b532b43242514031431054bab3874296b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b832843140314310b387 box12112_25_gram403_run32_eq (run_from_eq row12112Orientation.signs 32 1 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b263b4536453425343b2b832b5326532431054bab3874296538686b3b873b26364534253b832b532 box12112_25_gram403_run64_eq (box12112_25_gram403_run96_eq)))

def box12112_25_gram403 : Tree 12 := .close 97 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b263b4536453425343b2b832b5326532431054bab3874296538686b3b873b26364534253b832b532b43242514031431054bab3874296b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b832843140314310b387b873b263b372b8324031b387b873b863b263b37243819283b2635163b37293626532813251329286b276b1657683728381635163538251628632613260322130
private theorem box12112_25_gram403_checked : box12112_25_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram402_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram403_run (by decide +kernel)

private def box12112_25_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram402_right.bind (run row12112Orientation.signs 5 0x81635162863261322130))).map Grid.toRows)
private def box12112_25_gram404_run0 : Option (Grid 12) := box12112_25_gram404_run0Rows.map Grid.ofRows
private theorem box12112_25_gram404_run0_eq : (box12112_25_gram402_right.bind (run row12112Orientation.signs 5 0x81635162863261322130)) = box12112_25_gram404_run0 := by decide +kernel

private theorem box12112_25_gram404_run : box12112_25_gram402_right.bind (run row12112Orientation.signs 5 0x81635162863261322130) = box12112_25_gram404_run0 :=
  box12112_25_gram404_run0_eq

private def box12112_25_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram404_run0 0 0 3 6 (-39348759127148) false).map Grid.toRows)
private def box12112_25_gram404_left : Option (Grid 12) := box12112_25_gram404_leftRows.map Grid.ofRows
private theorem box12112_25_gram404_left_eq : splitChild? row12112Orientation.signs box12112_25_gram404_run0 0 0 3 6 (-39348759127148) false = box12112_25_gram404_left := by decide +kernel

private def box12112_25_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram404_run0 0 0 3 6 (-39348759127148) true).map Grid.toRows)
private def box12112_25_gram404_right : Option (Grid 12) := box12112_25_gram404_rightRows.map Grid.ofRows
private theorem box12112_25_gram404_right_eq : splitChild? row12112Orientation.signs box12112_25_gram404_run0 0 0 3 6 (-39348759127148) true = box12112_25_gram404_right := by decide +kernel

private def box12112_25_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram404_left.bind (run row12112Orientation.signs 5 0xb376b165768361326032))).map Grid.toRows)
private def box12112_25_gram405_run0 : Option (Grid 12) := box12112_25_gram405_run0Rows.map Grid.ofRows
private theorem box12112_25_gram405_run0_eq : (box12112_25_gram404_left.bind (run row12112Orientation.signs 5 0xb376b165768361326032)) = box12112_25_gram405_run0 := by decide +kernel

private theorem box12112_25_gram405_run : box12112_25_gram404_left.bind (run row12112Orientation.signs 5 0xb376b165768361326032) = box12112_25_gram405_run0 :=
  box12112_25_gram405_run0_eq

private def box12112_25_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram405_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram405_left : Option (Grid 12) := box12112_25_gram405_leftRows.map Grid.ofRows
private theorem box12112_25_gram405_left_eq : splitChild? row12112Orientation.signs box12112_25_gram405_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram405_left := by decide +kernel

private def box12112_25_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram405_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram405_right : Option (Grid 12) := box12112_25_gram405_rightRows.map Grid.ofRows
private theorem box12112_25_gram405_right_eq : splitChild? row12112Orientation.signs box12112_25_gram405_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram405_right := by decide +kernel

private def box12112_25_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram405_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729172713292867283b26365828632))).map Grid.toRows)
private def box12112_25_gram406_run0 : Option (Grid 12) := box12112_25_gram406_run0Rows.map Grid.ofRows
private theorem box12112_25_gram406_run0_eq : (box12112_25_gram405_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729172713292867283b26365828632)) = box12112_25_gram406_run0 := by decide +kernel

private theorem box12112_25_gram406_run : box12112_25_gram405_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729172713292867283b26365828632) = box12112_25_gram406_run0 :=
  box12112_25_gram406_run0_eq

private def box12112_25_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram406_run0 0 0 2 3 (51004988518484) false).map Grid.toRows)
private def box12112_25_gram406_left : Option (Grid 12) := box12112_25_gram406_leftRows.map Grid.ofRows
private theorem box12112_25_gram406_left_eq : splitChild? row12112Orientation.signs box12112_25_gram406_run0 0 0 2 3 (51004988518484) false = box12112_25_gram406_left := by decide +kernel

private def box12112_25_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram406_run0 0 0 2 3 (51004988518484) true).map Grid.toRows)
private def box12112_25_gram406_right : Option (Grid 12) := box12112_25_gram406_rightRows.map Grid.ofRows
private theorem box12112_25_gram406_right_eq : splitChild? row12112Orientation.signs box12112_25_gram406_run0 0 0 2 3 (51004988518484) true = box12112_25_gram406_right := by decide +kernel

private def box12112_25_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram406_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a1947283b563b2636582538291825182b3728632b5328132713251322130))).map Grid.toRows)
private def box12112_25_gram407_run0 : Option (Grid 12) := box12112_25_gram407_run0Rows.map Grid.ofRows
private theorem box12112_25_gram407_run0_eq : (box12112_25_gram406_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a1947283b563b2636582538291825182b3728632b5328132713251322130)) = box12112_25_gram407_run0 := by decide +kernel

private theorem box12112_25_gram407_run : box12112_25_gram406_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a1947283b563b2636582538291825182b3728632b5328132713251322130) = box12112_25_gram407_run0 :=
  box12112_25_gram407_run0_eq

def box12112_25_gram407 : Tree 12 := .close 17 0x21b7b1a5a1947283b563b2636582538291825182b3728632b5328132713251322130
private theorem box12112_25_gram407_checked : box12112_25_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram406_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram407_run (by decide +kernel)

private def box12112_25_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram406_right.bind (run row12112Orientation.signs 30 0xb683b873b8638692b37272b1b271b3219286b1a59285a1947283b5639563b263538291825182b3729562936286326532b13281327132513292712130))).map Grid.toRows)
private def box12112_25_gram408_run0 : Option (Grid 12) := box12112_25_gram408_run0Rows.map Grid.ofRows
private theorem box12112_25_gram408_run0_eq : (box12112_25_gram406_right.bind (run row12112Orientation.signs 30 0xb683b873b8638692b37272b1b271b3219286b1a59285a1947283b5639563b263538291825182b3729562936286326532b13281327132513292712130)) = box12112_25_gram408_run0 := by decide +kernel

private theorem box12112_25_gram408_run : box12112_25_gram406_right.bind (run row12112Orientation.signs 30 0xb683b873b8638692b37272b1b271b3219286b1a59285a1947283b5639563b263538291825182b3729562936286326532b13281327132513292712130) = box12112_25_gram408_run0 :=
  box12112_25_gram408_run0_eq

def box12112_25_gram408 : Tree 12 := .close 30 0xb683b873b8638692b37272b1b271b3219286b1a59285a1947283b5639563b263538291825182b3729562936286326532b13281327132513292712130
private theorem box12112_25_gram408_checked : box12112_25_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram406_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram408_run (by decide +kernel)

def box12112_25_gram406 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729172713292867283b26365828632 2 3 (51004988518484) box12112_25_gram407 box12112_25_gram408
private theorem box12112_25_gram406_checked : box12112_25_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram405_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram406_run box12112_25_gram406_left_eq box12112_25_gram406_right_eq box12112_25_gram407_checked box12112_25_gram408_checked

private def box12112_25_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram405_right.bind (run row12112Orientation.signs 14 0x61949184846161948453648043104031438153829182863281328032))).map Grid.toRows)
private def box12112_25_gram409_run0 : Option (Grid 12) := box12112_25_gram409_run0Rows.map Grid.ofRows
private theorem box12112_25_gram409_run0_eq : (box12112_25_gram405_right.bind (run row12112Orientation.signs 14 0x61949184846161948453648043104031438153829182863281328032)) = box12112_25_gram409_run0 := by decide +kernel

private theorem box12112_25_gram409_run : box12112_25_gram405_right.bind (run row12112Orientation.signs 14 0x61949184846161948453648043104031438153829182863281328032) = box12112_25_gram409_run0 :=
  box12112_25_gram409_run0_eq

def box12112_25_gram409 : Tree 12 := .close 14 0x61949184846161948453648043104031438153829182863281328032
private theorem box12112_25_gram409_checked : box12112_25_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram405_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram409_run (by decide +kernel)

def box12112_25_gram405 : Tree 12 := .split 5 0xb376b165768361326032 2 8 (-106521794291262) box12112_25_gram406 box12112_25_gram409
private theorem box12112_25_gram405_checked : box12112_25_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram404_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram405_run box12112_25_gram405_left_eq box12112_25_gram405_right_eq box12112_25_gram406_checked box12112_25_gram409_checked

private def box12112_25_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram404_right.bind (run row12112Orientation.signs 2 0x61326032))).map Grid.toRows)
private def box12112_25_gram410_run0 : Option (Grid 12) := box12112_25_gram410_run0Rows.map Grid.ofRows
private theorem box12112_25_gram410_run0_eq : (box12112_25_gram404_right.bind (run row12112Orientation.signs 2 0x61326032)) = box12112_25_gram410_run0 := by decide +kernel

private theorem box12112_25_gram410_run : box12112_25_gram404_right.bind (run row12112Orientation.signs 2 0x61326032) = box12112_25_gram410_run0 :=
  box12112_25_gram410_run0_eq

private def box12112_25_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram410_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram410_left : Option (Grid 12) := box12112_25_gram410_leftRows.map Grid.ofRows
private theorem box12112_25_gram410_left_eq : splitChild? row12112Orientation.signs box12112_25_gram410_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram410_left := by decide +kernel

private def box12112_25_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram410_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram410_right : Option (Grid 12) := box12112_25_gram410_rightRows.map Grid.ofRows
private theorem box12112_25_gram410_right_eq : splitChild? row12112Orientation.signs box12112_25_gram410_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram410_right := by decide +kernel

private theorem box12112_25_gram411_run : box12112_25_gram410_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram410_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram410_left

private def box12112_25_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram410_left 0 0 2 3 (51004988518484) false).map Grid.toRows)
private def box12112_25_gram411_left : Option (Grid 12) := box12112_25_gram411_leftRows.map Grid.ofRows
private theorem box12112_25_gram411_left_eq : splitChild? row12112Orientation.signs box12112_25_gram410_left 0 0 2 3 (51004988518484) false = box12112_25_gram411_left := by decide +kernel

private def box12112_25_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram410_left 0 0 2 3 (51004988518484) true).map Grid.toRows)
private def box12112_25_gram411_right : Option (Grid 12) := box12112_25_gram411_rightRows.map Grid.ofRows
private theorem box12112_25_gram411_right_eq : splitChild? row12112Orientation.signs box12112_25_gram410_left 0 0 2 3 (51004988518484) true = box12112_25_gram411_right := by decide +kernel

private def box12112_25_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram411_left.bind (run row12112Orientation.signs 6 0x819491828461813261322130))).map Grid.toRows)
private def box12112_25_gram412_run0 : Option (Grid 12) := box12112_25_gram412_run0Rows.map Grid.ofRows
private theorem box12112_25_gram412_run0_eq : (box12112_25_gram411_left.bind (run row12112Orientation.signs 6 0x819491828461813261322130)) = box12112_25_gram412_run0 := by decide +kernel

private theorem box12112_25_gram412_run : box12112_25_gram411_left.bind (run row12112Orientation.signs 6 0x819491828461813261322130) = box12112_25_gram412_run0 :=
  box12112_25_gram412_run0_eq

def box12112_25_gram412 : Tree 12 := .close 6 0x819491828461813261322130
private theorem box12112_25_gram412_checked : box12112_25_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram411_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram412_run (by decide +kernel)

private def box12112_25_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram411_right.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130))).map Grid.toRows)
private def box12112_25_gram413_run0 : Option (Grid 12) := box12112_25_gram413_run0Rows.map Grid.ofRows
private theorem box12112_25_gram413_run0_eq : (box12112_25_gram411_right.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130)) = box12112_25_gram413_run0 := by decide +kernel

private theorem box12112_25_gram413_run : box12112_25_gram411_right.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130) = box12112_25_gram413_run0 :=
  box12112_25_gram413_run0_eq

def box12112_25_gram413 : Tree 12 := .close 7 0x8194918284618632813261322130
private theorem box12112_25_gram413_checked : box12112_25_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram411_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram413_run (by decide +kernel)

def box12112_25_gram411 : Tree 12 := .split 0 0x0 2 3 (51004988518484) box12112_25_gram412 box12112_25_gram413
private theorem box12112_25_gram411_checked : box12112_25_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram410_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram411_run box12112_25_gram411_left_eq box12112_25_gram411_right_eq box12112_25_gram412_checked box12112_25_gram413_checked

private def box12112_25_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram410_right.bind (run row12112Orientation.signs 15 0x619491846483845384616194648043104031438153829182863281328032))).map Grid.toRows)
private def box12112_25_gram414_run0 : Option (Grid 12) := box12112_25_gram414_run0Rows.map Grid.ofRows
private theorem box12112_25_gram414_run0_eq : (box12112_25_gram410_right.bind (run row12112Orientation.signs 15 0x619491846483845384616194648043104031438153829182863281328032)) = box12112_25_gram414_run0 := by decide +kernel

private theorem box12112_25_gram414_run : box12112_25_gram410_right.bind (run row12112Orientation.signs 15 0x619491846483845384616194648043104031438153829182863281328032) = box12112_25_gram414_run0 :=
  box12112_25_gram414_run0_eq

def box12112_25_gram414 : Tree 12 := .close 15 0x619491846483845384616194648043104031438153829182863281328032
private theorem box12112_25_gram414_checked : box12112_25_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram410_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram414_run (by decide +kernel)

def box12112_25_gram410 : Tree 12 := .split 2 0x61326032 2 8 (-106521794291262) box12112_25_gram411 box12112_25_gram414
private theorem box12112_25_gram410_checked : box12112_25_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram404_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram410_run box12112_25_gram410_left_eq box12112_25_gram410_right_eq box12112_25_gram411_checked box12112_25_gram414_checked

def box12112_25_gram404 : Tree 12 := .split 5 0x81635162863261322130 3 6 (-39348759127148) box12112_25_gram405 box12112_25_gram410
private theorem box12112_25_gram404_checked : box12112_25_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram402_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram404_run box12112_25_gram404_left_eq box12112_25_gram404_right_eq box12112_25_gram405_checked box12112_25_gram410_checked

def box12112_25_gram402 : Tree 12 := .split 0 0x0 2 3 (43048320462682) box12112_25_gram403 box12112_25_gram404
private theorem box12112_25_gram402_checked : box12112_25_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram401_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram402_run box12112_25_gram402_left_eq box12112_25_gram402_right_eq box12112_25_gram403_checked box12112_25_gram404_checked

private def box12112_25_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram401_right.bind (run row12112Orientation.signs 3 0x863242858652))).map Grid.toRows)
private def box12112_25_gram415_run0 : Option (Grid 12) := box12112_25_gram415_run0Rows.map Grid.ofRows
private theorem box12112_25_gram415_run0_eq : (box12112_25_gram401_right.bind (run row12112Orientation.signs 3 0x863242858652)) = box12112_25_gram415_run0 := by decide +kernel

private theorem box12112_25_gram415_run : box12112_25_gram401_right.bind (run row12112Orientation.signs 3 0x863242858652) = box12112_25_gram415_run0 :=
  box12112_25_gram415_run0_eq

private def box12112_25_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram415_run0 0 0 2 3 (43048320462682) false).map Grid.toRows)
private def box12112_25_gram415_left : Option (Grid 12) := box12112_25_gram415_leftRows.map Grid.ofRows
private theorem box12112_25_gram415_left_eq : splitChild? row12112Orientation.signs box12112_25_gram415_run0 0 0 2 3 (43048320462682) false = box12112_25_gram415_left := by decide +kernel

private def box12112_25_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram415_run0 0 0 2 3 (43048320462682) true).map Grid.toRows)
private def box12112_25_gram415_right : Option (Grid 12) := box12112_25_gram415_rightRows.map Grid.ofRows
private theorem box12112_25_gram415_right_eq : splitChild? row12112Orientation.signs box12112_25_gram415_run0 0 0 2 3 (43048320462682) true = box12112_25_gram415_right := by decide +kernel

private def box12112_25_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram415_left.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632))).map Grid.toRows)
private def box12112_25_gram416_run0 : Option (Grid 12) := box12112_25_gram416_run0Rows.map Grid.ofRows
private theorem box12112_25_gram416_run0_eq : (box12112_25_gram415_left.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632)) = box12112_25_gram416_run0 := by decide +kernel

private theorem box12112_25_gram416_run : box12112_25_gram415_left.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632) = box12112_25_gram416_run0 :=
  box12112_25_gram416_run0_eq

def box12112_25_gram416 : Tree 12 := .close 6 0x63b77683863263b776838632
private theorem box12112_25_gram416_checked : box12112_25_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram415_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram416_run (by decide +kernel)

private def box12112_25_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram415_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_25_gram417_run0 : Option (Grid 12) := box12112_25_gram417_run0Rows.map Grid.ofRows
private theorem box12112_25_gram417_run0_eq : (box12112_25_gram415_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130)) = box12112_25_gram417_run0 := by decide +kernel

private theorem box12112_25_gram417_run : box12112_25_gram415_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130) = box12112_25_gram417_run0 :=
  box12112_25_gram417_run0_eq

def box12112_25_gram417 : Tree 12 := .close 11 0x86428432428184314321431042104031438181322130
private theorem box12112_25_gram417_checked : box12112_25_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram415_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram417_run (by decide +kernel)

def box12112_25_gram415 : Tree 12 := .split 3 0x863242858652 2 3 (43048320462682) box12112_25_gram416 box12112_25_gram417
private theorem box12112_25_gram415_checked : box12112_25_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram401_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram415_run box12112_25_gram415_left_eq box12112_25_gram415_right_eq box12112_25_gram416_checked box12112_25_gram417_checked

def box12112_25_gram401 : Tree 12 := .split 3 0x865265326130 2 8 (-95180821442664) box12112_25_gram402 box12112_25_gram415
private theorem box12112_25_gram401_checked : box12112_25_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram383_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram401_run box12112_25_gram401_left_eq box12112_25_gram401_right_eq box12112_25_gram402_checked box12112_25_gram415_checked

def box12112_25_gram383 : Tree 12 := .split 3 0x865265326032 3 6 (-51155392891709) box12112_25_gram384 box12112_25_gram401
theorem box12112_25_gram383_checked : box12112_25_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram382_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram383_run box12112_25_gram383_left_eq box12112_25_gram383_right_eq box12112_25_gram384_checked box12112_25_gram401_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
