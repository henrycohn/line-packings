module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box06.Bounds

/-! # Gram checks for row 5620 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5620_6_gram4_run : box5620_6_gram3_left.bind (run row5620Orientation.signs 0 0x0) = box5620_6_gram3_left :=
  run_from_zero row5620Orientation.signs 0 box5620_6_gram3_left

private def box5620_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram3_left 0 0 1 9 (63219753662580) false).map Grid.toRows)
private def box5620_6_gram4_left : Option (Grid 12) := box5620_6_gram4_leftRows.map Grid.ofRows
private theorem box5620_6_gram4_left_eq : splitChild? row5620Orientation.signs box5620_6_gram3_left 0 0 1 9 (63219753662580) false = box5620_6_gram4_left := by decide +kernel

private def box5620_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram3_left 0 0 1 9 (63219753662580) true).map Grid.toRows)
private def box5620_6_gram4_right : Option (Grid 12) := box5620_6_gram4_rightRows.map Grid.ofRows
private theorem box5620_6_gram4_right_eq : splitChild? row5620Orientation.signs box5620_6_gram3_left 0 0 1 9 (63219753662580) true = box5620_6_gram4_right := by decide +kernel

private theorem box5620_6_gram5_run : box5620_6_gram4_left.bind (run row5620Orientation.signs 0 0x0) = box5620_6_gram4_left :=
  run_from_zero row5620Orientation.signs 0 box5620_6_gram4_left

private def box5620_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram4_left 0 0 3 9 (-167058242280947) false).map Grid.toRows)
private def box5620_6_gram5_left : Option (Grid 12) := box5620_6_gram5_leftRows.map Grid.ofRows
private theorem box5620_6_gram5_left_eq : splitChild? row5620Orientation.signs box5620_6_gram4_left 0 0 3 9 (-167058242280947) false = box5620_6_gram5_left := by decide +kernel

private def box5620_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram4_left 0 0 3 9 (-167058242280947) true).map Grid.toRows)
private def box5620_6_gram5_right : Option (Grid 12) := box5620_6_gram5_rightRows.map Grid.ofRows
private theorem box5620_6_gram5_right_eq : splitChild? row5620Orientation.signs box5620_6_gram4_left 0 0 3 9 (-167058242280947) true = box5620_6_gram5_right := by decide +kernel

private def box5620_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram5_left.bind (run row5620Orientation.signs 7 0x4290403172637693906398434391))).map Grid.toRows)
private def box5620_6_gram6_run0 : Option (Grid 12) := box5620_6_gram6_run0Rows.map Grid.ofRows
private theorem box5620_6_gram6_run0_eq : (box5620_6_gram5_left.bind (run row5620Orientation.signs 7 0x4290403172637693906398434391)) = box5620_6_gram6_run0 := by decide +kernel

private theorem box5620_6_gram6_run : box5620_6_gram5_left.bind (run row5620Orientation.signs 7 0x4290403172637693906398434391) = box5620_6_gram6_run0 :=
  box5620_6_gram6_run0_eq

private def box5620_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram6_run0 0 0 7 9 (-183085206186910) false).map Grid.toRows)
private def box5620_6_gram6_left : Option (Grid 12) := box5620_6_gram6_leftRows.map Grid.ofRows
private theorem box5620_6_gram6_left_eq : splitChild? row5620Orientation.signs box5620_6_gram6_run0 0 0 7 9 (-183085206186910) false = box5620_6_gram6_left := by decide +kernel

private def box5620_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram6_run0 0 0 7 9 (-183085206186910) true).map Grid.toRows)
private def box5620_6_gram6_right : Option (Grid 12) := box5620_6_gram6_rightRows.map Grid.ofRows
private theorem box5620_6_gram6_right_eq : splitChild? row5620Orientation.signs box5620_6_gram6_run0 0 0 7 9 (-183085206186910) true = box5620_6_gram6_right := by decide +kernel

private def box5620_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram6_left.bind (run row5620Orientation.signs 2 0xa193a397))).map Grid.toRows)
private def box5620_6_gram7_run0 : Option (Grid 12) := box5620_6_gram7_run0Rows.map Grid.ofRows
private theorem box5620_6_gram7_run0_eq : (box5620_6_gram6_left.bind (run row5620Orientation.signs 2 0xa193a397)) = box5620_6_gram7_run0 := by decide +kernel

private theorem box5620_6_gram7_run : box5620_6_gram6_left.bind (run row5620Orientation.signs 2 0xa193a397) = box5620_6_gram7_run0 :=
  box5620_6_gram7_run0_eq

private def box5620_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram7_run0 0 0 1 9 (41613664457315) false).map Grid.toRows)
private def box5620_6_gram7_left : Option (Grid 12) := box5620_6_gram7_leftRows.map Grid.ofRows
private theorem box5620_6_gram7_left_eq : splitChild? row5620Orientation.signs box5620_6_gram7_run0 0 0 1 9 (41613664457315) false = box5620_6_gram7_left := by decide +kernel

private def box5620_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram7_run0 0 0 1 9 (41613664457315) true).map Grid.toRows)
private def box5620_6_gram7_right : Option (Grid 12) := box5620_6_gram7_rightRows.map Grid.ofRows
private theorem box5620_6_gram7_right_eq : splitChild? row5620Orientation.signs box5620_6_gram7_run0 0 0 1 9 (41613664457315) true = box5620_6_gram7_right := by decide +kernel

private def box5620_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram7_left.bind (run row5620Orientation.signs 8 0x91727132321072a9a29595a2a291926172902190a1947143a4929072427074a972a9a295a493729395a24391429192619031))).map Grid.toRows)
private def box5620_6_gram8_run0 : Option (Grid 12) := box5620_6_gram8_run0Rows.map Grid.ofRows
private theorem box5620_6_gram8_run0_eq : (box5620_6_gram7_left.bind (run row5620Orientation.signs 8 0x91727132321072a9a29595a2a291926172902190a1947143a4929072427074a972a9a295a493729395a24391429192619031)) = box5620_6_gram8_run0 := by decide +kernel

private def box5620_6_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram8_run0.bind (run row5620Orientation.signs 8 0x91727132321072a9a29595a2a291926172902190a1947143a4929072427074a972a9))).map Grid.toRows)
private def box5620_6_gram8_run8 : Option (Grid 12) := box5620_6_gram8_run8Rows.map Grid.ofRows
private theorem box5620_6_gram8_run8_eq : (box5620_6_gram8_run0.bind (run row5620Orientation.signs 8 0x91727132321072a9a29595a2a291926172902190a1947143a4929072427074a972a9)) = box5620_6_gram8_run8 := by decide +kernel

private def box5620_6_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram8_run8.bind (run row5620Orientation.signs 8 0x91727132321072a9a29595a2a29192617290))).map Grid.toRows)
private def box5620_6_gram8_run16 : Option (Grid 12) := box5620_6_gram8_run16Rows.map Grid.ofRows
private theorem box5620_6_gram8_run16_eq : (box5620_6_gram8_run8.bind (run row5620Orientation.signs 8 0x91727132321072a9a29595a2a29192617290)) = box5620_6_gram8_run16 := by decide +kernel

private def box5620_6_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram8_run16.bind (run row5620Orientation.signs 1 0x9172))).map Grid.toRows)
private def box5620_6_gram8_run24 : Option (Grid 12) := box5620_6_gram8_run24Rows.map Grid.ofRows
private theorem box5620_6_gram8_run24_eq : (box5620_6_gram8_run16.bind (run row5620Orientation.signs 1 0x9172)) = box5620_6_gram8_run24 := by decide +kernel

private theorem box5620_6_gram8_run : box5620_6_gram7_left.bind (run row5620Orientation.signs 25 0x91727132321072a9a29595a2a291926172902190a1947143a4929072427074a972a9a295a493729395a24391429192619031) = box5620_6_gram8_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x91727132321072a9a29595a2a291926172902190a1947143a4929072427074a972a9a295a493729395a24391429192619031 box5620_6_gram8_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x91727132321072a9a29595a2a291926172902190a1947143a4929072427074a972a9 box5620_6_gram8_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x91727132321072a9a29595a2a29192617290 box5620_6_gram8_run16_eq (box5620_6_gram8_run24_eq)))

def box5620_6_gram8 : Tree 12 := .close 25 0x91727132321072a9a29595a2a291926172902190a1947143a4929072427074a972a9a295a493729395a24391429192619031
private theorem box5620_6_gram8_checked : box5620_6_gram8.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box5620_6_gram8_run (by decide +kernel)

private def box5620_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram7_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_6_gram9_run0 : Option (Grid 12) := box5620_6_gram9_run0Rows.map Grid.ofRows
private theorem box5620_6_gram9_run0_eq : (box5620_6_gram7_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_6_gram9_run0 := by decide +kernel

private theorem box5620_6_gram9_run : box5620_6_gram7_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_6_gram9_run0 :=
  box5620_6_gram9_run0_eq

def box5620_6_gram9 : Tree 12 := .close 1 0x9031
private theorem box5620_6_gram9_checked : box5620_6_gram9.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram9_run (by decide +kernel)

def box5620_6_gram7 : Tree 12 := .split 2 0xa193a397 1 9 (41613664457315) box5620_6_gram8 box5620_6_gram9
private theorem box5620_6_gram7_checked : box5620_6_gram7.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram7_run box5620_6_gram7_left_eq box5620_6_gram7_right_eq box5620_6_gram8_checked box5620_6_gram9_checked

private def box5620_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram6_right.bind (run row5620Orientation.signs 2 0xa193a397))).map Grid.toRows)
private def box5620_6_gram10_run0 : Option (Grid 12) := box5620_6_gram10_run0Rows.map Grid.ofRows
private theorem box5620_6_gram10_run0_eq : (box5620_6_gram6_right.bind (run row5620Orientation.signs 2 0xa193a397)) = box5620_6_gram10_run0 := by decide +kernel

private theorem box5620_6_gram10_run : box5620_6_gram6_right.bind (run row5620Orientation.signs 2 0xa193a397) = box5620_6_gram10_run0 :=
  box5620_6_gram10_run0_eq

private def box5620_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram10_run0 0 0 1 9 (41613664457315) false).map Grid.toRows)
private def box5620_6_gram10_left : Option (Grid 12) := box5620_6_gram10_leftRows.map Grid.ofRows
private theorem box5620_6_gram10_left_eq : splitChild? row5620Orientation.signs box5620_6_gram10_run0 0 0 1 9 (41613664457315) false = box5620_6_gram10_left := by decide +kernel

private def box5620_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram10_run0 0 0 1 9 (41613664457315) true).map Grid.toRows)
private def box5620_6_gram10_right : Option (Grid 12) := box5620_6_gram10_rightRows.map Grid.ofRows
private theorem box5620_6_gram10_right_eq : splitChild? row5620Orientation.signs box5620_6_gram10_run0 0 0 1 9 (41613664457315) true = box5620_6_gram10_right := by decide +kernel

private def box5620_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram10_left.bind (run row5620Orientation.signs 8 0x904343929372907292614031729021904270321043a972a9a295327495a2a4927492907292612190427072a9a297a29595a290727290429072a9a297a2954283904395a2a29182914031729074a972a9a295a194a493814395a24391429192619031))).map Grid.toRows)
private def box5620_6_gram11_run0 : Option (Grid 12) := box5620_6_gram11_run0Rows.map Grid.ofRows
private theorem box5620_6_gram11_run0_eq : (box5620_6_gram10_left.bind (run row5620Orientation.signs 8 0x904343929372907292614031729021904270321043a972a9a295327495a2a4927492907292612190427072a9a297a29595a290727290429072a9a297a2954283904395a2a29182914031729074a972a9a295a194a493814395a24391429192619031)) = box5620_6_gram11_run0 := by decide +kernel

private def box5620_6_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram11_run0.bind (run row5620Orientation.signs 8 0x904343929372907292614031729021904270321043a972a9a295327495a2a4927492907292612190427072a9a297a29595a290727290429072a9a297a2954283904395a2a29182914031729074a972a9a295))).map Grid.toRows)
private def box5620_6_gram11_run8 : Option (Grid 12) := box5620_6_gram11_run8Rows.map Grid.ofRows
private theorem box5620_6_gram11_run8_eq : (box5620_6_gram11_run0.bind (run row5620Orientation.signs 8 0x904343929372907292614031729021904270321043a972a9a295327495a2a4927492907292612190427072a9a297a29595a290727290429072a9a297a2954283904395a2a29182914031729074a972a9a295)) = box5620_6_gram11_run8 := by decide +kernel

private def box5620_6_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram11_run8.bind (run row5620Orientation.signs 8 0x904343929372907292614031729021904270321043a972a9a295327495a2a4927492907292612190427072a9a297a29595a290727290429072a9a297a29542839043))).map Grid.toRows)
private def box5620_6_gram11_run16 : Option (Grid 12) := box5620_6_gram11_run16Rows.map Grid.ofRows
private theorem box5620_6_gram11_run16_eq : (box5620_6_gram11_run8.bind (run row5620Orientation.signs 8 0x904343929372907292614031729021904270321043a972a9a295327495a2a4927492907292612190427072a9a297a29595a290727290429072a9a297a29542839043)) = box5620_6_gram11_run16 := by decide +kernel

private def box5620_6_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram11_run16.bind (run row5620Orientation.signs 8 0x904343929372907292614031729021904270321043a972a9a295327495a2a4927492907292612190427072a9a297a29595a2))).map Grid.toRows)
private def box5620_6_gram11_run24 : Option (Grid 12) := box5620_6_gram11_run24Rows.map Grid.ofRows
private theorem box5620_6_gram11_run24_eq : (box5620_6_gram11_run16.bind (run row5620Orientation.signs 8 0x904343929372907292614031729021904270321043a972a9a295327495a2a4927492907292612190427072a9a297a29595a2)) = box5620_6_gram11_run24 := by decide +kernel

private def box5620_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram11_run24.bind (run row5620Orientation.signs 8 0x904343929372907292614031729021904270321043a972a9a295327495a2a4927492))).map Grid.toRows)
private def box5620_6_gram11_run32 : Option (Grid 12) := box5620_6_gram11_run32Rows.map Grid.ofRows
private theorem box5620_6_gram11_run32_eq : (box5620_6_gram11_run24.bind (run row5620Orientation.signs 8 0x904343929372907292614031729021904270321043a972a9a295327495a2a4927492)) = box5620_6_gram11_run32 := by decide +kernel

private def box5620_6_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram11_run32.bind (run row5620Orientation.signs 8 0x904343929372907292614031729021904270))).map Grid.toRows)
private def box5620_6_gram11_run40 : Option (Grid 12) := box5620_6_gram11_run40Rows.map Grid.ofRows
private theorem box5620_6_gram11_run40_eq : (box5620_6_gram11_run32.bind (run row5620Orientation.signs 8 0x904343929372907292614031729021904270)) = box5620_6_gram11_run40 := by decide +kernel

private def box5620_6_gram11_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram11_run40.bind (run row5620Orientation.signs 1 0x9043))).map Grid.toRows)
private def box5620_6_gram11_run48 : Option (Grid 12) := box5620_6_gram11_run48Rows.map Grid.ofRows
private theorem box5620_6_gram11_run48_eq : (box5620_6_gram11_run40.bind (run row5620Orientation.signs 1 0x9043)) = box5620_6_gram11_run48 := by decide +kernel

private theorem box5620_6_gram11_run : box5620_6_gram10_left.bind (run row5620Orientation.signs 49 0x904343929372907292614031729021904270321043a972a9a295327495a2a4927492907292612190427072a9a297a29595a290727290429072a9a297a2954283904395a2a29182914031729074a972a9a295a194a493814395a24391429192619031) = box5620_6_gram11_run48 :=
  run_from_eq row5620Orientation.signs 8 41 0x904343929372907292614031729021904270321043a972a9a295327495a2a4927492907292612190427072a9a297a29595a290727290429072a9a297a2954283904395a2a29182914031729074a972a9a295a194a493814395a24391429192619031 box5620_6_gram11_run0_eq (run_from_eq row5620Orientation.signs 8 33 0x904343929372907292614031729021904270321043a972a9a295327495a2a4927492907292612190427072a9a297a29595a290727290429072a9a297a2954283904395a2a29182914031729074a972a9a295 box5620_6_gram11_run8_eq (run_from_eq row5620Orientation.signs 8 25 0x904343929372907292614031729021904270321043a972a9a295327495a2a4927492907292612190427072a9a297a29595a290727290429072a9a297a29542839043 box5620_6_gram11_run16_eq (run_from_eq row5620Orientation.signs 8 17 0x904343929372907292614031729021904270321043a972a9a295327495a2a4927492907292612190427072a9a297a29595a2 box5620_6_gram11_run24_eq (run_from_eq row5620Orientation.signs 8 9 0x904343929372907292614031729021904270321043a972a9a295327495a2a4927492 box5620_6_gram11_run32_eq (run_from_eq row5620Orientation.signs 8 1 0x904343929372907292614031729021904270 box5620_6_gram11_run40_eq (box5620_6_gram11_run48_eq))))))

def box5620_6_gram11 : Tree 12 := .close 49 0x904343929372907292614031729021904270321043a972a9a295327495a2a4927492907292612190427072a9a297a29595a290727290429072a9a297a2954283904395a2a29182914031729074a972a9a295a194a493814395a24391429192619031
private theorem box5620_6_gram11_checked : box5620_6_gram11.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box5620_6_gram11_run (by decide +kernel)

private def box5620_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram10_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_6_gram12_run0 : Option (Grid 12) := box5620_6_gram12_run0Rows.map Grid.ofRows
private theorem box5620_6_gram12_run0_eq : (box5620_6_gram10_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_6_gram12_run0 := by decide +kernel

private theorem box5620_6_gram12_run : box5620_6_gram10_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_6_gram12_run0 :=
  box5620_6_gram12_run0_eq

def box5620_6_gram12 : Tree 12 := .close 1 0x9031
private theorem box5620_6_gram12_checked : box5620_6_gram12.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram12_run (by decide +kernel)

def box5620_6_gram10 : Tree 12 := .split 2 0xa193a397 1 9 (41613664457315) box5620_6_gram11 box5620_6_gram12
private theorem box5620_6_gram10_checked : box5620_6_gram10.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box5620_6_gram10_run box5620_6_gram10_left_eq box5620_6_gram10_right_eq box5620_6_gram11_checked box5620_6_gram12_checked

def box5620_6_gram6 : Tree 12 := .split 7 0x4290403172637693906398434391 7 9 (-183085206186910) box5620_6_gram7 box5620_6_gram10
private theorem box5620_6_gram6_checked : box5620_6_gram6.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram6_run box5620_6_gram6_left_eq box5620_6_gram6_right_eq box5620_6_gram7_checked box5620_6_gram10_checked

private def box5620_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram5_right.bind (run row5620Orientation.signs 4 0x7483726376939063))).map Grid.toRows)
private def box5620_6_gram13_run0 : Option (Grid 12) := box5620_6_gram13_run0Rows.map Grid.ofRows
private theorem box5620_6_gram13_run0_eq : (box5620_6_gram5_right.bind (run row5620Orientation.signs 4 0x7483726376939063)) = box5620_6_gram13_run0 := by decide +kernel

private theorem box5620_6_gram13_run : box5620_6_gram5_right.bind (run row5620Orientation.signs 4 0x7483726376939063) = box5620_6_gram13_run0 :=
  box5620_6_gram13_run0_eq

private def box5620_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram13_run0 0 0 7 9 (-183085206186910) false).map Grid.toRows)
private def box5620_6_gram13_left : Option (Grid 12) := box5620_6_gram13_leftRows.map Grid.ofRows
private theorem box5620_6_gram13_left_eq : splitChild? row5620Orientation.signs box5620_6_gram13_run0 0 0 7 9 (-183085206186910) false = box5620_6_gram13_left := by decide +kernel

private def box5620_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram13_run0 0 0 7 9 (-183085206186910) true).map Grid.toRows)
private def box5620_6_gram13_right : Option (Grid 12) := box5620_6_gram13_rightRows.map Grid.ofRows
private theorem box5620_6_gram13_right_eq : splitChild? row5620Orientation.signs box5620_6_gram13_run0 0 0 7 9 (-183085206186910) true = box5620_6_gram13_right := by decide +kernel

private def box5620_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram13_left.bind (run row5620Orientation.signs 3 0xa293a193a397))).map Grid.toRows)
private def box5620_6_gram14_run0 : Option (Grid 12) := box5620_6_gram14_run0Rows.map Grid.ofRows
private theorem box5620_6_gram14_run0_eq : (box5620_6_gram13_left.bind (run row5620Orientation.signs 3 0xa293a193a397)) = box5620_6_gram14_run0 := by decide +kernel

private theorem box5620_6_gram14_run : box5620_6_gram13_left.bind (run row5620Orientation.signs 3 0xa293a193a397) = box5620_6_gram14_run0 :=
  box5620_6_gram14_run0_eq

private def box5620_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram14_run0 0 0 1 9 (41641930874279) false).map Grid.toRows)
private def box5620_6_gram14_left : Option (Grid 12) := box5620_6_gram14_leftRows.map Grid.ofRows
private theorem box5620_6_gram14_left_eq : splitChild? row5620Orientation.signs box5620_6_gram14_run0 0 0 1 9 (41641930874279) false = box5620_6_gram14_left := by decide +kernel

private def box5620_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram14_run0 0 0 1 9 (41641930874279) true).map Grid.toRows)
private def box5620_6_gram14_right : Option (Grid 12) := box5620_6_gram14_rightRows.map Grid.ofRows
private theorem box5620_6_gram14_right_eq : splitChild? row5620Orientation.signs box5620_6_gram14_run0 0 0 1 9 (41641930874279) true = box5620_6_gram14_right := by decide +kernel

private def box5620_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram14_left.bind (run row5620Orientation.signs 8 0x21a9a197a295a19471932193917395a2a492719293727132a2919261723142702130321072a93297a295a194714395a2a49274927192a13292614270213072a9a2973297a29595a27492403172a9a295a293729395a24391429140919261))).map Grid.toRows)
private def box5620_6_gram15_run0 : Option (Grid 12) := box5620_6_gram15_run0Rows.map Grid.ofRows
private theorem box5620_6_gram15_run0_eq : (box5620_6_gram14_left.bind (run row5620Orientation.signs 8 0x21a9a197a295a19471932193917395a2a492719293727132a2919261723142702130321072a93297a295a194714395a2a49274927192a13292614270213072a9a2973297a29595a27492403172a9a295a293729395a24391429140919261)) = box5620_6_gram15_run0 := by decide +kernel

private def box5620_6_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram15_run0.bind (run row5620Orientation.signs 8 0x21a9a197a295a19471932193917395a2a492719293727132a2919261723142702130321072a93297a295a194714395a2a49274927192a13292614270213072a9a2973297a29595a27492403172a9))).map Grid.toRows)
private def box5620_6_gram15_run8 : Option (Grid 12) := box5620_6_gram15_run8Rows.map Grid.ofRows
private theorem box5620_6_gram15_run8_eq : (box5620_6_gram15_run0.bind (run row5620Orientation.signs 8 0x21a9a197a295a19471932193917395a2a492719293727132a2919261723142702130321072a93297a295a194714395a2a49274927192a13292614270213072a9a2973297a29595a27492403172a9)) = box5620_6_gram15_run8 := by decide +kernel

private def box5620_6_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram15_run8.bind (run row5620Orientation.signs 8 0x21a9a197a295a19471932193917395a2a492719293727132a2919261723142702130321072a93297a295a194714395a2a49274927192a132926142702130))).map Grid.toRows)
private def box5620_6_gram15_run16 : Option (Grid 12) := box5620_6_gram15_run16Rows.map Grid.ofRows
private theorem box5620_6_gram15_run16_eq : (box5620_6_gram15_run8.bind (run row5620Orientation.signs 8 0x21a9a197a295a19471932193917395a2a492719293727132a2919261723142702130321072a93297a295a194714395a2a49274927192a132926142702130)) = box5620_6_gram15_run16 := by decide +kernel

private def box5620_6_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram15_run16.bind (run row5620Orientation.signs 8 0x21a9a197a295a19471932193917395a2a492719293727132a2919261723142702130321072a93297a295a1947143))).map Grid.toRows)
private def box5620_6_gram15_run24 : Option (Grid 12) := box5620_6_gram15_run24Rows.map Grid.ofRows
private theorem box5620_6_gram15_run24_eq : (box5620_6_gram15_run16.bind (run row5620Orientation.signs 8 0x21a9a197a295a19471932193917395a2a492719293727132a2919261723142702130321072a93297a295a1947143)) = box5620_6_gram15_run24 := by decide +kernel

private def box5620_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram15_run24.bind (run row5620Orientation.signs 8 0x21a9a197a295a19471932193917395a2a492719293727132a29192617231))).map Grid.toRows)
private def box5620_6_gram15_run32 : Option (Grid 12) := box5620_6_gram15_run32Rows.map Grid.ofRows
private theorem box5620_6_gram15_run32_eq : (box5620_6_gram15_run24.bind (run row5620Orientation.signs 8 0x21a9a197a295a19471932193917395a2a492719293727132a29192617231)) = box5620_6_gram15_run32 := by decide +kernel

private def box5620_6_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram15_run32.bind (run row5620Orientation.signs 7 0x21a9a197a295a194719321939173))).map Grid.toRows)
private def box5620_6_gram15_run40 : Option (Grid 12) := box5620_6_gram15_run40Rows.map Grid.ofRows
private theorem box5620_6_gram15_run40_eq : (box5620_6_gram15_run32.bind (run row5620Orientation.signs 7 0x21a9a197a295a194719321939173)) = box5620_6_gram15_run40 := by decide +kernel

private theorem box5620_6_gram15_run : box5620_6_gram14_left.bind (run row5620Orientation.signs 47 0x21a9a197a295a19471932193917395a2a492719293727132a2919261723142702130321072a93297a295a194714395a2a49274927192a13292614270213072a9a2973297a29595a27492403172a9a295a293729395a24391429140919261) = box5620_6_gram15_run40 :=
  run_from_eq row5620Orientation.signs 8 39 0x21a9a197a295a19471932193917395a2a492719293727132a2919261723142702130321072a93297a295a194714395a2a49274927192a13292614270213072a9a2973297a29595a27492403172a9a295a293729395a24391429140919261 box5620_6_gram15_run0_eq (run_from_eq row5620Orientation.signs 8 31 0x21a9a197a295a19471932193917395a2a492719293727132a2919261723142702130321072a93297a295a194714395a2a49274927192a13292614270213072a9a2973297a29595a27492403172a9 box5620_6_gram15_run8_eq (run_from_eq row5620Orientation.signs 8 23 0x21a9a197a295a19471932193917395a2a492719293727132a2919261723142702130321072a93297a295a194714395a2a49274927192a132926142702130 box5620_6_gram15_run16_eq (run_from_eq row5620Orientation.signs 8 15 0x21a9a197a295a19471932193917395a2a492719293727132a2919261723142702130321072a93297a295a1947143 box5620_6_gram15_run24_eq (run_from_eq row5620Orientation.signs 8 7 0x21a9a197a295a19471932193917395a2a492719293727132a29192617231 box5620_6_gram15_run32_eq (box5620_6_gram15_run40_eq)))))

def box5620_6_gram15 : Tree 12 := .close 47 0x21a9a197a295a19471932193917395a2a492719293727132a2919261723142702130321072a93297a295a194714395a2a49274927192a13292614270213072a9a2973297a29595a27492403172a9a295a293729395a24391429140919261
private theorem box5620_6_gram15_checked : box5620_6_gram15.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box5620_6_gram15_run (by decide +kernel)

private def box5620_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram14_right.bind (run row5620Orientation.signs 2 0x82918194))).map Grid.toRows)
private def box5620_6_gram16_run0 : Option (Grid 12) := box5620_6_gram16_run0Rows.map Grid.ofRows
private theorem box5620_6_gram16_run0_eq : (box5620_6_gram14_right.bind (run row5620Orientation.signs 2 0x82918194)) = box5620_6_gram16_run0 := by decide +kernel

private theorem box5620_6_gram16_run : box5620_6_gram14_right.bind (run row5620Orientation.signs 2 0x82918194) = box5620_6_gram16_run0 :=
  box5620_6_gram16_run0_eq

private def box5620_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram16_run0 0 0 3 9 (-147400396177899) false).map Grid.toRows)
private def box5620_6_gram16_left : Option (Grid 12) := box5620_6_gram16_leftRows.map Grid.ofRows
private theorem box5620_6_gram16_left_eq : splitChild? row5620Orientation.signs box5620_6_gram16_run0 0 0 3 9 (-147400396177899) false = box5620_6_gram16_left := by decide +kernel

private def box5620_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram16_run0 0 0 3 9 (-147400396177899) true).map Grid.toRows)
private def box5620_6_gram16_right : Option (Grid 12) := box5620_6_gram16_rightRows.map Grid.ofRows
private theorem box5620_6_gram16_right_eq : splitChild? row5620Orientation.signs box5620_6_gram16_run0 0 0 3 9 (-147400396177899) true = box5620_6_gram16_right := by decide +kernel

private def box5620_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram16_left.bind (run row5620Orientation.signs 8 0x937272a99286a295729395a2829198418130a293804380628291803121908396819490639843439140919031))).map Grid.toRows)
private def box5620_6_gram17_run0 : Option (Grid 12) := box5620_6_gram17_run0Rows.map Grid.ofRows
private theorem box5620_6_gram17_run0_eq : (box5620_6_gram16_left.bind (run row5620Orientation.signs 8 0x937272a99286a295729395a2829198418130a293804380628291803121908396819490639843439140919031)) = box5620_6_gram17_run0 := by decide +kernel

private def box5620_6_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram17_run0.bind (run row5620Orientation.signs 8 0x937272a99286a295729395a2829198418130a2938043806282918031))).map Grid.toRows)
private def box5620_6_gram17_run8 : Option (Grid 12) := box5620_6_gram17_run8Rows.map Grid.ofRows
private theorem box5620_6_gram17_run8_eq : (box5620_6_gram17_run0.bind (run row5620Orientation.signs 8 0x937272a99286a295729395a2829198418130a2938043806282918031)) = box5620_6_gram17_run8 := by decide +kernel

private def box5620_6_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram17_run8.bind (run row5620Orientation.signs 6 0x937272a99286a295729395a2))).map Grid.toRows)
private def box5620_6_gram17_run16 : Option (Grid 12) := box5620_6_gram17_run16Rows.map Grid.ofRows
private theorem box5620_6_gram17_run16_eq : (box5620_6_gram17_run8.bind (run row5620Orientation.signs 6 0x937272a99286a295729395a2)) = box5620_6_gram17_run16 := by decide +kernel

private theorem box5620_6_gram17_run : box5620_6_gram16_left.bind (run row5620Orientation.signs 22 0x937272a99286a295729395a2829198418130a293804380628291803121908396819490639843439140919031) = box5620_6_gram17_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x937272a99286a295729395a2829198418130a293804380628291803121908396819490639843439140919031 box5620_6_gram17_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x937272a99286a295729395a2829198418130a2938043806282918031 box5620_6_gram17_run8_eq (box5620_6_gram17_run16_eq))

def box5620_6_gram17 : Tree 12 := .close 22 0x937272a99286a295729395a2829198418130a293804380628291803121908396819490639843439140919031
private theorem box5620_6_gram17_checked : box5620_6_gram17.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box5620_6_gram17_run (by decide +kernel)

private def box5620_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram16_right.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a932969286a29350629832a13260328291984121303210a2958194a29395a28162983282912130a39732968194a2939832))).map Grid.toRows)
private def box5620_6_gram18_run0 : Option (Grid 12) := box5620_6_gram18_run0Rows.map Grid.ofRows
private theorem box5620_6_gram18_run0_eq : (box5620_6_gram16_right.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a932969286a29350629832a13260328291984121303210a2958194a29395a28162983282912130a39732968194a2939832)) = box5620_6_gram18_run0 := by decide +kernel

private def box5620_6_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram18_run0.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a932969286a29350629832a13260328291984121303210a2958194a29395a28162))).map Grid.toRows)
private def box5620_6_gram18_run8 : Option (Grid 12) := box5620_6_gram18_run8Rows.map Grid.ofRows
private theorem box5620_6_gram18_run8_eq : (box5620_6_gram18_run0.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a932969286a29350629832a13260328291984121303210a2958194a29395a28162)) = box5620_6_gram18_run8 := by decide +kernel

private def box5620_6_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram18_run8.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a932969286a29350629832a13260328291))).map Grid.toRows)
private def box5620_6_gram18_run16 : Option (Grid 12) := box5620_6_gram18_run16Rows.map Grid.ofRows
private theorem box5620_6_gram18_run16_eq : (box5620_6_gram18_run8.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a932969286a29350629832a13260328291)) = box5620_6_gram18_run16 := by decide +kernel

private def box5620_6_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram18_run16.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a9))).map Grid.toRows)
private def box5620_6_gram18_run24 : Option (Grid 12) := box5620_6_gram18_run24Rows.map Grid.ofRows
private theorem box5620_6_gram18_run24_eq : (box5620_6_gram18_run16.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a9)) = box5620_6_gram18_run24 := by decide +kernel

private def box5620_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram18_run24.bind (run row5620Orientation.signs 2 0x32a992a5))).map Grid.toRows)
private def box5620_6_gram18_run32 : Option (Grid 12) := box5620_6_gram18_run32Rows.map Grid.ofRows
private theorem box5620_6_gram18_run32_eq : (box5620_6_gram18_run24.bind (run row5620Orientation.signs 2 0x32a992a5)) = box5620_6_gram18_run32 := by decide +kernel

private theorem box5620_6_gram18_run : box5620_6_gram16_right.bind (run row5620Orientation.signs 34 0x32a992a5a295a29395a2952121305120321051a932969286a29350629832a13260328291984121303210a2958194a29395a28162983282912130a39732968194a2939832) = box5620_6_gram18_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x32a992a5a295a29395a2952121305120321051a932969286a29350629832a13260328291984121303210a2958194a29395a28162983282912130a39732968194a2939832 box5620_6_gram18_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x32a992a5a295a29395a2952121305120321051a932969286a29350629832a13260328291984121303210a2958194a29395a28162 box5620_6_gram18_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x32a992a5a295a29395a2952121305120321051a932969286a29350629832a13260328291 box5620_6_gram18_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x32a992a5a295a29395a2952121305120321051a9 box5620_6_gram18_run24_eq (box5620_6_gram18_run32_eq))))

def box5620_6_gram18 : Tree 12 := .close 34 0x32a992a5a295a29395a2952121305120321051a932969286a29350629832a13260328291984121303210a2958194a29395a28162983282912130a39732968194a2939832
private theorem box5620_6_gram18_checked : box5620_6_gram18.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram18_run (by decide +kernel)

def box5620_6_gram16 : Tree 12 := .split 2 0x82918194 3 9 (-147400396177899) box5620_6_gram17 box5620_6_gram18
private theorem box5620_6_gram16_checked : box5620_6_gram16.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box5620_6_gram16_run box5620_6_gram16_left_eq box5620_6_gram16_right_eq box5620_6_gram17_checked box5620_6_gram18_checked

def box5620_6_gram14 : Tree 12 := .split 3 0xa293a193a397 1 9 (41641930874279) box5620_6_gram15 box5620_6_gram16
private theorem box5620_6_gram14_checked : box5620_6_gram14.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram14_run box5620_6_gram14_left_eq box5620_6_gram14_right_eq box5620_6_gram15_checked box5620_6_gram16_checked

private def box5620_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram13_right.bind (run row5620Orientation.signs 2 0xa293a397))).map Grid.toRows)
private def box5620_6_gram19_run0 : Option (Grid 12) := box5620_6_gram19_run0Rows.map Grid.ofRows
private theorem box5620_6_gram19_run0_eq : (box5620_6_gram13_right.bind (run row5620Orientation.signs 2 0xa293a397)) = box5620_6_gram19_run0 := by decide +kernel

private theorem box5620_6_gram19_run : box5620_6_gram13_right.bind (run row5620Orientation.signs 2 0xa293a397) = box5620_6_gram19_run0 :=
  box5620_6_gram19_run0_eq

private def box5620_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram19_run0 0 0 1 9 (41641930874279) false).map Grid.toRows)
private def box5620_6_gram19_left : Option (Grid 12) := box5620_6_gram19_leftRows.map Grid.ofRows
private theorem box5620_6_gram19_left_eq : splitChild? row5620Orientation.signs box5620_6_gram19_run0 0 0 1 9 (41641930874279) false = box5620_6_gram19_left := by decide +kernel

private def box5620_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram19_run0 0 0 1 9 (41641930874279) true).map Grid.toRows)
private def box5620_6_gram19_right : Option (Grid 12) := box5620_6_gram19_rightRows.map Grid.ofRows
private theorem box5620_6_gram19_right_eq : splitChild? row5620Orientation.signs box5620_6_gram19_run0 0 0 1 9 (41641930874279) true = box5620_6_gram19_right := by decide +kernel

private def box5620_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram19_left.bind (run row5620Orientation.signs 8 0x9172713272312130321072a93297a295714395a27492719242919261432142702130321072a9a2973297a295729395a27492429192614270213072a9a2973297a29595a274927431429072a9a297a29595a27192403172a9a295a293729395a2439142919261))).map Grid.toRows)
private def box5620_6_gram20_run0 : Option (Grid 12) := box5620_6_gram20_run0Rows.map Grid.ofRows
private theorem box5620_6_gram20_run0_eq : (box5620_6_gram19_left.bind (run row5620Orientation.signs 8 0x9172713272312130321072a93297a295714395a27492719242919261432142702130321072a9a2973297a295729395a27492429192614270213072a9a2973297a29595a274927431429072a9a297a29595a27192403172a9a295a293729395a2439142919261)) = box5620_6_gram20_run0 := by decide +kernel

private def box5620_6_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram20_run0.bind (run row5620Orientation.signs 8 0x9172713272312130321072a93297a295714395a27492719242919261432142702130321072a9a2973297a295729395a27492429192614270213072a9a2973297a29595a274927431429072a9a297a29595a271924031))).map Grid.toRows)
private def box5620_6_gram20_run8 : Option (Grid 12) := box5620_6_gram20_run8Rows.map Grid.ofRows
private theorem box5620_6_gram20_run8_eq : (box5620_6_gram20_run0.bind (run row5620Orientation.signs 8 0x9172713272312130321072a93297a295714395a27492719242919261432142702130321072a9a2973297a295729395a27492429192614270213072a9a2973297a29595a274927431429072a9a297a29595a271924031)) = box5620_6_gram20_run8 := by decide +kernel

private def box5620_6_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram20_run8.bind (run row5620Orientation.signs 8 0x9172713272312130321072a93297a295714395a27492719242919261432142702130321072a9a2973297a295729395a27492429192614270213072a9a2973297a29595a27492))).map Grid.toRows)
private def box5620_6_gram20_run16 : Option (Grid 12) := box5620_6_gram20_run16Rows.map Grid.ofRows
private theorem box5620_6_gram20_run16_eq : (box5620_6_gram20_run8.bind (run row5620Orientation.signs 8 0x9172713272312130321072a93297a295714395a27492719242919261432142702130321072a9a2973297a295729395a27492429192614270213072a9a2973297a29595a27492)) = box5620_6_gram20_run16 := by decide +kernel

private def box5620_6_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram20_run16.bind (run row5620Orientation.signs 8 0x9172713272312130321072a93297a295714395a27492719242919261432142702130321072a9a2973297a295729395a2749242919261))).map Grid.toRows)
private def box5620_6_gram20_run24 : Option (Grid 12) := box5620_6_gram20_run24Rows.map Grid.ofRows
private theorem box5620_6_gram20_run24_eq : (box5620_6_gram20_run16.bind (run row5620Orientation.signs 8 0x9172713272312130321072a93297a295714395a27492719242919261432142702130321072a9a2973297a295729395a2749242919261)) = box5620_6_gram20_run24 := by decide +kernel

private def box5620_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram20_run24.bind (run row5620Orientation.signs 8 0x9172713272312130321072a93297a295714395a27492719242919261432142702130321072a9))).map Grid.toRows)
private def box5620_6_gram20_run32 : Option (Grid 12) := box5620_6_gram20_run32Rows.map Grid.ofRows
private theorem box5620_6_gram20_run32_eq : (box5620_6_gram20_run24.bind (run row5620Orientation.signs 8 0x9172713272312130321072a93297a295714395a27492719242919261432142702130321072a9)) = box5620_6_gram20_run32 := by decide +kernel

private def box5620_6_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram20_run32.bind (run row5620Orientation.signs 8 0x9172713272312130321072a93297a295714395a27492))).map Grid.toRows)
private def box5620_6_gram20_run40 : Option (Grid 12) := box5620_6_gram20_run40Rows.map Grid.ofRows
private theorem box5620_6_gram20_run40_eq : (box5620_6_gram20_run32.bind (run row5620Orientation.signs 8 0x9172713272312130321072a93297a295714395a27492)) = box5620_6_gram20_run40 := by decide +kernel

private def box5620_6_gram20_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram20_run40.bind (run row5620Orientation.signs 3 0x917271327231))).map Grid.toRows)
private def box5620_6_gram20_run48 : Option (Grid 12) := box5620_6_gram20_run48Rows.map Grid.ofRows
private theorem box5620_6_gram20_run48_eq : (box5620_6_gram20_run40.bind (run row5620Orientation.signs 3 0x917271327231)) = box5620_6_gram20_run48 := by decide +kernel

private theorem box5620_6_gram20_run : box5620_6_gram19_left.bind (run row5620Orientation.signs 51 0x9172713272312130321072a93297a295714395a27492719242919261432142702130321072a9a2973297a295729395a27492429192614270213072a9a2973297a29595a274927431429072a9a297a29595a27192403172a9a295a293729395a2439142919261) = box5620_6_gram20_run48 :=
  run_from_eq row5620Orientation.signs 8 43 0x9172713272312130321072a93297a295714395a27492719242919261432142702130321072a9a2973297a295729395a27492429192614270213072a9a2973297a29595a274927431429072a9a297a29595a27192403172a9a295a293729395a2439142919261 box5620_6_gram20_run0_eq (run_from_eq row5620Orientation.signs 8 35 0x9172713272312130321072a93297a295714395a27492719242919261432142702130321072a9a2973297a295729395a27492429192614270213072a9a2973297a29595a274927431429072a9a297a29595a271924031 box5620_6_gram20_run8_eq (run_from_eq row5620Orientation.signs 8 27 0x9172713272312130321072a93297a295714395a27492719242919261432142702130321072a9a2973297a295729395a27492429192614270213072a9a2973297a29595a27492 box5620_6_gram20_run16_eq (run_from_eq row5620Orientation.signs 8 19 0x9172713272312130321072a93297a295714395a27492719242919261432142702130321072a9a2973297a295729395a2749242919261 box5620_6_gram20_run24_eq (run_from_eq row5620Orientation.signs 8 11 0x9172713272312130321072a93297a295714395a27492719242919261432142702130321072a9 box5620_6_gram20_run32_eq (run_from_eq row5620Orientation.signs 8 3 0x9172713272312130321072a93297a295714395a27492 box5620_6_gram20_run40_eq (box5620_6_gram20_run48_eq))))))

def box5620_6_gram20 : Tree 12 := .close 51 0x9172713272312130321072a93297a295714395a27492719242919261432142702130321072a9a2973297a295729395a27492429192614270213072a9a2973297a29595a274927431429072a9a297a29595a27192403172a9a295a293729395a2439142919261
private theorem box5620_6_gram20_checked : box5620_6_gram20.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box5620_6_gram20_run (by decide +kernel)

private def box5620_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram19_right.bind (run row5620Orientation.signs 3 0x82918194a193))).map Grid.toRows)
private def box5620_6_gram21_run0 : Option (Grid 12) := box5620_6_gram21_run0Rows.map Grid.ofRows
private theorem box5620_6_gram21_run0_eq : (box5620_6_gram19_right.bind (run row5620Orientation.signs 3 0x82918194a193)) = box5620_6_gram21_run0 := by decide +kernel

private theorem box5620_6_gram21_run : box5620_6_gram19_right.bind (run row5620Orientation.signs 3 0x82918194a193) = box5620_6_gram21_run0 :=
  box5620_6_gram21_run0_eq

private def box5620_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram21_run0 0 0 3 9 (-147400396177899) false).map Grid.toRows)
private def box5620_6_gram21_left : Option (Grid 12) := box5620_6_gram21_leftRows.map Grid.ofRows
private theorem box5620_6_gram21_left_eq : splitChild? row5620Orientation.signs box5620_6_gram21_run0 0 0 3 9 (-147400396177899) false = box5620_6_gram21_left := by decide +kernel

private def box5620_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_6_gram21_run0 0 0 3 9 (-147400396177899) true).map Grid.toRows)
private def box5620_6_gram21_right : Option (Grid 12) := box5620_6_gram21_rightRows.map Grid.ofRows
private theorem box5620_6_gram21_right_eq : splitChild? row5620Orientation.signs box5620_6_gram21_run0 0 0 3 9 (-147400396177899) true = box5620_6_gram21_right := by decide +kernel

private def box5620_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram21_left.bind (run row5620Orientation.signs 8 0x937272a99286a295729395a2a2918291984181303210a176716380438062829140918031219083968194a6937693a1939063984343919031))).map Grid.toRows)
private def box5620_6_gram22_run0 : Option (Grid 12) := box5620_6_gram22_run0Rows.map Grid.ofRows
private theorem box5620_6_gram22_run0_eq : (box5620_6_gram21_left.bind (run row5620Orientation.signs 8 0x937272a99286a295729395a2a2918291984181303210a176716380438062829140918031219083968194a6937693a1939063984343919031)) = box5620_6_gram22_run0 := by decide +kernel

private def box5620_6_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram22_run0.bind (run row5620Orientation.signs 8 0x937272a99286a295729395a2a2918291984181303210a17671638043806282914091803121908396))).map Grid.toRows)
private def box5620_6_gram22_run8 : Option (Grid 12) := box5620_6_gram22_run8Rows.map Grid.ofRows
private theorem box5620_6_gram22_run8_eq : (box5620_6_gram22_run0.bind (run row5620Orientation.signs 8 0x937272a99286a295729395a2a2918291984181303210a17671638043806282914091803121908396)) = box5620_6_gram22_run8 := by decide +kernel

private def box5620_6_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram22_run8.bind (run row5620Orientation.signs 8 0x937272a99286a295729395a2a2918291984181303210a176))).map Grid.toRows)
private def box5620_6_gram22_run16 : Option (Grid 12) := box5620_6_gram22_run16Rows.map Grid.ofRows
private theorem box5620_6_gram22_run16_eq : (box5620_6_gram22_run8.bind (run row5620Orientation.signs 8 0x937272a99286a295729395a2a2918291984181303210a176)) = box5620_6_gram22_run16 := by decide +kernel

private def box5620_6_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram22_run16.bind (run row5620Orientation.signs 4 0x937272a99286a295))).map Grid.toRows)
private def box5620_6_gram22_run24 : Option (Grid 12) := box5620_6_gram22_run24Rows.map Grid.ofRows
private theorem box5620_6_gram22_run24_eq : (box5620_6_gram22_run16.bind (run row5620Orientation.signs 4 0x937272a99286a295)) = box5620_6_gram22_run24 := by decide +kernel

private theorem box5620_6_gram22_run : box5620_6_gram21_left.bind (run row5620Orientation.signs 28 0x937272a99286a295729395a2a2918291984181303210a176716380438062829140918031219083968194a6937693a1939063984343919031) = box5620_6_gram22_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0x937272a99286a295729395a2a2918291984181303210a176716380438062829140918031219083968194a6937693a1939063984343919031 box5620_6_gram22_run0_eq (run_from_eq row5620Orientation.signs 8 12 0x937272a99286a295729395a2a2918291984181303210a17671638043806282914091803121908396 box5620_6_gram22_run8_eq (run_from_eq row5620Orientation.signs 8 4 0x937272a99286a295729395a2a2918291984181303210a176 box5620_6_gram22_run16_eq (box5620_6_gram22_run24_eq)))

def box5620_6_gram22 : Tree 12 := .close 28 0x937272a99286a295729395a2a2918291984181303210a176716380438062829140918031219083968194a6937693a1939063984343919031
private theorem box5620_6_gram22_checked : box5620_6_gram22.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box5620_6_gram22_run (by decide +kernel)

private def box5620_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram21_right.bind (run row5620Orientation.signs 8 0x32812130321032a9a29783969286a2958194729395a29832829198419521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031213032108396a2958194a29395a28162983282912130a39732968194a2939832))).map Grid.toRows)
private def box5620_6_gram23_run0 : Option (Grid 12) := box5620_6_gram23_run0Rows.map Grid.ofRows
private theorem box5620_6_gram23_run0_eq : (box5620_6_gram21_right.bind (run row5620Orientation.signs 8 0x32812130321032a9a29783969286a2958194729395a29832829198419521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031213032108396a2958194a29395a28162983282912130a39732968194a2939832)) = box5620_6_gram23_run0 := by decide +kernel

private def box5620_6_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram23_run0.bind (run row5620Orientation.signs 8 0x32812130321032a9a29783969286a2958194729395a29832829198419521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031213032108396a2958194a29395a28162))).map Grid.toRows)
private def box5620_6_gram23_run8 : Option (Grid 12) := box5620_6_gram23_run8Rows.map Grid.ofRows
private theorem box5620_6_gram23_run8_eq : (box5620_6_gram23_run0.bind (run row5620Orientation.signs 8 0x32812130321032a9a29783969286a2958194729395a29832829198419521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031213032108396a2958194a29395a28162)) = box5620_6_gram23_run8 := by decide +kernel

private def box5620_6_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram23_run8.bind (run row5620Orientation.signs 8 0x32812130321032a9a29783969286a2958194729395a29832829198419521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031))).map Grid.toRows)
private def box5620_6_gram23_run16 : Option (Grid 12) := box5620_6_gram23_run16Rows.map Grid.ofRows
private theorem box5620_6_gram23_run16_eq : (box5620_6_gram23_run8.bind (run row5620Orientation.signs 8 0x32812130321032a9a29783969286a2958194729395a29832829198419521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031)) = box5620_6_gram23_run16 := by decide +kernel

private def box5620_6_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram23_run16.bind (run row5620Orientation.signs 8 0x32812130321032a9a29783969286a2958194729395a29832829198419521813021305120321072a951a9839632969286a2958194a29395a2))).map Grid.toRows)
private def box5620_6_gram23_run24 : Option (Grid 12) := box5620_6_gram23_run24Rows.map Grid.ofRows
private theorem box5620_6_gram23_run24_eq : (box5620_6_gram23_run16.bind (run row5620Orientation.signs 8 0x32812130321032a9a29783969286a2958194729395a29832829198419521813021305120321072a951a9839632969286a2958194a29395a2)) = box5620_6_gram23_run24 := by decide +kernel

private def box5620_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram23_run24.bind (run row5620Orientation.signs 8 0x32812130321032a9a29783969286a2958194729395a29832829198419521813021305120321072a9))).map Grid.toRows)
private def box5620_6_gram23_run32 : Option (Grid 12) := box5620_6_gram23_run32Rows.map Grid.ofRows
private theorem box5620_6_gram23_run32_eq : (box5620_6_gram23_run24.bind (run row5620Orientation.signs 8 0x32812130321032a9a29783969286a2958194729395a29832829198419521813021305120321072a9)) = box5620_6_gram23_run32 := by decide +kernel

private def box5620_6_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram23_run32.bind (run row5620Orientation.signs 8 0x32812130321032a9a29783969286a2958194729395a29832))).map Grid.toRows)
private def box5620_6_gram23_run40 : Option (Grid 12) := box5620_6_gram23_run40Rows.map Grid.ofRows
private theorem box5620_6_gram23_run40_eq : (box5620_6_gram23_run32.bind (run row5620Orientation.signs 8 0x32812130321032a9a29783969286a2958194729395a29832)) = box5620_6_gram23_run40 := by decide +kernel

private def box5620_6_gram23_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram23_run40.bind (run row5620Orientation.signs 4 0x32812130321032a9))).map Grid.toRows)
private def box5620_6_gram23_run48 : Option (Grid 12) := box5620_6_gram23_run48Rows.map Grid.ofRows
private theorem box5620_6_gram23_run48_eq : (box5620_6_gram23_run40.bind (run row5620Orientation.signs 4 0x32812130321032a9)) = box5620_6_gram23_run48 := by decide +kernel

private theorem box5620_6_gram23_run : box5620_6_gram21_right.bind (run row5620Orientation.signs 52 0x32812130321032a9a29783969286a2958194729395a29832829198419521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031213032108396a2958194a29395a28162983282912130a39732968194a2939832) = box5620_6_gram23_run48 :=
  run_from_eq row5620Orientation.signs 8 44 0x32812130321032a9a29783969286a2958194729395a29832829198419521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031213032108396a2958194a29395a28162983282912130a39732968194a2939832 box5620_6_gram23_run0_eq (run_from_eq row5620Orientation.signs 8 36 0x32812130321032a9a29783969286a2958194729395a29832829198419521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031213032108396a2958194a29395a28162 box5620_6_gram23_run8_eq (run_from_eq row5620Orientation.signs 8 28 0x32812130321032a9a29783969286a2958194729395a29832829198419521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031 box5620_6_gram23_run16_eq (run_from_eq row5620Orientation.signs 8 20 0x32812130321032a9a29783969286a2958194729395a29832829198419521813021305120321072a951a9839632969286a2958194a29395a2 box5620_6_gram23_run24_eq (run_from_eq row5620Orientation.signs 8 12 0x32812130321032a9a29783969286a2958194729395a29832829198419521813021305120321072a9 box5620_6_gram23_run32_eq (run_from_eq row5620Orientation.signs 8 4 0x32812130321032a9a29783969286a2958194729395a29832 box5620_6_gram23_run40_eq (box5620_6_gram23_run48_eq))))))

def box5620_6_gram23 : Tree 12 := .close 52 0x32812130321032a9a29783969286a2958194729395a29832829198419521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031213032108396a2958194a29395a28162983282912130a39732968194a2939832
private theorem box5620_6_gram23_checked : box5620_6_gram23.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram23_run (by decide +kernel)

def box5620_6_gram21 : Tree 12 := .split 3 0x82918194a193 3 9 (-147400396177899) box5620_6_gram22 box5620_6_gram23
private theorem box5620_6_gram21_checked : box5620_6_gram21.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box5620_6_gram21_run box5620_6_gram21_left_eq box5620_6_gram21_right_eq box5620_6_gram22_checked box5620_6_gram23_checked

def box5620_6_gram19 : Tree 12 := .split 2 0xa293a397 1 9 (41641930874279) box5620_6_gram20 box5620_6_gram21
private theorem box5620_6_gram19_checked : box5620_6_gram19.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box5620_6_gram19_run box5620_6_gram19_left_eq box5620_6_gram19_right_eq box5620_6_gram20_checked box5620_6_gram21_checked

def box5620_6_gram13 : Tree 12 := .split 4 0x7483726376939063 7 9 (-183085206186910) box5620_6_gram14 box5620_6_gram19
private theorem box5620_6_gram13_checked : box5620_6_gram13.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box5620_6_gram13_run box5620_6_gram13_left_eq box5620_6_gram13_right_eq box5620_6_gram14_checked box5620_6_gram19_checked

def box5620_6_gram5 : Tree 12 := .split 0 0x0 3 9 (-167058242280947) box5620_6_gram6 box5620_6_gram13
private theorem box5620_6_gram5_checked : box5620_6_gram5.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram5_run box5620_6_gram5_left_eq box5620_6_gram5_right_eq box5620_6_gram6_checked box5620_6_gram13_checked

private def box5620_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram4_right.bind (run row5620Orientation.signs 8 0x928198419821813021303210839621868194806282919841803198218130806282918031839681949321))).map Grid.toRows)
private def box5620_6_gram24_run0 : Option (Grid 12) := box5620_6_gram24_run0Rows.map Grid.ofRows
private theorem box5620_6_gram24_run0_eq : (box5620_6_gram4_right.bind (run row5620Orientation.signs 8 0x928198419821813021303210839621868194806282919841803198218130806282918031839681949321)) = box5620_6_gram24_run0 := by decide +kernel

private def box5620_6_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram24_run0.bind (run row5620Orientation.signs 8 0x9281984198218130213032108396218681948062829198418031))).map Grid.toRows)
private def box5620_6_gram24_run8 : Option (Grid 12) := box5620_6_gram24_run8Rows.map Grid.ofRows
private theorem box5620_6_gram24_run8_eq : (box5620_6_gram24_run0.bind (run row5620Orientation.signs 8 0x9281984198218130213032108396218681948062829198418031)) = box5620_6_gram24_run8 := by decide +kernel

private def box5620_6_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_6_gram24_run8.bind (run row5620Orientation.signs 5 0x92819841982181302130))).map Grid.toRows)
private def box5620_6_gram24_run16 : Option (Grid 12) := box5620_6_gram24_run16Rows.map Grid.ofRows
private theorem box5620_6_gram24_run16_eq : (box5620_6_gram24_run8.bind (run row5620Orientation.signs 5 0x92819841982181302130)) = box5620_6_gram24_run16 := by decide +kernel

private theorem box5620_6_gram24_run : box5620_6_gram4_right.bind (run row5620Orientation.signs 21 0x928198419821813021303210839621868194806282919841803198218130806282918031839681949321) = box5620_6_gram24_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x928198419821813021303210839621868194806282919841803198218130806282918031839681949321 box5620_6_gram24_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x9281984198218130213032108396218681948062829198418031 box5620_6_gram24_run8_eq (box5620_6_gram24_run16_eq))

def box5620_6_gram24 : Tree 12 := .close 21 0x928198419821813021303210839621868194806282919841803198218130806282918031839681949321
private theorem box5620_6_gram24_checked : box5620_6_gram24.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box5620_6_gram24_run (by decide +kernel)

def box5620_6_gram4 : Tree 12 := .split 0 0x0 1 9 (63219753662580) box5620_6_gram5 box5620_6_gram24
theorem box5620_6_gram4_checked : box5620_6_gram4.checkToFrom row5620Orientation.signs (fun _ => false) box5620_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box5620_6_gram4_run box5620_6_gram4_left_eq box5620_6_gram4_right_eq box5620_6_gram5_checked box5620_6_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
