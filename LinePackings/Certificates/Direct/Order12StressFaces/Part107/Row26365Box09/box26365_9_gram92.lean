module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box09.Bounds

/-! # Gram checks for row 26365 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_9_gram92_run : box26365_9_gram0_right.bind (run row26365Orientation.signs 0 0x0) = box26365_9_gram0_right :=
  run_from_zero row26365Orientation.signs 0 box26365_9_gram0_right

private def box26365_9_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram0_right 0 0 2 4 (-108546393069173) false).map Grid.toRows)
private def box26365_9_gram92_left : Option (Grid 12) := box26365_9_gram92_leftRows.map Grid.ofRows
private theorem box26365_9_gram92_left_eq : splitChild? row26365Orientation.signs box26365_9_gram0_right 0 0 2 4 (-108546393069173) false = box26365_9_gram92_left := by decide +kernel

private def box26365_9_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram0_right 0 0 2 4 (-108546393069173) true).map Grid.toRows)
private def box26365_9_gram92_right : Option (Grid 12) := box26365_9_gram92_rightRows.map Grid.ofRows
private theorem box26365_9_gram92_right_eq : splitChild? row26365Orientation.signs box26365_9_gram0_right 0 0 2 4 (-108546393069173) true = box26365_9_gram92_right := by decide +kernel

private def box26365_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram92_left.bind (run row26365Orientation.signs 27 0xa186a821a16565a1a261a186a16565a1a821a186a16565a1a261a821a186a261a821a165964092409041904284329132423132402140))).map Grid.toRows)
private def box26365_9_gram93_run0 : Option (Grid 12) := box26365_9_gram93_run0Rows.map Grid.ofRows
private theorem box26365_9_gram93_run0_eq : (box26365_9_gram92_left.bind (run row26365Orientation.signs 27 0xa186a821a16565a1a261a186a16565a1a821a186a16565a1a261a821a186a261a821a165964092409041904284329132423132402140)) = box26365_9_gram93_run0 := by decide +kernel

private theorem box26365_9_gram93_run : box26365_9_gram92_left.bind (run row26365Orientation.signs 27 0xa186a821a16565a1a261a186a16565a1a821a186a16565a1a261a821a186a261a821a165964092409041904284329132423132402140) = box26365_9_gram93_run0 :=
  box26365_9_gram93_run0_eq

private def box26365_9_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram93_run0 0 0 2 9 (-74653540170766) false).map Grid.toRows)
private def box26365_9_gram93_left : Option (Grid 12) := box26365_9_gram93_leftRows.map Grid.ofRows
private theorem box26365_9_gram93_left_eq : splitChild? row26365Orientation.signs box26365_9_gram93_run0 0 0 2 9 (-74653540170766) false = box26365_9_gram93_left := by decide +kernel

private def box26365_9_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram93_run0 0 0 2 9 (-74653540170766) true).map Grid.toRows)
private def box26365_9_gram93_right : Option (Grid 12) := box26365_9_gram93_rightRows.map Grid.ofRows
private theorem box26365_9_gram93_right_eq : splitChild? row26365Orientation.signs box26365_9_gram93_run0 0 0 2 9 (-74653540170766) true = box26365_9_gram93_right := by decide +kernel

private theorem box26365_9_gram94_run : box26365_9_gram93_left.bind (run row26365Orientation.signs 0 0x0) = box26365_9_gram93_left :=
  run_from_zero row26365Orientation.signs 0 box26365_9_gram93_left

private def box26365_9_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram93_left 0 0 2 4 (-142169309968577) false).map Grid.toRows)
private def box26365_9_gram94_left : Option (Grid 12) := box26365_9_gram94_leftRows.map Grid.ofRows
private theorem box26365_9_gram94_left_eq : splitChild? row26365Orientation.signs box26365_9_gram93_left 0 0 2 4 (-142169309968577) false = box26365_9_gram94_left := by decide +kernel

private def box26365_9_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram93_left 0 0 2 4 (-142169309968577) true).map Grid.toRows)
private def box26365_9_gram94_right : Option (Grid 12) := box26365_9_gram94_rightRows.map Grid.ofRows
private theorem box26365_9_gram94_right_eq : splitChild? row26365Orientation.signs box26365_9_gram93_left 0 0 2 4 (-142169309968577) true = box26365_9_gram94_right := by decide +kernel

private def box26365_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram94_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_9_gram95_run0 : Option (Grid 12) := box26365_9_gram95_run0Rows.map Grid.ofRows
private theorem box26365_9_gram95_run0_eq : (box26365_9_gram94_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_9_gram95_run0 := by decide +kernel

private theorem box26365_9_gram95_run : box26365_9_gram94_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_9_gram95_run0 :=
  box26365_9_gram95_run0_eq

def box26365_9_gram95 : Tree 12 := .close 1 0x4120
private theorem box26365_9_gram95_checked : box26365_9_gram95.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram94_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram95_run (by decide +kernel)

private def box26365_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram94_right.bind (run row26365Orientation.signs 15 0xa186a1656543a82163406092a2619640a1656394219460929642904265a1))).map Grid.toRows)
private def box26365_9_gram96_run0 : Option (Grid 12) := box26365_9_gram96_run0Rows.map Grid.ofRows
private theorem box26365_9_gram96_run0_eq : (box26365_9_gram94_right.bind (run row26365Orientation.signs 15 0xa186a1656543a82163406092a2619640a1656394219460929642904265a1)) = box26365_9_gram96_run0 := by decide +kernel

private theorem box26365_9_gram96_run : box26365_9_gram94_right.bind (run row26365Orientation.signs 15 0xa186a1656543a82163406092a2619640a1656394219460929642904265a1) = box26365_9_gram96_run0 :=
  box26365_9_gram96_run0_eq

private def box26365_9_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram96_run0 0 0 2 9 (-95026682352822) false).map Grid.toRows)
private def box26365_9_gram96_left : Option (Grid 12) := box26365_9_gram96_leftRows.map Grid.ofRows
private theorem box26365_9_gram96_left_eq : splitChild? row26365Orientation.signs box26365_9_gram96_run0 0 0 2 9 (-95026682352822) false = box26365_9_gram96_left := by decide +kernel

private def box26365_9_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram96_run0 0 0 2 9 (-95026682352822) true).map Grid.toRows)
private def box26365_9_gram96_right : Option (Grid 12) := box26365_9_gram96_rightRows.map Grid.ofRows
private theorem box26365_9_gram96_right_eq : splitChild? row26365Orientation.signs box26365_9_gram96_run0 0 0 2 9 (-95026682352822) true = box26365_9_gram96_right := by decide +kernel

private def box26365_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram96_left.bind (run row26365Orientation.signs 32 0xa186a821a16565a1a251a186a821a16565a1a251a186a165a821a251a186a82152936543a251329063409140a186529360929072a8213290a16565437092a26170949072964063407096a1867692749260929642a821))).map Grid.toRows)
private def box26365_9_gram97_run0 : Option (Grid 12) := box26365_9_gram97_run0Rows.map Grid.ofRows
private theorem box26365_9_gram97_run0_eq : (box26365_9_gram96_left.bind (run row26365Orientation.signs 32 0xa186a821a16565a1a251a186a821a16565a1a251a186a165a821a251a186a82152936543a251329063409140a186529360929072a8213290a16565437092a26170949072964063407096a1867692749260929642a821)) = box26365_9_gram97_run0 := by decide +kernel

private def box26365_9_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram97_run0.bind (run row26365Orientation.signs 11 0xa186a821a16565a1a251a186a821a16565a1a251a186))).map Grid.toRows)
private def box26365_9_gram97_run32 : Option (Grid 12) := box26365_9_gram97_run32Rows.map Grid.ofRows
private theorem box26365_9_gram97_run32_eq : (box26365_9_gram97_run0.bind (run row26365Orientation.signs 11 0xa186a821a16565a1a251a186a821a16565a1a251a186)) = box26365_9_gram97_run32 := by decide +kernel

private theorem box26365_9_gram97_run : box26365_9_gram96_left.bind (run row26365Orientation.signs 43 0xa186a821a16565a1a251a186a821a16565a1a251a186a165a821a251a186a82152936543a251329063409140a186529360929072a8213290a16565437092a26170949072964063407096a1867692749260929642a821) = box26365_9_gram97_run32 :=
  run_from_eq row26365Orientation.signs 32 11 0xa186a821a16565a1a251a186a821a16565a1a251a186a165a821a251a186a82152936543a251329063409140a186529360929072a8213290a16565437092a26170949072964063407096a1867692749260929642a821 box26365_9_gram97_run0_eq (box26365_9_gram97_run32_eq)

private def box26365_9_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram97_run32 0 0 2 4 (-125357851518875) false).map Grid.toRows)
private def box26365_9_gram97_left : Option (Grid 12) := box26365_9_gram97_leftRows.map Grid.ofRows
private theorem box26365_9_gram97_left_eq : splitChild? row26365Orientation.signs box26365_9_gram97_run32 0 0 2 4 (-125357851518875) false = box26365_9_gram97_left := by decide +kernel

private def box26365_9_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram97_run32 0 0 2 4 (-125357851518875) true).map Grid.toRows)
private def box26365_9_gram97_right : Option (Grid 12) := box26365_9_gram97_rightRows.map Grid.ofRows
private theorem box26365_9_gram97_right_eq : splitChild? row26365Orientation.signs box26365_9_gram97_run32 0 0 2 4 (-125357851518875) true = box26365_9_gram97_right := by decide +kernel

private def box26365_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram97_left.bind (run row26365Orientation.signs 14 0x91a5a962a261a2519140a186a195a96296429042a951a251a8212140))).map Grid.toRows)
private def box26365_9_gram98_run0 : Option (Grid 12) := box26365_9_gram98_run0Rows.map Grid.ofRows
private theorem box26365_9_gram98_run0_eq : (box26365_9_gram97_left.bind (run row26365Orientation.signs 14 0x91a5a962a261a2519140a186a195a96296429042a951a251a8212140)) = box26365_9_gram98_run0 := by decide +kernel

private theorem box26365_9_gram98_run : box26365_9_gram97_left.bind (run row26365Orientation.signs 14 0x91a5a962a261a2519140a186a195a96296429042a951a251a8212140) = box26365_9_gram98_run0 :=
  box26365_9_gram98_run0_eq

def box26365_9_gram98 : Tree 12 := .close 14 0x91a5a962a261a2519140a186a195a96296429042a951a251a8212140
private theorem box26365_9_gram98_checked : box26365_9_gram98.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram97_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram98_run (by decide +kernel)

private def box26365_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram97_right.bind (run row26365Orientation.signs 29 0x81a6a195a953a962a84284328132a251324061403210a386a18652936042a82153219140614021403210a165219460929642904265a1a951a251))).map Grid.toRows)
private def box26365_9_gram99_run0 : Option (Grid 12) := box26365_9_gram99_run0Rows.map Grid.ofRows
private theorem box26365_9_gram99_run0_eq : (box26365_9_gram97_right.bind (run row26365Orientation.signs 29 0x81a6a195a953a962a84284328132a251324061403210a386a18652936042a82153219140614021403210a165219460929642904265a1a951a251)) = box26365_9_gram99_run0 := by decide +kernel

private theorem box26365_9_gram99_run : box26365_9_gram97_right.bind (run row26365Orientation.signs 29 0x81a6a195a953a962a84284328132a251324061403210a386a18652936042a82153219140614021403210a165219460929642904265a1a951a251) = box26365_9_gram99_run0 :=
  box26365_9_gram99_run0_eq

def box26365_9_gram99 : Tree 12 := .close 29 0x81a6a195a953a962a84284328132a251324061403210a386a18652936042a82153219140614021403210a165219460929642904265a1a951a251
private theorem box26365_9_gram99_checked : box26365_9_gram99.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram97_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram99_run (by decide +kernel)

def box26365_9_gram97 : Tree 12 := .split 43 0xa186a821a16565a1a251a186a821a16565a1a251a186a165a821a251a186a82152936543a251329063409140a186529360929072a8213290a16565437092a26170949072964063407096a1867692749260929642a821 2 4 (-125357851518875) box26365_9_gram98 box26365_9_gram99
private theorem box26365_9_gram97_checked : box26365_9_gram97.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram96_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram97_run box26365_9_gram97_left_eq box26365_9_gram97_right_eq box26365_9_gram98_checked box26365_9_gram99_checked

private def box26365_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram96_right.bind (run row26365Orientation.signs 32 0xa186a195a962a261a251a821a186a195a962a951a251a8216140a186a165659352936092a251a82132909640634091406140a186219452936092964290429132a261a8213290))).map Grid.toRows)
private def box26365_9_gram100_run0 : Option (Grid 12) := box26365_9_gram100_run0Rows.map Grid.ofRows
private theorem box26365_9_gram100_run0_eq : (box26365_9_gram96_right.bind (run row26365Orientation.signs 32 0xa186a195a962a261a251a821a186a195a962a951a251a8216140a186a165659352936092a251a82132909640634091406140a186219452936092964290429132a261a8213290)) = box26365_9_gram100_run0 := by decide +kernel

private def box26365_9_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram100_run0.bind (run row26365Orientation.signs 3 0xa186a195a962))).map Grid.toRows)
private def box26365_9_gram100_run32 : Option (Grid 12) := box26365_9_gram100_run32Rows.map Grid.ofRows
private theorem box26365_9_gram100_run32_eq : (box26365_9_gram100_run0.bind (run row26365Orientation.signs 3 0xa186a195a962)) = box26365_9_gram100_run32 := by decide +kernel

private theorem box26365_9_gram100_run : box26365_9_gram96_right.bind (run row26365Orientation.signs 35 0xa186a195a962a261a251a821a186a195a962a951a251a8216140a186a165659352936092a251a82132909640634091406140a186219452936092964290429132a261a8213290) = box26365_9_gram100_run32 :=
  run_from_eq row26365Orientation.signs 32 3 0xa186a195a962a261a251a821a186a195a962a951a251a8216140a186a165659352936092a251a82132909640634091406140a186219452936092964290429132a261a8213290 box26365_9_gram100_run0_eq (box26365_9_gram100_run32_eq)

def box26365_9_gram100 : Tree 12 := .close 35 0xa186a195a962a261a251a821a186a195a962a951a251a8216140a186a165659352936092a251a82132909640634091406140a186219452936092964290429132a261a8213290
private theorem box26365_9_gram100_checked : box26365_9_gram100.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram96_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram100_run (by decide +kernel)

def box26365_9_gram96 : Tree 12 := .split 15 0xa186a1656543a82163406092a2619640a1656394219460929642904265a1 2 9 (-95026682352822) box26365_9_gram97 box26365_9_gram100
private theorem box26365_9_gram96_checked : box26365_9_gram96.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram94_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram96_run box26365_9_gram96_left_eq box26365_9_gram96_right_eq box26365_9_gram97_checked box26365_9_gram100_checked

def box26365_9_gram94 : Tree 12 := .split 0 0x0 2 4 (-142169309968577) box26365_9_gram95 box26365_9_gram96
private theorem box26365_9_gram94_checked : box26365_9_gram94.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram93_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram94_run box26365_9_gram94_left_eq box26365_9_gram94_right_eq box26365_9_gram95_checked box26365_9_gram96_checked

private def box26365_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram93_right.bind (run row26365Orientation.signs 32 0x803181a6a195a95381438043a962a362a82196406340914061402196a386a1656593a2938463a9536092a3629042a951a821429096409340634091406140a386a186a1656593609293429042a251a8214290964063406140a16563943294529360929642904265a1a26142903290))).map Grid.toRows)
private def box26365_9_gram101_run0 : Option (Grid 12) := box26365_9_gram101_run0Rows.map Grid.ofRows
private theorem box26365_9_gram101_run0_eq : (box26365_9_gram93_right.bind (run row26365Orientation.signs 32 0x803181a6a195a95381438043a962a362a82196406340914061402196a386a1656593a2938463a9536092a3629042a951a821429096409340634091406140a386a186a1656593609293429042a251a8214290964063406140a16563943294529360929642904265a1a26142903290)) = box26365_9_gram101_run0 := by decide +kernel

private def box26365_9_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram101_run0.bind (run row26365Orientation.signs 23 0x803181a6a195a95381438043a962a362a82196406340914061402196a386a1656593a2938463a9536092a3629042))).map Grid.toRows)
private def box26365_9_gram101_run32 : Option (Grid 12) := box26365_9_gram101_run32Rows.map Grid.ofRows
private theorem box26365_9_gram101_run32_eq : (box26365_9_gram101_run0.bind (run row26365Orientation.signs 23 0x803181a6a195a95381438043a962a362a82196406340914061402196a386a1656593a2938463a9536092a3629042)) = box26365_9_gram101_run32 := by decide +kernel

private theorem box26365_9_gram101_run : box26365_9_gram93_right.bind (run row26365Orientation.signs 55 0x803181a6a195a95381438043a962a362a82196406340914061402196a386a1656593a2938463a9536092a3629042a951a821429096409340634091406140a386a186a1656593609293429042a251a8214290964063406140a16563943294529360929642904265a1a26142903290) = box26365_9_gram101_run32 :=
  run_from_eq row26365Orientation.signs 32 23 0x803181a6a195a95381438043a962a362a82196406340914061402196a386a1656593a2938463a9536092a3629042a951a821429096409340634091406140a386a186a1656593609293429042a251a8214290964063406140a16563943294529360929642904265a1a26142903290 box26365_9_gram101_run0_eq (box26365_9_gram101_run32_eq)

def box26365_9_gram101 : Tree 12 := .close 55 0x803181a6a195a95381438043a962a362a82196406340914061402196a386a1656593a2938463a9536092a3629042a951a821429096409340634091406140a386a186a1656593609293429042a251a8214290964063406140a16563943294529360929642904265a1a26142903290
private theorem box26365_9_gram101_checked : box26365_9_gram101.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram93_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram101_run (by decide +kernel)

def box26365_9_gram93 : Tree 12 := .split 27 0xa186a821a16565a1a261a186a16565a1a821a186a16565a1a261a821a186a261a821a165964092409041904284329132423132402140 2 9 (-74653540170766) box26365_9_gram94 box26365_9_gram101
private theorem box26365_9_gram93_checked : box26365_9_gram93.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram92_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram93_run box26365_9_gram93_left_eq box26365_9_gram93_right_eq box26365_9_gram94_checked box26365_9_gram101_checked

private def box26365_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram92_right.bind (run row26365Orientation.signs 2 0x32808462))).map Grid.toRows)
private def box26365_9_gram102_run0 : Option (Grid 12) := box26365_9_gram102_run0Rows.map Grid.ofRows
private theorem box26365_9_gram102_run0_eq : (box26365_9_gram92_right.bind (run row26365Orientation.signs 2 0x32808462)) = box26365_9_gram102_run0 := by decide +kernel

private theorem box26365_9_gram102_run : box26365_9_gram92_right.bind (run row26365Orientation.signs 2 0x32808462) = box26365_9_gram102_run0 :=
  box26365_9_gram102_run0_eq

private def box26365_9_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram102_run0 0 0 2 9 (-69358615698396) false).map Grid.toRows)
private def box26365_9_gram102_left : Option (Grid 12) := box26365_9_gram102_leftRows.map Grid.ofRows
private theorem box26365_9_gram102_left_eq : splitChild? row26365Orientation.signs box26365_9_gram102_run0 0 0 2 9 (-69358615698396) false = box26365_9_gram102_left := by decide +kernel

private def box26365_9_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram102_run0 0 0 2 9 (-69358615698396) true).map Grid.toRows)
private def box26365_9_gram102_right : Option (Grid 12) := box26365_9_gram102_rightRows.map Grid.ofRows
private theorem box26365_9_gram102_right_eq : splitChild? row26365Orientation.signs box26365_9_gram102_run0 0 0 2 9 (-69358615698396) true = box26365_9_gram102_right := by decide +kernel

private theorem box26365_9_gram103_run : box26365_9_gram102_left.bind (run row26365Orientation.signs 0 0x0) = box26365_9_gram102_left :=
  run_from_zero row26365Orientation.signs 0 box26365_9_gram102_left

private def box26365_9_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram102_left 0 0 2 4 (-68060644510635) false).map Grid.toRows)
private def box26365_9_gram103_left : Option (Grid 12) := box26365_9_gram103_leftRows.map Grid.ofRows
private theorem box26365_9_gram103_left_eq : splitChild? row26365Orientation.signs box26365_9_gram102_left 0 0 2 4 (-68060644510635) false = box26365_9_gram103_left := by decide +kernel

private def box26365_9_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram102_left 0 0 2 4 (-68060644510635) true).map Grid.toRows)
private def box26365_9_gram103_right : Option (Grid 12) := box26365_9_gram103_rightRows.map Grid.ofRows
private theorem box26365_9_gram103_right_eq : splitChild? row26365Orientation.signs box26365_9_gram102_left 0 0 2 4 (-68060644510635) true = box26365_9_gram103_right := by decide +kernel

private theorem box26365_9_gram104_run : box26365_9_gram103_left.bind (run row26365Orientation.signs 0 0x0) = box26365_9_gram103_left :=
  run_from_zero row26365Orientation.signs 0 box26365_9_gram103_left

private def box26365_9_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram103_left 0 0 2 9 (-92379220116637) false).map Grid.toRows)
private def box26365_9_gram104_left : Option (Grid 12) := box26365_9_gram104_leftRows.map Grid.ofRows
private theorem box26365_9_gram104_left_eq : splitChild? row26365Orientation.signs box26365_9_gram103_left 0 0 2 9 (-92379220116637) false = box26365_9_gram104_left := by decide +kernel

private def box26365_9_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram103_left 0 0 2 9 (-92379220116637) true).map Grid.toRows)
private def box26365_9_gram104_right : Option (Grid 12) := box26365_9_gram104_rightRows.map Grid.ofRows
private theorem box26365_9_gram104_right_eq : splitChild? row26365Orientation.signs box26365_9_gram103_left 0 0 2 9 (-92379220116637) true = box26365_9_gram104_right := by decide +kernel

private def box26365_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram104_left.bind (run row26365Orientation.signs 32 0xa796a976a794a9537692a7427642a342a251a321532142909640934092403240214021307420a386a186a16521945293709260929072a8428432329096409340634091409130709660929072964063107096706476927492609296429042))).map Grid.toRows)
private def box26365_9_gram105_run0 : Option (Grid 12) := box26365_9_gram105_run0Rows.map Grid.ofRows
private theorem box26365_9_gram105_run0_eq : (box26365_9_gram104_left.bind (run row26365Orientation.signs 32 0xa796a976a794a9537692a7427642a342a251a321532142909640934092403240214021307420a386a186a16521945293709260929072a8428432329096409340634091409130709660929072964063107096706476927492609296429042)) = box26365_9_gram105_run0 := by decide +kernel

private def box26365_9_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram105_run0.bind (run row26365Orientation.signs 15 0xa796a976a794a9537692a7427642a342a251a32153214290964093409240))).map Grid.toRows)
private def box26365_9_gram105_run32 : Option (Grid 12) := box26365_9_gram105_run32Rows.map Grid.ofRows
private theorem box26365_9_gram105_run32_eq : (box26365_9_gram105_run0.bind (run row26365Orientation.signs 15 0xa796a976a794a9537692a7427642a342a251a32153214290964093409240)) = box26365_9_gram105_run32 := by decide +kernel

private theorem box26365_9_gram105_run : box26365_9_gram104_left.bind (run row26365Orientation.signs 47 0xa796a976a794a9537692a7427642a342a251a321532142909640934092403240214021307420a386a186a16521945293709260929072a8428432329096409340634091409130709660929072964063107096706476927492609296429042) = box26365_9_gram105_run32 :=
  run_from_eq row26365Orientation.signs 32 15 0xa796a976a794a9537692a7427642a342a251a321532142909640934092403240214021307420a386a186a16521945293709260929072a8428432329096409340634091409130709660929072964063107096706476927492609296429042 box26365_9_gram105_run0_eq (box26365_9_gram105_run32_eq)

def box26365_9_gram105 : Tree 12 := .close 47 0xa796a976a794a9537692a7427642a342a251a321532142909640934092403240214021307420a386a186a16521945293709260929072a8428432329096409340634091409130709660929072964063107096706476927492609296429042
private theorem box26365_9_gram105_checked : box26365_9_gram105.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram104_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram105_run (by decide +kernel)

private def box26365_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram104_right.bind (run row26365Orientation.signs 32 0xa794a9537492a352a74252a1a2514231532121303210a386a186a165659352938143a84284326340324061402140213032102194609290729132329021609640631070967692609296429042))).map Grid.toRows)
private def box26365_9_gram106_run0 : Option (Grid 12) := box26365_9_gram106_run0Rows.map Grid.ofRows
private theorem box26365_9_gram106_run0_eq : (box26365_9_gram104_right.bind (run row26365Orientation.signs 32 0xa794a9537492a352a74252a1a2514231532121303210a386a186a165659352938143a84284326340324061402140213032102194609290729132329021609640631070967692609296429042)) = box26365_9_gram106_run0 := by decide +kernel

private def box26365_9_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram106_run0.bind (run row26365Orientation.signs 6 0xa794a9537492a352a74252a1))).map Grid.toRows)
private def box26365_9_gram106_run32 : Option (Grid 12) := box26365_9_gram106_run32Rows.map Grid.ofRows
private theorem box26365_9_gram106_run32_eq : (box26365_9_gram106_run0.bind (run row26365Orientation.signs 6 0xa794a9537492a352a74252a1)) = box26365_9_gram106_run32 := by decide +kernel

private theorem box26365_9_gram106_run : box26365_9_gram104_right.bind (run row26365Orientation.signs 38 0xa794a9537492a352a74252a1a2514231532121303210a386a186a165659352938143a84284326340324061402140213032102194609290729132329021609640631070967692609296429042) = box26365_9_gram106_run32 :=
  run_from_eq row26365Orientation.signs 32 6 0xa794a9537492a352a74252a1a2514231532121303210a386a186a165659352938143a84284326340324061402140213032102194609290729132329021609640631070967692609296429042 box26365_9_gram106_run0_eq (box26365_9_gram106_run32_eq)

def box26365_9_gram106 : Tree 12 := .close 38 0xa794a9537492a352a74252a1a2514231532121303210a386a186a165659352938143a84284326340324061402140213032102194609290729132329021609640631070967692609296429042
private theorem box26365_9_gram106_checked : box26365_9_gram106.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram104_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram106_run (by decide +kernel)

def box26365_9_gram104 : Tree 12 := .split 0 0x0 2 9 (-92379220116637) box26365_9_gram105 box26365_9_gram106
private theorem box26365_9_gram104_checked : box26365_9_gram104.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram103_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram104_run box26365_9_gram104_left_eq box26365_9_gram104_right_eq box26365_9_gram105_checked box26365_9_gram106_checked

private def box26365_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram103_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_9_gram107_run0 : Option (Grid 12) := box26365_9_gram107_run0Rows.map Grid.ofRows
private theorem box26365_9_gram107_run0_eq : (box26365_9_gram103_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_9_gram107_run0 := by decide +kernel

private theorem box26365_9_gram107_run : box26365_9_gram103_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_9_gram107_run0 :=
  box26365_9_gram107_run0_eq

def box26365_9_gram107 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_9_gram107_checked : box26365_9_gram107.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram103_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram107_run (by decide +kernel)

def box26365_9_gram103 : Tree 12 := .split 0 0x0 2 4 (-68060644510635) box26365_9_gram104 box26365_9_gram107
private theorem box26365_9_gram103_checked : box26365_9_gram103.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram102_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram103_run box26365_9_gram103_left_eq box26365_9_gram103_right_eq box26365_9_gram104_checked box26365_9_gram107_checked

private def box26365_9_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram102_right.bind (run row26365Orientation.signs 32 0xa195a9329132a95121303210a386a1866340214021304210a16521946392609296829062a842983284329132a2519640324021304210a1862194529360929682423132402130421032102194a84298329132423121303240321021949132329098729062))).map Grid.toRows)
private def box26365_9_gram108_run0 : Option (Grid 12) := box26365_9_gram108_run0Rows.map Grid.ofRows
private theorem box26365_9_gram108_run0_eq : (box26365_9_gram102_right.bind (run row26365Orientation.signs 32 0xa195a9329132a95121303210a386a1866340214021304210a16521946392609296829062a842983284329132a2519640324021304210a1862194529360929682423132402130421032102194a84298329132423121303240321021949132329098729062)) = box26365_9_gram108_run0 := by decide +kernel

private def box26365_9_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram108_run0.bind (run row26365Orientation.signs 18 0xa195a9329132a95121303210a386a1866340214021304210a16521946392609296829062))).map Grid.toRows)
private def box26365_9_gram108_run32 : Option (Grid 12) := box26365_9_gram108_run32Rows.map Grid.ofRows
private theorem box26365_9_gram108_run32_eq : (box26365_9_gram108_run0.bind (run row26365Orientation.signs 18 0xa195a9329132a95121303210a386a1866340214021304210a16521946392609296829062)) = box26365_9_gram108_run32 := by decide +kernel

private theorem box26365_9_gram108_run : box26365_9_gram102_right.bind (run row26365Orientation.signs 50 0xa195a9329132a95121303210a386a1866340214021304210a16521946392609296829062a842983284329132a2519640324021304210a1862194529360929682423132402130421032102194a84298329132423121303240321021949132329098729062) = box26365_9_gram108_run32 :=
  run_from_eq row26365Orientation.signs 32 18 0xa195a9329132a95121303210a386a1866340214021304210a16521946392609296829062a842983284329132a2519640324021304210a1862194529360929682423132402130421032102194a84298329132423121303240321021949132329098729062 box26365_9_gram108_run0_eq (box26365_9_gram108_run32_eq)

def box26365_9_gram108 : Tree 12 := .close 50 0xa195a9329132a95121303210a386a1866340214021304210a16521946392609296829062a842983284329132a2519640324021304210a1862194529360929682423132402130421032102194a84298329132423121303240321021949132329098729062
private theorem box26365_9_gram108_checked : box26365_9_gram108.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram102_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram108_run (by decide +kernel)

def box26365_9_gram102 : Tree 12 := .split 2 0x32808462 2 9 (-69358615698396) box26365_9_gram103 box26365_9_gram108
private theorem box26365_9_gram102_checked : box26365_9_gram102.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram92_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram102_run box26365_9_gram102_left_eq box26365_9_gram102_right_eq box26365_9_gram103_checked box26365_9_gram108_checked

def box26365_9_gram92 : Tree 12 := .split 0 0x0 2 4 (-108546393069173) box26365_9_gram93 box26365_9_gram102
theorem box26365_9_gram92_checked : box26365_9_gram92.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram92_run box26365_9_gram92_left_eq box26365_9_gram92_right_eq box26365_9_gram93_checked box26365_9_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
