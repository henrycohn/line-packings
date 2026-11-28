module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34500 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34500_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34500Pattern row34500Cuts (195937194194333, 196367059260328)))).map Grid.toRows)
private def box34500_4_start : Option (Grid 11) := box34500_4_startRows.map Grid.ofRows
private theorem box34500_4_start_eq : (some (angleStart row34500Pattern row34500Cuts (195937194194333, 196367059260328))) = box34500_4_start := by decide +kernel

private def box34500_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_start.bind (run row34500Orientation.signs 7 0x3210a16554939153904360412130))).map Grid.toRows)
private def box34500_4_gram0_run0 : Option (Grid 11) := box34500_4_gram0_run0Rows.map Grid.ofRows
private theorem box34500_4_gram0_run0_eq : (box34500_4_start.bind (run row34500Orientation.signs 7 0x3210a16554939153904360412130)) = box34500_4_gram0_run0 := by decide +kernel

private theorem box34500_4_gram0_run : box34500_4_start.bind (run row34500Orientation.signs 7 0x3210a16554939153904360412130) = box34500_4_gram0_run0 :=
  box34500_4_gram0_run0_eq

private def box34500_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram0_run0 0 0 0 7 (93839636603959) false).map Grid.toRows)
private def box34500_4_gram0_left : Option (Grid 11) := box34500_4_gram0_leftRows.map Grid.ofRows
private theorem box34500_4_gram0_left_eq : splitChild? row34500Orientation.signs box34500_4_gram0_run0 0 0 0 7 (93839636603959) false = box34500_4_gram0_left := by decide +kernel

private def box34500_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram0_run0 0 0 0 7 (93839636603959) true).map Grid.toRows)
private def box34500_4_gram0_right : Option (Grid 11) := box34500_4_gram0_rightRows.map Grid.ofRows
private theorem box34500_4_gram0_right_eq : splitChild? row34500Orientation.signs box34500_4_gram0_run0 0 0 0 7 (93839636603959) true = box34500_4_gram0_right := by decide +kernel

private def box34500_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram0_left.bind (run row34500Orientation.signs 1 0x9072))).map Grid.toRows)
private def box34500_4_gram1_run0 : Option (Grid 11) := box34500_4_gram1_run0Rows.map Grid.ofRows
private theorem box34500_4_gram1_run0_eq : (box34500_4_gram0_left.bind (run row34500Orientation.signs 1 0x9072)) = box34500_4_gram1_run0 := by decide +kernel

private theorem box34500_4_gram1_run : box34500_4_gram0_left.bind (run row34500Orientation.signs 1 0x9072) = box34500_4_gram1_run0 :=
  box34500_4_gram1_run0_eq

private def box34500_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram1_run0 0 0 4 7 (-93839636603959) false).map Grid.toRows)
private def box34500_4_gram1_left : Option (Grid 11) := box34500_4_gram1_leftRows.map Grid.ofRows
private theorem box34500_4_gram1_left_eq : splitChild? row34500Orientation.signs box34500_4_gram1_run0 0 0 4 7 (-93839636603959) false = box34500_4_gram1_left := by decide +kernel

private def box34500_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram1_run0 0 0 4 7 (-93839636603959) true).map Grid.toRows)
private def box34500_4_gram1_right : Option (Grid 11) := box34500_4_gram1_rightRows.map Grid.ofRows
private theorem box34500_4_gram1_right_eq : splitChild? row34500Orientation.signs box34500_4_gram1_run0 0 0 4 7 (-93839636603959) true = box34500_4_gram1_right := by decide +kernel

private def box34500_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram1_left.bind (run row34500Orientation.signs 3 0x409790877094))).map Grid.toRows)
private def box34500_4_gram2_run0 : Option (Grid 11) := box34500_4_gram2_run0Rows.map Grid.ofRows
private theorem box34500_4_gram2_run0_eq : (box34500_4_gram1_left.bind (run row34500Orientation.signs 3 0x409790877094)) = box34500_4_gram2_run0 := by decide +kernel

private theorem box34500_4_gram2_run : box34500_4_gram1_left.bind (run row34500Orientation.signs 3 0x409790877094) = box34500_4_gram2_run0 :=
  box34500_4_gram2_run0_eq

def box34500_4_gram2 : Tree 11 := .close 3 0x409790877094
private theorem box34500_4_gram2_checked : box34500_4_gram2.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box34500_4_gram2_run (by decide +kernel)

private theorem box34500_4_gram3_run : box34500_4_gram1_right.bind (run row34500Orientation.signs 0 0x0) = box34500_4_gram1_right :=
  run_from_zero row34500Orientation.signs 0 box34500_4_gram1_right

private def box34500_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram1_right 0 0 0 7 (42575925275774) false).map Grid.toRows)
private def box34500_4_gram3_left : Option (Grid 11) := box34500_4_gram3_leftRows.map Grid.ofRows
private theorem box34500_4_gram3_left_eq : splitChild? row34500Orientation.signs box34500_4_gram1_right 0 0 0 7 (42575925275774) false = box34500_4_gram3_left := by decide +kernel

private def box34500_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram1_right 0 0 0 7 (42575925275774) true).map Grid.toRows)
private def box34500_4_gram3_right : Option (Grid 11) := box34500_4_gram3_rightRows.map Grid.ofRows
private theorem box34500_4_gram3_right_eq : splitChild? row34500Orientation.signs box34500_4_gram1_right 0 0 0 7 (42575925275774) true = box34500_4_gram3_right := by decide +kernel

private def box34500_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram3_left.bind (run row34500Orientation.signs 8 0x97329241423142703270734092302130732032109087804374908470913021309087807332707340))).map Grid.toRows)
private def box34500_4_gram4_run0 : Option (Grid 11) := box34500_4_gram4_run0Rows.map Grid.ofRows
private theorem box34500_4_gram4_run0_eq : (box34500_4_gram3_left.bind (run row34500Orientation.signs 8 0x97329241423142703270734092302130732032109087804374908470913021309087807332707340)) = box34500_4_gram4_run0 := by decide +kernel

private def box34500_4_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram4_run0.bind (run row34500Orientation.signs 8 0x973292414231427032707340923021307320321090878043))).map Grid.toRows)
private def box34500_4_gram4_run8 : Option (Grid 11) := box34500_4_gram4_run8Rows.map Grid.ofRows
private theorem box34500_4_gram4_run8_eq : (box34500_4_gram4_run0.bind (run row34500Orientation.signs 8 0x973292414231427032707340923021307320321090878043)) = box34500_4_gram4_run8 := by decide +kernel

private def box34500_4_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram4_run8.bind (run row34500Orientation.signs 4 0x9732924142314270))).map Grid.toRows)
private def box34500_4_gram4_run16 : Option (Grid 11) := box34500_4_gram4_run16Rows.map Grid.ofRows
private theorem box34500_4_gram4_run16_eq : (box34500_4_gram4_run8.bind (run row34500Orientation.signs 4 0x9732924142314270)) = box34500_4_gram4_run16 := by decide +kernel

private theorem box34500_4_gram4_run : box34500_4_gram3_left.bind (run row34500Orientation.signs 20 0x97329241423142703270734092302130732032109087804374908470913021309087807332707340) = box34500_4_gram4_run16 :=
  run_from_eq row34500Orientation.signs 8 12 0x97329241423142703270734092302130732032109087804374908470913021309087807332707340 box34500_4_gram4_run0_eq (run_from_eq row34500Orientation.signs 8 4 0x973292414231427032707340923021307320321090878043 box34500_4_gram4_run8_eq (box34500_4_gram4_run16_eq))

def box34500_4_gram4 : Tree 11 := .close 20 0x97329241423142703270734092302130732032109087804374908470913021309087807332707340
private theorem box34500_4_gram4_checked : box34500_4_gram4.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box34500_4_gram4_run (by decide +kernel)

private def box34500_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram3_right.bind (run row34500Orientation.signs 8 0x21a8218686a5a195a98585936593829386438143983253919681a261652163218490529032909280328021809870827093409140521080935093918290729281987082702130321080439841847021308073327073407490))).map Grid.toRows)
private def box34500_4_gram5_run0 : Option (Grid 11) := box34500_4_gram5_run0Rows.map Grid.ofRows
private theorem box34500_4_gram5_run0_eq : (box34500_4_gram3_right.bind (run row34500Orientation.signs 8 0x21a8218686a5a195a98585936593829386438143983253919681a261652163218490529032909280328021809870827093409140521080935093918290729281987082702130321080439841847021308073327073407490)) = box34500_4_gram5_run0 := by decide +kernel

private def box34500_4_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram5_run0.bind (run row34500Orientation.signs 8 0x21a8218686a5a195a98585936593829386438143983253919681a2616521632184905290329092803280218098708270934091405210809350939182907292819870827021303210))).map Grid.toRows)
private def box34500_4_gram5_run8 : Option (Grid 11) := box34500_4_gram5_run8Rows.map Grid.ofRows
private theorem box34500_4_gram5_run8_eq : (box34500_4_gram5_run0.bind (run row34500Orientation.signs 8 0x21a8218686a5a195a98585936593829386438143983253919681a2616521632184905290329092803280218098708270934091405210809350939182907292819870827021303210)) = box34500_4_gram5_run8 := by decide +kernel

private def box34500_4_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram5_run8.bind (run row34500Orientation.signs 8 0x21a8218686a5a195a98585936593829386438143983253919681a26165216321849052903290928032802180987082709340914052108093))).map Grid.toRows)
private def box34500_4_gram5_run16 : Option (Grid 11) := box34500_4_gram5_run16Rows.map Grid.ofRows
private theorem box34500_4_gram5_run16_eq : (box34500_4_gram5_run8.bind (run row34500Orientation.signs 8 0x21a8218686a5a195a98585936593829386438143983253919681a26165216321849052903290928032802180987082709340914052108093)) = box34500_4_gram5_run16 := by decide +kernel

private def box34500_4_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram5_run16.bind (run row34500Orientation.signs 8 0x21a8218686a5a195a98585936593829386438143983253919681a261652163218490529032909280))).map Grid.toRows)
private def box34500_4_gram5_run24 : Option (Grid 11) := box34500_4_gram5_run24Rows.map Grid.ofRows
private theorem box34500_4_gram5_run24_eq : (box34500_4_gram5_run16.bind (run row34500Orientation.signs 8 0x21a8218686a5a195a98585936593829386438143983253919681a261652163218490529032909280)) = box34500_4_gram5_run24 := by decide +kernel

private def box34500_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram5_run24.bind (run row34500Orientation.signs 8 0x21a8218686a5a195a9858593659382938643814398325391))).map Grid.toRows)
private def box34500_4_gram5_run32 : Option (Grid 11) := box34500_4_gram5_run32Rows.map Grid.ofRows
private theorem box34500_4_gram5_run32_eq : (box34500_4_gram5_run24.bind (run row34500Orientation.signs 8 0x21a8218686a5a195a9858593659382938643814398325391)) = box34500_4_gram5_run32 := by decide +kernel

private def box34500_4_gram5_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram5_run32.bind (run row34500Orientation.signs 4 0x21a8218686a5a195))).map Grid.toRows)
private def box34500_4_gram5_run40 : Option (Grid 11) := box34500_4_gram5_run40Rows.map Grid.ofRows
private theorem box34500_4_gram5_run40_eq : (box34500_4_gram5_run32.bind (run row34500Orientation.signs 4 0x21a8218686a5a195)) = box34500_4_gram5_run40 := by decide +kernel

private theorem box34500_4_gram5_run : box34500_4_gram3_right.bind (run row34500Orientation.signs 44 0x21a8218686a5a195a98585936593829386438143983253919681a261652163218490529032909280328021809870827093409140521080935093918290729281987082702130321080439841847021308073327073407490) = box34500_4_gram5_run40 :=
  run_from_eq row34500Orientation.signs 8 36 0x21a8218686a5a195a98585936593829386438143983253919681a261652163218490529032909280328021809870827093409140521080935093918290729281987082702130321080439841847021308073327073407490 box34500_4_gram5_run0_eq (run_from_eq row34500Orientation.signs 8 28 0x21a8218686a5a195a98585936593829386438143983253919681a2616521632184905290329092803280218098708270934091405210809350939182907292819870827021303210 box34500_4_gram5_run8_eq (run_from_eq row34500Orientation.signs 8 20 0x21a8218686a5a195a98585936593829386438143983253919681a26165216321849052903290928032802180987082709340914052108093 box34500_4_gram5_run16_eq (run_from_eq row34500Orientation.signs 8 12 0x21a8218686a5a195a98585936593829386438143983253919681a261652163218490529032909280 box34500_4_gram5_run24_eq (run_from_eq row34500Orientation.signs 8 4 0x21a8218686a5a195a9858593659382938643814398325391 box34500_4_gram5_run32_eq (box34500_4_gram5_run40_eq)))))

def box34500_4_gram5 : Tree 11 := .close 44 0x21a8218686a5a195a98585936593829386438143983253919681a261652163218490529032909280328021809870827093409140521080935093918290729281987082702130321080439841847021308073327073407490
private theorem box34500_4_gram5_checked : box34500_4_gram5.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box34500_4_gram5_run (by decide +kernel)

def box34500_4_gram3 : Tree 11 := .split 0 0x0 0 7 (42575925275774) box34500_4_gram4 box34500_4_gram5
private theorem box34500_4_gram3_checked : box34500_4_gram3.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box34500_4_gram3_run box34500_4_gram3_left_eq box34500_4_gram3_right_eq box34500_4_gram4_checked box34500_4_gram5_checked

def box34500_4_gram1 : Tree 11 := .split 1 0x9072 4 7 (-93839636603959) box34500_4_gram2 box34500_4_gram3
private theorem box34500_4_gram1_checked : box34500_4_gram1.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box34500_4_gram1_run box34500_4_gram1_left_eq box34500_4_gram1_right_eq box34500_4_gram2_checked box34500_4_gram3_checked

private theorem box34500_4_gram6_run : box34500_4_gram0_right.bind (run row34500Orientation.signs 0 0x0) = box34500_4_gram0_right :=
  run_from_zero row34500Orientation.signs 0 box34500_4_gram0_right

private def box34500_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram0_right 0 0 4 7 (-93839636603959) false).map Grid.toRows)
private def box34500_4_gram6_left : Option (Grid 11) := box34500_4_gram6_leftRows.map Grid.ofRows
private theorem box34500_4_gram6_left_eq : splitChild? row34500Orientation.signs box34500_4_gram0_right 0 0 4 7 (-93839636603959) false = box34500_4_gram6_left := by decide +kernel

private def box34500_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram0_right 0 0 4 7 (-93839636603959) true).map Grid.toRows)
private def box34500_4_gram6_right : Option (Grid 11) := box34500_4_gram6_rightRows.map Grid.ofRows
private theorem box34500_4_gram6_right_eq : splitChild? row34500Orientation.signs box34500_4_gram0_right 0 0 4 7 (-93839636603959) true = box34500_4_gram6_right := by decide +kernel

private theorem box34500_4_gram7_run : box34500_4_gram6_left.bind (run row34500Orientation.signs 0 0x0) = box34500_4_gram6_left :=
  run_from_zero row34500Orientation.signs 0 box34500_4_gram6_left

private def box34500_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram6_left 0 0 0 7 (145103347932143) false).map Grid.toRows)
private def box34500_4_gram7_left : Option (Grid 11) := box34500_4_gram7_leftRows.map Grid.ofRows
private theorem box34500_4_gram7_left_eq : splitChild? row34500Orientation.signs box34500_4_gram6_left 0 0 0 7 (145103347932143) false = box34500_4_gram7_left := by decide +kernel

private def box34500_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram6_left 0 0 0 7 (145103347932143) true).map Grid.toRows)
private def box34500_4_gram7_right : Option (Grid 11) := box34500_4_gram7_rightRows.map Grid.ofRows
private theorem box34500_4_gram7_right_eq : splitChild? row34500Orientation.signs box34500_4_gram6_left 0 0 0 7 (145103347932143) true = box34500_4_gram7_right := by decide +kernel

private def box34500_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram7_left.bind (run row34500Orientation.signs 1 0x9072))).map Grid.toRows)
private def box34500_4_gram8_run0 : Option (Grid 11) := box34500_4_gram8_run0Rows.map Grid.ofRows
private theorem box34500_4_gram8_run0_eq : (box34500_4_gram7_left.bind (run row34500Orientation.signs 1 0x9072)) = box34500_4_gram8_run0 := by decide +kernel

private theorem box34500_4_gram8_run : box34500_4_gram7_left.bind (run row34500Orientation.signs 1 0x9072) = box34500_4_gram8_run0 :=
  box34500_4_gram8_run0_eq

private def box34500_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram8_run0 0 0 4 7 (-145103347932144) false).map Grid.toRows)
private def box34500_4_gram8_left : Option (Grid 11) := box34500_4_gram8_leftRows.map Grid.ofRows
private theorem box34500_4_gram8_left_eq : splitChild? row34500Orientation.signs box34500_4_gram8_run0 0 0 4 7 (-145103347932144) false = box34500_4_gram8_left := by decide +kernel

private def box34500_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram8_run0 0 0 4 7 (-145103347932144) true).map Grid.toRows)
private def box34500_4_gram8_right : Option (Grid 11) := box34500_4_gram8_rightRows.map Grid.ofRows
private theorem box34500_4_gram8_right_eq : splitChild? row34500Orientation.signs box34500_4_gram8_run0 0 0 4 7 (-145103347932144) true = box34500_4_gram8_right := by decide +kernel

private def box34500_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram8_left.bind (run row34500Orientation.signs 5 0x70949072927332707340))).map Grid.toRows)
private def box34500_4_gram9_run0 : Option (Grid 11) := box34500_4_gram9_run0Rows.map Grid.ofRows
private theorem box34500_4_gram9_run0_eq : (box34500_4_gram8_left.bind (run row34500Orientation.signs 5 0x70949072927332707340)) = box34500_4_gram9_run0 := by decide +kernel

private theorem box34500_4_gram9_run : box34500_4_gram8_left.bind (run row34500Orientation.signs 5 0x70949072927332707340) = box34500_4_gram9_run0 :=
  box34500_4_gram9_run0_eq

def box34500_4_gram9 : Tree 11 := .close 5 0x70949072927332707340
private theorem box34500_4_gram9_checked : box34500_4_gram9.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box34500_4_gram9_run (by decide +kernel)

private def box34500_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram8_right.bind (run row34500Orientation.signs 5 0x42909270427070949074))).map Grid.toRows)
private def box34500_4_gram10_run0 : Option (Grid 11) := box34500_4_gram10_run0Rows.map Grid.ofRows
private theorem box34500_4_gram10_run0_eq : (box34500_4_gram8_right.bind (run row34500Orientation.signs 5 0x42909270427070949074)) = box34500_4_gram10_run0 := by decide +kernel

private theorem box34500_4_gram10_run : box34500_4_gram8_right.bind (run row34500Orientation.signs 5 0x42909270427070949074) = box34500_4_gram10_run0 :=
  box34500_4_gram10_run0_eq

def box34500_4_gram10 : Tree 11 := .close 5 0x42909270427070949074
private theorem box34500_4_gram10_checked : box34500_4_gram10.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box34500_4_gram10_run (by decide +kernel)

def box34500_4_gram8 : Tree 11 := .split 1 0x9072 4 7 (-145103347932144) box34500_4_gram9 box34500_4_gram10
private theorem box34500_4_gram8_checked : box34500_4_gram8.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box34500_4_gram8_run box34500_4_gram8_left_eq box34500_4_gram8_right_eq box34500_4_gram9_checked box34500_4_gram10_checked

private def box34500_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram7_right.bind (run row34500Orientation.signs 2 0x73407320))).map Grid.toRows)
private def box34500_4_gram11_run0 : Option (Grid 11) := box34500_4_gram11_run0Rows.map Grid.ofRows
private theorem box34500_4_gram11_run0_eq : (box34500_4_gram7_right.bind (run row34500Orientation.signs 2 0x73407320)) = box34500_4_gram11_run0 := by decide +kernel

private theorem box34500_4_gram11_run : box34500_4_gram7_right.bind (run row34500Orientation.signs 2 0x73407320) = box34500_4_gram11_run0 :=
  box34500_4_gram11_run0_eq

private def box34500_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram11_run0 0 0 4 7 (-145103347932144) false).map Grid.toRows)
private def box34500_4_gram11_left : Option (Grid 11) := box34500_4_gram11_leftRows.map Grid.ofRows
private theorem box34500_4_gram11_left_eq : splitChild? row34500Orientation.signs box34500_4_gram11_run0 0 0 4 7 (-145103347932144) false = box34500_4_gram11_left := by decide +kernel

private def box34500_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram11_run0 0 0 4 7 (-145103347932144) true).map Grid.toRows)
private def box34500_4_gram11_right : Option (Grid 11) := box34500_4_gram11_rightRows.map Grid.ofRows
private theorem box34500_4_gram11_right_eq : splitChild? row34500Orientation.signs box34500_4_gram11_run0 0 0 4 7 (-145103347932144) true = box34500_4_gram11_right := by decide +kernel

private def box34500_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram11_left.bind (run row34500Orientation.signs 8 0x61a5a184846386436571a460716063406140a083a4636072a06180616340762063106072a395a9757694719475937340))).map Grid.toRows)
private def box34500_4_gram12_run0 : Option (Grid 11) := box34500_4_gram12_run0Rows.map Grid.ofRows
private theorem box34500_4_gram12_run0_eq : (box34500_4_gram11_left.bind (run row34500Orientation.signs 8 0x61a5a184846386436571a460716063406140a083a4636072a06180616340762063106072a395a9757694719475937340)) = box34500_4_gram12_run0 := by decide +kernel

private def box34500_4_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram12_run0.bind (run row34500Orientation.signs 8 0x61a5a184846386436571a460716063406140a083a4636072a061806163407620))).map Grid.toRows)
private def box34500_4_gram12_run8 : Option (Grid 11) := box34500_4_gram12_run8Rows.map Grid.ofRows
private theorem box34500_4_gram12_run8_eq : (box34500_4_gram12_run0.bind (run row34500Orientation.signs 8 0x61a5a184846386436571a460716063406140a083a4636072a061806163407620)) = box34500_4_gram12_run8 := by decide +kernel

private def box34500_4_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram12_run8.bind (run row34500Orientation.signs 8 0x61a5a184846386436571a46071606340))).map Grid.toRows)
private def box34500_4_gram12_run16 : Option (Grid 11) := box34500_4_gram12_run16Rows.map Grid.ofRows
private theorem box34500_4_gram12_run16_eq : (box34500_4_gram12_run8.bind (run row34500Orientation.signs 8 0x61a5a184846386436571a46071606340)) = box34500_4_gram12_run16 := by decide +kernel

private theorem box34500_4_gram12_run : box34500_4_gram11_left.bind (run row34500Orientation.signs 24 0x61a5a184846386436571a460716063406140a083a4636072a06180616340762063106072a395a9757694719475937340) = box34500_4_gram12_run16 :=
  run_from_eq row34500Orientation.signs 8 16 0x61a5a184846386436571a460716063406140a083a4636072a06180616340762063106072a395a9757694719475937340 box34500_4_gram12_run0_eq (run_from_eq row34500Orientation.signs 8 8 0x61a5a184846386436571a460716063406140a083a4636072a061806163407620 box34500_4_gram12_run8_eq (box34500_4_gram12_run16_eq))

def box34500_4_gram12 : Tree 11 := .close 24 0x61a5a184846386436571a460716063406140a083a4636072a06180616340762063106072a395a9757694719475937340
private theorem box34500_4_gram12_checked : box34500_4_gram12.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box34500_4_gram12_run (by decide +kernel)

private def box34500_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram11_right.bind (run row34500Orientation.signs 2 0x75947194))).map Grid.toRows)
private def box34500_4_gram13_run0 : Option (Grid 11) := box34500_4_gram13_run0Rows.map Grid.ofRows
private theorem box34500_4_gram13_run0_eq : (box34500_4_gram11_right.bind (run row34500Orientation.signs 2 0x75947194)) = box34500_4_gram13_run0 := by decide +kernel

private theorem box34500_4_gram13_run : box34500_4_gram11_right.bind (run row34500Orientation.signs 2 0x75947194) = box34500_4_gram13_run0 :=
  box34500_4_gram13_run0_eq

private def box34500_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram13_run0 0 0 0 7 (170735203596235) false).map Grid.toRows)
private def box34500_4_gram13_left : Option (Grid 11) := box34500_4_gram13_leftRows.map Grid.ofRows
private theorem box34500_4_gram13_left_eq : splitChild? row34500Orientation.signs box34500_4_gram13_run0 0 0 0 7 (170735203596235) false = box34500_4_gram13_left := by decide +kernel

private def box34500_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram13_run0 0 0 0 7 (170735203596235) true).map Grid.toRows)
private def box34500_4_gram13_right : Option (Grid 11) := box34500_4_gram13_rightRows.map Grid.ofRows
private theorem box34500_4_gram13_right_eq : splitChild? row34500Orientation.signs box34500_4_gram13_run0 0 0 0 7 (170735203596235) true = box34500_4_gram13_right := by decide +kernel

private def box34500_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram13_left.bind (run row34500Orientation.signs 8 0x3071734174909087719498328271213091769674927480437642847142703270734071407130))).map Grid.toRows)
private def box34500_4_gram14_run0 : Option (Grid 11) := box34500_4_gram14_run0Rows.map Grid.ofRows
private theorem box34500_4_gram14_run0_eq : (box34500_4_gram13_left.bind (run row34500Orientation.signs 8 0x3071734174909087719498328271213091769674927480437642847142703270734071407130)) = box34500_4_gram14_run0 := by decide +kernel

private def box34500_4_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram14_run0.bind (run row34500Orientation.signs 8 0x30717341749090877194983282712130917696749274))).map Grid.toRows)
private def box34500_4_gram14_run8 : Option (Grid 11) := box34500_4_gram14_run8Rows.map Grid.ofRows
private theorem box34500_4_gram14_run8_eq : (box34500_4_gram14_run0.bind (run row34500Orientation.signs 8 0x30717341749090877194983282712130917696749274)) = box34500_4_gram14_run8 := by decide +kernel

private def box34500_4_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram14_run8.bind (run row34500Orientation.signs 3 0x307173417490))).map Grid.toRows)
private def box34500_4_gram14_run16 : Option (Grid 11) := box34500_4_gram14_run16Rows.map Grid.ofRows
private theorem box34500_4_gram14_run16_eq : (box34500_4_gram14_run8.bind (run row34500Orientation.signs 3 0x307173417490)) = box34500_4_gram14_run16 := by decide +kernel

private theorem box34500_4_gram14_run : box34500_4_gram13_left.bind (run row34500Orientation.signs 19 0x3071734174909087719498328271213091769674927480437642847142703270734071407130) = box34500_4_gram14_run16 :=
  run_from_eq row34500Orientation.signs 8 11 0x3071734174909087719498328271213091769674927480437642847142703270734071407130 box34500_4_gram14_run0_eq (run_from_eq row34500Orientation.signs 8 3 0x30717341749090877194983282712130917696749274 box34500_4_gram14_run8_eq (box34500_4_gram14_run16_eq))

def box34500_4_gram14 : Tree 11 := .close 19 0x3071734174909087719498328271213091769674927480437642847142703270734071407130
private theorem box34500_4_gram14_checked : box34500_4_gram14.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box34500_4_gram14_run (by decide +kernel)

private def box34500_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram13_right.bind (run row34500Orientation.signs 8 0xa176a175a781a761762171949176a165967465717621714071302130762075936072327073407320))).map Grid.toRows)
private def box34500_4_gram15_run0 : Option (Grid 11) := box34500_4_gram15_run0Rows.map Grid.ofRows
private theorem box34500_4_gram15_run0_eq : (box34500_4_gram13_right.bind (run row34500Orientation.signs 8 0xa176a175a781a761762171949176a165967465717621714071302130762075936072327073407320)) = box34500_4_gram15_run0 := by decide +kernel

private def box34500_4_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram15_run0.bind (run row34500Orientation.signs 8 0xa176a175a781a761762171949176a1659674657176217140))).map Grid.toRows)
private def box34500_4_gram15_run8 : Option (Grid 11) := box34500_4_gram15_run8Rows.map Grid.ofRows
private theorem box34500_4_gram15_run8_eq : (box34500_4_gram15_run0.bind (run row34500Orientation.signs 8 0xa176a175a781a761762171949176a1659674657176217140)) = box34500_4_gram15_run8 := by decide +kernel

private def box34500_4_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram15_run8.bind (run row34500Orientation.signs 4 0xa176a175a781a761))).map Grid.toRows)
private def box34500_4_gram15_run16 : Option (Grid 11) := box34500_4_gram15_run16Rows.map Grid.ofRows
private theorem box34500_4_gram15_run16_eq : (box34500_4_gram15_run8.bind (run row34500Orientation.signs 4 0xa176a175a781a761)) = box34500_4_gram15_run16 := by decide +kernel

private theorem box34500_4_gram15_run : box34500_4_gram13_right.bind (run row34500Orientation.signs 20 0xa176a175a781a761762171949176a165967465717621714071302130762075936072327073407320) = box34500_4_gram15_run16 :=
  run_from_eq row34500Orientation.signs 8 12 0xa176a175a781a761762171949176a165967465717621714071302130762075936072327073407320 box34500_4_gram15_run0_eq (run_from_eq row34500Orientation.signs 8 4 0xa176a175a781a761762171949176a1659674657176217140 box34500_4_gram15_run8_eq (box34500_4_gram15_run16_eq))

def box34500_4_gram15 : Tree 11 := .close 20 0xa176a175a781a761762171949176a165967465717621714071302130762075936072327073407320
private theorem box34500_4_gram15_checked : box34500_4_gram15.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box34500_4_gram15_run (by decide +kernel)

def box34500_4_gram13 : Tree 11 := .split 2 0x75947194 0 7 (170735203596235) box34500_4_gram14 box34500_4_gram15
private theorem box34500_4_gram13_checked : box34500_4_gram13.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box34500_4_gram13_run box34500_4_gram13_left_eq box34500_4_gram13_right_eq box34500_4_gram14_checked box34500_4_gram15_checked

def box34500_4_gram11 : Tree 11 := .split 2 0x73407320 4 7 (-145103347932144) box34500_4_gram12 box34500_4_gram13
private theorem box34500_4_gram11_checked : box34500_4_gram11.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box34500_4_gram11_run box34500_4_gram11_left_eq box34500_4_gram11_right_eq box34500_4_gram12_checked box34500_4_gram13_checked

def box34500_4_gram7 : Tree 11 := .split 0 0x0 0 7 (145103347932143) box34500_4_gram8 box34500_4_gram11
private theorem box34500_4_gram7_checked : box34500_4_gram7.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box34500_4_gram7_run box34500_4_gram7_left_eq box34500_4_gram7_right_eq box34500_4_gram8_checked box34500_4_gram11_checked

private theorem box34500_4_gram16_run : box34500_4_gram6_right.bind (run row34500Orientation.signs 0 0x0) = box34500_4_gram6_right :=
  run_from_zero row34500Orientation.signs 0 box34500_4_gram6_right

private def box34500_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram6_right 0 0 0 7 (145103347932143) false).map Grid.toRows)
private def box34500_4_gram16_left : Option (Grid 11) := box34500_4_gram16_leftRows.map Grid.ofRows
private theorem box34500_4_gram16_left_eq : splitChild? row34500Orientation.signs box34500_4_gram6_right 0 0 0 7 (145103347932143) false = box34500_4_gram16_left := by decide +kernel

private def box34500_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram6_right 0 0 0 7 (145103347932143) true).map Grid.toRows)
private def box34500_4_gram16_right : Option (Grid 11) := box34500_4_gram16_rightRows.map Grid.ofRows
private theorem box34500_4_gram16_right_eq : splitChild? row34500Orientation.signs box34500_4_gram6_right 0 0 0 7 (145103347932143) true = box34500_4_gram16_right := by decide +kernel

private def box34500_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram16_left.bind (run row34500Orientation.signs 1 0x7130))).map Grid.toRows)
private def box34500_4_gram17_run0 : Option (Grid 11) := box34500_4_gram17_run0Rows.map Grid.ofRows
private theorem box34500_4_gram17_run0_eq : (box34500_4_gram16_left.bind (run row34500Orientation.signs 1 0x7130)) = box34500_4_gram17_run0 := by decide +kernel

private theorem box34500_4_gram17_run : box34500_4_gram16_left.bind (run row34500Orientation.signs 1 0x7130) = box34500_4_gram17_run0 :=
  box34500_4_gram17_run0_eq

private def box34500_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram17_run0 0 0 4 7 (-42575925275775) false).map Grid.toRows)
private def box34500_4_gram17_left : Option (Grid 11) := box34500_4_gram17_leftRows.map Grid.ofRows
private theorem box34500_4_gram17_left_eq : splitChild? row34500Orientation.signs box34500_4_gram17_run0 0 0 4 7 (-42575925275775) false = box34500_4_gram17_left := by decide +kernel

private def box34500_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram17_run0 0 0 4 7 (-42575925275775) true).map Grid.toRows)
private def box34500_4_gram17_right : Option (Grid 11) := box34500_4_gram17_rightRows.map Grid.ofRows
private theorem box34500_4_gram17_right_eq : splitChild? row34500Orientation.signs box34500_4_gram17_run0 0 0 4 7 (-42575925275775) true = box34500_4_gram17_right := by decide +kernel

private def box34500_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram17_left.bind (run row34500Orientation.signs 5 0x70949074907292744270))).map Grid.toRows)
private def box34500_4_gram18_run0 : Option (Grid 11) := box34500_4_gram18_run0Rows.map Grid.ofRows
private theorem box34500_4_gram18_run0_eq : (box34500_4_gram17_left.bind (run row34500Orientation.signs 5 0x70949074907292744270)) = box34500_4_gram18_run0 := by decide +kernel

private theorem box34500_4_gram18_run : box34500_4_gram17_left.bind (run row34500Orientation.signs 5 0x70949074907292744270) = box34500_4_gram18_run0 :=
  box34500_4_gram18_run0_eq

def box34500_4_gram18 : Tree 11 := .close 5 0x70949074907292744270
private theorem box34500_4_gram18_checked : box34500_4_gram18.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box34500_4_gram18_run (by decide +kernel)

private def box34500_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram17_right.bind (run row34500Orientation.signs 8 0x61a56593a1828271a2616390218096409340634096746074804390728271762160212180847082709274804384718041847042707140))).map Grid.toRows)
private def box34500_4_gram19_run0 : Option (Grid 11) := box34500_4_gram19_run0Rows.map Grid.ofRows
private theorem box34500_4_gram19_run0_eq : (box34500_4_gram17_right.bind (run row34500Orientation.signs 8 0x61a56593a1828271a2616390218096409340634096746074804390728271762160212180847082709274804384718041847042707140)) = box34500_4_gram19_run0 := by decide +kernel

private def box34500_4_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram19_run0.bind (run row34500Orientation.signs 8 0x61a56593a1828271a26163902180964093406340967460748043907282717621602121808470))).map Grid.toRows)
private def box34500_4_gram19_run8 : Option (Grid 11) := box34500_4_gram19_run8Rows.map Grid.ofRows
private theorem box34500_4_gram19_run8_eq : (box34500_4_gram19_run0.bind (run row34500Orientation.signs 8 0x61a56593a1828271a26163902180964093406340967460748043907282717621602121808470)) = box34500_4_gram19_run8 := by decide +kernel

private def box34500_4_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram19_run8.bind (run row34500Orientation.signs 8 0x61a56593a1828271a261639021809640934063409674))).map Grid.toRows)
private def box34500_4_gram19_run16 : Option (Grid 11) := box34500_4_gram19_run16Rows.map Grid.ofRows
private theorem box34500_4_gram19_run16_eq : (box34500_4_gram19_run8.bind (run row34500Orientation.signs 8 0x61a56593a1828271a261639021809640934063409674)) = box34500_4_gram19_run16 := by decide +kernel

private def box34500_4_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram19_run16.bind (run row34500Orientation.signs 3 0x61a56593a182))).map Grid.toRows)
private def box34500_4_gram19_run24 : Option (Grid 11) := box34500_4_gram19_run24Rows.map Grid.ofRows
private theorem box34500_4_gram19_run24_eq : (box34500_4_gram19_run16.bind (run row34500Orientation.signs 3 0x61a56593a182)) = box34500_4_gram19_run24 := by decide +kernel

private theorem box34500_4_gram19_run : box34500_4_gram17_right.bind (run row34500Orientation.signs 27 0x61a56593a1828271a2616390218096409340634096746074804390728271762160212180847082709274804384718041847042707140) = box34500_4_gram19_run24 :=
  run_from_eq row34500Orientation.signs 8 19 0x61a56593a1828271a2616390218096409340634096746074804390728271762160212180847082709274804384718041847042707140 box34500_4_gram19_run0_eq (run_from_eq row34500Orientation.signs 8 11 0x61a56593a1828271a26163902180964093406340967460748043907282717621602121808470 box34500_4_gram19_run8_eq (run_from_eq row34500Orientation.signs 8 3 0x61a56593a1828271a261639021809640934063409674 box34500_4_gram19_run16_eq (box34500_4_gram19_run24_eq)))

def box34500_4_gram19 : Tree 11 := .close 27 0x61a56593a1828271a2616390218096409340634096746074804390728271762160212180847082709274804384718041847042707140
private theorem box34500_4_gram19_checked : box34500_4_gram19.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box34500_4_gram19_run (by decide +kernel)

def box34500_4_gram17 : Tree 11 := .split 1 0x7130 4 7 (-42575925275775) box34500_4_gram18 box34500_4_gram19
private theorem box34500_4_gram17_checked : box34500_4_gram17.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box34500_4_gram17_run box34500_4_gram17_left_eq box34500_4_gram17_right_eq box34500_4_gram18_checked box34500_4_gram19_checked

private def box34500_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram16_right.bind (run row34500Orientation.signs 2 0x71307320))).map Grid.toRows)
private def box34500_4_gram20_run0 : Option (Grid 11) := box34500_4_gram20_run0Rows.map Grid.ofRows
private theorem box34500_4_gram20_run0_eq : (box34500_4_gram16_right.bind (run row34500Orientation.signs 2 0x71307320)) = box34500_4_gram20_run0 := by decide +kernel

private theorem box34500_4_gram20_run : box34500_4_gram16_right.bind (run row34500Orientation.signs 2 0x71307320) = box34500_4_gram20_run0 :=
  box34500_4_gram20_run0_eq

private def box34500_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram20_run0 0 0 4 7 (-42575925275775) false).map Grid.toRows)
private def box34500_4_gram20_left : Option (Grid 11) := box34500_4_gram20_leftRows.map Grid.ofRows
private theorem box34500_4_gram20_left_eq : splitChild? row34500Orientation.signs box34500_4_gram20_run0 0 0 4 7 (-42575925275775) false = box34500_4_gram20_left := by decide +kernel

private def box34500_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram20_run0 0 0 4 7 (-42575925275775) true).map Grid.toRows)
private def box34500_4_gram20_right : Option (Grid 11) := box34500_4_gram20_rightRows.map Grid.ofRows
private theorem box34500_4_gram20_right_eq : splitChild? row34500Orientation.signs box34500_4_gram20_run0 0 0 4 7 (-42575925275775) true = box34500_4_gram20_right := by decide +kernel

private theorem box34500_4_gram21_run : box34500_4_gram20_left.bind (run row34500Orientation.signs 0 0x0) = box34500_4_gram20_left :=
  run_from_zero row34500Orientation.signs 0 box34500_4_gram20_left

private def box34500_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram20_left 0 0 0 7 (170735203596235) false).map Grid.toRows)
private def box34500_4_gram21_left : Option (Grid 11) := box34500_4_gram21_leftRows.map Grid.ofRows
private theorem box34500_4_gram21_left_eq : splitChild? row34500Orientation.signs box34500_4_gram20_left 0 0 0 7 (170735203596235) false = box34500_4_gram21_left := by decide +kernel

private def box34500_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram20_left 0 0 0 7 (170735203596235) true).map Grid.toRows)
private def box34500_4_gram21_right : Option (Grid 11) := box34500_4_gram21_rightRows.map Grid.ofRows
private theorem box34500_4_gram21_right_eq : splitChild? row34500Orientation.signs box34500_4_gram20_left 0 0 0 7 (170735203596235) true = box34500_4_gram21_right := by decide +kernel

private def box34500_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram21_left.bind (run row34500Orientation.signs 5 0x40979074907292744270))).map Grid.toRows)
private def box34500_4_gram22_run0 : Option (Grid 11) := box34500_4_gram22_run0Rows.map Grid.ofRows
private theorem box34500_4_gram22_run0_eq : (box34500_4_gram21_left.bind (run row34500Orientation.signs 5 0x40979074907292744270)) = box34500_4_gram22_run0 := by decide +kernel

private theorem box34500_4_gram22_run : box34500_4_gram21_left.bind (run row34500Orientation.signs 5 0x40979074907292744270) = box34500_4_gram22_run0 :=
  box34500_4_gram22_run0_eq

def box34500_4_gram22 : Tree 11 := .close 5 0x40979074907292744270
private theorem box34500_4_gram22_checked : box34500_4_gram22.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box34500_4_gram22_run (by decide +kernel)

private def box34500_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram21_right.bind (run row34500Orientation.signs 8 0x21309176967460727642427032707340714071307320))).map Grid.toRows)
private def box34500_4_gram23_run0 : Option (Grid 11) := box34500_4_gram23_run0Rows.map Grid.ofRows
private theorem box34500_4_gram23_run0_eq : (box34500_4_gram21_right.bind (run row34500Orientation.signs 8 0x21309176967460727642427032707340714071307320)) = box34500_4_gram23_run0 := by decide +kernel

private def box34500_4_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram23_run0.bind (run row34500Orientation.signs 3 0x213091769674))).map Grid.toRows)
private def box34500_4_gram23_run8 : Option (Grid 11) := box34500_4_gram23_run8Rows.map Grid.ofRows
private theorem box34500_4_gram23_run8_eq : (box34500_4_gram23_run0.bind (run row34500Orientation.signs 3 0x213091769674)) = box34500_4_gram23_run8 := by decide +kernel

private theorem box34500_4_gram23_run : box34500_4_gram21_right.bind (run row34500Orientation.signs 11 0x21309176967460727642427032707340714071307320) = box34500_4_gram23_run8 :=
  run_from_eq row34500Orientation.signs 8 3 0x21309176967460727642427032707340714071307320 box34500_4_gram23_run0_eq (box34500_4_gram23_run8_eq)

private def box34500_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram23_run8 0 0 4 7 (-68207780939867) false).map Grid.toRows)
private def box34500_4_gram23_left : Option (Grid 11) := box34500_4_gram23_leftRows.map Grid.ofRows
private theorem box34500_4_gram23_left_eq : splitChild? row34500Orientation.signs box34500_4_gram23_run8 0 0 4 7 (-68207780939867) false = box34500_4_gram23_left := by decide +kernel

private def box34500_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_4_gram23_run8 0 0 4 7 (-68207780939867) true).map Grid.toRows)
private def box34500_4_gram23_right : Option (Grid 11) := box34500_4_gram23_rightRows.map Grid.ofRows
private theorem box34500_4_gram23_right_eq : splitChild? row34500Orientation.signs box34500_4_gram23_run8 0 0 4 7 (-68207780939867) true = box34500_4_gram23_right := by decide +kernel

private def box34500_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram23_left.bind (run row34500Orientation.signs 8 0x9651914065a885a69674657490748543549186718471903176212130759471949174327073407140))).map Grid.toRows)
private def box34500_4_gram24_run0 : Option (Grid 11) := box34500_4_gram24_run0Rows.map Grid.ofRows
private theorem box34500_4_gram24_run0_eq : (box34500_4_gram23_left.bind (run row34500Orientation.signs 8 0x9651914065a885a69674657490748543549186718471903176212130759471949174327073407140)) = box34500_4_gram24_run0 := by decide +kernel

private def box34500_4_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram24_run0.bind (run row34500Orientation.signs 8 0x9651914065a885a696746574907485435491867184719031))).map Grid.toRows)
private def box34500_4_gram24_run8 : Option (Grid 11) := box34500_4_gram24_run8Rows.map Grid.ofRows
private theorem box34500_4_gram24_run8_eq : (box34500_4_gram24_run0.bind (run row34500Orientation.signs 8 0x9651914065a885a696746574907485435491867184719031)) = box34500_4_gram24_run8 := by decide +kernel

private def box34500_4_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram24_run8.bind (run row34500Orientation.signs 4 0x9651914065a885a6))).map Grid.toRows)
private def box34500_4_gram24_run16 : Option (Grid 11) := box34500_4_gram24_run16Rows.map Grid.ofRows
private theorem box34500_4_gram24_run16_eq : (box34500_4_gram24_run8.bind (run row34500Orientation.signs 4 0x9651914065a885a6)) = box34500_4_gram24_run16 := by decide +kernel

private theorem box34500_4_gram24_run : box34500_4_gram23_left.bind (run row34500Orientation.signs 20 0x9651914065a885a69674657490748543549186718471903176212130759471949174327073407140) = box34500_4_gram24_run16 :=
  run_from_eq row34500Orientation.signs 8 12 0x9651914065a885a69674657490748543549186718471903176212130759471949174327073407140 box34500_4_gram24_run0_eq (run_from_eq row34500Orientation.signs 8 4 0x9651914065a885a696746574907485435491867184719031 box34500_4_gram24_run8_eq (box34500_4_gram24_run16_eq))

def box34500_4_gram24 : Tree 11 := .close 20 0x9651914065a885a69674657490748543549186718471903176212130759471949174327073407140
private theorem box34500_4_gram24_checked : box34500_4_gram24.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box34500_4_gram24_run (by decide +kernel)

private def box34500_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram23_right.bind (run row34500Orientation.signs 8 0x21a55293a1828132a2818271a2612180529771949274617481438043847182717541427076407140))).map Grid.toRows)
private def box34500_4_gram25_run0 : Option (Grid 11) := box34500_4_gram25_run0Rows.map Grid.ofRows
private theorem box34500_4_gram25_run0_eq : (box34500_4_gram23_right.bind (run row34500Orientation.signs 8 0x21a55293a1828132a2818271a2612180529771949274617481438043847182717541427076407140)) = box34500_4_gram25_run0 := by decide +kernel

private def box34500_4_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram25_run0.bind (run row34500Orientation.signs 8 0x21a55293a1828132a2818271a26121805297719492746174))).map Grid.toRows)
private def box34500_4_gram25_run8 : Option (Grid 11) := box34500_4_gram25_run8Rows.map Grid.ofRows
private theorem box34500_4_gram25_run8_eq : (box34500_4_gram25_run0.bind (run row34500Orientation.signs 8 0x21a55293a1828132a2818271a26121805297719492746174)) = box34500_4_gram25_run8 := by decide +kernel

private def box34500_4_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram25_run8.bind (run row34500Orientation.signs 4 0x21a55293a1828132))).map Grid.toRows)
private def box34500_4_gram25_run16 : Option (Grid 11) := box34500_4_gram25_run16Rows.map Grid.ofRows
private theorem box34500_4_gram25_run16_eq : (box34500_4_gram25_run8.bind (run row34500Orientation.signs 4 0x21a55293a1828132)) = box34500_4_gram25_run16 := by decide +kernel

private theorem box34500_4_gram25_run : box34500_4_gram23_right.bind (run row34500Orientation.signs 20 0x21a55293a1828132a2818271a2612180529771949274617481438043847182717541427076407140) = box34500_4_gram25_run16 :=
  run_from_eq row34500Orientation.signs 8 12 0x21a55293a1828132a2818271a2612180529771949274617481438043847182717541427076407140 box34500_4_gram25_run0_eq (run_from_eq row34500Orientation.signs 8 4 0x21a55293a1828132a2818271a26121805297719492746174 box34500_4_gram25_run8_eq (box34500_4_gram25_run16_eq))

def box34500_4_gram25 : Tree 11 := .close 20 0x21a55293a1828132a2818271a2612180529771949274617481438043847182717541427076407140
private theorem box34500_4_gram25_checked : box34500_4_gram25.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box34500_4_gram25_run (by decide +kernel)

def box34500_4_gram23 : Tree 11 := .split 11 0x21309176967460727642427032707340714071307320 4 7 (-68207780939867) box34500_4_gram24 box34500_4_gram25
private theorem box34500_4_gram23_checked : box34500_4_gram23.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box34500_4_gram23_run box34500_4_gram23_left_eq box34500_4_gram23_right_eq box34500_4_gram24_checked box34500_4_gram25_checked

def box34500_4_gram21 : Tree 11 := .split 0 0x0 0 7 (170735203596235) box34500_4_gram22 box34500_4_gram23
private theorem box34500_4_gram21_checked : box34500_4_gram21.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box34500_4_gram21_run box34500_4_gram21_left_eq box34500_4_gram21_right_eq box34500_4_gram22_checked box34500_4_gram23_checked

private def box34500_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram20_right.bind (run row34500Orientation.signs 8 0x61a56593a1828271a2619640634061746074907260727621218092748043827180412160607460727642847142707140))).map Grid.toRows)
private def box34500_4_gram26_run0 : Option (Grid 11) := box34500_4_gram26_run0Rows.map Grid.ofRows
private theorem box34500_4_gram26_run0_eq : (box34500_4_gram20_right.bind (run row34500Orientation.signs 8 0x61a56593a1828271a2619640634061746074907260727621218092748043827180412160607460727642847142707140)) = box34500_4_gram26_run0 := by decide +kernel

private def box34500_4_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram26_run0.bind (run row34500Orientation.signs 8 0x61a56593a1828271a26196406340617460749072607276212180927480438271))).map Grid.toRows)
private def box34500_4_gram26_run8 : Option (Grid 11) := box34500_4_gram26_run8Rows.map Grid.ofRows
private theorem box34500_4_gram26_run8_eq : (box34500_4_gram26_run0.bind (run row34500Orientation.signs 8 0x61a56593a1828271a26196406340617460749072607276212180927480438271)) = box34500_4_gram26_run8 := by decide +kernel

private def box34500_4_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_4_gram26_run8.bind (run row34500Orientation.signs 8 0x61a56593a1828271a261964063406174))).map Grid.toRows)
private def box34500_4_gram26_run16 : Option (Grid 11) := box34500_4_gram26_run16Rows.map Grid.ofRows
private theorem box34500_4_gram26_run16_eq : (box34500_4_gram26_run8.bind (run row34500Orientation.signs 8 0x61a56593a1828271a261964063406174)) = box34500_4_gram26_run16 := by decide +kernel

private theorem box34500_4_gram26_run : box34500_4_gram20_right.bind (run row34500Orientation.signs 24 0x61a56593a1828271a2619640634061746074907260727621218092748043827180412160607460727642847142707140) = box34500_4_gram26_run16 :=
  run_from_eq row34500Orientation.signs 8 16 0x61a56593a1828271a2619640634061746074907260727621218092748043827180412160607460727642847142707140 box34500_4_gram26_run0_eq (run_from_eq row34500Orientation.signs 8 8 0x61a56593a1828271a26196406340617460749072607276212180927480438271 box34500_4_gram26_run8_eq (box34500_4_gram26_run16_eq))

def box34500_4_gram26 : Tree 11 := .close 24 0x61a56593a1828271a2619640634061746074907260727621218092748043827180412160607460727642847142707140
private theorem box34500_4_gram26_checked : box34500_4_gram26.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box34500_4_gram26_run (by decide +kernel)

def box34500_4_gram20 : Tree 11 := .split 2 0x71307320 4 7 (-42575925275775) box34500_4_gram21 box34500_4_gram26
private theorem box34500_4_gram20_checked : box34500_4_gram20.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box34500_4_gram20_run box34500_4_gram20_left_eq box34500_4_gram20_right_eq box34500_4_gram21_checked box34500_4_gram26_checked

def box34500_4_gram16 : Tree 11 := .split 0 0x0 0 7 (145103347932143) box34500_4_gram17 box34500_4_gram20
private theorem box34500_4_gram16_checked : box34500_4_gram16.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box34500_4_gram16_run box34500_4_gram16_left_eq box34500_4_gram16_right_eq box34500_4_gram17_checked box34500_4_gram20_checked

def box34500_4_gram6 : Tree 11 := .split 0 0x0 4 7 (-93839636603959) box34500_4_gram7 box34500_4_gram16
private theorem box34500_4_gram6_checked : box34500_4_gram6.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box34500_4_gram6_run box34500_4_gram6_left_eq box34500_4_gram6_right_eq box34500_4_gram7_checked box34500_4_gram16_checked

def box34500_4_gram0 : Tree 11 := .split 7 0x3210a16554939153904360412130 0 7 (93839636603959) box34500_4_gram1 box34500_4_gram6
private theorem box34500_4_gram0_checked : box34500_4_gram0.checkToFrom row34500Orientation.signs (fun _ => false) box34500_4_start = true :=
  Tree.checkToFrom_split_eq box34500_4_gram0_run box34500_4_gram0_left_eq box34500_4_gram0_right_eq box34500_4_gram1_checked box34500_4_gram6_checked

def box34500_4 : CoherenceTree 11 := .box box34500_4_gram0

theorem box34500_4_checked : box34500_4.withAngles row34500Pattern row34500Orientation.signs row34500Cuts
    (fun _ _ => false) (195937194194333, 196367059260328) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34500Pattern) (s := row34500Orientation.signs) (cuts := row34500Cuts)
    (finish := (fun _ _ => false)) (b := (195937194194333, 196367059260328)) (t := box34500_4_gram0)
    box34500_4_start_eq box34500_4_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
