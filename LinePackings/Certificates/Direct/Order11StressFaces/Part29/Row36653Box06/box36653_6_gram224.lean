module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

/-! # Gram checks for row 36653 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_6_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram223_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_6_gram224_run0 : Option (Grid 11) := box36653_6_gram224_run0Rows.map Grid.ofRows
private theorem box36653_6_gram224_run0_eq : (box36653_6_gram223_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_6_gram224_run0 := by decide +kernel

private theorem box36653_6_gram224_run : box36653_6_gram223_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_6_gram224_run0 :=
  box36653_6_gram224_run0_eq

private def box36653_6_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram224_run0 0 0 5 8 (-44590193718658) false).map Grid.toRows)
private def box36653_6_gram224_left : Option (Grid 11) := box36653_6_gram224_leftRows.map Grid.ofRows
private theorem box36653_6_gram224_left_eq : splitChild? row36653Orientation.signs box36653_6_gram224_run0 0 0 5 8 (-44590193718658) false = box36653_6_gram224_left := by decide +kernel

private def box36653_6_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram224_run0 0 0 5 8 (-44590193718658) true).map Grid.toRows)
private def box36653_6_gram224_right : Option (Grid 11) := box36653_6_gram224_rightRows.map Grid.ofRows
private theorem box36653_6_gram224_right_eq : splitChild? row36653Orientation.signs box36653_6_gram224_run0 0 0 5 8 (-44590193718658) true = box36653_6_gram224_right := by decide +kernel

private theorem box36653_6_gram225_run : box36653_6_gram224_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram224_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram224_left

private def box36653_6_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram224_left 0 0 0 8 (44590193718657) false).map Grid.toRows)
private def box36653_6_gram225_left : Option (Grid 11) := box36653_6_gram225_leftRows.map Grid.ofRows
private theorem box36653_6_gram225_left_eq : splitChild? row36653Orientation.signs box36653_6_gram224_left 0 0 0 8 (44590193718657) false = box36653_6_gram225_left := by decide +kernel

private def box36653_6_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram224_left 0 0 0 8 (44590193718657) true).map Grid.toRows)
private def box36653_6_gram225_right : Option (Grid 11) := box36653_6_gram225_rightRows.map Grid.ofRows
private theorem box36653_6_gram225_right_eq : splitChild? row36653Orientation.signs box36653_6_gram224_left 0 0 0 8 (44590193718657) true = box36653_6_gram225_right := by decide +kernel

private def box36653_6_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram225_left.bind (run row36653Orientation.signs 5 0x53a8a052a285a0838250))).map Grid.toRows)
private def box36653_6_gram226_run0 : Option (Grid 11) := box36653_6_gram226_run0Rows.map Grid.ofRows
private theorem box36653_6_gram226_run0_eq : (box36653_6_gram225_left.bind (run row36653Orientation.signs 5 0x53a8a052a285a0838250)) = box36653_6_gram226_run0 := by decide +kernel

private theorem box36653_6_gram226_run : box36653_6_gram225_left.bind (run row36653Orientation.signs 5 0x53a8a052a285a0838250) = box36653_6_gram226_run0 :=
  box36653_6_gram226_run0_eq

private def box36653_6_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram226_run0 0 0 0 5 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram226_left : Option (Grid 11) := box36653_6_gram226_leftRows.map Grid.ofRows
private theorem box36653_6_gram226_left_eq : splitChild? row36653Orientation.signs box36653_6_gram226_run0 0 0 0 5 (120908491555488) false = box36653_6_gram226_left := by decide +kernel

private def box36653_6_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram226_run0 0 0 0 5 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram226_right : Option (Grid 11) := box36653_6_gram226_rightRows.map Grid.ofRows
private theorem box36653_6_gram226_right_eq : splitChild? row36653Orientation.signs box36653_6_gram226_run0 0 0 0 5 (120908491555488) true = box36653_6_gram226_right := by decide +kernel

private def box36653_6_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram226_left.bind (run row36653Orientation.signs 8 0x65a8a65365325320321053a8a365315053a8a685a365a3806520532031203210a685a085608565823180825081502150))).map Grid.toRows)
private def box36653_6_gram227_run0 : Option (Grid 11) := box36653_6_gram227_run0Rows.map Grid.ofRows
private theorem box36653_6_gram227_run0_eq : (box36653_6_gram226_left.bind (run row36653Orientation.signs 8 0x65a8a65365325320321053a8a365315053a8a685a365a3806520532031203210a685a085608565823180825081502150)) = box36653_6_gram227_run0 := by decide +kernel

private def box36653_6_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram227_run0.bind (run row36653Orientation.signs 8 0x65a8a65365325320321053a8a365315053a8a685a365a3806520532031203210))).map Grid.toRows)
private def box36653_6_gram227_run8 : Option (Grid 11) := box36653_6_gram227_run8Rows.map Grid.ofRows
private theorem box36653_6_gram227_run8_eq : (box36653_6_gram227_run0.bind (run row36653Orientation.signs 8 0x65a8a65365325320321053a8a365315053a8a685a365a3806520532031203210)) = box36653_6_gram227_run8 := by decide +kernel

private def box36653_6_gram227_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram227_run8.bind (run row36653Orientation.signs 8 0x65a8a65365325320321053a8a3653150))).map Grid.toRows)
private def box36653_6_gram227_run16 : Option (Grid 11) := box36653_6_gram227_run16Rows.map Grid.ofRows
private theorem box36653_6_gram227_run16_eq : (box36653_6_gram227_run8.bind (run row36653Orientation.signs 8 0x65a8a65365325320321053a8a3653150)) = box36653_6_gram227_run16 := by decide +kernel

private theorem box36653_6_gram227_run : box36653_6_gram226_left.bind (run row36653Orientation.signs 24 0x65a8a65365325320321053a8a365315053a8a685a365a3806520532031203210a685a085608565823180825081502150) = box36653_6_gram227_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x65a8a65365325320321053a8a365315053a8a685a365a3806520532031203210a685a085608565823180825081502150 box36653_6_gram227_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x65a8a65365325320321053a8a365315053a8a685a365a3806520532031203210 box36653_6_gram227_run8_eq (box36653_6_gram227_run16_eq))

def box36653_6_gram227 : Tree 11 := .close 24 0x65a8a65365325320321053a8a365315053a8a685a365a3806520532031203210a685a085608565823180825081502150
private theorem box36653_6_gram227_checked : box36653_6_gram227.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram226_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram227_run (by decide +kernel)

private def box36653_6_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram226_right.bind (run row36653Orientation.signs 8 0x5420541042864086608440516480548064506520608440515480645065206085603254a140515480a18065203210a0856085658240813180825081502150))).map Grid.toRows)
private def box36653_6_gram228_run0 : Option (Grid 11) := box36653_6_gram228_run0Rows.map Grid.ofRows
private theorem box36653_6_gram228_run0_eq : (box36653_6_gram226_right.bind (run row36653Orientation.signs 8 0x5420541042864086608440516480548064506520608440515480645065206085603254a140515480a18065203210a0856085658240813180825081502150)) = box36653_6_gram228_run0 := by decide +kernel

private def box36653_6_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram228_run0.bind (run row36653Orientation.signs 8 0x5420541042864086608440516480548064506520608440515480645065206085603254a140515480a18065203210))).map Grid.toRows)
private def box36653_6_gram228_run8 : Option (Grid 11) := box36653_6_gram228_run8Rows.map Grid.ofRows
private theorem box36653_6_gram228_run8_eq : (box36653_6_gram228_run0.bind (run row36653Orientation.signs 8 0x5420541042864086608440516480548064506520608440515480645065206085603254a140515480a18065203210)) = box36653_6_gram228_run8 := by decide +kernel

private def box36653_6_gram228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram228_run8.bind (run row36653Orientation.signs 8 0x542054104286408660844051648054806450652060844051548064506520))).map Grid.toRows)
private def box36653_6_gram228_run16 : Option (Grid 11) := box36653_6_gram228_run16Rows.map Grid.ofRows
private theorem box36653_6_gram228_run16_eq : (box36653_6_gram228_run8.bind (run row36653Orientation.signs 8 0x542054104286408660844051648054806450652060844051548064506520)) = box36653_6_gram228_run16 := by decide +kernel

private def box36653_6_gram228_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram228_run16.bind (run row36653Orientation.signs 7 0x5420541042864086608440516480))).map Grid.toRows)
private def box36653_6_gram228_run24 : Option (Grid 11) := box36653_6_gram228_run24Rows.map Grid.ofRows
private theorem box36653_6_gram228_run24_eq : (box36653_6_gram228_run16.bind (run row36653Orientation.signs 7 0x5420541042864086608440516480)) = box36653_6_gram228_run24 := by decide +kernel

private theorem box36653_6_gram228_run : box36653_6_gram226_right.bind (run row36653Orientation.signs 31 0x5420541042864086608440516480548064506520608440515480645065206085603254a140515480a18065203210a0856085658240813180825081502150) = box36653_6_gram228_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x5420541042864086608440516480548064506520608440515480645065206085603254a140515480a18065203210a0856085658240813180825081502150 box36653_6_gram228_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x5420541042864086608440516480548064506520608440515480645065206085603254a140515480a18065203210 box36653_6_gram228_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x542054104286408660844051648054806450652060844051548064506520 box36653_6_gram228_run16_eq (box36653_6_gram228_run24_eq)))

def box36653_6_gram228 : Tree 11 := .close 31 0x5420541042864086608440516480548064506520608440515480645065206085603254a140515480a18065203210a0856085658240813180825081502150
private theorem box36653_6_gram228_checked : box36653_6_gram228.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram226_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram228_run (by decide +kernel)

def box36653_6_gram226 : Tree 11 := .split 5 0x53a8a052a285a0838250 0 5 (120908491555488) box36653_6_gram227 box36653_6_gram228
private theorem box36653_6_gram226_checked : box36653_6_gram226.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram225_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram226_run box36653_6_gram226_left_eq box36653_6_gram226_right_eq box36653_6_gram227_checked box36653_6_gram228_checked

private theorem box36653_6_gram229_run : box36653_6_gram225_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram225_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram225_right

private def box36653_6_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram225_right 0 0 0 5 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram229_left : Option (Grid 11) := box36653_6_gram229_leftRows.map Grid.ofRows
private theorem box36653_6_gram229_left_eq : splitChild? row36653Orientation.signs box36653_6_gram225_right 0 0 0 5 (120908491555488) false = box36653_6_gram229_left := by decide +kernel

private def box36653_6_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram225_right 0 0 0 5 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram229_right : Option (Grid 11) := box36653_6_gram229_rightRows.map Grid.ofRows
private theorem box36653_6_gram229_right_eq : splitChild? row36653Orientation.signs box36653_6_gram225_right 0 0 0 5 (120908491555488) true = box36653_6_gram229_right := by decide +kernel

private def box36653_6_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram229_left.bind (run row36653Orientation.signs 6 0x5310a052a285318082508150))).map Grid.toRows)
private def box36653_6_gram230_run0 : Option (Grid 11) := box36653_6_gram230_run0Rows.map Grid.ofRows
private theorem box36653_6_gram230_run0_eq : (box36653_6_gram229_left.bind (run row36653Orientation.signs 6 0x5310a052a285318082508150)) = box36653_6_gram230_run0 := by decide +kernel

private theorem box36653_6_gram230_run : box36653_6_gram229_left.bind (run row36653Orientation.signs 6 0x5310a052a285318082508150) = box36653_6_gram230_run0 :=
  box36653_6_gram230_run0_eq

private def box36653_6_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram230_run0 0 0 0 8 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram230_left : Option (Grid 11) := box36653_6_gram230_leftRows.map Grid.ofRows
private theorem box36653_6_gram230_left_eq : splitChild? row36653Orientation.signs box36653_6_gram230_run0 0 0 0 8 (70029626330934) false = box36653_6_gram230_left := by decide +kernel

private def box36653_6_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram230_run0 0 0 0 8 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram230_right : Option (Grid 11) := box36653_6_gram230_rightRows.map Grid.ofRows
private theorem box36653_6_gram230_right_eq : splitChild? row36653Orientation.signs box36653_6_gram230_run0 0 0 0 8 (70029626330934) true = box36653_6_gram230_right := by decide +kernel

private def box36653_6_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram230_left.bind (run row36653Orientation.signs 8 0xa083a340a083405154804380a08540515480))).map Grid.toRows)
private def box36653_6_gram231_run0 : Option (Grid 11) := box36653_6_gram231_run0Rows.map Grid.ofRows
private theorem box36653_6_gram231_run0_eq : (box36653_6_gram230_left.bind (run row36653Orientation.signs 8 0xa083a340a083405154804380a08540515480)) = box36653_6_gram231_run0 := by decide +kernel

private def box36653_6_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram231_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_6_gram231_run8 : Option (Grid 11) := box36653_6_gram231_run8Rows.map Grid.ofRows
private theorem box36653_6_gram231_run8_eq : (box36653_6_gram231_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_6_gram231_run8 := by decide +kernel

private theorem box36653_6_gram231_run : box36653_6_gram230_left.bind (run row36653Orientation.signs 9 0xa083a340a083405154804380a08540515480) = box36653_6_gram231_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a340a083405154804380a08540515480 box36653_6_gram231_run0_eq (box36653_6_gram231_run8_eq)

def box36653_6_gram231 : Tree 11 := .close 9 0xa083a340a083405154804380a08540515480
private theorem box36653_6_gram231_checked : box36653_6_gram231.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram230_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram231_run (by decide +kernel)

private def box36653_6_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram230_right.bind (run row36653Orientation.signs 8 0x853053a8a3404051548043804051548040515480a083408153808150))).map Grid.toRows)
private def box36653_6_gram232_run0 : Option (Grid 11) := box36653_6_gram232_run0Rows.map Grid.ofRows
private theorem box36653_6_gram232_run0_eq : (box36653_6_gram230_right.bind (run row36653Orientation.signs 8 0x853053a8a3404051548043804051548040515480a083408153808150)) = box36653_6_gram232_run0 := by decide +kernel

private def box36653_6_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram232_run0.bind (run row36653Orientation.signs 6 0x853053a8a340405154804380))).map Grid.toRows)
private def box36653_6_gram232_run8 : Option (Grid 11) := box36653_6_gram232_run8Rows.map Grid.ofRows
private theorem box36653_6_gram232_run8_eq : (box36653_6_gram232_run0.bind (run row36653Orientation.signs 6 0x853053a8a340405154804380)) = box36653_6_gram232_run8 := by decide +kernel

private theorem box36653_6_gram232_run : box36653_6_gram230_right.bind (run row36653Orientation.signs 14 0x853053a8a3404051548043804051548040515480a083408153808150) = box36653_6_gram232_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x853053a8a3404051548043804051548040515480a083408153808150 box36653_6_gram232_run0_eq (box36653_6_gram232_run8_eq)

def box36653_6_gram232 : Tree 11 := .close 14 0x853053a8a3404051548043804051548040515480a083408153808150
private theorem box36653_6_gram232_checked : box36653_6_gram232.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram230_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram232_run (by decide +kernel)

def box36653_6_gram230 : Tree 11 := .split 6 0x5310a052a285318082508150 0 8 (70029626330934) box36653_6_gram231 box36653_6_gram232
private theorem box36653_6_gram230_checked : box36653_6_gram230.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram229_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram230_run box36653_6_gram230_left_eq box36653_6_gram230_right_eq box36653_6_gram231_checked box36653_6_gram232_checked

private def box36653_6_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram229_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_6_gram233_run0 : Option (Grid 11) := box36653_6_gram233_run0Rows.map Grid.ofRows
private theorem box36653_6_gram233_run0_eq : (box36653_6_gram229_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_6_gram233_run0 := by decide +kernel

private theorem box36653_6_gram233_run : box36653_6_gram229_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_6_gram233_run0 :=
  box36653_6_gram233_run0_eq

private def box36653_6_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram233_run0 0 0 0 8 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram233_left : Option (Grid 11) := box36653_6_gram233_leftRows.map Grid.ofRows
private theorem box36653_6_gram233_left_eq : splitChild? row36653Orientation.signs box36653_6_gram233_run0 0 0 0 8 (70029626330934) false = box36653_6_gram233_left := by decide +kernel

private def box36653_6_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram233_run0 0 0 0 8 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram233_right : Option (Grid 11) := box36653_6_gram233_rightRows.map Grid.ofRows
private theorem box36653_6_gram233_right_eq : splitChild? row36653Orientation.signs box36653_6_gram233_run0 0 0 0 8 (70029626330934) true = box36653_6_gram233_right := by decide +kernel

private def box36653_6_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram233_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a052405154804380a285405154808250))).map Grid.toRows)
private def box36653_6_gram234_run0 : Option (Grid 11) := box36653_6_gram234_run0Rows.map Grid.ofRows
private theorem box36653_6_gram234_run0_eq : (box36653_6_gram233_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a052405154804380a285405154808250)) = box36653_6_gram234_run0 := by decide +kernel

private def box36653_6_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram234_run0.bind (run row36653Orientation.signs 4 0x80a5a083a340a085))).map Grid.toRows)
private def box36653_6_gram234_run8 : Option (Grid 11) := box36653_6_gram234_run8Rows.map Grid.ofRows
private theorem box36653_6_gram234_run8_eq : (box36653_6_gram234_run0.bind (run row36653Orientation.signs 4 0x80a5a083a340a085)) = box36653_6_gram234_run8 := by decide +kernel

private theorem box36653_6_gram234_run : box36653_6_gram233_left.bind (run row36653Orientation.signs 12 0x80a5a083a340a085a052405154804380a285405154808250) = box36653_6_gram234_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x80a5a083a340a085a052405154804380a285405154808250 box36653_6_gram234_run0_eq (box36653_6_gram234_run8_eq)

def box36653_6_gram234 : Tree 11 := .close 12 0x80a5a083a340a085a052405154804380a285405154808250
private theorem box36653_6_gram234_checked : box36653_6_gram234.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram233_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram234_run (by decide +kernel)

private def box36653_6_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram233_right.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150))).map Grid.toRows)
private def box36653_6_gram235_run0 : Option (Grid 11) := box36653_6_gram235_run0Rows.map Grid.ofRows
private theorem box36653_6_gram235_run0_eq : (box36653_6_gram233_right.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150)) = box36653_6_gram235_run0 := by decide +kernel

private theorem box36653_6_gram235_run : box36653_6_gram233_right.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150) = box36653_6_gram235_run0 :=
  box36653_6_gram235_run0_eq

private def box36653_6_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram235_run0 0 0 5 8 (-70029626330935) false).map Grid.toRows)
private def box36653_6_gram235_left : Option (Grid 11) := box36653_6_gram235_leftRows.map Grid.ofRows
private theorem box36653_6_gram235_left_eq : splitChild? row36653Orientation.signs box36653_6_gram235_run0 0 0 5 8 (-70029626330935) false = box36653_6_gram235_left := by decide +kernel

private def box36653_6_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram235_run0 0 0 5 8 (-70029626330935) true).map Grid.toRows)
private def box36653_6_gram235_right : Option (Grid 11) := box36653_6_gram235_rightRows.map Grid.ofRows
private theorem box36653_6_gram235_right_eq : splitChild? row36653Orientation.signs box36653_6_gram235_run0 0 0 5 8 (-70029626330935) true = box36653_6_gram235_right := by decide +kernel

private def box36653_6_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram235_left.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380))).map Grid.toRows)
private def box36653_6_gram236_run0 : Option (Grid 11) := box36653_6_gram236_run0Rows.map Grid.ofRows
private theorem box36653_6_gram236_run0_eq : (box36653_6_gram235_left.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380)) = box36653_6_gram236_run0 := by decide +kernel

private theorem box36653_6_gram236_run : box36653_6_gram235_left.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380) = box36653_6_gram236_run0 :=
  box36653_6_gram236_run0_eq

def box36653_6_gram236 : Tree 11 := .close 5 0x80a5a083a350a0855380
private theorem box36653_6_gram236_checked : box36653_6_gram236.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram235_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram236_run (by decide +kernel)

private def box36653_6_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram235_right.bind (run row36653Orientation.signs 6 0x853053a8a384438040515480))).map Grid.toRows)
private def box36653_6_gram237_run0 : Option (Grid 11) := box36653_6_gram237_run0Rows.map Grid.ofRows
private theorem box36653_6_gram237_run0_eq : (box36653_6_gram235_right.bind (run row36653Orientation.signs 6 0x853053a8a384438040515480)) = box36653_6_gram237_run0 := by decide +kernel

private theorem box36653_6_gram237_run : box36653_6_gram235_right.bind (run row36653Orientation.signs 6 0x853053a8a384438040515480) = box36653_6_gram237_run0 :=
  box36653_6_gram237_run0_eq

def box36653_6_gram237 : Tree 11 := .close 6 0x853053a8a384438040515480
private theorem box36653_6_gram237_checked : box36653_6_gram237.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram235_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram237_run (by decide +kernel)

def box36653_6_gram235 : Tree 11 := .split 6 0xa0525310a285318082508150 5 8 (-70029626330935) box36653_6_gram236 box36653_6_gram237
private theorem box36653_6_gram235_checked : box36653_6_gram235.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram233_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram235_run box36653_6_gram235_left_eq box36653_6_gram235_right_eq box36653_6_gram236_checked box36653_6_gram237_checked

def box36653_6_gram233 : Tree 11 := .split 1 0x4051 0 8 (70029626330934) box36653_6_gram234 box36653_6_gram235
private theorem box36653_6_gram233_checked : box36653_6_gram233.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram229_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram233_run box36653_6_gram233_left_eq box36653_6_gram233_right_eq box36653_6_gram234_checked box36653_6_gram235_checked

def box36653_6_gram229 : Tree 11 := .split 0 0x0 0 5 (120908491555488) box36653_6_gram230 box36653_6_gram233
private theorem box36653_6_gram229_checked : box36653_6_gram229.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram225_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram229_run box36653_6_gram229_left_eq box36653_6_gram229_right_eq box36653_6_gram230_checked box36653_6_gram233_checked

def box36653_6_gram225 : Tree 11 := .split 0 0x0 0 8 (44590193718657) box36653_6_gram226 box36653_6_gram229
private theorem box36653_6_gram225_checked : box36653_6_gram225.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram224_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram225_run box36653_6_gram225_left_eq box36653_6_gram225_right_eq box36653_6_gram226_checked box36653_6_gram229_checked

private theorem box36653_6_gram238_run : box36653_6_gram224_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram224_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram224_right

private def box36653_6_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram224_right 0 0 0 8 (44590193718657) false).map Grid.toRows)
private def box36653_6_gram238_left : Option (Grid 11) := box36653_6_gram238_leftRows.map Grid.ofRows
private theorem box36653_6_gram238_left_eq : splitChild? row36653Orientation.signs box36653_6_gram224_right 0 0 0 8 (44590193718657) false = box36653_6_gram238_left := by decide +kernel

private def box36653_6_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram224_right 0 0 0 8 (44590193718657) true).map Grid.toRows)
private def box36653_6_gram238_right : Option (Grid 11) := box36653_6_gram238_rightRows.map Grid.ofRows
private theorem box36653_6_gram238_right_eq : splitChild? row36653Orientation.signs box36653_6_gram224_right 0 0 0 8 (44590193718657) true = box36653_6_gram238_right := by decide +kernel

private def box36653_6_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram238_left.bind (run row36653Orientation.signs 8 0x60526540608454a140515480645065206085a15460324051548065203210608565824081318082508150))).map Grid.toRows)
private def box36653_6_gram239_run0 : Option (Grid 11) := box36653_6_gram239_run0Rows.map Grid.ofRows
private theorem box36653_6_gram239_run0_eq : (box36653_6_gram238_left.bind (run row36653Orientation.signs 8 0x60526540608454a140515480645065206085a15460324051548065203210608565824081318082508150)) = box36653_6_gram239_run0 := by decide +kernel

private def box36653_6_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram239_run0.bind (run row36653Orientation.signs 8 0x60526540608454a140515480645065206085a154603240515480))).map Grid.toRows)
private def box36653_6_gram239_run8 : Option (Grid 11) := box36653_6_gram239_run8Rows.map Grid.ofRows
private theorem box36653_6_gram239_run8_eq : (box36653_6_gram239_run0.bind (run row36653Orientation.signs 8 0x60526540608454a140515480645065206085a154603240515480)) = box36653_6_gram239_run8 := by decide +kernel

private def box36653_6_gram239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram239_run8.bind (run row36653Orientation.signs 5 0x60526540608454a14051))).map Grid.toRows)
private def box36653_6_gram239_run16 : Option (Grid 11) := box36653_6_gram239_run16Rows.map Grid.ofRows
private theorem box36653_6_gram239_run16_eq : (box36653_6_gram239_run8.bind (run row36653Orientation.signs 5 0x60526540608454a14051)) = box36653_6_gram239_run16 := by decide +kernel

private theorem box36653_6_gram239_run : box36653_6_gram238_left.bind (run row36653Orientation.signs 21 0x60526540608454a140515480645065206085a15460324051548065203210608565824081318082508150) = box36653_6_gram239_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x60526540608454a140515480645065206085a15460324051548065203210608565824081318082508150 box36653_6_gram239_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x60526540608454a140515480645065206085a154603240515480 box36653_6_gram239_run8_eq (box36653_6_gram239_run16_eq))

def box36653_6_gram239 : Tree 11 := .close 21 0x60526540608454a140515480645065206085a15460324051548065203210608565824081318082508150
private theorem box36653_6_gram239_checked : box36653_6_gram239.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram238_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram239_run (by decide +kernel)

private theorem box36653_6_gram240_run : box36653_6_gram238_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram238_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram238_right

private def box36653_6_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram238_right 0 0 0 5 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram240_left : Option (Grid 11) := box36653_6_gram240_leftRows.map Grid.ofRows
private theorem box36653_6_gram240_left_eq : splitChild? row36653Orientation.signs box36653_6_gram238_right 0 0 0 5 (120908491555488) false = box36653_6_gram240_left := by decide +kernel

private def box36653_6_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram238_right 0 0 0 5 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram240_right : Option (Grid 11) := box36653_6_gram240_rightRows.map Grid.ofRows
private theorem box36653_6_gram240_right_eq : splitChild? row36653Orientation.signs box36653_6_gram238_right 0 0 0 5 (120908491555488) true = box36653_6_gram240_right := by decide +kernel

private def box36653_6_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram240_left.bind (run row36653Orientation.signs 8 0x436263424251324054204263643254a1425143806430a154405154804380321040515480318081502150))).map Grid.toRows)
private def box36653_6_gram241_run0 : Option (Grid 11) := box36653_6_gram241_run0Rows.map Grid.ofRows
private theorem box36653_6_gram241_run0_eq : (box36653_6_gram240_left.bind (run row36653Orientation.signs 8 0x436263424251324054204263643254a1425143806430a154405154804380321040515480318081502150)) = box36653_6_gram241_run0 := by decide +kernel

private def box36653_6_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram241_run0.bind (run row36653Orientation.signs 8 0x436263424251324054204263643254a1425143806430a1544051))).map Grid.toRows)
private def box36653_6_gram241_run8 : Option (Grid 11) := box36653_6_gram241_run8Rows.map Grid.ofRows
private theorem box36653_6_gram241_run8_eq : (box36653_6_gram241_run0.bind (run row36653Orientation.signs 8 0x436263424251324054204263643254a1425143806430a1544051)) = box36653_6_gram241_run8 := by decide +kernel

private def box36653_6_gram241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram241_run8.bind (run row36653Orientation.signs 5 0x43626342425132405420))).map Grid.toRows)
private def box36653_6_gram241_run16 : Option (Grid 11) := box36653_6_gram241_run16Rows.map Grid.ofRows
private theorem box36653_6_gram241_run16_eq : (box36653_6_gram241_run8.bind (run row36653Orientation.signs 5 0x43626342425132405420)) = box36653_6_gram241_run16 := by decide +kernel

private theorem box36653_6_gram241_run : box36653_6_gram240_left.bind (run row36653Orientation.signs 21 0x436263424251324054204263643254a1425143806430a154405154804380321040515480318081502150) = box36653_6_gram241_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x436263424251324054204263643254a1425143806430a154405154804380321040515480318081502150 box36653_6_gram241_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x436263424251324054204263643254a1425143806430a1544051 box36653_6_gram241_run8_eq (box36653_6_gram241_run16_eq))

def box36653_6_gram241 : Tree 11 := .close 21 0x436263424251324054204263643254a1425143806430a154405154804380321040515480318081502150
private theorem box36653_6_gram241_checked : box36653_6_gram241.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram240_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram241_run (by decide +kernel)

private def box36653_6_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram240_right.bind (run row36653Orientation.signs 8 0x54204263643254a1405154a04380a1503240a14042866483a0834051548043804250a340a083a0524251405154804380a285408182508150))).map Grid.toRows)
private def box36653_6_gram242_run0 : Option (Grid 11) := box36653_6_gram242_run0Rows.map Grid.ofRows
private theorem box36653_6_gram242_run0_eq : (box36653_6_gram240_right.bind (run row36653Orientation.signs 8 0x54204263643254a1405154a04380a1503240a14042866483a0834051548043804250a340a083a0524251405154804380a285408182508150)) = box36653_6_gram242_run0 := by decide +kernel

private def box36653_6_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram242_run0.bind (run row36653Orientation.signs 8 0x54204263643254a1405154a04380a1503240a14042866483a0834051548043804250a340a083a052))).map Grid.toRows)
private def box36653_6_gram242_run8 : Option (Grid 11) := box36653_6_gram242_run8Rows.map Grid.ofRows
private theorem box36653_6_gram242_run8_eq : (box36653_6_gram242_run0.bind (run row36653Orientation.signs 8 0x54204263643254a1405154a04380a1503240a14042866483a0834051548043804250a340a083a052)) = box36653_6_gram242_run8 := by decide +kernel

private def box36653_6_gram242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram242_run8.bind (run row36653Orientation.signs 8 0x54204263643254a1405154a04380a1503240a14042866483))).map Grid.toRows)
private def box36653_6_gram242_run16 : Option (Grid 11) := box36653_6_gram242_run16Rows.map Grid.ofRows
private theorem box36653_6_gram242_run16_eq : (box36653_6_gram242_run8.bind (run row36653Orientation.signs 8 0x54204263643254a1405154a04380a1503240a14042866483)) = box36653_6_gram242_run16 := by decide +kernel

private def box36653_6_gram242_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram242_run16.bind (run row36653Orientation.signs 4 0x54204263643254a1))).map Grid.toRows)
private def box36653_6_gram242_run24 : Option (Grid 11) := box36653_6_gram242_run24Rows.map Grid.ofRows
private theorem box36653_6_gram242_run24_eq : (box36653_6_gram242_run16.bind (run row36653Orientation.signs 4 0x54204263643254a1)) = box36653_6_gram242_run24 := by decide +kernel

private theorem box36653_6_gram242_run : box36653_6_gram240_right.bind (run row36653Orientation.signs 28 0x54204263643254a1405154a04380a1503240a14042866483a0834051548043804250a340a083a0524251405154804380a285408182508150) = box36653_6_gram242_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x54204263643254a1405154a04380a1503240a14042866483a0834051548043804250a340a083a0524251405154804380a285408182508150 box36653_6_gram242_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x54204263643254a1405154a04380a1503240a14042866483a0834051548043804250a340a083a052 box36653_6_gram242_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x54204263643254a1405154a04380a1503240a14042866483 box36653_6_gram242_run16_eq (box36653_6_gram242_run24_eq)))

def box36653_6_gram242 : Tree 11 := .close 28 0x54204263643254a1405154a04380a1503240a14042866483a0834051548043804250a340a083a0524251405154804380a285408182508150
private theorem box36653_6_gram242_checked : box36653_6_gram242.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram240_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram242_run (by decide +kernel)

def box36653_6_gram240 : Tree 11 := .split 0 0x0 0 5 (120908491555488) box36653_6_gram241 box36653_6_gram242
private theorem box36653_6_gram240_checked : box36653_6_gram240.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram238_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram240_run box36653_6_gram240_left_eq box36653_6_gram240_right_eq box36653_6_gram241_checked box36653_6_gram242_checked

def box36653_6_gram238 : Tree 11 := .split 0 0x0 0 8 (44590193718657) box36653_6_gram239 box36653_6_gram240
private theorem box36653_6_gram238_checked : box36653_6_gram238.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram224_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram238_run box36653_6_gram238_left_eq box36653_6_gram238_right_eq box36653_6_gram239_checked box36653_6_gram240_checked

def box36653_6_gram224 : Tree 11 := .split 1 0x2150 5 8 (-44590193718658) box36653_6_gram225 box36653_6_gram238
theorem box36653_6_gram224_checked : box36653_6_gram224.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram223_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram224_run box36653_6_gram224_left_eq box36653_6_gram224_right_eq box36653_6_gram225_checked box36653_6_gram238_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
