module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box10.Bounds

/-! # Gram checks for row 11104 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11104_10_gram3_run : box11104_10_gram2_left.bind (run row11104Orientation.signs 0 0x0) = box11104_10_gram2_left :=
  run_from_zero row11104Orientation.signs 0 box11104_10_gram2_left

private def box11104_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram2_left 0 0 3 4 (64032788332378) false).map Grid.toRows)
private def box11104_10_gram3_left : Option (Grid 12) := box11104_10_gram3_leftRows.map Grid.ofRows
private theorem box11104_10_gram3_left_eq : splitChild? row11104Orientation.signs box11104_10_gram2_left 0 0 3 4 (64032788332378) false = box11104_10_gram3_left := by decide +kernel

private def box11104_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram2_left 0 0 3 4 (64032788332378) true).map Grid.toRows)
private def box11104_10_gram3_right : Option (Grid 12) := box11104_10_gram3_rightRows.map Grid.ofRows
private theorem box11104_10_gram3_right_eq : splitChild? row11104Orientation.signs box11104_10_gram2_left 0 0 3 4 (64032788332378) true = box11104_10_gram3_right := by decide +kernel

private theorem box11104_10_gram4_run : box11104_10_gram3_left.bind (run row11104Orientation.signs 0 0x0) = box11104_10_gram3_left :=
  run_from_zero row11104Orientation.signs 0 box11104_10_gram3_left

private def box11104_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram3_left 0 0 3 6 (46372299421607) false).map Grid.toRows)
private def box11104_10_gram4_left : Option (Grid 12) := box11104_10_gram4_leftRows.map Grid.ofRows
private theorem box11104_10_gram4_left_eq : splitChild? row11104Orientation.signs box11104_10_gram3_left 0 0 3 6 (46372299421607) false = box11104_10_gram4_left := by decide +kernel

private def box11104_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram3_left 0 0 3 6 (46372299421607) true).map Grid.toRows)
private def box11104_10_gram4_right : Option (Grid 12) := box11104_10_gram4_rightRows.map Grid.ofRows
private theorem box11104_10_gram4_right_eq : splitChild? row11104Orientation.signs box11104_10_gram3_left 0 0 3 6 (46372299421607) true = box11104_10_gram4_right := by decide +kernel

private theorem box11104_10_gram5_run : box11104_10_gram4_left.bind (run row11104Orientation.signs 0 0x0) = box11104_10_gram4_left :=
  run_from_zero row11104Orientation.signs 0 box11104_10_gram4_left

private def box11104_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram4_left 0 0 3 4 (44219253598314) false).map Grid.toRows)
private def box11104_10_gram5_left : Option (Grid 12) := box11104_10_gram5_leftRows.map Grid.ofRows
private theorem box11104_10_gram5_left_eq : splitChild? row11104Orientation.signs box11104_10_gram4_left 0 0 3 4 (44219253598314) false = box11104_10_gram5_left := by decide +kernel

private def box11104_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram4_left 0 0 3 4 (44219253598314) true).map Grid.toRows)
private def box11104_10_gram5_right : Option (Grid 12) := box11104_10_gram5_rightRows.map Grid.ofRows
private theorem box11104_10_gram5_right_eq : splitChild? row11104Orientation.signs box11104_10_gram4_left 0 0 3 4 (44219253598314) true = box11104_10_gram5_right := by decide +kernel

private def box11104_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram5_left.bind (run row11104Orientation.signs 23 0x804384903240804384904263804390318490324040639043934190316031a3b7b397936491649143614363414031))).map Grid.toRows)
private def box11104_10_gram6_run0 : Option (Grid 12) := box11104_10_gram6_run0Rows.map Grid.ofRows
private theorem box11104_10_gram6_run0_eq : (box11104_10_gram5_left.bind (run row11104Orientation.signs 23 0x804384903240804384904263804390318490324040639043934190316031a3b7b397936491649143614363414031)) = box11104_10_gram6_run0 := by decide +kernel

private theorem box11104_10_gram6_run : box11104_10_gram5_left.bind (run row11104Orientation.signs 23 0x804384903240804384904263804390318490324040639043934190316031a3b7b397936491649143614363414031) = box11104_10_gram6_run0 :=
  box11104_10_gram6_run0_eq

private def box11104_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram6_run0 0 0 3 6 (35520715185356) false).map Grid.toRows)
private def box11104_10_gram6_left : Option (Grid 12) := box11104_10_gram6_leftRows.map Grid.ofRows
private theorem box11104_10_gram6_left_eq : splitChild? row11104Orientation.signs box11104_10_gram6_run0 0 0 3 6 (35520715185356) false = box11104_10_gram6_left := by decide +kernel

private def box11104_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram6_run0 0 0 3 6 (35520715185356) true).map Grid.toRows)
private def box11104_10_gram6_right : Option (Grid 12) := box11104_10_gram6_rightRows.map Grid.ofRows
private theorem box11104_10_gram6_right_eq : splitChild? row11104Orientation.signs box11104_10_gram6_run0 0 0 3 6 (35520715185356) true = box11104_10_gram6_right := by decide +kernel

private def box11104_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram6_left.bind (run row11104Orientation.signs 24 0x5432324054ba53b8b387b5a4b584b483876354634263406386436532436184903240b387876342634063864361436031))).map Grid.toRows)
private def box11104_10_gram7_run0 : Option (Grid 12) := box11104_10_gram7_run0Rows.map Grid.ofRows
private theorem box11104_10_gram7_run0_eq : (box11104_10_gram6_left.bind (run row11104Orientation.signs 24 0x5432324054ba53b8b387b5a4b584b483876354634263406386436532436184903240b387876342634063864361436031)) = box11104_10_gram7_run0 := by decide +kernel

private theorem box11104_10_gram7_run : box11104_10_gram6_left.bind (run row11104Orientation.signs 24 0x5432324054ba53b8b387b5a4b584b483876354634263406386436532436184903240b387876342634063864361436031) = box11104_10_gram7_run0 :=
  box11104_10_gram7_run0_eq

def box11104_10_gram7 : Tree 12 := .close 24 0x5432324054ba53b8b387b5a4b584b483876354634263406386436532436184903240b387876342634063864361436031
private theorem box11104_10_gram7_checked : box11104_10_gram7.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box11104_10_gram7_run (by decide +kernel)

private def box11104_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram6_right.bind (run row11104Orientation.signs 32 0x543254ba53b832b7b3a5b5a4b2a4b584a354a254b483546372634263b342a34265328490324054bab4a5b5a4b2a4b584a254b483b27354637263426380436532a3418490324054bab584b4835463426340638043653290316031849032409164426340636143804360318490))).map Grid.toRows)
private def box11104_10_gram8_run0 : Option (Grid 12) := box11104_10_gram8_run0Rows.map Grid.ofRows
private theorem box11104_10_gram8_run0_eq : (box11104_10_gram6_right.bind (run row11104Orientation.signs 32 0x543254ba53b832b7b3a5b5a4b2a4b584a354a254b483546372634263b342a34265328490324054bab4a5b5a4b2a4b584a254b483b27354637263426380436532a3418490324054bab584b4835463426340638043653290316031849032409164426340636143804360318490)) = box11104_10_gram8_run0 := by decide +kernel

private def box11104_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram8_run0.bind (run row11104Orientation.signs 22 0x543254ba53b832b7b3a5b5a4b2a4b584a354a254b483546372634263b342a34265328490324054bab4a5b5a4))).map Grid.toRows)
private def box11104_10_gram8_run32 : Option (Grid 12) := box11104_10_gram8_run32Rows.map Grid.ofRows
private theorem box11104_10_gram8_run32_eq : (box11104_10_gram8_run0.bind (run row11104Orientation.signs 22 0x543254ba53b832b7b3a5b5a4b2a4b584a354a254b483546372634263b342a34265328490324054bab4a5b5a4)) = box11104_10_gram8_run32 := by decide +kernel

private theorem box11104_10_gram8_run : box11104_10_gram6_right.bind (run row11104Orientation.signs 54 0x543254ba53b832b7b3a5b5a4b2a4b584a354a254b483546372634263b342a34265328490324054bab4a5b5a4b2a4b584a254b483b27354637263426380436532a3418490324054bab584b4835463426340638043653290316031849032409164426340636143804360318490) = box11104_10_gram8_run32 :=
  run_from_eq row11104Orientation.signs 32 22 0x543254ba53b832b7b3a5b5a4b2a4b584a354a254b483546372634263b342a34265328490324054bab4a5b5a4b2a4b584a254b483b27354637263426380436532a3418490324054bab584b4835463426340638043653290316031849032409164426340636143804360318490 box11104_10_gram8_run0_eq (box11104_10_gram8_run32_eq)

def box11104_10_gram8 : Tree 12 := .close 54 0x543254ba53b832b7b3a5b5a4b2a4b584a354a254b483546372634263b342a34265328490324054bab4a5b5a4b2a4b584a254b483b27354637263426380436532a3418490324054bab584b4835463426340638043653290316031849032409164426340636143804360318490
private theorem box11104_10_gram8_checked : box11104_10_gram8.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram8_run (by decide +kernel)

def box11104_10_gram6 : Tree 12 := .split 23 0x804384903240804384904263804390318490324040639043934190316031a3b7b397936491649143614363414031 3 6 (35520715185356) box11104_10_gram7 box11104_10_gram8
private theorem box11104_10_gram6_checked : box11104_10_gram6.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram6_run box11104_10_gram6_left_eq box11104_10_gram6_right_eq box11104_10_gram7_checked box11104_10_gram8_checked

private def box11104_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram5_right.bind (run row11104Orientation.signs 30 0x65a3a643a342a3b7a764a653a2536532a3403240a0b9a097a364a254b07354634263a6539043653232407430a3b7b397936470636043a34190414031))).map Grid.toRows)
private def box11104_10_gram9_run0 : Option (Grid 12) := box11104_10_gram9_run0Rows.map Grid.ofRows
private theorem box11104_10_gram9_run0_eq : (box11104_10_gram5_right.bind (run row11104Orientation.signs 30 0x65a3a643a342a3b7a764a653a2536532a3403240a0b9a097a364a254b07354634263a6539043653232407430a3b7b397936470636043a34190414031)) = box11104_10_gram9_run0 := by decide +kernel

private theorem box11104_10_gram9_run : box11104_10_gram5_right.bind (run row11104Orientation.signs 30 0x65a3a643a342a3b7a764a653a2536532a3403240a0b9a097a364a254b07354634263a6539043653232407430a3b7b397936470636043a34190414031) = box11104_10_gram9_run0 :=
  box11104_10_gram9_run0_eq

def box11104_10_gram9 : Tree 12 := .close 30 0x65a3a643a342a3b7a764a653a2536532a3403240a0b9a097a364a254b07354634263a6539043653232407430a3b7b397936470636043a34190414031
private theorem box11104_10_gram9_checked : box11104_10_gram9.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram9_run (by decide +kernel)

def box11104_10_gram5 : Tree 12 := .split 0 0x0 3 4 (44219253598314) box11104_10_gram6 box11104_10_gram9
private theorem box11104_10_gram5_checked : box11104_10_gram5.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram5_run box11104_10_gram5_left_eq box11104_10_gram5_right_eq box11104_10_gram6_checked box11104_10_gram9_checked

private theorem box11104_10_gram10_run : box11104_10_gram4_right.bind (run row11104Orientation.signs 0 0x0) = box11104_10_gram4_right :=
  run_from_zero row11104Orientation.signs 0 box11104_10_gram4_right

private def box11104_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram4_right 0 0 3 4 (44219253598314) false).map Grid.toRows)
private def box11104_10_gram10_left : Option (Grid 12) := box11104_10_gram10_leftRows.map Grid.ofRows
private theorem box11104_10_gram10_left_eq : splitChild? row11104Orientation.signs box11104_10_gram4_right 0 0 3 4 (44219253598314) false = box11104_10_gram10_left := by decide +kernel

private def box11104_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram4_right 0 0 3 4 (44219253598314) true).map Grid.toRows)
private def box11104_10_gram10_right : Option (Grid 12) := box11104_10_gram10_rightRows.map Grid.ofRows
private theorem box11104_10_gram10_right_eq : splitChild? row11104Orientation.signs box11104_10_gram4_right 0 0 3 4 (44219253598314) true = box11104_10_gram10_right := by decide +kernel

private def box11104_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram10_left.bind (run row11104Orientation.signs 4 0x6031654361434031))).map Grid.toRows)
private def box11104_10_gram11_run0 : Option (Grid 12) := box11104_10_gram11_run0Rows.map Grid.ofRows
private theorem box11104_10_gram11_run0_eq : (box11104_10_gram10_left.bind (run row11104Orientation.signs 4 0x6031654361434031)) = box11104_10_gram11_run0 := by decide +kernel

private theorem box11104_10_gram11_run : box11104_10_gram10_left.bind (run row11104Orientation.signs 4 0x6031654361434031) = box11104_10_gram11_run0 :=
  box11104_10_gram11_run0_eq

private def box11104_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram11_run0 0 0 3 6 (57355589700286) false).map Grid.toRows)
private def box11104_10_gram11_left : Option (Grid 12) := box11104_10_gram11_leftRows.map Grid.ofRows
private theorem box11104_10_gram11_left_eq : splitChild? row11104Orientation.signs box11104_10_gram11_run0 0 0 3 6 (57355589700286) false = box11104_10_gram11_left := by decide +kernel

private def box11104_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram11_run0 0 0 3 6 (57355589700286) true).map Grid.toRows)
private def box11104_10_gram11_right : Option (Grid 12) := box11104_10_gram11_rightRows.map Grid.ofRows
private theorem box11104_10_gram11_right_eq : splitChild? row11104Orientation.signs box11104_10_gram11_run0 0 0 3 6 (57355589700286) true = box11104_10_gram11_right := by decide +kernel

private def box11104_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram11_left.bind (run row11104Orientation.signs 13 0x3240426370634063756265326031326072636143604360313260))).map Grid.toRows)
private def box11104_10_gram12_run0 : Option (Grid 12) := box11104_10_gram12_run0Rows.map Grid.ofRows
private theorem box11104_10_gram12_run0_eq : (box11104_10_gram11_left.bind (run row11104Orientation.signs 13 0x3240426370634063756265326031326072636143604360313260)) = box11104_10_gram12_run0 := by decide +kernel

private theorem box11104_10_gram12_run : box11104_10_gram11_left.bind (run row11104Orientation.signs 13 0x3240426370634063756265326031326072636143604360313260) = box11104_10_gram12_run0 :=
  box11104_10_gram12_run0_eq

private def box11104_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram12_run0 0 0 3 4 (34312486231282) false).map Grid.toRows)
private def box11104_10_gram12_left : Option (Grid 12) := box11104_10_gram12_leftRows.map Grid.ofRows
private theorem box11104_10_gram12_left_eq : splitChild? row11104Orientation.signs box11104_10_gram12_run0 0 0 3 4 (34312486231282) false = box11104_10_gram12_left := by decide +kernel

private def box11104_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram12_run0 0 0 3 4 (34312486231282) true).map Grid.toRows)
private def box11104_10_gram12_right : Option (Grid 12) := box11104_10_gram12_rightRows.map Grid.ofRows
private theorem box11104_10_gram12_right_eq : splitChild? row11104Orientation.signs box11104_10_gram12_run0 0 0 3 4 (34312486231282) true = box11104_10_gram12_right := by decide +kernel

private def box11104_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram12_left.bind (run row11104Orientation.signs 31 0xa764a75454a375635463a6536532752132402140a7b942a575a4a394a374a274a76497649364746354637263426371635163216340636532634140317430))).map Grid.toRows)
private def box11104_10_gram13_run0 : Option (Grid 12) := box11104_10_gram13_run0Rows.map Grid.ofRows
private theorem box11104_10_gram13_run0_eq : (box11104_10_gram12_left.bind (run row11104Orientation.signs 31 0xa764a75454a375635463a6536532752132402140a7b942a575a4a394a374a274a76497649364746354637263426371635163216340636532634140317430)) = box11104_10_gram13_run0 := by decide +kernel

private theorem box11104_10_gram13_run : box11104_10_gram12_left.bind (run row11104Orientation.signs 31 0xa764a75454a375635463a6536532752132402140a7b942a575a4a394a374a274a76497649364746354637263426371635163216340636532634140317430) = box11104_10_gram13_run0 :=
  box11104_10_gram13_run0_eq

def box11104_10_gram13 : Tree 12 := .close 31 0xa764a75454a375635463a6536532752132402140a7b942a575a4a394a374a274a76497649364746354637263426371635163216340636532634140317430
private theorem box11104_10_gram13_checked : box11104_10_gram13.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box11104_10_gram13_run (by decide +kernel)

private def box11104_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram12_right.bind (run row11104Orientation.signs 19 0x75a4756354637532653275613240a7b997647463726342637163516361436532403132407430))).map Grid.toRows)
private def box11104_10_gram14_run0 : Option (Grid 12) := box11104_10_gram14_run0Rows.map Grid.ofRows
private theorem box11104_10_gram14_run0_eq : (box11104_10_gram12_right.bind (run row11104Orientation.signs 19 0x75a4756354637532653275613240a7b997647463726342637163516361436532403132407430)) = box11104_10_gram14_run0 := by decide +kernel

private theorem box11104_10_gram14_run : box11104_10_gram12_right.bind (run row11104Orientation.signs 19 0x75a4756354637532653275613240a7b997647463726342637163516361436532403132407430) = box11104_10_gram14_run0 :=
  box11104_10_gram14_run0_eq

def box11104_10_gram14 : Tree 12 := .close 19 0x75a4756354637532653275613240a7b997647463726342637163516361436532403132407430
private theorem box11104_10_gram14_checked : box11104_10_gram14.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram14_run (by decide +kernel)

def box11104_10_gram12 : Tree 12 := .split 13 0x3240426370634063756265326031326072636143604360313260 3 4 (34312486231282) box11104_10_gram13 box11104_10_gram14
private theorem box11104_10_gram12_checked : box11104_10_gram12.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram12_run box11104_10_gram12_left_eq box11104_10_gram12_right_eq box11104_10_gram13_checked box11104_10_gram14_checked

private def box11104_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram11_right.bind (run row11104Orientation.signs 17 0xa7b9a376a67497647463726375626532326074309364726370634063604360313260))).map Grid.toRows)
private def box11104_10_gram15_run0 : Option (Grid 12) := box11104_10_gram15_run0Rows.map Grid.ofRows
private theorem box11104_10_gram15_run0_eq : (box11104_10_gram11_right.bind (run row11104Orientation.signs 17 0xa7b9a376a67497647463726375626532326074309364726370634063604360313260)) = box11104_10_gram15_run0 := by decide +kernel

private theorem box11104_10_gram15_run : box11104_10_gram11_right.bind (run row11104Orientation.signs 17 0xa7b9a376a67497647463726375626532326074309364726370634063604360313260) = box11104_10_gram15_run0 :=
  box11104_10_gram15_run0_eq

private def box11104_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram15_run0 0 0 3 4 (34312486231282) false).map Grid.toRows)
private def box11104_10_gram15_left : Option (Grid 12) := box11104_10_gram15_leftRows.map Grid.ofRows
private theorem box11104_10_gram15_left_eq : splitChild? row11104Orientation.signs box11104_10_gram15_run0 0 0 3 4 (34312486231282) false = box11104_10_gram15_left := by decide +kernel

private def box11104_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram15_run0 0 0 3 4 (34312486231282) true).map Grid.toRows)
private def box11104_10_gram15_right : Option (Grid 12) := box11104_10_gram15_rightRows.map Grid.ofRows
private theorem box11104_10_gram15_right_eq : splitChild? row11104Orientation.signs box11104_10_gram15_run0 0 0 3 4 (34312486231282) true = box11104_10_gram15_right := by decide +kernel

private def box11104_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram15_left.bind (run row11104Orientation.signs 32 0x5432324054bab597537642a575a454a3b4837563546340639543a243653254326031752132602140a7b9b397a376a3949764936484937463426371635163a64361436043a34193414031))).map Grid.toRows)
private def box11104_10_gram16_run0 : Option (Grid 12) := box11104_10_gram16_run0Rows.map Grid.ofRows
private theorem box11104_10_gram16_run0_eq : (box11104_10_gram15_left.bind (run row11104Orientation.signs 32 0x5432324054bab597537642a575a454a3b4837563546340639543a243653254326031752132602140a7b9b397a376a3949764936484937463426371635163a64361436043a34193414031)) = box11104_10_gram16_run0 := by decide +kernel

private def box11104_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram16_run0.bind (run row11104Orientation.signs 5 0x5432324054bab5975376))).map Grid.toRows)
private def box11104_10_gram16_run32 : Option (Grid 12) := box11104_10_gram16_run32Rows.map Grid.ofRows
private theorem box11104_10_gram16_run32_eq : (box11104_10_gram16_run0.bind (run row11104Orientation.signs 5 0x5432324054bab5975376)) = box11104_10_gram16_run32 := by decide +kernel

private theorem box11104_10_gram16_run : box11104_10_gram15_left.bind (run row11104Orientation.signs 37 0x5432324054bab597537642a575a454a3b4837563546340639543a243653254326031752132602140a7b9b397a376a3949764936484937463426371635163a64361436043a34193414031) = box11104_10_gram16_run32 :=
  run_from_eq row11104Orientation.signs 32 5 0x5432324054bab597537642a575a454a3b4837563546340639543a243653254326031752132602140a7b9b397a376a3949764936484937463426371635163a64361436043a34193414031 box11104_10_gram16_run0_eq (box11104_10_gram16_run32_eq)

def box11104_10_gram16 : Tree 12 := .close 37 0x5432324054bab597537642a575a454a3b4837563546340639543a243653254326031752132602140a7b9b397a376a3949764936484937463426371635163a64361436043a34193414031
private theorem box11104_10_gram16_checked : box11104_10_gram16.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box11104_10_gram16_run (by decide +kernel)

private def box11104_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram15_right.bind (run row11104Orientation.signs 13 0x75a4a76454a375635463a653754365325432a341324042634031))).map Grid.toRows)
private def box11104_10_gram17_run0 : Option (Grid 12) := box11104_10_gram17_run0Rows.map Grid.ofRows
private theorem box11104_10_gram17_run0_eq : (box11104_10_gram15_right.bind (run row11104Orientation.signs 13 0x75a4a76454a375635463a653754365325432a341324042634031)) = box11104_10_gram17_run0 := by decide +kernel

private theorem box11104_10_gram17_run : box11104_10_gram15_right.bind (run row11104Orientation.signs 13 0x75a4a76454a375635463a653754365325432a341324042634031) = box11104_10_gram17_run0 :=
  box11104_10_gram17_run0_eq

def box11104_10_gram17 : Tree 12 := .close 13 0x75a4a76454a375635463a653754365325432a341324042634031
private theorem box11104_10_gram17_checked : box11104_10_gram17.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram17_run (by decide +kernel)

def box11104_10_gram15 : Tree 12 := .split 17 0xa7b9a376a67497647463726375626532326074309364726370634063604360313260 3 4 (34312486231282) box11104_10_gram16 box11104_10_gram17
private theorem box11104_10_gram15_checked : box11104_10_gram15.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box11104_10_gram15_run box11104_10_gram15_left_eq box11104_10_gram15_right_eq box11104_10_gram16_checked box11104_10_gram17_checked

def box11104_10_gram11 : Tree 12 := .split 4 0x6031654361434031 3 6 (57355589700286) box11104_10_gram12 box11104_10_gram15
private theorem box11104_10_gram11_checked : box11104_10_gram11.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram11_run box11104_10_gram11_left_eq box11104_10_gram11_right_eq box11104_10_gram12_checked box11104_10_gram15_checked

private def box11104_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram10_right.bind (run row11104Orientation.signs 32 0x74a5746575a4a76454a3a653a342a376a653a253a342a376a653a253a265a36475635463a6537532653275613240a376a6747463726342635163a6537562653232407430a3b7b397936470636043a3414031))).map Grid.toRows)
private def box11104_10_gram18_run0 : Option (Grid 12) := box11104_10_gram18_run0Rows.map Grid.ofRows
private theorem box11104_10_gram18_run0_eq : (box11104_10_gram10_right.bind (run row11104Orientation.signs 32 0x74a5746575a4a76454a3a653a342a376a653a253a342a376a653a253a265a36475635463a6537532653275613240a376a6747463726342635163a6537562653232407430a3b7b397936470636043a3414031)) = box11104_10_gram18_run0 := by decide +kernel

private def box11104_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram18_run0.bind (run row11104Orientation.signs 9 0x74a5746575a4a76454a3a653a342a376a653))).map Grid.toRows)
private def box11104_10_gram18_run32 : Option (Grid 12) := box11104_10_gram18_run32Rows.map Grid.ofRows
private theorem box11104_10_gram18_run32_eq : (box11104_10_gram18_run0.bind (run row11104Orientation.signs 9 0x74a5746575a4a76454a3a653a342a376a653)) = box11104_10_gram18_run32 := by decide +kernel

private theorem box11104_10_gram18_run : box11104_10_gram10_right.bind (run row11104Orientation.signs 41 0x74a5746575a4a76454a3a653a342a376a653a253a342a376a653a253a265a36475635463a6537532653275613240a376a6747463726342635163a6537562653232407430a3b7b397936470636043a3414031) = box11104_10_gram18_run32 :=
  run_from_eq row11104Orientation.signs 32 9 0x74a5746575a4a76454a3a653a342a376a653a253a342a376a653a253a265a36475635463a6537532653275613240a376a6747463726342635163a6537562653232407430a3b7b397936470636043a3414031 box11104_10_gram18_run0_eq (box11104_10_gram18_run32_eq)

def box11104_10_gram18 : Tree 12 := .close 41 0x74a5746575a4a76454a3a653a342a376a653a253a342a376a653a253a265a36475635463a6537532653275613240a376a6747463726342635163a6537562653232407430a3b7b397936470636043a3414031
private theorem box11104_10_gram18_checked : box11104_10_gram18.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram18_run (by decide +kernel)

def box11104_10_gram10 : Tree 12 := .split 0 0x0 3 4 (44219253598314) box11104_10_gram11 box11104_10_gram18
private theorem box11104_10_gram10_checked : box11104_10_gram10.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box11104_10_gram10_run box11104_10_gram10_left_eq box11104_10_gram10_right_eq box11104_10_gram11_checked box11104_10_gram18_checked

def box11104_10_gram4 : Tree 12 := .split 0 0x0 3 6 (46372299421607) box11104_10_gram5 box11104_10_gram10
private theorem box11104_10_gram4_checked : box11104_10_gram4.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram4_run box11104_10_gram4_left_eq box11104_10_gram4_right_eq box11104_10_gram5_checked box11104_10_gram10_checked

private def box11104_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram3_right.bind (run row11104Orientation.signs 4 0x3240a342a3414031))).map Grid.toRows)
private def box11104_10_gram19_run0 : Option (Grid 12) := box11104_10_gram19_run0Rows.map Grid.ofRows
private theorem box11104_10_gram19_run0_eq : (box11104_10_gram3_right.bind (run row11104Orientation.signs 4 0x3240a342a3414031)) = box11104_10_gram19_run0 := by decide +kernel

private theorem box11104_10_gram19_run : box11104_10_gram3_right.bind (run row11104Orientation.signs 4 0x3240a342a3414031) = box11104_10_gram19_run0 :=
  box11104_10_gram19_run0_eq

private def box11104_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram19_run0 0 0 3 6 (46372299421607) false).map Grid.toRows)
private def box11104_10_gram19_left : Option (Grid 12) := box11104_10_gram19_leftRows.map Grid.ofRows
private theorem box11104_10_gram19_left_eq : splitChild? row11104Orientation.signs box11104_10_gram19_run0 0 0 3 6 (46372299421607) false = box11104_10_gram19_left := by decide +kernel

private def box11104_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram19_run0 0 0 3 6 (46372299421607) true).map Grid.toRows)
private def box11104_10_gram19_right : Option (Grid 12) := box11104_10_gram19_rightRows.map Grid.ofRows
private theorem box11104_10_gram19_right_eq : splitChild? row11104Orientation.signs box11104_10_gram19_run0 0 0 3 6 (46372299421607) true = box11104_10_gram19_right := by decide +kernel

private def box11104_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram19_left.bind (run row11104Orientation.signs 2 0x9364a263))).map Grid.toRows)
private def box11104_10_gram20_run0 : Option (Grid 12) := box11104_10_gram20_run0Rows.map Grid.ofRows
private theorem box11104_10_gram20_run0_eq : (box11104_10_gram19_left.bind (run row11104Orientation.signs 2 0x9364a263)) = box11104_10_gram20_run0 := by decide +kernel

private theorem box11104_10_gram20_run : box11104_10_gram19_left.bind (run row11104Orientation.signs 2 0x9364a263) = box11104_10_gram20_run0 :=
  box11104_10_gram20_run0_eq

private def box11104_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram20_run0 0 0 3 4 (83846323066442) false).map Grid.toRows)
private def box11104_10_gram20_left : Option (Grid 12) := box11104_10_gram20_leftRows.map Grid.ofRows
private theorem box11104_10_gram20_left_eq : splitChild? row11104Orientation.signs box11104_10_gram20_run0 0 0 3 4 (83846323066442) false = box11104_10_gram20_left := by decide +kernel

private def box11104_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram20_run0 0 0 3 4 (83846323066442) true).map Grid.toRows)
private def box11104_10_gram20_right : Option (Grid 12) := box11104_10_gram20_rightRows.map Grid.ofRows
private theorem box11104_10_gram20_right_eq : splitChild? row11104Orientation.signs box11104_10_gram20_run0 0 0 3 4 (83846323066442) true = box11104_10_gram20_right := by decide +kernel

private def box11104_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram20_left.bind (run row11104Orientation.signs 32 0xa253a24353a2a352a342a240a0b9a964a653a253a643a342a042a3b7a764b073a653a25390436532a34032407430b397a097a265a364936442637063a653904360436532a341a041904140313240))).map Grid.toRows)
private def box11104_10_gram21_run0 : Option (Grid 12) := box11104_10_gram21_run0Rows.map Grid.ofRows
private theorem box11104_10_gram21_run0_eq : (box11104_10_gram20_left.bind (run row11104Orientation.signs 32 0xa253a24353a2a352a342a240a0b9a964a653a253a643a342a042a3b7a764b073a653a25390436532a34032407430b397a097a265a364936442637063a653904360436532a341a041904140313240)) = box11104_10_gram21_run0 := by decide +kernel

private def box11104_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram21_run0.bind (run row11104Orientation.signs 7 0xa253a24353a2a352a342a240a0b9))).map Grid.toRows)
private def box11104_10_gram21_run32 : Option (Grid 12) := box11104_10_gram21_run32Rows.map Grid.ofRows
private theorem box11104_10_gram21_run32_eq : (box11104_10_gram21_run0.bind (run row11104Orientation.signs 7 0xa253a24353a2a352a342a240a0b9)) = box11104_10_gram21_run32 := by decide +kernel

private theorem box11104_10_gram21_run : box11104_10_gram20_left.bind (run row11104Orientation.signs 39 0xa253a24353a2a352a342a240a0b9a964a653a253a643a342a042a3b7a764b073a653a25390436532a34032407430b397a097a265a364936442637063a653904360436532a341a041904140313240) = box11104_10_gram21_run32 :=
  run_from_eq row11104Orientation.signs 32 7 0xa253a24353a2a352a342a240a0b9a964a653a253a643a342a042a3b7a764b073a653a25390436532a34032407430b397a097a265a364936442637063a653904360436532a341a041904140313240 box11104_10_gram21_run0_eq (box11104_10_gram21_run32_eq)

def box11104_10_gram21 : Tree 12 := .close 39 0xa253a24353a2a352a342a240a0b9a964a653a253a643a342a042a3b7a764b073a653a25390436532a34032407430b397a097a265a364936442637063a653904360436532a341a041904140313240
private theorem box11104_10_gram21_checked : box11104_10_gram21.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box11104_10_gram21_run (by decide +kernel)

private def box11104_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram20_right.bind (run row11104Orientation.signs 32 0x60b7b6a7b6a4b0a470a460a4a764a653a342a042a6326532b480a340a240a7b9b0a9a097a964a764a653a253a342a042a6328490a340a2403240a097a25380439062a342a0428493b0734263a2539243904365326032a341a3403240a1407430b397a0979364706390436043a04190414031))).map Grid.toRows)
private def box11104_10_gram22_run0 : Option (Grid 12) := box11104_10_gram22_run0Rows.map Grid.ofRows
private theorem box11104_10_gram22_run0_eq : (box11104_10_gram20_right.bind (run row11104Orientation.signs 32 0x60b7b6a7b6a4b0a470a460a4a764a653a342a042a6326532b480a340a240a7b9b0a9a097a964a764a653a253a342a042a6328490a340a2403240a097a25380439062a342a0428493b0734263a2539243904365326032a341a3403240a1407430b397a0979364706390436043a04190414031)) = box11104_10_gram22_run0 := by decide +kernel

private def box11104_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram22_run0.bind (run row11104Orientation.signs 25 0x60b7b6a7b6a4b0a470a460a4a764a653a342a042a6326532b480a340a240a7b9b0a9a097a964a764a653a253a342a042a632))).map Grid.toRows)
private def box11104_10_gram22_run32 : Option (Grid 12) := box11104_10_gram22_run32Rows.map Grid.ofRows
private theorem box11104_10_gram22_run32_eq : (box11104_10_gram22_run0.bind (run row11104Orientation.signs 25 0x60b7b6a7b6a4b0a470a460a4a764a653a342a042a6326532b480a340a240a7b9b0a9a097a964a764a653a253a342a042a632)) = box11104_10_gram22_run32 := by decide +kernel

private theorem box11104_10_gram22_run : box11104_10_gram20_right.bind (run row11104Orientation.signs 57 0x60b7b6a7b6a4b0a470a460a4a764a653a342a042a6326532b480a340a240a7b9b0a9a097a964a764a653a253a342a042a6328490a340a2403240a097a25380439062a342a0428493b0734263a2539243904365326032a341a3403240a1407430b397a0979364706390436043a04190414031) = box11104_10_gram22_run32 :=
  run_from_eq row11104Orientation.signs 32 25 0x60b7b6a7b6a4b0a470a460a4a764a653a342a042a6326532b480a340a240a7b9b0a9a097a964a764a653a253a342a042a6328490a340a2403240a097a25380439062a342a0428493b0734263a2539243904365326032a341a3403240a1407430b397a0979364706390436043a04190414031 box11104_10_gram22_run0_eq (box11104_10_gram22_run32_eq)

def box11104_10_gram22 : Tree 12 := .close 57 0x60b7b6a7b6a4b0a470a460a4a764a653a342a042a6326532b480a340a240a7b9b0a9a097a964a764a653a253a342a042a6328490a340a2403240a097a25380439062a342a0428493b0734263a2539243904365326032a341a3403240a1407430b397a0979364706390436043a04190414031
private theorem box11104_10_gram22_checked : box11104_10_gram22.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram22_run (by decide +kernel)

def box11104_10_gram20 : Tree 12 := .split 2 0x9364a263 3 4 (83846323066442) box11104_10_gram21 box11104_10_gram22
private theorem box11104_10_gram20_checked : box11104_10_gram20.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram20_run box11104_10_gram20_left_eq box11104_10_gram20_right_eq box11104_10_gram21_checked box11104_10_gram22_checked

private def box11104_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram19_right.bind (run row11104Orientation.signs 5 0x9243a2659364a6536532))).map Grid.toRows)
private def box11104_10_gram23_run0 : Option (Grid 12) := box11104_10_gram23_run0Rows.map Grid.ofRows
private theorem box11104_10_gram23_run0_eq : (box11104_10_gram19_right.bind (run row11104Orientation.signs 5 0x9243a2659364a6536532)) = box11104_10_gram23_run0 := by decide +kernel

private theorem box11104_10_gram23_run : box11104_10_gram19_right.bind (run row11104Orientation.signs 5 0x9243a2659364a6536532) = box11104_10_gram23_run0 :=
  box11104_10_gram23_run0_eq

private def box11104_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram23_run0 0 0 3 4 (83846323066442) false).map Grid.toRows)
private def box11104_10_gram23_left : Option (Grid 12) := box11104_10_gram23_leftRows.map Grid.ofRows
private theorem box11104_10_gram23_left_eq : splitChild? row11104Orientation.signs box11104_10_gram23_run0 0 0 3 4 (83846323066442) false = box11104_10_gram23_left := by decide +kernel

private def box11104_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram23_run0 0 0 3 4 (83846323066442) true).map Grid.toRows)
private def box11104_10_gram23_right : Option (Grid 12) := box11104_10_gram23_rightRows.map Grid.ofRows
private theorem box11104_10_gram23_right_eq : splitChild? row11104Orientation.signs box11104_10_gram23_run0 0 0 3 4 (83846323066442) true = box11104_10_gram23_right := by decide +kernel

private def box11104_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram23_left.bind (run row11104Orientation.signs 32 0xa732a7b9a376a964a364a653a253a643a243a372a342a7327263a253a3426532a3403240a0974263a2539043a341a3403240a197a097936491646143904390414031))).map Grid.toRows)
private def box11104_10_gram24_run0 : Option (Grid 12) := box11104_10_gram24_run0Rows.map Grid.ofRows
private theorem box11104_10_gram24_run0_eq : (box11104_10_gram23_left.bind (run row11104Orientation.signs 32 0xa732a7b9a376a964a364a653a253a643a243a372a342a7327263a253a3426532a3403240a0974263a2539043a341a3403240a197a097936491646143904390414031)) = box11104_10_gram24_run0 := by decide +kernel

private def box11104_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram24_run0.bind (run row11104Orientation.signs 1 0xa732))).map Grid.toRows)
private def box11104_10_gram24_run32 : Option (Grid 12) := box11104_10_gram24_run32Rows.map Grid.ofRows
private theorem box11104_10_gram24_run32_eq : (box11104_10_gram24_run0.bind (run row11104Orientation.signs 1 0xa732)) = box11104_10_gram24_run32 := by decide +kernel

private theorem box11104_10_gram24_run : box11104_10_gram23_left.bind (run row11104Orientation.signs 33 0xa732a7b9a376a964a364a653a253a643a243a372a342a7327263a253a3426532a3403240a0974263a2539043a341a3403240a197a097936491646143904390414031) = box11104_10_gram24_run32 :=
  run_from_eq row11104Orientation.signs 32 1 0xa732a7b9a376a964a364a653a253a643a243a372a342a7327263a253a3426532a3403240a0974263a2539043a341a3403240a197a097936491646143904390414031 box11104_10_gram24_run0_eq (box11104_10_gram24_run32_eq)

def box11104_10_gram24 : Tree 12 := .close 33 0xa732a7b9a376a964a364a653a253a643a243a372a342a7327263a253a3426532a3403240a0974263a2539043a341a3403240a197a097936491646143904390414031
private theorem box11104_10_gram24_checked : box11104_10_gram24.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box11104_10_gram24_run (by decide +kernel)

private def box11104_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram23_right.bind (run row11104Orientation.signs 32 0x42a5a265a26465a342a3a673a763a653a253a643a372a342a732a2403240a7b9a097a96472634263a653a2539062a342a042a63265325432a340a2403240a09792644263a25390439062a0426032a341a3403240a197a0979364926442637063a25392439143904360439362a3426032a341904140313240))).map Grid.toRows)
private def box11104_10_gram25_run0 : Option (Grid 12) := box11104_10_gram25_run0Rows.map Grid.ofRows
private theorem box11104_10_gram25_run0_eq : (box11104_10_gram23_right.bind (run row11104Orientation.signs 32 0x42a5a265a26465a342a3a673a763a653a253a643a372a342a732a2403240a7b9a097a96472634263a653a2539062a342a042a63265325432a340a2403240a09792644263a25390439062a0426032a341a3403240a197a0979364926442637063a25392439143904360439362a3426032a341904140313240)) = box11104_10_gram25_run0 := by decide +kernel

private def box11104_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram25_run0.bind (run row11104Orientation.signs 28 0x42a5a265a26465a342a3a673a763a653a253a643a372a342a732a2403240a7b9a097a96472634263a653a2539062a342a042a63265325432))).map Grid.toRows)
private def box11104_10_gram25_run32 : Option (Grid 12) := box11104_10_gram25_run32Rows.map Grid.ofRows
private theorem box11104_10_gram25_run32_eq : (box11104_10_gram25_run0.bind (run row11104Orientation.signs 28 0x42a5a265a26465a342a3a673a763a653a253a643a372a342a732a2403240a7b9a097a96472634263a653a2539062a342a042a63265325432)) = box11104_10_gram25_run32 := by decide +kernel

private theorem box11104_10_gram25_run : box11104_10_gram23_right.bind (run row11104Orientation.signs 60 0x42a5a265a26465a342a3a673a763a653a253a643a372a342a732a2403240a7b9a097a96472634263a653a2539062a342a042a63265325432a340a2403240a09792644263a25390439062a0426032a341a3403240a197a0979364926442637063a25392439143904360439362a3426032a341904140313240) = box11104_10_gram25_run32 :=
  run_from_eq row11104Orientation.signs 32 28 0x42a5a265a26465a342a3a673a763a653a253a643a372a342a732a2403240a7b9a097a96472634263a653a2539062a342a042a63265325432a340a2403240a09792644263a25390439062a0426032a341a3403240a197a0979364926442637063a25392439143904360439362a3426032a341904140313240 box11104_10_gram25_run0_eq (box11104_10_gram25_run32_eq)

def box11104_10_gram25 : Tree 12 := .close 60 0x42a5a265a26465a342a3a673a763a653a253a643a372a342a732a2403240a7b9a097a96472634263a653a2539062a342a042a63265325432a340a2403240a09792644263a25390439062a0426032a341a3403240a197a0979364926442637063a25392439143904360439362a3426032a341904140313240
private theorem box11104_10_gram25_checked : box11104_10_gram25.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram25_run (by decide +kernel)

def box11104_10_gram23 : Tree 12 := .split 5 0x9243a2659364a6536532 3 4 (83846323066442) box11104_10_gram24 box11104_10_gram25
private theorem box11104_10_gram23_checked : box11104_10_gram23.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box11104_10_gram23_run box11104_10_gram23_left_eq box11104_10_gram23_right_eq box11104_10_gram24_checked box11104_10_gram25_checked

def box11104_10_gram19 : Tree 12 := .split 4 0x3240a342a3414031 3 6 (46372299421607) box11104_10_gram20 box11104_10_gram23
private theorem box11104_10_gram19_checked : box11104_10_gram19.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box11104_10_gram19_run box11104_10_gram19_left_eq box11104_10_gram19_right_eq box11104_10_gram20_checked box11104_10_gram23_checked

def box11104_10_gram3 : Tree 12 := .split 0 0x0 3 4 (64032788332378) box11104_10_gram4 box11104_10_gram19
theorem box11104_10_gram3_checked : box11104_10_gram3.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram3_run box11104_10_gram3_left_eq box11104_10_gram3_right_eq box11104_10_gram4_checked box11104_10_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
