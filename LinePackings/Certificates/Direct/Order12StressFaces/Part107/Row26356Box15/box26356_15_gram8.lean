module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box15.Bounds

/-! # Gram checks for row 26356 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26356_15_gram8_run : box26356_15_gram0_right.bind (run row26356Orientation.signs 0 0x0) = box26356_15_gram0_right :=
  run_from_zero row26356Orientation.signs 0 box26356_15_gram0_right

private def box26356_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram0_right 0 0 4 7 (-121726370613166) false).map Grid.toRows)
private def box26356_15_gram8_left : Option (Grid 12) := box26356_15_gram8_leftRows.map Grid.ofRows
private theorem box26356_15_gram8_left_eq : splitChild? row26356Orientation.signs box26356_15_gram0_right 0 0 4 7 (-121726370613166) false = box26356_15_gram8_left := by decide +kernel

private def box26356_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram0_right 0 0 4 7 (-121726370613166) true).map Grid.toRows)
private def box26356_15_gram8_right : Option (Grid 12) := box26356_15_gram8_rightRows.map Grid.ofRows
private theorem box26356_15_gram8_right_eq : splitChild? row26356Orientation.signs box26356_15_gram0_right 0 0 4 7 (-121726370613166) true = box26356_15_gram8_right := by decide +kernel

private def box26356_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram8_left.bind (run row26356Orientation.signs 1 0xb784))).map Grid.toRows)
private def box26356_15_gram9_run0 : Option (Grid 12) := box26356_15_gram9_run0Rows.map Grid.ofRows
private theorem box26356_15_gram9_run0_eq : (box26356_15_gram8_left.bind (run row26356Orientation.signs 1 0xb784)) = box26356_15_gram9_run0 := by decide +kernel

private theorem box26356_15_gram9_run : box26356_15_gram8_left.bind (run row26356Orientation.signs 1 0xb784) = box26356_15_gram9_run0 :=
  box26356_15_gram9_run0_eq

private def box26356_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram9_run0 0 0 0 7 (164743236225479) false).map Grid.toRows)
private def box26356_15_gram9_left : Option (Grid 12) := box26356_15_gram9_leftRows.map Grid.ofRows
private theorem box26356_15_gram9_left_eq : splitChild? row26356Orientation.signs box26356_15_gram9_run0 0 0 0 7 (164743236225479) false = box26356_15_gram9_left := by decide +kernel

private def box26356_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram9_run0 0 0 0 7 (164743236225479) true).map Grid.toRows)
private def box26356_15_gram9_right : Option (Grid 12) := box26356_15_gram9_rightRows.map Grid.ofRows
private theorem box26356_15_gram9_right_eq : splitChild? row26356Orientation.signs box26356_15_gram9_run0 0 0 0 7 (164743236225479) true = box26356_15_gram9_right := by decide +kernel

private def box26356_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram9_left.bind (run row26356Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26356_15_gram10_run0 : Option (Grid 12) := box26356_15_gram10_run0Rows.map Grid.ofRows
private theorem box26356_15_gram10_run0_eq : (box26356_15_gram9_left.bind (run row26356Orientation.signs 1 0x7340)) = box26356_15_gram10_run0 := by decide +kernel

private theorem box26356_15_gram10_run : box26356_15_gram9_left.bind (run row26356Orientation.signs 1 0x7340) = box26356_15_gram10_run0 :=
  box26356_15_gram10_run0_eq

private def box26356_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram10_run0 0 0 4 7 (-165712614131303) false).map Grid.toRows)
private def box26356_15_gram10_left : Option (Grid 12) := box26356_15_gram10_leftRows.map Grid.ofRows
private theorem box26356_15_gram10_left_eq : splitChild? row26356Orientation.signs box26356_15_gram10_run0 0 0 4 7 (-165712614131303) false = box26356_15_gram10_left := by decide +kernel

private def box26356_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram10_run0 0 0 4 7 (-165712614131303) true).map Grid.toRows)
private def box26356_15_gram10_right : Option (Grid 12) := box26356_15_gram10_rightRows.map Grid.ofRows
private theorem box26356_15_gram10_right_eq : splitChild? row26356Orientation.signs box26356_15_gram10_run0 0 0 4 7 (-165712614131303) true = box26356_15_gram10_right := by decide +kernel

private def box26356_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram10_left.bind (run row26356Orientation.signs 1 0x7043))).map Grid.toRows)
private def box26356_15_gram11_run0 : Option (Grid 12) := box26356_15_gram11_run0Rows.map Grid.ofRows
private theorem box26356_15_gram11_run0_eq : (box26356_15_gram10_left.bind (run row26356Orientation.signs 1 0x7043)) = box26356_15_gram11_run0 := by decide +kernel

private theorem box26356_15_gram11_run : box26356_15_gram10_left.bind (run row26356Orientation.signs 1 0x7043) = box26356_15_gram11_run0 :=
  box26356_15_gram11_run0_eq

def box26356_15_gram11 : Tree 12 := .close 1 0x7043
private theorem box26356_15_gram11_checked : box26356_15_gram11.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box26356_15_gram11_run (by decide +kernel)

private theorem box26356_15_gram12_run : box26356_15_gram10_right.bind (run row26356Orientation.signs 0 0x0) = box26356_15_gram10_right :=
  run_from_zero row26356Orientation.signs 0 box26356_15_gram10_right

private def box26356_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram10_right 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box26356_15_gram12_left : Option (Grid 12) := box26356_15_gram12_leftRows.map Grid.ofRows
private theorem box26356_15_gram12_left_eq : splitChild? row26356Orientation.signs box26356_15_gram10_right 0 0 0 7 (142265425513499) false = box26356_15_gram12_left := by decide +kernel

private def box26356_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram10_right 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box26356_15_gram12_right : Option (Grid 12) := box26356_15_gram12_rightRows.map Grid.ofRows
private theorem box26356_15_gram12_right_eq : splitChild? row26356Orientation.signs box26356_15_gram10_right 0 0 0 7 (142265425513499) true = box26356_15_gram12_right := by decide +kernel

private def box26356_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram12_left.bind (run row26356Orientation.signs 20 0x90439370734070949074749090419174915454717194913292739253213052733270734071407130))).map Grid.toRows)
private def box26356_15_gram13_run0 : Option (Grid 12) := box26356_15_gram13_run0Rows.map Grid.ofRows
private theorem box26356_15_gram13_run0_eq : (box26356_15_gram12_left.bind (run row26356Orientation.signs 20 0x90439370734070949074749090419174915454717194913292739253213052733270734071407130)) = box26356_15_gram13_run0 := by decide +kernel

private theorem box26356_15_gram13_run : box26356_15_gram12_left.bind (run row26356Orientation.signs 20 0x90439370734070949074749090419174915454717194913292739253213052733270734071407130) = box26356_15_gram13_run0 :=
  box26356_15_gram13_run0_eq

def box26356_15_gram13 : Tree 12 := .close 20 0x90439370734070949074749090419174915454717194913292739253213052733270734071407130
private theorem box26356_15_gram13_checked : box26356_15_gram13.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box26356_15_gram13_run (by decide +kernel)

private def box26356_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram12_right.bind (run row26356Orientation.signs 4 0x9253527332707130))).map Grid.toRows)
private def box26356_15_gram14_run0 : Option (Grid 12) := box26356_15_gram14_run0Rows.map Grid.ofRows
private theorem box26356_15_gram14_run0_eq : (box26356_15_gram12_right.bind (run row26356Orientation.signs 4 0x9253527332707130)) = box26356_15_gram14_run0 := by decide +kernel

private theorem box26356_15_gram14_run : box26356_15_gram12_right.bind (run row26356Orientation.signs 4 0x9253527332707130) = box26356_15_gram14_run0 :=
  box26356_15_gram14_run0_eq

private def box26356_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram14_run0 0 0 4 7 (-143719492372235) false).map Grid.toRows)
private def box26356_15_gram14_left : Option (Grid 12) := box26356_15_gram14_leftRows.map Grid.ofRows
private theorem box26356_15_gram14_left_eq : splitChild? row26356Orientation.signs box26356_15_gram14_run0 0 0 4 7 (-143719492372235) false = box26356_15_gram14_left := by decide +kernel

private def box26356_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram14_run0 0 0 4 7 (-143719492372235) true).map Grid.toRows)
private def box26356_15_gram14_right : Option (Grid 12) := box26356_15_gram14_rightRows.map Grid.ofRows
private theorem box26356_15_gram14_right_eq : splitChild? row26356Orientation.signs box26356_15_gram14_run0 0 0 4 7 (-143719492372235) true = box26356_15_gram14_right := by decide +kernel

private def box26356_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram14_left.bind (run row26356Orientation.signs 25 0xb195b571b195b1849041b587b187b195719491749132854171408430713021306394b7849674807485738473927332707340))).map Grid.toRows)
private def box26356_15_gram15_run0 : Option (Grid 12) := box26356_15_gram15_run0Rows.map Grid.ofRows
private theorem box26356_15_gram15_run0_eq : (box26356_15_gram14_left.bind (run row26356Orientation.signs 25 0xb195b571b195b1849041b587b187b195719491749132854171408430713021306394b7849674807485738473927332707340)) = box26356_15_gram15_run0 := by decide +kernel

private theorem box26356_15_gram15_run : box26356_15_gram14_left.bind (run row26356Orientation.signs 25 0xb195b571b195b1849041b587b187b195719491749132854171408430713021306394b7849674807485738473927332707340) = box26356_15_gram15_run0 :=
  box26356_15_gram15_run0_eq

private def box26356_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram15_run0 0 0 0 7 (153504330869489) false).map Grid.toRows)
private def box26356_15_gram15_left : Option (Grid 12) := box26356_15_gram15_leftRows.map Grid.ofRows
private theorem box26356_15_gram15_left_eq : splitChild? row26356Orientation.signs box26356_15_gram15_run0 0 0 0 7 (153504330869489) false = box26356_15_gram15_left := by decide +kernel

private def box26356_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram15_run0 0 0 0 7 (153504330869489) true).map Grid.toRows)
private def box26356_15_gram15_right : Option (Grid 12) := box26356_15_gram15_rightRows.map Grid.ofRows
private theorem box26356_15_gram15_right_eq : splitChild? row26356Orientation.signs box26356_15_gram15_run0 0 0 0 7 (153504330869489) true = box26356_15_gram15_right := by decide +kernel

private def box26356_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram15_left.bind (run row26356Orientation.signs 32 0xb481b490b087b195847585b481b4b1845493b781b57154715371b041b490b14085b975b998b7b497b087b195b781b571b041b195b571b087b195b1849074b5718571847173407140))).map Grid.toRows)
private def box26356_15_gram16_run0 : Option (Grid 12) := box26356_15_gram16_run0Rows.map Grid.ofRows
private theorem box26356_15_gram16_run0_eq : (box26356_15_gram15_left.bind (run row26356Orientation.signs 32 0xb481b490b087b195847585b481b4b1845493b781b57154715371b041b490b14085b975b998b7b497b087b195b781b571b041b195b571b087b195b1849074b5718571847173407140)) = box26356_15_gram16_run0 := by decide +kernel

private def box26356_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram16_run0.bind (run row26356Orientation.signs 4 0xb481b490b087b195))).map Grid.toRows)
private def box26356_15_gram16_run32 : Option (Grid 12) := box26356_15_gram16_run32Rows.map Grid.ofRows
private theorem box26356_15_gram16_run32_eq : (box26356_15_gram16_run0.bind (run row26356Orientation.signs 4 0xb481b490b087b195)) = box26356_15_gram16_run32 := by decide +kernel

private theorem box26356_15_gram16_run : box26356_15_gram15_left.bind (run row26356Orientation.signs 36 0xb481b490b087b195847585b481b4b1845493b781b57154715371b041b490b14085b975b998b7b497b087b195b781b571b041b195b571b087b195b1849074b5718571847173407140) = box26356_15_gram16_run32 :=
  run_from_eq row26356Orientation.signs 32 4 0xb481b490b087b195847585b481b4b1845493b781b57154715371b041b490b14085b975b998b7b497b087b195b781b571b041b195b571b087b195b1849074b5718571847173407140 box26356_15_gram16_run0_eq (box26356_15_gram16_run32_eq)

def box26356_15_gram16 : Tree 12 := .close 36 0xb481b490b087b195847585b481b4b1845493b781b57154715371b041b490b14085b975b998b7b497b087b195b781b571b041b195b571b087b195b1849074b5718571847173407140
private theorem box26356_15_gram16_checked : box26356_15_gram16.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box26356_15_gram16_run (by decide +kernel)

private def box26356_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram15_right.bind (run row26356Orientation.signs 28 0xb640b195b571b041b195b571a261b1952173b57173648640634061407620b184b084607284308130762080746072a7613270764073407140))).map Grid.toRows)
private def box26356_15_gram17_run0 : Option (Grid 12) := box26356_15_gram17_run0Rows.map Grid.ofRows
private theorem box26356_15_gram17_run0_eq : (box26356_15_gram15_right.bind (run row26356Orientation.signs 28 0xb640b195b571b041b195b571a261b1952173b57173648640634061407620b184b084607284308130762080746072a7613270764073407140)) = box26356_15_gram17_run0 := by decide +kernel

private theorem box26356_15_gram17_run : box26356_15_gram15_right.bind (run row26356Orientation.signs 28 0xb640b195b571b041b195b571a261b1952173b57173648640634061407620b184b084607284308130762080746072a7613270764073407140) = box26356_15_gram17_run0 :=
  box26356_15_gram17_run0_eq

private def box26356_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram17_run0 0 0 4 7 (-154716053251769) false).map Grid.toRows)
private def box26356_15_gram17_left : Option (Grid 12) := box26356_15_gram17_leftRows.map Grid.ofRows
private theorem box26356_15_gram17_left_eq : splitChild? row26356Orientation.signs box26356_15_gram17_run0 0 0 4 7 (-154716053251769) false = box26356_15_gram17_left := by decide +kernel

private def box26356_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram17_run0 0 0 4 7 (-154716053251769) true).map Grid.toRows)
private def box26356_15_gram17_right : Option (Grid 12) := box26356_15_gram17_rightRows.map Grid.ofRows
private theorem box26356_15_gram17_right_eq : splitChild? row26356Orientation.signs box26356_15_gram17_run0 0 0 4 7 (-154716053251769) true = box26356_15_gram17_right := by decide +kernel

private def box26356_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram17_left.bind (run row26356Orientation.signs 14 0x86518640614065ba85b998746072b6818671b5719841847076407140))).map Grid.toRows)
private def box26356_15_gram18_run0 : Option (Grid 12) := box26356_15_gram18_run0Rows.map Grid.ofRows
private theorem box26356_15_gram18_run0_eq : (box26356_15_gram17_left.bind (run row26356Orientation.signs 14 0x86518640614065ba85b998746072b6818671b5719841847076407140)) = box26356_15_gram18_run0 := by decide +kernel

private theorem box26356_15_gram18_run : box26356_15_gram17_left.bind (run row26356Orientation.signs 14 0x86518640614065ba85b998746072b6818671b5719841847076407140) = box26356_15_gram18_run0 :=
  box26356_15_gram18_run0_eq

def box26356_15_gram18 : Tree 12 := .close 14 0x86518640614065ba85b998746072b6818671b5719841847076407140
private theorem box26356_15_gram18_checked : box26356_15_gram18.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box26356_15_gram18_run (by decide +kernel)

private def box26356_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram17_right.bind (run row26356Orientation.signs 21 0x71a6a175a7b1b781a761b14075b9b497b087b195a175a1657194b5745493a762b7815471537176407140))).map Grid.toRows)
private def box26356_15_gram19_run0 : Option (Grid 12) := box26356_15_gram19_run0Rows.map Grid.ofRows
private theorem box26356_15_gram19_run0_eq : (box26356_15_gram17_right.bind (run row26356Orientation.signs 21 0x71a6a175a7b1b781a761b14075b9b497b087b195a175a1657194b5745493a762b7815471537176407140)) = box26356_15_gram19_run0 := by decide +kernel

private theorem box26356_15_gram19_run : box26356_15_gram17_right.bind (run row26356Orientation.signs 21 0x71a6a175a7b1b781a761b14075b9b497b087b195a175a1657194b5745493a762b7815471537176407140) = box26356_15_gram19_run0 :=
  box26356_15_gram19_run0_eq

def box26356_15_gram19 : Tree 12 := .close 21 0x71a6a175a7b1b781a761b14075b9b497b087b195a175a1657194b5745493a762b7815471537176407140
private theorem box26356_15_gram19_checked : box26356_15_gram19.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box26356_15_gram19_run (by decide +kernel)

def box26356_15_gram17 : Tree 12 := .split 28 0xb640b195b571b041b195b571a261b1952173b57173648640634061407620b184b084607284308130762080746072a7613270764073407140 4 7 (-154716053251769) box26356_15_gram18 box26356_15_gram19
private theorem box26356_15_gram17_checked : box26356_15_gram17.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box26356_15_gram17_run box26356_15_gram17_left_eq box26356_15_gram17_right_eq box26356_15_gram18_checked box26356_15_gram19_checked

def box26356_15_gram15 : Tree 12 := .split 25 0xb195b571b195b1849041b587b187b195719491749132854171408430713021306394b7849674807485738473927332707340 0 7 (153504330869489) box26356_15_gram16 box26356_15_gram17
private theorem box26356_15_gram15_checked : box26356_15_gram15.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box26356_15_gram15_run box26356_15_gram15_left_eq box26356_15_gram15_right_eq box26356_15_gram16_checked box26356_15_gram17_checked

private def box26356_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram14_right.bind (run row26356Orientation.signs 7 0x9041907491549054504354717140))).map Grid.toRows)
private def box26356_15_gram20_run0 : Option (Grid 12) := box26356_15_gram20_run0Rows.map Grid.ofRows
private theorem box26356_15_gram20_run0_eq : (box26356_15_gram14_right.bind (run row26356Orientation.signs 7 0x9041907491549054504354717140)) = box26356_15_gram20_run0 := by decide +kernel

private theorem box26356_15_gram20_run : box26356_15_gram14_right.bind (run row26356Orientation.signs 7 0x9041907491549054504354717140) = box26356_15_gram20_run0 :=
  box26356_15_gram20_run0_eq

private def box26356_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram20_run0 0 0 0 7 (153504330869489) false).map Grid.toRows)
private def box26356_15_gram20_left : Option (Grid 12) := box26356_15_gram20_leftRows.map Grid.ofRows
private theorem box26356_15_gram20_left_eq : splitChild? row26356Orientation.signs box26356_15_gram20_run0 0 0 0 7 (153504330869489) false = box26356_15_gram20_left := by decide +kernel

private def box26356_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram20_run0 0 0 0 7 (153504330869489) true).map Grid.toRows)
private def box26356_15_gram20_right : Option (Grid 12) := box26356_15_gram20_rightRows.map Grid.ofRows
private theorem box26356_15_gram20_right_eq : splitChild? row26356Orientation.signs box26356_15_gram20_run0 0 0 0 7 (153504330869489) true = box26356_15_gram20_right := by decide +kernel

private def box26356_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram20_left.bind (run row26356Orientation.signs 4 0x4097709490747490))).map Grid.toRows)
private def box26356_15_gram21_run0 : Option (Grid 12) := box26356_15_gram21_run0Rows.map Grid.ofRows
private theorem box26356_15_gram21_run0_eq : (box26356_15_gram20_left.bind (run row26356Orientation.signs 4 0x4097709490747490)) = box26356_15_gram21_run0 := by decide +kernel

private theorem box26356_15_gram21_run : box26356_15_gram20_left.bind (run row26356Orientation.signs 4 0x4097709490747490) = box26356_15_gram21_run0 :=
  box26356_15_gram21_run0_eq

def box26356_15_gram21 : Tree 12 := .close 4 0x4097709490747490
private theorem box26356_15_gram21_checked : box26356_15_gram21.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box26356_15_gram21_run (by decide +kernel)

private def box26356_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram20_right.bind (run row26356Orientation.signs 3 0xb187b195b574))).map Grid.toRows)
private def box26356_15_gram22_run0 : Option (Grid 12) := box26356_15_gram22_run0Rows.map Grid.ofRows
private theorem box26356_15_gram22_run0_eq : (box26356_15_gram20_right.bind (run row26356Orientation.signs 3 0xb187b195b574)) = box26356_15_gram22_run0 := by decide +kernel

private theorem box26356_15_gram22_run : box26356_15_gram20_right.bind (run row26356Orientation.signs 3 0xb187b195b574) = box26356_15_gram22_run0 :=
  box26356_15_gram22_run0_eq

private def box26356_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram22_run0 0 0 4 7 (-132722931492701) false).map Grid.toRows)
private def box26356_15_gram22_left : Option (Grid 12) := box26356_15_gram22_leftRows.map Grid.ofRows
private theorem box26356_15_gram22_left_eq : splitChild? row26356Orientation.signs box26356_15_gram22_run0 0 0 4 7 (-132722931492701) false = box26356_15_gram22_left := by decide +kernel

private def box26356_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram22_run0 0 0 4 7 (-132722931492701) true).map Grid.toRows)
private def box26356_15_gram22_right : Option (Grid 12) := box26356_15_gram22_rightRows.map Grid.ofRows
private theorem box26356_15_gram22_right_eq : splitChild? row26356Orientation.signs box26356_15_gram22_run0 0 0 4 7 (-132722931492701) true = box26356_15_gram22_right := by decide +kernel

private def box26356_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram22_left.bind (run row26356Orientation.signs 14 0xb481b4718471b195b574b174b781b187b1957194b574b75454717140))).map Grid.toRows)
private def box26356_15_gram23_run0 : Option (Grid 12) := box26356_15_gram23_run0Rows.map Grid.ofRows
private theorem box26356_15_gram23_run0_eq : (box26356_15_gram22_left.bind (run row26356Orientation.signs 14 0xb481b4718471b195b574b174b781b187b1957194b574b75454717140)) = box26356_15_gram23_run0 := by decide +kernel

private theorem box26356_15_gram23_run : box26356_15_gram22_left.bind (run row26356Orientation.signs 14 0xb481b4718471b195b574b174b781b187b1957194b574b75454717140) = box26356_15_gram23_run0 :=
  box26356_15_gram23_run0_eq

def box26356_15_gram23 : Tree 12 := .close 14 0xb481b4718471b195b574b174b781b187b1957194b574b75454717140
private theorem box26356_15_gram23_checked : box26356_15_gram23.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box26356_15_gram23_run (by decide +kernel)

private def box26356_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram22_right.bind (run row26356Orientation.signs 9 0xb074b781b041b1957194b574b174b0745471))).map Grid.toRows)
private def box26356_15_gram24_run0 : Option (Grid 12) := box26356_15_gram24_run0Rows.map Grid.ofRows
private theorem box26356_15_gram24_run0_eq : (box26356_15_gram22_right.bind (run row26356Orientation.signs 9 0xb074b781b041b1957194b574b174b0745471)) = box26356_15_gram24_run0 := by decide +kernel

private theorem box26356_15_gram24_run : box26356_15_gram22_right.bind (run row26356Orientation.signs 9 0xb074b781b041b1957194b574b174b0745471) = box26356_15_gram24_run0 :=
  box26356_15_gram24_run0_eq

def box26356_15_gram24 : Tree 12 := .close 9 0xb074b781b041b1957194b574b174b0745471
private theorem box26356_15_gram24_checked : box26356_15_gram24.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box26356_15_gram24_run (by decide +kernel)

def box26356_15_gram22 : Tree 12 := .split 3 0xb187b195b574 4 7 (-132722931492701) box26356_15_gram23 box26356_15_gram24
private theorem box26356_15_gram22_checked : box26356_15_gram22.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box26356_15_gram22_run box26356_15_gram22_left_eq box26356_15_gram22_right_eq box26356_15_gram23_checked box26356_15_gram24_checked

def box26356_15_gram20 : Tree 12 := .split 7 0x9041907491549054504354717140 0 7 (153504330869489) box26356_15_gram21 box26356_15_gram22
private theorem box26356_15_gram20_checked : box26356_15_gram20.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box26356_15_gram20_run box26356_15_gram20_left_eq box26356_15_gram20_right_eq box26356_15_gram21_checked box26356_15_gram22_checked

def box26356_15_gram14 : Tree 12 := .split 4 0x9253527332707130 4 7 (-143719492372235) box26356_15_gram15 box26356_15_gram20
private theorem box26356_15_gram14_checked : box26356_15_gram14.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box26356_15_gram14_run box26356_15_gram14_left_eq box26356_15_gram14_right_eq box26356_15_gram15_checked box26356_15_gram20_checked

def box26356_15_gram12 : Tree 12 := .split 0 0x0 0 7 (142265425513499) box26356_15_gram13 box26356_15_gram14
private theorem box26356_15_gram12_checked : box26356_15_gram12.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box26356_15_gram12_run box26356_15_gram12_left_eq box26356_15_gram12_right_eq box26356_15_gram13_checked box26356_15_gram14_checked

def box26356_15_gram10 : Tree 12 := .split 1 0x7340 4 7 (-165712614131303) box26356_15_gram11 box26356_15_gram12
private theorem box26356_15_gram10_checked : box26356_15_gram10.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box26356_15_gram10_run box26356_15_gram10_left_eq box26356_15_gram10_right_eq box26356_15_gram11_checked box26356_15_gram12_checked

private def box26356_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram9_right.bind (run row26356Orientation.signs 4 0xb1a4a4b676407320))).map Grid.toRows)
private def box26356_15_gram25_run0 : Option (Grid 12) := box26356_15_gram25_run0Rows.map Grid.ofRows
private theorem box26356_15_gram25_run0_eq : (box26356_15_gram9_right.bind (run row26356Orientation.signs 4 0xb1a4a4b676407320)) = box26356_15_gram25_run0 := by decide +kernel

private theorem box26356_15_gram25_run : box26356_15_gram9_right.bind (run row26356Orientation.signs 4 0xb1a4a4b676407320) = box26356_15_gram25_run0 :=
  box26356_15_gram25_run0_eq

private def box26356_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram25_run0 0 0 4 7 (-163831931868866) false).map Grid.toRows)
private def box26356_15_gram25_left : Option (Grid 12) := box26356_15_gram25_leftRows.map Grid.ofRows
private theorem box26356_15_gram25_left_eq : splitChild? row26356Orientation.signs box26356_15_gram25_run0 0 0 4 7 (-163831931868866) false = box26356_15_gram25_left := by decide +kernel

private def box26356_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram25_run0 0 0 4 7 (-163831931868866) true).map Grid.toRows)
private def box26356_15_gram25_right : Option (Grid 12) := box26356_15_gram25_rightRows.map Grid.ofRows
private theorem box26356_15_gram25_right_eq : splitChild? row26356Orientation.signs box26356_15_gram25_run0 0 0 4 7 (-163831931868866) true = box26356_15_gram25_right := by decide +kernel

private def box26356_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram25_left.bind (run row26356Orientation.signs 1 0x7043))).map Grid.toRows)
private def box26356_15_gram26_run0 : Option (Grid 12) := box26356_15_gram26_run0Rows.map Grid.ofRows
private theorem box26356_15_gram26_run0_eq : (box26356_15_gram25_left.bind (run row26356Orientation.signs 1 0x7043)) = box26356_15_gram26_run0 := by decide +kernel

private theorem box26356_15_gram26_run : box26356_15_gram25_left.bind (run row26356Orientation.signs 1 0x7043) = box26356_15_gram26_run0 :=
  box26356_15_gram26_run0_eq

def box26356_15_gram26 : Tree 12 := .close 1 0x7043
private theorem box26356_15_gram26_checked : box26356_15_gram26.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box26356_15_gram26_run (by decide +kernel)

private def box26356_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram25_right.bind (run row26356Orientation.signs 1 0x6072))).map Grid.toRows)
private def box26356_15_gram27_run0 : Option (Grid 12) := box26356_15_gram27_run0Rows.map Grid.ofRows
private theorem box26356_15_gram27_run0_eq : (box26356_15_gram25_right.bind (run row26356Orientation.signs 1 0x6072)) = box26356_15_gram27_run0 := by decide +kernel

private theorem box26356_15_gram27_run : box26356_15_gram25_right.bind (run row26356Orientation.signs 1 0x6072) = box26356_15_gram27_run0 :=
  box26356_15_gram27_run0_eq

private def box26356_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram27_run0 0 0 0 7 (187221046937459) false).map Grid.toRows)
private def box26356_15_gram27_left : Option (Grid 12) := box26356_15_gram27_leftRows.map Grid.ofRows
private theorem box26356_15_gram27_left_eq : splitChild? row26356Orientation.signs box26356_15_gram27_run0 0 0 0 7 (187221046937459) false = box26356_15_gram27_left := by decide +kernel

private def box26356_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram27_run0 0 0 0 7 (187221046937459) true).map Grid.toRows)
private def box26356_15_gram27_right : Option (Grid 12) := box26356_15_gram27_rightRows.map Grid.ofRows
private theorem box26356_15_gram27_right_eq : splitChild? row26356Orientation.signs box26356_15_gram27_run0 0 0 0 7 (187221046937459) true = box26356_15_gram27_right := by decide +kernel

private def box26356_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram27_left.bind (run row26356Orientation.signs 4 0x7620631060727340))).map Grid.toRows)
private def box26356_15_gram28_run0 : Option (Grid 12) := box26356_15_gram28_run0Rows.map Grid.ofRows
private theorem box26356_15_gram28_run0_eq : (box26356_15_gram27_left.bind (run row26356Orientation.signs 4 0x7620631060727340)) = box26356_15_gram28_run0 := by decide +kernel

private theorem box26356_15_gram28_run : box26356_15_gram27_left.bind (run row26356Orientation.signs 4 0x7620631060727340) = box26356_15_gram28_run0 :=
  box26356_15_gram28_run0_eq

private def box26356_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram28_run0 0 0 4 7 (-142779151241016) false).map Grid.toRows)
private def box26356_15_gram28_left : Option (Grid 12) := box26356_15_gram28_leftRows.map Grid.ofRows
private theorem box26356_15_gram28_left_eq : splitChild? row26356Orientation.signs box26356_15_gram28_run0 0 0 4 7 (-142779151241016) false = box26356_15_gram28_left := by decide +kernel

private def box26356_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram28_run0 0 0 4 7 (-142779151241016) true).map Grid.toRows)
private def box26356_15_gram28_right : Option (Grid 12) := box26356_15_gram28_rightRows.map Grid.ofRows
private theorem box26356_15_gram28_right_eq : splitChild? row26356Orientation.signs box26356_15_gram28_run0 0 0 4 7 (-142779151241016) true = box26356_15_gram28_right := by decide +kernel

private def box26356_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram28_left.bind (run row26356Orientation.signs 32 0xb195b584b18484b154b1b48185b9b195b571857154719841b195b1847184987491749164614084308130b587b187b7847184967480748573607285418470764073407140))).map Grid.toRows)
private def box26356_15_gram29_run0 : Option (Grid 12) := box26356_15_gram29_run0Rows.map Grid.ofRows
private theorem box26356_15_gram29_run0_eq : (box26356_15_gram28_left.bind (run row26356Orientation.signs 32 0xb195b584b18484b154b1b48185b9b195b571857154719841b195b1847184987491749164614084308130b587b187b7847184967480748573607285418470764073407140)) = box26356_15_gram29_run0 := by decide +kernel

private def box26356_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram29_run0.bind (run row26356Orientation.signs 2 0xb195b584))).map Grid.toRows)
private def box26356_15_gram29_run32 : Option (Grid 12) := box26356_15_gram29_run32Rows.map Grid.ofRows
private theorem box26356_15_gram29_run32_eq : (box26356_15_gram29_run0.bind (run row26356Orientation.signs 2 0xb195b584)) = box26356_15_gram29_run32 := by decide +kernel

private theorem box26356_15_gram29_run : box26356_15_gram28_left.bind (run row26356Orientation.signs 34 0xb195b584b18484b154b1b48185b9b195b571857154719841b195b1847184987491749164614084308130b587b187b7847184967480748573607285418470764073407140) = box26356_15_gram29_run32 :=
  run_from_eq row26356Orientation.signs 32 2 0xb195b584b18484b154b1b48185b9b195b571857154719841b195b1847184987491749164614084308130b587b187b7847184967480748573607285418470764073407140 box26356_15_gram29_run0_eq (box26356_15_gram29_run32_eq)

def box26356_15_gram29 : Tree 12 := .close 34 0xb195b584b18484b154b1b48185b9b195b571857154719841b195b1847184987491749164614084308130b587b187b7847184967480748573607285418470764073407140
private theorem box26356_15_gram29_checked : box26356_15_gram29.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box26356_15_gram29_run (by decide +kernel)

private theorem box26356_15_gram30_run : box26356_15_gram28_right.bind (run row26356Orientation.signs 0 0x0) = box26356_15_gram28_right :=
  run_from_zero row26356Orientation.signs 0 box26356_15_gram28_right

private def box26356_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram28_right 0 0 0 7 (175982141581469) false).map Grid.toRows)
private def box26356_15_gram30_left : Option (Grid 12) := box26356_15_gram30_leftRows.map Grid.ofRows
private theorem box26356_15_gram30_left_eq : splitChild? row26356Orientation.signs box26356_15_gram28_right 0 0 0 7 (175982141581469) false = box26356_15_gram30_left := by decide +kernel

private def box26356_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram28_right 0 0 0 7 (175982141581469) true).map Grid.toRows)
private def box26356_15_gram30_right : Option (Grid 12) := box26356_15_gram30_rightRows.map Grid.ofRows
private theorem box26356_15_gram30_right_eq : splitChild? row26356Orientation.signs box26356_15_gram28_right 0 0 0 7 (175982141581469) true = box26356_15_gram30_right := by decide +kernel

private def box26356_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram30_left.bind (run row26356Orientation.signs 8 0xb187b574915490545043547171407130))).map Grid.toRows)
private def box26356_15_gram31_run0 : Option (Grid 12) := box26356_15_gram31_run0Rows.map Grid.ofRows
private theorem box26356_15_gram31_run0_eq : (box26356_15_gram30_left.bind (run row26356Orientation.signs 8 0xb187b574915490545043547171407130)) = box26356_15_gram31_run0 := by decide +kernel

private theorem box26356_15_gram31_run : box26356_15_gram30_left.bind (run row26356Orientation.signs 8 0xb187b574915490545043547171407130) = box26356_15_gram31_run0 :=
  box26356_15_gram31_run0_eq

private def box26356_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram31_run0 0 0 4 7 (-132252760927091) false).map Grid.toRows)
private def box26356_15_gram31_left : Option (Grid 12) := box26356_15_gram31_leftRows.map Grid.ofRows
private theorem box26356_15_gram31_left_eq : splitChild? row26356Orientation.signs box26356_15_gram31_run0 0 0 4 7 (-132252760927091) false = box26356_15_gram31_left := by decide +kernel

private def box26356_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram31_run0 0 0 4 7 (-132252760927091) true).map Grid.toRows)
private def box26356_15_gram31_right : Option (Grid 12) := box26356_15_gram31_rightRows.map Grid.ofRows
private theorem box26356_15_gram31_right_eq : splitChild? row26356Orientation.signs box26356_15_gram31_run0 0 0 4 7 (-132252760927091) true = box26356_15_gram31_right := by decide +kernel

private def box26356_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram31_left.bind (run row26356Orientation.signs 32 0xb68386b1b6a1b395b195a175a7b1a761a175b5715371a761b6408640764063406140b195a175a1656072a762b571a761a2617640b195b184b08421738073607284713270764073407140))).map Grid.toRows)
private def box26356_15_gram32_run0 : Option (Grid 12) := box26356_15_gram32_run0Rows.map Grid.ofRows
private theorem box26356_15_gram32_run0_eq : (box26356_15_gram31_left.bind (run row26356Orientation.signs 32 0xb68386b1b6a1b395b195a175a7b1a761a175b5715371a761b6408640764063406140b195a175a1656072a762b571a761a2617640b195b184b08421738073607284713270764073407140)) = box26356_15_gram32_run0 := by decide +kernel

private def box26356_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram32_run0.bind (run row26356Orientation.signs 5 0xb68386b1b6a1b395b195))).map Grid.toRows)
private def box26356_15_gram32_run32 : Option (Grid 12) := box26356_15_gram32_run32Rows.map Grid.ofRows
private theorem box26356_15_gram32_run32_eq : (box26356_15_gram32_run0.bind (run row26356Orientation.signs 5 0xb68386b1b6a1b395b195)) = box26356_15_gram32_run32 := by decide +kernel

private theorem box26356_15_gram32_run : box26356_15_gram31_left.bind (run row26356Orientation.signs 37 0xb68386b1b6a1b395b195a175a7b1a761a175b5715371a761b6408640764063406140b195a175a1656072a762b571a761a2617640b195b184b08421738073607284713270764073407140) = box26356_15_gram32_run32 :=
  run_from_eq row26356Orientation.signs 32 5 0xb68386b1b6a1b395b195a175a7b1a761a175b5715371a761b6408640764063406140b195a175a1656072a762b571a761a2617640b195b184b08421738073607284713270764073407140 box26356_15_gram32_run0_eq (box26356_15_gram32_run32_eq)

def box26356_15_gram32 : Tree 12 := .close 37 0xb68386b1b6a1b395b195a175a7b1a761a175b5715371a761b6408640764063406140b195a175a1656072a762b571a761a2617640b195b184b08421738073607284713270764073407140
private theorem box26356_15_gram32_checked : box26356_15_gram32.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box26356_15_gram32_run (by decide +kernel)

private def box26356_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram31_right.bind (run row26356Orientation.signs 20 0xb18771b5b19571b4b574b1745493b781b7419340b187b195b5749074b75454935471537173407140))).map Grid.toRows)
private def box26356_15_gram33_run0 : Option (Grid 12) := box26356_15_gram33_run0Rows.map Grid.ofRows
private theorem box26356_15_gram33_run0_eq : (box26356_15_gram31_right.bind (run row26356Orientation.signs 20 0xb18771b5b19571b4b574b1745493b781b7419340b187b195b5749074b75454935471537173407140)) = box26356_15_gram33_run0 := by decide +kernel

private theorem box26356_15_gram33_run : box26356_15_gram31_right.bind (run row26356Orientation.signs 20 0xb18771b5b19571b4b574b1745493b781b7419340b187b195b5749074b75454935471537173407140) = box26356_15_gram33_run0 :=
  box26356_15_gram33_run0_eq

def box26356_15_gram33 : Tree 12 := .close 20 0xb18771b5b19571b4b574b1745493b781b7419340b187b195b5749074b75454935471537173407140
private theorem box26356_15_gram33_checked : box26356_15_gram33.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box26356_15_gram33_run (by decide +kernel)

def box26356_15_gram31 : Tree 12 := .split 8 0xb187b574915490545043547171407130 4 7 (-132252760927091) box26356_15_gram32 box26356_15_gram33
private theorem box26356_15_gram31_checked : box26356_15_gram31.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box26356_15_gram31_run box26356_15_gram31_left_eq box26356_15_gram31_right_eq box26356_15_gram32_checked box26356_15_gram33_checked

private def box26356_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram30_right.bind (run row26356Orientation.signs 16 0xb195b5717620b19560727620b187b57491749154607254717640714071307320))).map Grid.toRows)
private def box26356_15_gram34_run0 : Option (Grid 12) := box26356_15_gram34_run0Rows.map Grid.ofRows
private theorem box26356_15_gram34_run0_eq : (box26356_15_gram30_right.bind (run row26356Orientation.signs 16 0xb195b5717620b19560727620b187b57491749154607254717640714071307320)) = box26356_15_gram34_run0 := by decide +kernel

private theorem box26356_15_gram34_run : box26356_15_gram30_right.bind (run row26356Orientation.signs 16 0xb195b5717620b19560727620b187b57491749154607254717640714071307320) = box26356_15_gram34_run0 :=
  box26356_15_gram34_run0_eq

private def box26356_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram34_run0 0 0 4 7 (-132252760927091) false).map Grid.toRows)
private def box26356_15_gram34_left : Option (Grid 12) := box26356_15_gram34_leftRows.map Grid.ofRows
private theorem box26356_15_gram34_left_eq : splitChild? row26356Orientation.signs box26356_15_gram34_run0 0 0 4 7 (-132252760927091) false = box26356_15_gram34_left := by decide +kernel

private def box26356_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram34_run0 0 0 4 7 (-132252760927091) true).map Grid.toRows)
private def box26356_15_gram34_right : Option (Grid 12) := box26356_15_gram34_rightRows.map Grid.ofRows
private theorem box26356_15_gram34_right_eq : splitChild? row26356Orientation.signs box26356_15_gram34_run0 0 0 4 7 (-132252760927091) true = box26356_15_gram34_right := by decide +kernel

private def box26356_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram34_left.bind (run row26356Orientation.signs 32 0x61baa1b8a8b681b6b1a6a17586b1b681a861a761b640864061407620b195a175a165b1846072a7628671b571a261b0416140843081307620b195b784b184b084807421736072b57184713270764073407140))).map Grid.toRows)
private def box26356_15_gram35_run0 : Option (Grid 12) := box26356_15_gram35_run0Rows.map Grid.ofRows
private theorem box26356_15_gram35_run0_eq : (box26356_15_gram34_left.bind (run row26356Orientation.signs 32 0x61baa1b8a8b681b6b1a6a17586b1b681a861a761b640864061407620b195a175a165b1846072a7628671b571a261b0416140843081307620b195b784b184b084807421736072b57184713270764073407140)) = box26356_15_gram35_run0 := by decide +kernel

private def box26356_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram35_run0.bind (run row26356Orientation.signs 9 0x61baa1b8a8b681b6b1a6a17586b1b681a861))).map Grid.toRows)
private def box26356_15_gram35_run32 : Option (Grid 12) := box26356_15_gram35_run32Rows.map Grid.ofRows
private theorem box26356_15_gram35_run32_eq : (box26356_15_gram35_run0.bind (run row26356Orientation.signs 9 0x61baa1b8a8b681b6b1a6a17586b1b681a861)) = box26356_15_gram35_run32 := by decide +kernel

private theorem box26356_15_gram35_run : box26356_15_gram34_left.bind (run row26356Orientation.signs 41 0x61baa1b8a8b681b6b1a6a17586b1b681a861a761b640864061407620b195a175a165b1846072a7628671b571a261b0416140843081307620b195b784b184b084807421736072b57184713270764073407140) = box26356_15_gram35_run32 :=
  run_from_eq row26356Orientation.signs 32 9 0x61baa1b8a8b681b6b1a6a17586b1b681a861a761b640864061407620b195a175a165b1846072a7628671b571a261b0416140843081307620b195b784b184b084807421736072b57184713270764073407140 box26356_15_gram35_run0_eq (box26356_15_gram35_run32_eq)

def box26356_15_gram35 : Tree 12 := .close 41 0x61baa1b8a8b681b6b1a6a17586b1b681a861a761b640864061407620b195a175a165b1846072a7628671b571a261b0416140843081307620b195b784b184b084807421736072b57184713270764073407140
private theorem box26356_15_gram35_checked : box26356_15_gram35.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box26356_15_gram35_run (by decide +kernel)

private def box26356_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram34_right.bind (run row26356Orientation.signs 18 0xb395b195b58785b9b5879875b75485b99875b384b1849874857184715471537173407140))).map Grid.toRows)
private def box26356_15_gram36_run0 : Option (Grid 12) := box26356_15_gram36_run0Rows.map Grid.ofRows
private theorem box26356_15_gram36_run0_eq : (box26356_15_gram34_right.bind (run row26356Orientation.signs 18 0xb395b195b58785b9b5879875b75485b99875b384b1849874857184715471537173407140)) = box26356_15_gram36_run0 := by decide +kernel

private theorem box26356_15_gram36_run : box26356_15_gram34_right.bind (run row26356Orientation.signs 18 0xb395b195b58785b9b5879875b75485b99875b384b1849874857184715471537173407140) = box26356_15_gram36_run0 :=
  box26356_15_gram36_run0_eq

private def box26356_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram36_run0 0 0 0 7 (181601594259464) false).map Grid.toRows)
private def box26356_15_gram36_left : Option (Grid 12) := box26356_15_gram36_leftRows.map Grid.ofRows
private theorem box26356_15_gram36_left_eq : splitChild? row26356Orientation.signs box26356_15_gram36_run0 0 0 0 7 (181601594259464) false = box26356_15_gram36_left := by decide +kernel

private def box26356_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram36_run0 0 0 0 7 (181601594259464) true).map Grid.toRows)
private def box26356_15_gram36_right : Option (Grid 12) := box26356_15_gram36_rightRows.map Grid.ofRows
private theorem box26356_15_gram36_right_eq : splitChild? row26356Orientation.signs box26356_15_gram36_run0 0 0 0 7 (181601594259464) true = box26356_15_gram36_right := by decide +kernel

private def box26356_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram36_left.bind (run row26356Orientation.signs 6 0xb17575b4b574b174b7817140))).map Grid.toRows)
private def box26356_15_gram37_run0 : Option (Grid 12) := box26356_15_gram37_run0Rows.map Grid.ofRows
private theorem box26356_15_gram37_run0_eq : (box26356_15_gram36_left.bind (run row26356Orientation.signs 6 0xb17575b4b574b174b7817140)) = box26356_15_gram37_run0 := by decide +kernel

private theorem box26356_15_gram37_run : box26356_15_gram36_left.bind (run row26356Orientation.signs 6 0xb17575b4b574b174b7817140) = box26356_15_gram37_run0 :=
  box26356_15_gram37_run0_eq

def box26356_15_gram37 : Tree 12 := .close 6 0xb17575b4b574b174b7817140
private theorem box26356_15_gram37_checked : box26356_15_gram37.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box26356_15_gram37_run (by decide +kernel)

private def box26356_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram36_right.bind (run row26356Orientation.signs 10 0xb17575b4b574b174b781b187b783734071407320))).map Grid.toRows)
private def box26356_15_gram38_run0 : Option (Grid 12) := box26356_15_gram38_run0Rows.map Grid.ofRows
private theorem box26356_15_gram38_run0_eq : (box26356_15_gram36_right.bind (run row26356Orientation.signs 10 0xb17575b4b574b174b781b187b783734071407320)) = box26356_15_gram38_run0 := by decide +kernel

private theorem box26356_15_gram38_run : box26356_15_gram36_right.bind (run row26356Orientation.signs 10 0xb17575b4b574b174b781b187b783734071407320) = box26356_15_gram38_run0 :=
  box26356_15_gram38_run0_eq

def box26356_15_gram38 : Tree 12 := .close 10 0xb17575b4b574b174b781b187b783734071407320
private theorem box26356_15_gram38_checked : box26356_15_gram38.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box26356_15_gram38_run (by decide +kernel)

def box26356_15_gram36 : Tree 12 := .split 18 0xb395b195b58785b9b5879875b75485b99875b384b1849874857184715471537173407140 0 7 (181601594259464) box26356_15_gram37 box26356_15_gram38
private theorem box26356_15_gram36_checked : box26356_15_gram36.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box26356_15_gram36_run box26356_15_gram36_left_eq box26356_15_gram36_right_eq box26356_15_gram37_checked box26356_15_gram38_checked

def box26356_15_gram34 : Tree 12 := .split 16 0xb195b5717620b19560727620b187b57491749154607254717640714071307320 4 7 (-132252760927091) box26356_15_gram35 box26356_15_gram36
private theorem box26356_15_gram34_checked : box26356_15_gram34.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box26356_15_gram34_run box26356_15_gram34_left_eq box26356_15_gram34_right_eq box26356_15_gram35_checked box26356_15_gram36_checked

def box26356_15_gram30 : Tree 12 := .split 0 0x0 0 7 (175982141581469) box26356_15_gram31 box26356_15_gram34
private theorem box26356_15_gram30_checked : box26356_15_gram30.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box26356_15_gram30_run box26356_15_gram30_left_eq box26356_15_gram30_right_eq box26356_15_gram31_checked box26356_15_gram34_checked

def box26356_15_gram28 : Tree 12 := .split 4 0x7620631060727340 4 7 (-142779151241016) box26356_15_gram29 box26356_15_gram30
private theorem box26356_15_gram28_checked : box26356_15_gram28.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box26356_15_gram28_run box26356_15_gram28_left_eq box26356_15_gram28_right_eq box26356_15_gram29_checked box26356_15_gram30_checked

private def box26356_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram27_right.bind (run row26356Orientation.signs 32 0xb1a6b18686b5a1756571a761b5618561b651b6406140713065ba75b9b587b195a175b7836072a762703286b1b6818671b57185716571a261b041b6408640614071307620321085b975b9b395b1957364b78398732173607298327032b57153718271a761b341b0416340713021307620321075b9b1957364b78392738273217360727032b541b34163407130213076203210b195a165736491642173607270325471b541634061407130213076203210b195736491642173607270325471b5416340614071307620b195967473649164b5736072634061407620b384b1847184b084967492536072843074308130213076206310b18771848074527360728471327076407340713076207320))).map Grid.toRows)
private def box26356_15_gram39_run0 : Option (Grid 12) := box26356_15_gram39_run0Rows.map Grid.ofRows
private theorem box26356_15_gram39_run0_eq : (box26356_15_gram27_right.bind (run row26356Orientation.signs 32 0xb1a6b18686b5a1756571a761b5618561b651b6406140713065ba75b9b587b195a175b7836072a762703286b1b6818671b57185716571a261b041b6408640614071307620321085b975b9b395b1957364b78398732173607298327032b57153718271a761b341b0416340713021307620321075b9b1957364b78392738273217360727032b541b34163407130213076203210b195a165736491642173607270325471b541634061407130213076203210b195736491642173607270325471b5416340614071307620b195967473649164b5736072634061407620b384b1847184b084967492536072843074308130213076206310b18771848074527360728471327076407340713076207320)) = box26356_15_gram39_run0 := by decide +kernel

private def box26356_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram39_run0.bind (run row26356Orientation.signs 32 0xb1a6b18686b5a1756571a761b5618561b651b6406140713065ba75b9b587b195a175b7836072a762703286b1b6818671b57185716571a261b041b6408640614071307620321085b975b9b395b1957364b78398732173607298327032b57153718271a761b341b0416340713021307620321075b9b1957364b78392738273217360727032b541b34163407130213076203210b195a165736491642173607270325471b541634061407130213076203210b195736491642173607270325471b5416340614071307620b1959674))).map Grid.toRows)
private def box26356_15_gram39_run32 : Option (Grid 12) := box26356_15_gram39_run32Rows.map Grid.ofRows
private theorem box26356_15_gram39_run32_eq : (box26356_15_gram39_run0.bind (run row26356Orientation.signs 32 0xb1a6b18686b5a1756571a761b5618561b651b6406140713065ba75b9b587b195a175b7836072a762703286b1b6818671b57185716571a261b041b6408640614071307620321085b975b9b395b1957364b78398732173607298327032b57153718271a761b341b0416340713021307620321075b9b1957364b78392738273217360727032b541b34163407130213076203210b195a165736491642173607270325471b541634061407130213076203210b195736491642173607270325471b5416340614071307620b1959674)) = box26356_15_gram39_run32 := by decide +kernel

private def box26356_15_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram39_run32.bind (run row26356Orientation.signs 32 0xb1a6b18686b5a1756571a761b5618561b651b6406140713065ba75b9b587b195a175b7836072a762703286b1b6818671b57185716571a261b041b6408640614071307620321085b975b9b395b1957364b78398732173607298327032b57153718271a761b341b0416340713021307620321075b9b1957364b78392738273217360727032b541b34163407130))).map Grid.toRows)
private def box26356_15_gram39_run64 : Option (Grid 12) := box26356_15_gram39_run64Rows.map Grid.ofRows
private theorem box26356_15_gram39_run64_eq : (box26356_15_gram39_run32.bind (run row26356Orientation.signs 32 0xb1a6b18686b5a1756571a761b5618561b651b6406140713065ba75b9b587b195a175b7836072a762703286b1b6818671b57185716571a261b041b6408640614071307620321085b975b9b395b1957364b78398732173607298327032b57153718271a761b341b0416340713021307620321075b9b1957364b78392738273217360727032b541b34163407130)) = box26356_15_gram39_run64 := by decide +kernel

private def box26356_15_gram39_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram39_run64.bind (run row26356Orientation.signs 32 0xb1a6b18686b5a1756571a761b5618561b651b6406140713065ba75b9b587b195a175b7836072a762703286b1b6818671b57185716571a261b041b6408640614071307620321085b975b9b395))).map Grid.toRows)
private def box26356_15_gram39_run96 : Option (Grid 12) := box26356_15_gram39_run96Rows.map Grid.ofRows
private theorem box26356_15_gram39_run96_eq : (box26356_15_gram39_run64.bind (run row26356Orientation.signs 32 0xb1a6b18686b5a1756571a761b5618561b651b6406140713065ba75b9b587b195a175b7836072a762703286b1b6818671b57185716571a261b041b6408640614071307620321085b975b9b395)) = box26356_15_gram39_run96 := by decide +kernel

private def box26356_15_gram39_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram39_run96.bind (run row26356Orientation.signs 6 0xb1a6b18686b5a1756571a761))).map Grid.toRows)
private def box26356_15_gram39_run128 : Option (Grid 12) := box26356_15_gram39_run128Rows.map Grid.ofRows
private theorem box26356_15_gram39_run128_eq : (box26356_15_gram39_run96.bind (run row26356Orientation.signs 6 0xb1a6b18686b5a1756571a761)) = box26356_15_gram39_run128 := by decide +kernel

private theorem box26356_15_gram39_run : box26356_15_gram27_right.bind (run row26356Orientation.signs 134 0xb1a6b18686b5a1756571a761b5618561b651b6406140713065ba75b9b587b195a175b7836072a762703286b1b6818671b57185716571a261b041b6408640614071307620321085b975b9b395b1957364b78398732173607298327032b57153718271a761b341b0416340713021307620321075b9b1957364b78392738273217360727032b541b34163407130213076203210b195a165736491642173607270325471b541634061407130213076203210b195736491642173607270325471b5416340614071307620b195967473649164b5736072634061407620b384b1847184b084967492536072843074308130213076206310b18771848074527360728471327076407340713076207320) = box26356_15_gram39_run128 :=
  run_from_eq row26356Orientation.signs 32 102 0xb1a6b18686b5a1756571a761b5618561b651b6406140713065ba75b9b587b195a175b7836072a762703286b1b6818671b57185716571a261b041b6408640614071307620321085b975b9b395b1957364b78398732173607298327032b57153718271a761b341b0416340713021307620321075b9b1957364b78392738273217360727032b541b34163407130213076203210b195a165736491642173607270325471b541634061407130213076203210b195736491642173607270325471b5416340614071307620b195967473649164b5736072634061407620b384b1847184b084967492536072843074308130213076206310b18771848074527360728471327076407340713076207320 box26356_15_gram39_run0_eq (run_from_eq row26356Orientation.signs 32 70 0xb1a6b18686b5a1756571a761b5618561b651b6406140713065ba75b9b587b195a175b7836072a762703286b1b6818671b57185716571a261b041b6408640614071307620321085b975b9b395b1957364b78398732173607298327032b57153718271a761b341b0416340713021307620321075b9b1957364b78392738273217360727032b541b34163407130213076203210b195a165736491642173607270325471b541634061407130213076203210b195736491642173607270325471b5416340614071307620b1959674 box26356_15_gram39_run32_eq (run_from_eq row26356Orientation.signs 32 38 0xb1a6b18686b5a1756571a761b5618561b651b6406140713065ba75b9b587b195a175b7836072a762703286b1b6818671b57185716571a261b041b6408640614071307620321085b975b9b395b1957364b78398732173607298327032b57153718271a761b341b0416340713021307620321075b9b1957364b78392738273217360727032b541b34163407130 box26356_15_gram39_run64_eq (run_from_eq row26356Orientation.signs 32 6 0xb1a6b18686b5a1756571a761b5618561b651b6406140713065ba75b9b587b195a175b7836072a762703286b1b6818671b57185716571a261b041b6408640614071307620321085b975b9b395 box26356_15_gram39_run96_eq (box26356_15_gram39_run128_eq))))

def box26356_15_gram39 : Tree 12 := .close 134 0xb1a6b18686b5a1756571a761b5618561b651b6406140713065ba75b9b587b195a175b7836072a762703286b1b6818671b57185716571a261b041b6408640614071307620321085b975b9b395b1957364b78398732173607298327032b57153718271a761b341b0416340713021307620321075b9b1957364b78392738273217360727032b541b34163407130213076203210b195a165736491642173607270325471b541634061407130213076203210b195736491642173607270325471b5416340614071307620b195967473649164b5736072634061407620b384b1847184b084967492536072843074308130213076206310b18771848074527360728471327076407340713076207320
private theorem box26356_15_gram39_checked : box26356_15_gram39.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box26356_15_gram39_run (by decide +kernel)

def box26356_15_gram27 : Tree 12 := .split 1 0x6072 0 7 (187221046937459) box26356_15_gram28 box26356_15_gram39
private theorem box26356_15_gram27_checked : box26356_15_gram27.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box26356_15_gram27_run box26356_15_gram27_left_eq box26356_15_gram27_right_eq box26356_15_gram28_checked box26356_15_gram39_checked

def box26356_15_gram25 : Tree 12 := .split 4 0xb1a4a4b676407320 4 7 (-163831931868866) box26356_15_gram26 box26356_15_gram27
private theorem box26356_15_gram25_checked : box26356_15_gram25.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box26356_15_gram25_run box26356_15_gram25_left_eq box26356_15_gram25_right_eq box26356_15_gram26_checked box26356_15_gram27_checked

def box26356_15_gram9 : Tree 12 := .split 1 0xb784 0 7 (164743236225479) box26356_15_gram10 box26356_15_gram25
private theorem box26356_15_gram9_checked : box26356_15_gram9.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box26356_15_gram9_run box26356_15_gram9_left_eq box26356_15_gram9_right_eq box26356_15_gram10_checked box26356_15_gram25_checked

private theorem box26356_15_gram40_run : box26356_15_gram8_right.bind (run row26356Orientation.signs 0 0x0) = box26356_15_gram8_right :=
  run_from_zero row26356Orientation.signs 0 box26356_15_gram8_right

private def box26356_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram8_right 0 0 0 7 (164743236225479) false).map Grid.toRows)
private def box26356_15_gram40_left : Option (Grid 12) := box26356_15_gram40_leftRows.map Grid.ofRows
private theorem box26356_15_gram40_left_eq : splitChild? row26356Orientation.signs box26356_15_gram8_right 0 0 0 7 (164743236225479) false = box26356_15_gram40_left := by decide +kernel

private def box26356_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram8_right 0 0 0 7 (164743236225479) true).map Grid.toRows)
private def box26356_15_gram40_right : Option (Grid 12) := box26356_15_gram40_rightRows.map Grid.ofRows
private theorem box26356_15_gram40_right_eq : splitChild? row26356Orientation.signs box26356_15_gram8_right 0 0 0 7 (164743236225479) true = box26356_15_gram40_right := by decide +kernel

private def box26356_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram40_left.bind (run row26356Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box26356_15_gram41_run0 : Option (Grid 12) := box26356_15_gram41_run0Rows.map Grid.ofRows
private theorem box26356_15_gram41_run0_eq : (box26356_15_gram40_left.bind (run row26356Orientation.signs 2 0x71307340)) = box26356_15_gram41_run0 := by decide +kernel

private theorem box26356_15_gram41_run : box26356_15_gram40_left.bind (run row26356Orientation.signs 2 0x71307340) = box26356_15_gram41_run0 :=
  box26356_15_gram41_run0_eq

private def box26356_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram41_run0 0 0 4 7 (-77740127095029) false).map Grid.toRows)
private def box26356_15_gram41_left : Option (Grid 12) := box26356_15_gram41_leftRows.map Grid.ofRows
private theorem box26356_15_gram41_left_eq : splitChild? row26356Orientation.signs box26356_15_gram41_run0 0 0 4 7 (-77740127095029) false = box26356_15_gram41_left := by decide +kernel

private def box26356_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram41_run0 0 0 4 7 (-77740127095029) true).map Grid.toRows)
private def box26356_15_gram41_right : Option (Grid 12) := box26356_15_gram41_rightRows.map Grid.ofRows
private theorem box26356_15_gram41_right_eq : splitChild? row26356Orientation.signs box26356_15_gram41_run0 0 0 4 7 (-77740127095029) true = box26356_15_gram41_right := by decide +kernel

private def box26356_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram41_left.bind (run row26356Orientation.signs 13 0xb0435041b187b1957194b574b754915454717140713054977340))).map Grid.toRows)
private def box26356_15_gram42_run0 : Option (Grid 12) := box26356_15_gram42_run0Rows.map Grid.ofRows
private theorem box26356_15_gram42_run0_eq : (box26356_15_gram41_left.bind (run row26356Orientation.signs 13 0xb0435041b187b1957194b574b754915454717140713054977340)) = box26356_15_gram42_run0 := by decide +kernel

private theorem box26356_15_gram42_run : box26356_15_gram41_left.bind (run row26356Orientation.signs 13 0xb0435041b187b1957194b574b754915454717140713054977340) = box26356_15_gram42_run0 :=
  box26356_15_gram42_run0_eq

private def box26356_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram42_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box26356_15_gram42_left : Option (Grid 12) := box26356_15_gram42_leftRows.map Grid.ofRows
private theorem box26356_15_gram42_left_eq : splitChild? row26356Orientation.signs box26356_15_gram42_run0 0 0 0 7 (142265425513499) false = box26356_15_gram42_left := by decide +kernel

private def box26356_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram42_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box26356_15_gram42_right : Option (Grid 12) := box26356_15_gram42_rightRows.map Grid.ofRows
private theorem box26356_15_gram42_right_eq : splitChild? row26356Orientation.signs box26356_15_gram42_run0 0 0 0 7 (142265425513499) true = box26356_15_gram42_right := by decide +kernel

private def box26356_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram42_left.bind (run row26356Orientation.signs 2 0x95415470))).map Grid.toRows)
private def box26356_15_gram43_run0 : Option (Grid 12) := box26356_15_gram43_run0Rows.map Grid.ofRows
private theorem box26356_15_gram43_run0_eq : (box26356_15_gram42_left.bind (run row26356Orientation.signs 2 0x95415470)) = box26356_15_gram43_run0 := by decide +kernel

private theorem box26356_15_gram43_run : box26356_15_gram42_left.bind (run row26356Orientation.signs 2 0x95415470) = box26356_15_gram43_run0 :=
  box26356_15_gram43_run0_eq

def box26356_15_gram43 : Tree 12 := .close 2 0x95415470
private theorem box26356_15_gram43_checked : box26356_15_gram43.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box26356_15_gram43_run (by decide +kernel)

private def box26356_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram42_right.bind (run row26356Orientation.signs 13 0xb781b74171b8b19571b4b740b540b074b041b087b1745471b741))).map Grid.toRows)
private def box26356_15_gram44_run0 : Option (Grid 12) := box26356_15_gram44_run0Rows.map Grid.ofRows
private theorem box26356_15_gram44_run0_eq : (box26356_15_gram42_right.bind (run row26356Orientation.signs 13 0xb781b74171b8b19571b4b740b540b074b041b087b1745471b741)) = box26356_15_gram44_run0 := by decide +kernel

private theorem box26356_15_gram44_run : box26356_15_gram42_right.bind (run row26356Orientation.signs 13 0xb781b74171b8b19571b4b740b540b074b041b087b1745471b741) = box26356_15_gram44_run0 :=
  box26356_15_gram44_run0_eq

def box26356_15_gram44 : Tree 12 := .close 13 0xb781b74171b8b19571b4b740b540b074b041b087b1745471b741
private theorem box26356_15_gram44_checked : box26356_15_gram44.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box26356_15_gram44_run (by decide +kernel)

def box26356_15_gram42 : Tree 12 := .split 13 0xb0435041b187b1957194b574b754915454717140713054977340 0 7 (142265425513499) box26356_15_gram43 box26356_15_gram44
private theorem box26356_15_gram42_checked : box26356_15_gram42.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box26356_15_gram42_run box26356_15_gram42_left_eq box26356_15_gram42_right_eq box26356_15_gram43_checked box26356_15_gram44_checked

private def box26356_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram41_right.bind (run row26356Orientation.signs 3 0x759454717140))).map Grid.toRows)
private def box26356_15_gram45_run0 : Option (Grid 12) := box26356_15_gram45_run0Rows.map Grid.ofRows
private theorem box26356_15_gram45_run0_eq : (box26356_15_gram41_right.bind (run row26356Orientation.signs 3 0x759454717140)) = box26356_15_gram45_run0 := by decide +kernel

private theorem box26356_15_gram45_run : box26356_15_gram41_right.bind (run row26356Orientation.signs 3 0x759454717140) = box26356_15_gram45_run0 :=
  box26356_15_gram45_run0_eq

def box26356_15_gram45 : Tree 12 := .close 3 0x759454717140
private theorem box26356_15_gram45_checked : box26356_15_gram45.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box26356_15_gram45_run (by decide +kernel)

def box26356_15_gram41 : Tree 12 := .split 2 0x71307340 4 7 (-77740127095029) box26356_15_gram42 box26356_15_gram45
private theorem box26356_15_gram41_checked : box26356_15_gram41.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box26356_15_gram41_run box26356_15_gram41_left_eq box26356_15_gram41_right_eq box26356_15_gram42_checked box26356_15_gram45_checked

private def box26356_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram40_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_15_gram46_run0 : Option (Grid 12) := box26356_15_gram46_run0Rows.map Grid.ofRows
private theorem box26356_15_gram46_run0_eq : (box26356_15_gram40_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_15_gram46_run0 := by decide +kernel

private theorem box26356_15_gram46_run : box26356_15_gram40_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_15_gram46_run0 :=
  box26356_15_gram46_run0_eq

private def box26356_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram46_run0 0 0 4 7 (-77740127095029) false).map Grid.toRows)
private def box26356_15_gram46_left : Option (Grid 12) := box26356_15_gram46_leftRows.map Grid.ofRows
private theorem box26356_15_gram46_left_eq : splitChild? row26356Orientation.signs box26356_15_gram46_run0 0 0 4 7 (-77740127095029) false = box26356_15_gram46_left := by decide +kernel

private def box26356_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram46_run0 0 0 4 7 (-77740127095029) true).map Grid.toRows)
private def box26356_15_gram46_right : Option (Grid 12) := box26356_15_gram46_rightRows.map Grid.ofRows
private theorem box26356_15_gram46_right_eq : splitChild? row26356Orientation.signs box26356_15_gram46_run0 0 0 4 7 (-77740127095029) true = box26356_15_gram46_right := by decide +kernel

private theorem box26356_15_gram47_run : box26356_15_gram46_left.bind (run row26356Orientation.signs 0 0x0) = box26356_15_gram46_left :=
  run_from_zero row26356Orientation.signs 0 box26356_15_gram46_left

private def box26356_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram46_left 0 0 0 7 (187221046937459) false).map Grid.toRows)
private def box26356_15_gram47_left : Option (Grid 12) := box26356_15_gram47_leftRows.map Grid.ofRows
private theorem box26356_15_gram47_left_eq : splitChild? row26356Orientation.signs box26356_15_gram46_left 0 0 0 7 (187221046937459) false = box26356_15_gram47_left := by decide +kernel

private def box26356_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram46_left 0 0 0 7 (187221046937459) true).map Grid.toRows)
private def box26356_15_gram47_right : Option (Grid 12) := box26356_15_gram47_rightRows.map Grid.ofRows
private theorem box26356_15_gram47_right_eq : splitChild? row26356Orientation.signs box26356_15_gram46_left 0 0 0 7 (187221046937459) true = box26356_15_gram47_right := by decide +kernel

private def box26356_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram47_left.bind (run row26356Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box26356_15_gram48_run0 : Option (Grid 12) := box26356_15_gram48_run0Rows.map Grid.ofRows
private theorem box26356_15_gram48_run0_eq : (box26356_15_gram47_left.bind (run row26356Orientation.signs 2 0x71307340)) = box26356_15_gram48_run0 := by decide +kernel

private theorem box26356_15_gram48_run : box26356_15_gram47_left.bind (run row26356Orientation.signs 2 0x71307340) = box26356_15_gram48_run0 :=
  box26356_15_gram48_run0_eq

private def box26356_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram48_run0 0 0 4 7 (-99733248854098) false).map Grid.toRows)
private def box26356_15_gram48_left : Option (Grid 12) := box26356_15_gram48_leftRows.map Grid.ofRows
private theorem box26356_15_gram48_left_eq : splitChild? row26356Orientation.signs box26356_15_gram48_run0 0 0 4 7 (-99733248854098) false = box26356_15_gram48_left := by decide +kernel

private def box26356_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram48_run0 0 0 4 7 (-99733248854098) true).map Grid.toRows)
private def box26356_15_gram48_right : Option (Grid 12) := box26356_15_gram48_rightRows.map Grid.ofRows
private theorem box26356_15_gram48_right_eq : splitChild? row26356Orientation.signs box26356_15_gram48_run0 0 0 4 7 (-99733248854098) true = box26356_15_gram48_right := by decide +kernel

private def box26356_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram48_left.bind (run row26356Orientation.signs 5 0x5497b574915454717140))).map Grid.toRows)
private def box26356_15_gram49_run0 : Option (Grid 12) := box26356_15_gram49_run0Rows.map Grid.ofRows
private theorem box26356_15_gram49_run0_eq : (box26356_15_gram48_left.bind (run row26356Orientation.signs 5 0x5497b574915454717140)) = box26356_15_gram49_run0 := by decide +kernel

private theorem box26356_15_gram49_run : box26356_15_gram48_left.bind (run row26356Orientation.signs 5 0x5497b574915454717140) = box26356_15_gram49_run0 :=
  box26356_15_gram49_run0_eq

private def box26356_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram49_run0 0 0 0 7 (175982141581469) false).map Grid.toRows)
private def box26356_15_gram49_left : Option (Grid 12) := box26356_15_gram49_leftRows.map Grid.ofRows
private theorem box26356_15_gram49_left_eq : splitChild? row26356Orientation.signs box26356_15_gram49_run0 0 0 0 7 (175982141581469) false = box26356_15_gram49_left := by decide +kernel

private def box26356_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram49_run0 0 0 0 7 (175982141581469) true).map Grid.toRows)
private def box26356_15_gram49_right : Option (Grid 12) := box26356_15_gram49_rightRows.map Grid.ofRows
private theorem box26356_15_gram49_right_eq : splitChild? row26356Orientation.signs box26356_15_gram49_run0 0 0 0 7 (175982141581469) true = box26356_15_gram49_right := by decide +kernel

private def box26356_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram49_left.bind (run row26356Orientation.signs 11 0xb074b781b04171b8b187b195b574b074b75454717140))).map Grid.toRows)
private def box26356_15_gram50_run0 : Option (Grid 12) := box26356_15_gram50_run0Rows.map Grid.ofRows
private theorem box26356_15_gram50_run0_eq : (box26356_15_gram49_left.bind (run row26356Orientation.signs 11 0xb074b781b04171b8b187b195b574b074b75454717140)) = box26356_15_gram50_run0 := by decide +kernel

private theorem box26356_15_gram50_run : box26356_15_gram49_left.bind (run row26356Orientation.signs 11 0xb074b781b04171b8b187b195b574b074b75454717140) = box26356_15_gram50_run0 :=
  box26356_15_gram50_run0_eq

def box26356_15_gram50 : Tree 12 := .close 11 0xb074b781b04171b8b187b195b574b074b75454717140
private theorem box26356_15_gram50_checked : box26356_15_gram50.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box26356_15_gram50_run (by decide +kernel)

private def box26356_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram49_right.bind (run row26356Orientation.signs 9 0xb387b341b187b195b574b754547173407140))).map Grid.toRows)
private def box26356_15_gram51_run0 : Option (Grid 12) := box26356_15_gram51_run0Rows.map Grid.ofRows
private theorem box26356_15_gram51_run0_eq : (box26356_15_gram49_right.bind (run row26356Orientation.signs 9 0xb387b341b187b195b574b754547173407140)) = box26356_15_gram51_run0 := by decide +kernel

private theorem box26356_15_gram51_run : box26356_15_gram49_right.bind (run row26356Orientation.signs 9 0xb387b341b187b195b574b754547173407140) = box26356_15_gram51_run0 :=
  box26356_15_gram51_run0_eq

private def box26356_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram51_run0 0 0 4 7 (-110729809733632) false).map Grid.toRows)
private def box26356_15_gram51_left : Option (Grid 12) := box26356_15_gram51_leftRows.map Grid.ofRows
private theorem box26356_15_gram51_left_eq : splitChild? row26356Orientation.signs box26356_15_gram51_run0 0 0 4 7 (-110729809733632) false = box26356_15_gram51_left := by decide +kernel

private def box26356_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram51_run0 0 0 4 7 (-110729809733632) true).map Grid.toRows)
private def box26356_15_gram51_right : Option (Grid 12) := box26356_15_gram51_rightRows.map Grid.ofRows
private theorem box26356_15_gram51_right_eq : splitChild? row26356Orientation.signs box26356_15_gram51_run0 0 0 4 7 (-110729809733632) true = box26356_15_gram51_right := by decide +kernel

private def box26356_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram51_left.bind (run row26356Orientation.signs 11 0x75b47594b574b781547171b8b195b574b75454717140))).map Grid.toRows)
private def box26356_15_gram52_run0 : Option (Grid 12) := box26356_15_gram52_run0Rows.map Grid.ofRows
private theorem box26356_15_gram52_run0_eq : (box26356_15_gram51_left.bind (run row26356Orientation.signs 11 0x75b47594b574b781547171b8b195b574b75454717140)) = box26356_15_gram52_run0 := by decide +kernel

private theorem box26356_15_gram52_run : box26356_15_gram51_left.bind (run row26356Orientation.signs 11 0x75b47594b574b781547171b8b195b574b75454717140) = box26356_15_gram52_run0 :=
  box26356_15_gram52_run0_eq

def box26356_15_gram52 : Tree 12 := .close 11 0x75b47594b574b781547171b8b195b574b75454717140
private theorem box26356_15_gram52_checked : box26356_15_gram52.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box26356_15_gram52_run (by decide +kernel)

private def box26356_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram51_right.bind (run row26356Orientation.signs 8 0x71b8b195b574b7835471b74173407140))).map Grid.toRows)
private def box26356_15_gram53_run0 : Option (Grid 12) := box26356_15_gram53_run0Rows.map Grid.ofRows
private theorem box26356_15_gram53_run0_eq : (box26356_15_gram51_right.bind (run row26356Orientation.signs 8 0x71b8b195b574b7835471b74173407140)) = box26356_15_gram53_run0 := by decide +kernel

private theorem box26356_15_gram53_run : box26356_15_gram51_right.bind (run row26356Orientation.signs 8 0x71b8b195b574b7835471b74173407140) = box26356_15_gram53_run0 :=
  box26356_15_gram53_run0_eq

def box26356_15_gram53 : Tree 12 := .close 8 0x71b8b195b574b7835471b74173407140
private theorem box26356_15_gram53_checked : box26356_15_gram53.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram51_right = true :=
  Tree.checkToFrom_close_eq box26356_15_gram53_run (by decide +kernel)

def box26356_15_gram51 : Tree 12 := .split 9 0xb387b341b187b195b574b754547173407140 4 7 (-110729809733632) box26356_15_gram52 box26356_15_gram53
private theorem box26356_15_gram51_checked : box26356_15_gram51.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram49_right = true :=
  Tree.checkToFrom_split_eq box26356_15_gram51_run box26356_15_gram51_left_eq box26356_15_gram51_right_eq box26356_15_gram52_checked box26356_15_gram53_checked

def box26356_15_gram49 : Tree 12 := .split 5 0x5497b574915454717140 0 7 (175982141581469) box26356_15_gram50 box26356_15_gram51
private theorem box26356_15_gram49_checked : box26356_15_gram49.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box26356_15_gram49_run box26356_15_gram49_left_eq box26356_15_gram49_right_eq box26356_15_gram50_checked box26356_15_gram51_checked

private def box26356_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram48_right.bind (run row26356Orientation.signs 9 0x754171b85497b195b574b754915454717140))).map Grid.toRows)
private def box26356_15_gram54_run0 : Option (Grid 12) := box26356_15_gram54_run0Rows.map Grid.ofRows
private theorem box26356_15_gram54_run0_eq : (box26356_15_gram48_right.bind (run row26356Orientation.signs 9 0x754171b85497b195b574b754915454717140)) = box26356_15_gram54_run0 := by decide +kernel

private theorem box26356_15_gram54_run : box26356_15_gram48_right.bind (run row26356Orientation.signs 9 0x754171b85497b195b574b754915454717140) = box26356_15_gram54_run0 :=
  box26356_15_gram54_run0_eq

def box26356_15_gram54 : Tree 12 := .close 9 0x754171b85497b195b574b754915454717140
private theorem box26356_15_gram54_checked : box26356_15_gram54.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box26356_15_gram54_run (by decide +kernel)

def box26356_15_gram48 : Tree 12 := .split 2 0x71307340 4 7 (-99733248854098) box26356_15_gram49 box26356_15_gram54
private theorem box26356_15_gram48_checked : box26356_15_gram48.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram47_left = true :=
  Tree.checkToFrom_split_eq box26356_15_gram48_run box26356_15_gram48_left_eq box26356_15_gram48_right_eq box26356_15_gram49_checked box26356_15_gram54_checked

private def box26356_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram47_right.bind (run row26356Orientation.signs 3 0x713073407320))).map Grid.toRows)
private def box26356_15_gram55_run0 : Option (Grid 12) := box26356_15_gram55_run0Rows.map Grid.ofRows
private theorem box26356_15_gram55_run0_eq : (box26356_15_gram47_right.bind (run row26356Orientation.signs 3 0x713073407320)) = box26356_15_gram55_run0 := by decide +kernel

private theorem box26356_15_gram55_run : box26356_15_gram47_right.bind (run row26356Orientation.signs 3 0x713073407320) = box26356_15_gram55_run0 :=
  box26356_15_gram55_run0_eq

private def box26356_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram55_run0 0 0 4 7 (-99733248854098) false).map Grid.toRows)
private def box26356_15_gram55_left : Option (Grid 12) := box26356_15_gram55_leftRows.map Grid.ofRows
private theorem box26356_15_gram55_left_eq : splitChild? row26356Orientation.signs box26356_15_gram55_run0 0 0 4 7 (-99733248854098) false = box26356_15_gram55_left := by decide +kernel

private def box26356_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram55_run0 0 0 4 7 (-99733248854098) true).map Grid.toRows)
private def box26356_15_gram55_right : Option (Grid 12) := box26356_15_gram55_rightRows.map Grid.ofRows
private theorem box26356_15_gram55_right_eq : splitChild? row26356Orientation.signs box26356_15_gram55_run0 0 0 4 7 (-99733248854098) true = box26356_15_gram55_right := by decide +kernel

private def box26356_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram55_left.bind (run row26356Orientation.signs 6 0x85415497b784607284717640))).map Grid.toRows)
private def box26356_15_gram56_run0 : Option (Grid 12) := box26356_15_gram56_run0Rows.map Grid.ofRows
private theorem box26356_15_gram56_run0_eq : (box26356_15_gram55_left.bind (run row26356Orientation.signs 6 0x85415497b784607284717640)) = box26356_15_gram56_run0 := by decide +kernel

private theorem box26356_15_gram56_run : box26356_15_gram55_left.bind (run row26356Orientation.signs 6 0x85415497b784607284717640) = box26356_15_gram56_run0 :=
  box26356_15_gram56_run0_eq

private def box26356_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram56_run0 0 0 0 7 (198459952293449) false).map Grid.toRows)
private def box26356_15_gram56_left : Option (Grid 12) := box26356_15_gram56_leftRows.map Grid.ofRows
private theorem box26356_15_gram56_left_eq : splitChild? row26356Orientation.signs box26356_15_gram56_run0 0 0 0 7 (198459952293449) false = box26356_15_gram56_left := by decide +kernel

private def box26356_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram56_run0 0 0 0 7 (198459952293449) true).map Grid.toRows)
private def box26356_15_gram56_right : Option (Grid 12) := box26356_15_gram56_rightRows.map Grid.ofRows
private theorem box26356_15_gram56_right_eq : splitChild? row26356Orientation.signs box26356_15_gram56_run0 0 0 0 7 (198459952293449) true = box26356_15_gram56_right := by decide +kernel

private def box26356_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram56_left.bind (run row26356Orientation.signs 4 0x9154547171407130))).map Grid.toRows)
private def box26356_15_gram57_run0 : Option (Grid 12) := box26356_15_gram57_run0Rows.map Grid.ofRows
private theorem box26356_15_gram57_run0_eq : (box26356_15_gram56_left.bind (run row26356Orientation.signs 4 0x9154547171407130)) = box26356_15_gram57_run0 := by decide +kernel

private theorem box26356_15_gram57_run : box26356_15_gram56_left.bind (run row26356Orientation.signs 4 0x9154547171407130) = box26356_15_gram57_run0 :=
  box26356_15_gram57_run0_eq

private def box26356_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram57_run0 0 0 4 7 (-110729809733632) false).map Grid.toRows)
private def box26356_15_gram57_left : Option (Grid 12) := box26356_15_gram57_leftRows.map Grid.ofRows
private theorem box26356_15_gram57_left_eq : splitChild? row26356Orientation.signs box26356_15_gram57_run0 0 0 4 7 (-110729809733632) false = box26356_15_gram57_left := by decide +kernel

private def box26356_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram57_run0 0 0 4 7 (-110729809733632) true).map Grid.toRows)
private def box26356_15_gram57_right : Option (Grid 12) := box26356_15_gram57_rightRows.map Grid.ofRows
private theorem box26356_15_gram57_right_eq : splitChild? row26356Orientation.signs box26356_15_gram57_run0 0 0 4 7 (-110729809733632) true = box26356_15_gram57_right := by decide +kernel

private def box26356_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram57_left.bind (run row26356Orientation.signs 23 0xb084b483804384b1b341b041b187b195b574b783b341b187b195b384b084b57491748074b7548471547173407140))).map Grid.toRows)
private def box26356_15_gram58_run0 : Option (Grid 12) := box26356_15_gram58_run0Rows.map Grid.ofRows
private theorem box26356_15_gram58_run0_eq : (box26356_15_gram57_left.bind (run row26356Orientation.signs 23 0xb084b483804384b1b341b041b187b195b574b783b341b187b195b384b084b57491748074b7548471547173407140)) = box26356_15_gram58_run0 := by decide +kernel

private theorem box26356_15_gram58_run : box26356_15_gram57_left.bind (run row26356Orientation.signs 23 0xb084b483804384b1b341b041b187b195b574b783b341b187b195b384b084b57491748074b7548471547173407140) = box26356_15_gram58_run0 :=
  box26356_15_gram58_run0_eq

def box26356_15_gram58 : Tree 12 := .close 23 0xb084b483804384b1b341b041b187b195b574b783b341b187b195b384b084b57491748074b7548471547173407140
private theorem box26356_15_gram58_checked : box26356_15_gram58.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box26356_15_gram58_run (by decide +kernel)

private def box26356_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram57_right.bind (run row26356Orientation.signs 9 0xb781b74171b8b195b5749174b75454717140))).map Grid.toRows)
private def box26356_15_gram59_run0 : Option (Grid 12) := box26356_15_gram59_run0Rows.map Grid.ofRows
private theorem box26356_15_gram59_run0_eq : (box26356_15_gram57_right.bind (run row26356Orientation.signs 9 0xb781b74171b8b195b5749174b75454717140)) = box26356_15_gram59_run0 := by decide +kernel

private theorem box26356_15_gram59_run : box26356_15_gram57_right.bind (run row26356Orientation.signs 9 0xb781b74171b8b195b5749174b75454717140) = box26356_15_gram59_run0 :=
  box26356_15_gram59_run0_eq

def box26356_15_gram59 : Tree 12 := .close 9 0xb781b74171b8b195b5749174b75454717140
private theorem box26356_15_gram59_checked : box26356_15_gram59.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box26356_15_gram59_run (by decide +kernel)

def box26356_15_gram57 : Tree 12 := .split 4 0x9154547171407130 4 7 (-110729809733632) box26356_15_gram58 box26356_15_gram59
private theorem box26356_15_gram57_checked : box26356_15_gram57.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box26356_15_gram57_run box26356_15_gram57_left_eq box26356_15_gram57_right_eq box26356_15_gram58_checked box26356_15_gram59_checked

private def box26356_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram56_right.bind (run row26356Orientation.signs 22 0xb58785b9987585b998759841917491646140b1879674b5746072857154717130762060727640734076207320))).map Grid.toRows)
private def box26356_15_gram60_run0 : Option (Grid 12) := box26356_15_gram60_run0Rows.map Grid.ofRows
private theorem box26356_15_gram60_run0_eq : (box26356_15_gram56_right.bind (run row26356Orientation.signs 22 0xb58785b9987585b998759841917491646140b1879674b5746072857154717130762060727640734076207320)) = box26356_15_gram60_run0 := by decide +kernel

private theorem box26356_15_gram60_run : box26356_15_gram56_right.bind (run row26356Orientation.signs 22 0xb58785b9987585b998759841917491646140b1879674b5746072857154717130762060727640734076207320) = box26356_15_gram60_run0 :=
  box26356_15_gram60_run0_eq

private def box26356_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram60_run0 0 0 4 7 (-110729809733632) false).map Grid.toRows)
private def box26356_15_gram60_left : Option (Grid 12) := box26356_15_gram60_leftRows.map Grid.ofRows
private theorem box26356_15_gram60_left_eq : splitChild? row26356Orientation.signs box26356_15_gram60_run0 0 0 4 7 (-110729809733632) false = box26356_15_gram60_left := by decide +kernel

private def box26356_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_15_gram60_run0 0 0 4 7 (-110729809733632) true).map Grid.toRows)
private def box26356_15_gram60_right : Option (Grid 12) := box26356_15_gram60_rightRows.map Grid.ofRows
private theorem box26356_15_gram60_right_eq : splitChild? row26356Orientation.signs box26356_15_gram60_run0 0 0 4 7 (-110729809733632) true = box26356_15_gram60_right := by decide +kernel

private def box26356_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram60_left.bind (run row26356Orientation.signs 7 0xb781b74171b8b195b78491747140))).map Grid.toRows)
private def box26356_15_gram61_run0 : Option (Grid 12) := box26356_15_gram61_run0Rows.map Grid.ofRows
private theorem box26356_15_gram61_run0_eq : (box26356_15_gram60_left.bind (run row26356Orientation.signs 7 0xb781b74171b8b195b78491747140)) = box26356_15_gram61_run0 := by decide +kernel

private theorem box26356_15_gram61_run : box26356_15_gram60_left.bind (run row26356Orientation.signs 7 0xb781b74171b8b195b78491747140) = box26356_15_gram61_run0 :=
  box26356_15_gram61_run0_eq

def box26356_15_gram61 : Tree 12 := .close 7 0xb781b74171b8b195b78491747140
private theorem box26356_15_gram61_checked : box26356_15_gram61.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram60_left = true :=
  Tree.checkToFrom_close_eq box26356_15_gram61_run (by decide +kernel)

private def box26356_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram60_right.bind (run row26356Orientation.signs 8 0xb781b74171b8b195b574917454717140))).map Grid.toRows)
private def box26356_15_gram62_run0 : Option (Grid 12) := box26356_15_gram62_run0Rows.map Grid.ofRows
private theorem box26356_15_gram62_run0_eq : (box26356_15_gram60_right.bind (run row26356Orientation.signs 8 0xb781b74171b8b195b574917454717140)) = box26356_15_gram62_run0 := by decide +kernel

private theorem box26356_15_gram62_run : box26356_15_gram60_right.bind (run row26356Orientation.signs 8 0xb781b74171b8b195b574917454717140) = box26356_15_gram62_run0 :=
  box26356_15_gram62_run0_eq

def box26356_15_gram62 : Tree 12 := .close 8 0xb781b74171b8b195b574917454717140
private theorem box26356_15_gram62_checked : box26356_15_gram62.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram60_right = true :=
  Tree.checkToFrom_close_eq box26356_15_gram62_run (by decide +kernel)

def box26356_15_gram60 : Tree 12 := .split 22 0xb58785b9987585b998759841917491646140b1879674b5746072857154717130762060727640734076207320 4 7 (-110729809733632) box26356_15_gram61 box26356_15_gram62
private theorem box26356_15_gram60_checked : box26356_15_gram60.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box26356_15_gram60_run box26356_15_gram60_left_eq box26356_15_gram60_right_eq box26356_15_gram61_checked box26356_15_gram62_checked

def box26356_15_gram56 : Tree 12 := .split 6 0x85415497b784607284717640 0 7 (198459952293449) box26356_15_gram57 box26356_15_gram60
private theorem box26356_15_gram56_checked : box26356_15_gram56.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram55_left = true :=
  Tree.checkToFrom_split_eq box26356_15_gram56_run box26356_15_gram56_left_eq box26356_15_gram56_right_eq box26356_15_gram57_checked box26356_15_gram60_checked

private def box26356_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram55_right.bind (run row26356Orientation.signs 18 0xb781b74171b8b187b195b574b78373b8b387b395b574b754915453415497547173407140))).map Grid.toRows)
private def box26356_15_gram63_run0 : Option (Grid 12) := box26356_15_gram63_run0Rows.map Grid.ofRows
private theorem box26356_15_gram63_run0_eq : (box26356_15_gram55_right.bind (run row26356Orientation.signs 18 0xb781b74171b8b187b195b574b78373b8b387b395b574b754915453415497547173407140)) = box26356_15_gram63_run0 := by decide +kernel

private theorem box26356_15_gram63_run : box26356_15_gram55_right.bind (run row26356Orientation.signs 18 0xb781b74171b8b187b195b574b78373b8b387b395b574b754915453415497547173407140) = box26356_15_gram63_run0 :=
  box26356_15_gram63_run0_eq

def box26356_15_gram63 : Tree 12 := .close 18 0xb781b74171b8b187b195b574b78373b8b387b395b574b754915453415497547173407140
private theorem box26356_15_gram63_checked : box26356_15_gram63.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box26356_15_gram63_run (by decide +kernel)

def box26356_15_gram55 : Tree 12 := .split 3 0x713073407320 4 7 (-99733248854098) box26356_15_gram56 box26356_15_gram63
private theorem box26356_15_gram55_checked : box26356_15_gram55.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box26356_15_gram55_run box26356_15_gram55_left_eq box26356_15_gram55_right_eq box26356_15_gram56_checked box26356_15_gram63_checked

def box26356_15_gram47 : Tree 12 := .split 0 0x0 0 7 (187221046937459) box26356_15_gram48 box26356_15_gram55
private theorem box26356_15_gram47_checked : box26356_15_gram47.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box26356_15_gram47_run box26356_15_gram47_left_eq box26356_15_gram47_right_eq box26356_15_gram48_checked box26356_15_gram55_checked

private def box26356_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_15_gram46_right.bind (run row26356Orientation.signs 29 0x7130731071b8b195b574b754735491547154718391535341547074507540541073b85497b395b794b57450745341754071305410507450415497))).map Grid.toRows)
private def box26356_15_gram64_run0 : Option (Grid 12) := box26356_15_gram64_run0Rows.map Grid.ofRows
private theorem box26356_15_gram64_run0_eq : (box26356_15_gram46_right.bind (run row26356Orientation.signs 29 0x7130731071b8b195b574b754735491547154718391535341547074507540541073b85497b395b794b57450745341754071305410507450415497)) = box26356_15_gram64_run0 := by decide +kernel

private theorem box26356_15_gram64_run : box26356_15_gram46_right.bind (run row26356Orientation.signs 29 0x7130731071b8b195b574b754735491547154718391535341547074507540541073b85497b395b794b57450745341754071305410507450415497) = box26356_15_gram64_run0 :=
  box26356_15_gram64_run0_eq

def box26356_15_gram64 : Tree 12 := .close 29 0x7130731071b8b195b574b754735491547154718391535341547074507540541073b85497b395b794b57450745341754071305410507450415497
private theorem box26356_15_gram64_checked : box26356_15_gram64.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box26356_15_gram64_run (by decide +kernel)

def box26356_15_gram46 : Tree 12 := .split 1 0x7320 4 7 (-77740127095029) box26356_15_gram47 box26356_15_gram64
private theorem box26356_15_gram46_checked : box26356_15_gram46.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box26356_15_gram46_run box26356_15_gram46_left_eq box26356_15_gram46_right_eq box26356_15_gram47_checked box26356_15_gram64_checked

def box26356_15_gram40 : Tree 12 := .split 0 0x0 0 7 (164743236225479) box26356_15_gram41 box26356_15_gram46
private theorem box26356_15_gram40_checked : box26356_15_gram40.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box26356_15_gram40_run box26356_15_gram40_left_eq box26356_15_gram40_right_eq box26356_15_gram41_checked box26356_15_gram46_checked

def box26356_15_gram8 : Tree 12 := .split 0 0x0 4 7 (-121726370613166) box26356_15_gram9 box26356_15_gram40
theorem box26356_15_gram8_checked : box26356_15_gram8.checkToFrom row26356Orientation.signs (fun _ => false) box26356_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box26356_15_gram8_run box26356_15_gram8_left_eq box26356_15_gram8_right_eq box26356_15_gram9_checked box26356_15_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
