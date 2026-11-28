module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box02.Bounds

/-! # Gram checks for row 27785 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27785_2_gram12_run : box27785_2_gram0_right.bind (run row27785Orientation.signs 0 0x0) = box27785_2_gram0_right :=
  run_from_zero row27785Orientation.signs 0 box27785_2_gram0_right

private def box27785_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram0_right 0 0 3 4 (123574500143394) false).map Grid.toRows)
private def box27785_2_gram12_left : Option (Grid 12) := box27785_2_gram12_leftRows.map Grid.ofRows
private theorem box27785_2_gram12_left_eq : splitChild? row27785Orientation.signs box27785_2_gram0_right 0 0 3 4 (123574500143394) false = box27785_2_gram12_left := by decide +kernel

private def box27785_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram0_right 0 0 3 4 (123574500143394) true).map Grid.toRows)
private def box27785_2_gram12_right : Option (Grid 12) := box27785_2_gram12_rightRows.map Grid.ofRows
private theorem box27785_2_gram12_right_eq : splitChild? row27785Orientation.signs box27785_2_gram0_right 0 0 3 4 (123574500143394) true = box27785_2_gram12_right := by decide +kernel

private def box27785_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram12_left.bind (run row27785Orientation.signs 1 0x5431))).map Grid.toRows)
private def box27785_2_gram13_run0 : Option (Grid 12) := box27785_2_gram13_run0Rows.map Grid.ofRows
private theorem box27785_2_gram13_run0_eq : (box27785_2_gram12_left.bind (run row27785Orientation.signs 1 0x5431)) = box27785_2_gram13_run0 := by decide +kernel

private theorem box27785_2_gram13_run : box27785_2_gram12_left.bind (run row27785Orientation.signs 1 0x5431) = box27785_2_gram13_run0 :=
  box27785_2_gram13_run0_eq

private def box27785_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram13_run0 0 0 4 8 (-61023504028104) false).map Grid.toRows)
private def box27785_2_gram13_left : Option (Grid 12) := box27785_2_gram13_leftRows.map Grid.ofRows
private theorem box27785_2_gram13_left_eq : splitChild? row27785Orientation.signs box27785_2_gram13_run0 0 0 4 8 (-61023504028104) false = box27785_2_gram13_left := by decide +kernel

private def box27785_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram13_run0 0 0 4 8 (-61023504028104) true).map Grid.toRows)
private def box27785_2_gram13_right : Option (Grid 12) := box27785_2_gram13_rightRows.map Grid.ofRows
private theorem box27785_2_gram13_right_eq : splitChild? row27785Orientation.signs box27785_2_gram13_run0 0 0 4 8 (-61023504028104) true = box27785_2_gram13_right := by decide +kernel

private def box27785_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram13_left.bind (run row27785Orientation.signs 1 0xa784))).map Grid.toRows)
private def box27785_2_gram14_run0 : Option (Grid 12) := box27785_2_gram14_run0Rows.map Grid.ofRows
private theorem box27785_2_gram14_run0_eq : (box27785_2_gram13_left.bind (run row27785Orientation.signs 1 0xa784)) = box27785_2_gram14_run0 := by decide +kernel

private theorem box27785_2_gram14_run : box27785_2_gram13_left.bind (run row27785Orientation.signs 1 0xa784) = box27785_2_gram14_run0 :=
  box27785_2_gram14_run0_eq

private def box27785_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram14_run0 0 0 3 4 (82913654785435) false).map Grid.toRows)
private def box27785_2_gram14_left : Option (Grid 12) := box27785_2_gram14_leftRows.map Grid.ofRows
private theorem box27785_2_gram14_left_eq : splitChild? row27785Orientation.signs box27785_2_gram14_run0 0 0 3 4 (82913654785435) false = box27785_2_gram14_left := by decide +kernel

private def box27785_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram14_run0 0 0 3 4 (82913654785435) true).map Grid.toRows)
private def box27785_2_gram14_right : Option (Grid 12) := box27785_2_gram14_rightRows.map Grid.ofRows
private theorem box27785_2_gram14_right_eq : splitChild? row27785Orientation.signs box27785_2_gram14_run0 0 0 3 4 (82913654785435) true = box27785_2_gram14_right := by decide +kernel

private def box27785_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram14_left.bind (run row27785Orientation.signs 32 0x5174715252717521215052b6b593b2715271218082705210b39898a580a470a495a3b19398538043954150314031a940b398985385439143a0434351a0519541534185a475a471a4a15454a39143504354314031))).map Grid.toRows)
private def box27785_2_gram15_run0 : Option (Grid 12) := box27785_2_gram15_run0Rows.map Grid.ofRows
private theorem box27785_2_gram15_run0_eq : (box27785_2_gram14_left.bind (run row27785Orientation.signs 32 0x5174715252717521215052b6b593b2715271218082705210b39898a580a470a495a3b19398538043954150314031a940b398985385439143a0434351a0519541534185a475a471a4a15454a39143504354314031)) = box27785_2_gram15_run0 := by decide +kernel

private def box27785_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram15_run0.bind (run row27785Orientation.signs 10 0x5174715252717521215052b6b593b27152712180))).map Grid.toRows)
private def box27785_2_gram15_run32 : Option (Grid 12) := box27785_2_gram15_run32Rows.map Grid.ofRows
private theorem box27785_2_gram15_run32_eq : (box27785_2_gram15_run0.bind (run row27785Orientation.signs 10 0x5174715252717521215052b6b593b27152712180)) = box27785_2_gram15_run32 := by decide +kernel

private theorem box27785_2_gram15_run : box27785_2_gram14_left.bind (run row27785Orientation.signs 42 0x5174715252717521215052b6b593b2715271218082705210b39898a580a470a495a3b19398538043954150314031a940b398985385439143a0434351a0519541534185a475a471a4a15454a39143504354314031) = box27785_2_gram15_run32 :=
  run_from_eq row27785Orientation.signs 32 10 0x5174715252717521215052b6b593b2715271218082705210b39898a580a470a495a3b19398538043954150314031a940b398985385439143a0434351a0519541534185a475a471a4a15454a39143504354314031 box27785_2_gram15_run0_eq (box27785_2_gram15_run32_eq)

def box27785_2_gram15 : Tree 12 := .close 42 0x5174715252717521215052b6b593b2715271218082705210b39898a580a470a495a3b19398538043954150314031a940b398985385439143a0434351a0519541534185a475a471a4a15454a39143504354314031
private theorem box27785_2_gram15_checked : box27785_2_gram15.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box27785_2_gram15_run (by decide +kernel)

private def box27785_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram14_right.bind (run row27785Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27785_2_gram16_run0 : Option (Grid 12) := box27785_2_gram16_run0Rows.map Grid.ofRows
private theorem box27785_2_gram16_run0_eq : (box27785_2_gram14_right.bind (run row27785Orientation.signs 1 0xb384)) = box27785_2_gram16_run0 := by decide +kernel

private theorem box27785_2_gram16_run : box27785_2_gram14_right.bind (run row27785Orientation.signs 1 0xb384) = box27785_2_gram16_run0 :=
  box27785_2_gram16_run0_eq

private def box27785_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram16_run0 0 0 4 8 (-83658491080213) false).map Grid.toRows)
private def box27785_2_gram16_left : Option (Grid 12) := box27785_2_gram16_leftRows.map Grid.ofRows
private theorem box27785_2_gram16_left_eq : splitChild? row27785Orientation.signs box27785_2_gram16_run0 0 0 4 8 (-83658491080213) false = box27785_2_gram16_left := by decide +kernel

private def box27785_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram16_run0 0 0 4 8 (-83658491080213) true).map Grid.toRows)
private def box27785_2_gram16_right : Option (Grid 12) := box27785_2_gram16_rightRows.map Grid.ofRows
private theorem box27785_2_gram16_right_eq : splitChild? row27785Orientation.signs box27785_2_gram16_run0 0 0 4 8 (-83658491080213) true = box27785_2_gram16_right := by decide +kernel

private def box27785_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram16_left.bind (run row27785Orientation.signs 4 0xa184a187a784b384))).map Grid.toRows)
private def box27785_2_gram17_run0 : Option (Grid 12) := box27785_2_gram17_run0Rows.map Grid.ofRows
private theorem box27785_2_gram17_run0_eq : (box27785_2_gram16_left.bind (run row27785Orientation.signs 4 0xa184a187a784b384)) = box27785_2_gram17_run0 := by decide +kernel

private theorem box27785_2_gram17_run : box27785_2_gram16_left.bind (run row27785Orientation.signs 4 0xa184a187a784b384) = box27785_2_gram17_run0 :=
  box27785_2_gram17_run0_eq

private def box27785_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram17_run0 0 0 3 4 (103244077464414) false).map Grid.toRows)
private def box27785_2_gram17_left : Option (Grid 12) := box27785_2_gram17_leftRows.map Grid.ofRows
private theorem box27785_2_gram17_left_eq : splitChild? row27785Orientation.signs box27785_2_gram17_run0 0 0 3 4 (103244077464414) false = box27785_2_gram17_left := by decide +kernel

private def box27785_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram17_run0 0 0 3 4 (103244077464414) true).map Grid.toRows)
private def box27785_2_gram17_right : Option (Grid 12) := box27785_2_gram17_rightRows.map Grid.ofRows
private theorem box27785_2_gram17_right_eq : splitChild? row27785Orientation.signs box27785_2_gram17_run0 0 0 3 4 (103244077464414) true = box27785_2_gram17_right := by decide +kernel

private def box27785_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram17_left.bind (run row27785Orientation.signs 8 0xb193b0839143a0439043a04154314031))).map Grid.toRows)
private def box27785_2_gram18_run0 : Option (Grid 12) := box27785_2_gram18_run0Rows.map Grid.ofRows
private theorem box27785_2_gram18_run0_eq : (box27785_2_gram17_left.bind (run row27785Orientation.signs 8 0xb193b0839143a0439043a04154314031)) = box27785_2_gram18_run0 := by decide +kernel

private theorem box27785_2_gram18_run : box27785_2_gram17_left.bind (run row27785Orientation.signs 8 0xb193b0839143a0439043a04154314031) = box27785_2_gram18_run0 :=
  box27785_2_gram18_run0_eq

private def box27785_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram18_run0 0 0 4 8 (-94975984606267) false).map Grid.toRows)
private def box27785_2_gram18_left : Option (Grid 12) := box27785_2_gram18_leftRows.map Grid.ofRows
private theorem box27785_2_gram18_left_eq : splitChild? row27785Orientation.signs box27785_2_gram18_run0 0 0 4 8 (-94975984606267) false = box27785_2_gram18_left := by decide +kernel

private def box27785_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram18_run0 0 0 4 8 (-94975984606267) true).map Grid.toRows)
private def box27785_2_gram18_right : Option (Grid 12) := box27785_2_gram18_rightRows.map Grid.ofRows
private theorem box27785_2_gram18_right_eq : splitChild? row27785Orientation.signs box27785_2_gram18_run0 0 0 4 8 (-94975984606267) true = box27785_2_gram18_right := by decide +kernel

private def box27785_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram18_left.bind (run row27785Orientation.signs 32 0xa27442a3a273a2533240a3b842b752b6ba74a2745273b571b27142b0b4902130b7a8ba84ba74b193b072b781b490327075a473a471a470a4a784b384b184a184b084b0438043b481))).map Grid.toRows)
private def box27785_2_gram19_run0 : Option (Grid 12) := box27785_2_gram19_run0Rows.map Grid.ofRows
private theorem box27785_2_gram19_run0_eq : (box27785_2_gram18_left.bind (run row27785Orientation.signs 32 0xa27442a3a273a2533240a3b842b752b6ba74a2745273b571b27142b0b4902130b7a8ba84ba74b193b072b781b490327075a473a471a470a4a784b384b184a184b084b0438043b481)) = box27785_2_gram19_run0 := by decide +kernel

private def box27785_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram19_run0.bind (run row27785Orientation.signs 4 0xa27442a3a273a253))).map Grid.toRows)
private def box27785_2_gram19_run32 : Option (Grid 12) := box27785_2_gram19_run32Rows.map Grid.ofRows
private theorem box27785_2_gram19_run32_eq : (box27785_2_gram19_run0.bind (run row27785Orientation.signs 4 0xa27442a3a273a253)) = box27785_2_gram19_run32 := by decide +kernel

private theorem box27785_2_gram19_run : box27785_2_gram18_left.bind (run row27785Orientation.signs 36 0xa27442a3a273a2533240a3b842b752b6ba74a2745273b571b27142b0b4902130b7a8ba84ba74b193b072b781b490327075a473a471a470a4a784b384b184a184b084b0438043b481) = box27785_2_gram19_run32 :=
  run_from_eq row27785Orientation.signs 32 4 0xa27442a3a273a2533240a3b842b752b6ba74a2745273b571b27142b0b4902130b7a8ba84ba74b193b072b781b490327075a473a471a470a4a784b384b184a184b084b0438043b481 box27785_2_gram19_run0_eq (box27785_2_gram19_run32_eq)

def box27785_2_gram19 : Tree 12 := .close 36 0xa27442a3a273a2533240a3b842b752b6ba74a2745273b571b27142b0b4902130b7a8ba84ba74b193b072b781b490327075a473a471a470a4a784b384b184a184b084b0438043b481
private theorem box27785_2_gram19_checked : box27785_2_gram19.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box27785_2_gram19_run (by decide +kernel)

private def box27785_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram18_right.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b4b064b083b0726072756276b1b781648186717621b49064b752b6617575a480a470a454a381935273984376b2b072b781b571b271a051218082703270984061a575a473a471a470a450a4a784a3847384b184a184a084b08381438043))).map Grid.toRows)
private def box27785_2_gram20_run0 : Option (Grid 12) := box27785_2_gram20_run0Rows.map Grid.ofRows
private theorem box27785_2_gram20_run0_eq : (box27785_2_gram18_right.bind (run row27785Orientation.signs 32 0x10b6b176b076617560b4b064b083b0726072756276b1b781648186717621b49064b752b6617575a480a470a454a381935273984376b2b072b781b571b271a051218082703270984061a575a473a471a470a450a4a784a3847384b184a184a084b08381438043)) = box27785_2_gram20_run0 := by decide +kernel

private def box27785_2_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram20_run0.bind (run row27785Orientation.signs 19 0x10b6b176b076617560b4b064b083b0726072756276b1b781648186717621b49064b752b66175))).map Grid.toRows)
private def box27785_2_gram20_run32 : Option (Grid 12) := box27785_2_gram20_run32Rows.map Grid.ofRows
private theorem box27785_2_gram20_run32_eq : (box27785_2_gram20_run0.bind (run row27785Orientation.signs 19 0x10b6b176b076617560b4b064b083b0726072756276b1b781648186717621b49064b752b66175)) = box27785_2_gram20_run32 := by decide +kernel

private theorem box27785_2_gram20_run : box27785_2_gram18_right.bind (run row27785Orientation.signs 51 0x10b6b176b076617560b4b064b083b0726072756276b1b781648186717621b49064b752b6617575a480a470a454a381935273984376b2b072b781b571b271a051218082703270984061a575a473a471a470a450a4a784a3847384b184a184a084b08381438043) = box27785_2_gram20_run32 :=
  run_from_eq row27785Orientation.signs 32 19 0x10b6b176b076617560b4b064b083b0726072756276b1b781648186717621b49064b752b6617575a480a470a454a381935273984376b2b072b781b571b271a051218082703270984061a575a473a471a470a450a4a784a3847384b184a184a084b08381438043 box27785_2_gram20_run0_eq (box27785_2_gram20_run32_eq)

def box27785_2_gram20 : Tree 12 := .close 51 0x10b6b176b076617560b4b064b083b0726072756276b1b781648186717621b49064b752b6617575a480a470a454a381935273984376b2b072b781b571b271a051218082703270984061a575a473a471a470a450a4a784a3847384b184a184a084b08381438043
private theorem box27785_2_gram20_checked : box27785_2_gram20.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box27785_2_gram20_run (by decide +kernel)

def box27785_2_gram18 : Tree 12 := .split 8 0xb193b0839143a0439043a04154314031 4 8 (-94975984606267) box27785_2_gram19 box27785_2_gram20
private theorem box27785_2_gram18_checked : box27785_2_gram18.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box27785_2_gram18_run box27785_2_gram18_left_eq box27785_2_gram18_right_eq box27785_2_gram19_checked box27785_2_gram20_checked

private def box27785_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram17_right.bind (run row27785Orientation.signs 20 0x64b754a3a3b8b7a8ba74b490ba40b193b083b043b384a084b483b0839143a04390438043a0414031))).map Grid.toRows)
private def box27785_2_gram21_run0 : Option (Grid 12) := box27785_2_gram21_run0Rows.map Grid.ofRows
private theorem box27785_2_gram21_run0_eq : (box27785_2_gram17_right.bind (run row27785Orientation.signs 20 0x64b754a3a3b8b7a8ba74b490ba40b193b083b043b384a084b483b0839143a04390438043a0414031)) = box27785_2_gram21_run0 := by decide +kernel

private theorem box27785_2_gram21_run : box27785_2_gram17_right.bind (run row27785Orientation.signs 20 0x64b754a3a3b8b7a8ba74b490ba40b193b083b043b384a084b483b0839143a04390438043a0414031) = box27785_2_gram21_run0 :=
  box27785_2_gram21_run0_eq

private def box27785_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram21_run0 0 0 4 8 (-94975984606267) false).map Grid.toRows)
private def box27785_2_gram21_left : Option (Grid 12) := box27785_2_gram21_leftRows.map Grid.ofRows
private theorem box27785_2_gram21_left_eq : splitChild? row27785Orientation.signs box27785_2_gram21_run0 0 0 4 8 (-94975984606267) false = box27785_2_gram21_left := by decide +kernel

private def box27785_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram21_run0 0 0 4 8 (-94975984606267) true).map Grid.toRows)
private def box27785_2_gram21_right : Option (Grid 12) := box27785_2_gram21_rightRows.map Grid.ofRows
private theorem box27785_2_gram21_right_eq : splitChild? row27785Orientation.signs box27785_2_gram21_run0 0 0 4 8 (-94975984606267) true = box27785_2_gram21_right := by decide +kernel

private def box27785_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram21_left.bind (run row27785Orientation.signs 21 0x7062765161b775b660b475a3b19376b2b571b270b7a875a471a470a4a784b3847384a184b084a0848043))).map Grid.toRows)
private def box27785_2_gram22_run0 : Option (Grid 12) := box27785_2_gram22_run0Rows.map Grid.ofRows
private theorem box27785_2_gram22_run0_eq : (box27785_2_gram21_left.bind (run row27785Orientation.signs 21 0x7062765161b775b660b475a3b19376b2b571b270b7a875a471a470a4a784b3847384a184b084a0848043)) = box27785_2_gram22_run0 := by decide +kernel

private theorem box27785_2_gram22_run : box27785_2_gram21_left.bind (run row27785Orientation.signs 21 0x7062765161b775b660b475a3b19376b2b571b270b7a875a471a470a4a784b3847384a184b084a0848043) = box27785_2_gram22_run0 :=
  box27785_2_gram22_run0_eq

def box27785_2_gram22 : Tree 12 := .close 21 0x7062765161b775b660b475a3b19376b2b571b270b7a875a471a470a4a784b3847384a184b084a0848043
private theorem box27785_2_gram22_checked : box27785_2_gram22.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box27785_2_gram22_run (by decide +kernel)

private def box27785_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram21_right.bind (run row27785Orientation.signs 32 0x725175212130321021b752b6b26575a352a3a273a2537532b571b2403240a3b8b7a842b7428775b652b6b27676b2b5718271b490ba40b2402130b7a882b742b771a4a1935273b0723270ba40a940b7a8a28775a470a4a7847384a084))).map Grid.toRows)
private def box27785_2_gram23_run0 : Option (Grid 12) := box27785_2_gram23_run0Rows.map Grid.ofRows
private theorem box27785_2_gram23_run0_eq : (box27785_2_gram21_right.bind (run row27785Orientation.signs 32 0x725175212130321021b752b6b26575a352a3a273a2537532b571b2403240a3b8b7a842b7428775b652b6b27676b2b5718271b490ba40b2402130b7a882b742b771a4a1935273b0723270ba40a940b7a8a28775a470a4a7847384a084)) = box27785_2_gram23_run0 := by decide +kernel

private def box27785_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram23_run0.bind (run row27785Orientation.signs 14 0x725175212130321021b752b6b26575a352a3a273a2537532b571b240))).map Grid.toRows)
private def box27785_2_gram23_run32 : Option (Grid 12) := box27785_2_gram23_run32Rows.map Grid.ofRows
private theorem box27785_2_gram23_run32_eq : (box27785_2_gram23_run0.bind (run row27785Orientation.signs 14 0x725175212130321021b752b6b26575a352a3a273a2537532b571b240)) = box27785_2_gram23_run32 := by decide +kernel

private theorem box27785_2_gram23_run : box27785_2_gram21_right.bind (run row27785Orientation.signs 46 0x725175212130321021b752b6b26575a352a3a273a2537532b571b2403240a3b8b7a842b7428775b652b6b27676b2b5718271b490ba40b2402130b7a882b742b771a4a1935273b0723270ba40a940b7a8a28775a470a4a7847384a084) = box27785_2_gram23_run32 :=
  run_from_eq row27785Orientation.signs 32 14 0x725175212130321021b752b6b26575a352a3a273a2537532b571b2403240a3b8b7a842b7428775b652b6b27676b2b5718271b490ba40b2402130b7a882b742b771a4a1935273b0723270ba40a940b7a8a28775a470a4a7847384a084 box27785_2_gram23_run0_eq (box27785_2_gram23_run32_eq)

def box27785_2_gram23 : Tree 12 := .close 46 0x725175212130321021b752b6b26575a352a3a273a2537532b571b2403240a3b8b7a842b7428775b652b6b27676b2b5718271b490ba40b2402130b7a882b742b771a4a1935273b0723270ba40a940b7a8a28775a470a4a7847384a084
private theorem box27785_2_gram23_checked : box27785_2_gram23.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box27785_2_gram23_run (by decide +kernel)

def box27785_2_gram21 : Tree 12 := .split 20 0x64b754a3a3b8b7a8ba74b490ba40b193b083b043b384a084b483b0839143a04390438043a0414031 4 8 (-94975984606267) box27785_2_gram22 box27785_2_gram23
private theorem box27785_2_gram21_checked : box27785_2_gram21.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box27785_2_gram21_run box27785_2_gram21_left_eq box27785_2_gram21_right_eq box27785_2_gram22_checked box27785_2_gram23_checked

def box27785_2_gram17 : Tree 12 := .split 4 0xa184a187a784b384 3 4 (103244077464414) box27785_2_gram18 box27785_2_gram21
private theorem box27785_2_gram17_checked : box27785_2_gram17.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box27785_2_gram17_run box27785_2_gram17_left_eq box27785_2_gram17_right_eq box27785_2_gram18_checked box27785_2_gram21_checked

private def box27785_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram16_right.bind (run row27785Orientation.signs 3 0xa184a187a784))).map Grid.toRows)
private def box27785_2_gram24_run0 : Option (Grid 12) := box27785_2_gram24_run0Rows.map Grid.ofRows
private theorem box27785_2_gram24_run0_eq : (box27785_2_gram16_right.bind (run row27785Orientation.signs 3 0xa184a187a784)) = box27785_2_gram24_run0 := by decide +kernel

private theorem box27785_2_gram24_run : box27785_2_gram16_right.bind (run row27785Orientation.signs 3 0xa184a187a784) = box27785_2_gram24_run0 :=
  box27785_2_gram24_run0_eq

private def box27785_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram24_run0 0 0 3 4 (103244077464414) false).map Grid.toRows)
private def box27785_2_gram24_left : Option (Grid 12) := box27785_2_gram24_leftRows.map Grid.ofRows
private theorem box27785_2_gram24_left_eq : splitChild? row27785Orientation.signs box27785_2_gram24_run0 0 0 3 4 (103244077464414) false = box27785_2_gram24_left := by decide +kernel

private def box27785_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram24_run0 0 0 3 4 (103244077464414) true).map Grid.toRows)
private def box27785_2_gram24_right : Option (Grid 12) := box27785_2_gram24_rightRows.map Grid.ofRows
private theorem box27785_2_gram24_right_eq : splitChild? row27785Orientation.signs box27785_2_gram24_run0 0 0 3 4 (103244077464414) true = box27785_2_gram24_right := by decide +kernel

private def box27785_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram24_left.bind (run row27785Orientation.signs 18 0x827195415341218082712180827070a4a08454a3b19391438143a0438043a04154314031))).map Grid.toRows)
private def box27785_2_gram25_run0 : Option (Grid 12) := box27785_2_gram25_run0Rows.map Grid.ofRows
private theorem box27785_2_gram25_run0_eq : (box27785_2_gram24_left.bind (run row27785Orientation.signs 18 0x827195415341218082712180827070a4a08454a3b19391438143a0438043a04154314031)) = box27785_2_gram25_run0 := by decide +kernel

private theorem box27785_2_gram25_run : box27785_2_gram24_left.bind (run row27785Orientation.signs 18 0x827195415341218082712180827070a4a08454a3b19391438143a0438043a04154314031) = box27785_2_gram25_run0 :=
  box27785_2_gram25_run0_eq

private def box27785_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram25_run0 0 0 4 8 (-72340997554159) false).map Grid.toRows)
private def box27785_2_gram25_left : Option (Grid 12) := box27785_2_gram25_leftRows.map Grid.ofRows
private theorem box27785_2_gram25_left_eq : splitChild? row27785Orientation.signs box27785_2_gram25_run0 0 0 4 8 (-72340997554159) false = box27785_2_gram25_left := by decide +kernel

private def box27785_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram25_run0 0 0 4 8 (-72340997554159) true).map Grid.toRows)
private def box27785_2_gram25_right : Option (Grid 12) := box27785_2_gram25_rightRows.map Grid.ofRows
private theorem box27785_2_gram25_right_eq : splitChild? row27785Orientation.signs box27785_2_gram25_run0 0 0 4 8 (-72340997554159) true = box27785_2_gram25_right := by decide +kernel

private def box27785_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram25_left.bind (run row27785Orientation.signs 24 0x752152b621b6617575a454a3b593b19376b2b781b2818271218061a571a4a784b384a384b184a1848193984380439840))).map Grid.toRows)
private def box27785_2_gram26_run0 : Option (Grid 12) := box27785_2_gram26_run0Rows.map Grid.ofRows
private theorem box27785_2_gram26_run0_eq : (box27785_2_gram25_left.bind (run row27785Orientation.signs 24 0x752152b621b6617575a454a3b593b19376b2b781b2818271218061a571a4a784b384a384b184a1848193984380439840)) = box27785_2_gram26_run0 := by decide +kernel

private theorem box27785_2_gram26_run : box27785_2_gram25_left.bind (run row27785Orientation.signs 24 0x752152b621b6617575a454a3b593b19376b2b781b2818271218061a571a4a784b384a384b184a1848193984380439840) = box27785_2_gram26_run0 :=
  box27785_2_gram26_run0_eq

def box27785_2_gram26 : Tree 12 := .close 24 0x752152b621b6617575a454a3b593b19376b2b781b2818271218061a571a4a784b384a384b184a1848193984380439840
private theorem box27785_2_gram26_checked : box27785_2_gram26.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box27785_2_gram26_run (by decide +kernel)

private def box27785_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram25_right.bind (run row27785Orientation.signs 20 0x21b6617575a454a3b193b281827176212180b39861a571a4a784a384b184a1848193984380439840))).map Grid.toRows)
private def box27785_2_gram27_run0 : Option (Grid 12) := box27785_2_gram27_run0Rows.map Grid.ofRows
private theorem box27785_2_gram27_run0_eq : (box27785_2_gram25_right.bind (run row27785Orientation.signs 20 0x21b6617575a454a3b193b281827176212180b39861a571a4a784a384b184a1848193984380439840)) = box27785_2_gram27_run0 := by decide +kernel

private theorem box27785_2_gram27_run : box27785_2_gram25_right.bind (run row27785Orientation.signs 20 0x21b6617575a454a3b193b281827176212180b39861a571a4a784a384b184a1848193984380439840) = box27785_2_gram27_run0 :=
  box27785_2_gram27_run0_eq

def box27785_2_gram27 : Tree 12 := .close 20 0x21b6617575a454a3b193b281827176212180b39861a571a4a784a384b184a1848193984380439840
private theorem box27785_2_gram27_checked : box27785_2_gram27.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box27785_2_gram27_run (by decide +kernel)

def box27785_2_gram25 : Tree 12 := .split 18 0x827195415341218082712180827070a4a08454a3b19391438143a0438043a04154314031 4 8 (-72340997554159) box27785_2_gram26 box27785_2_gram27
private theorem box27785_2_gram25_checked : box27785_2_gram25.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram24_left = true :=
  Tree.checkToFrom_split_eq box27785_2_gram25_run box27785_2_gram25_left_eq box27785_2_gram25_right_eq box27785_2_gram26_checked box27785_2_gram27_checked

private def box27785_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram24_right.bind (run row27785Orientation.signs 3 0x9043a0414031))).map Grid.toRows)
private def box27785_2_gram28_run0 : Option (Grid 12) := box27785_2_gram28_run0Rows.map Grid.ofRows
private theorem box27785_2_gram28_run0_eq : (box27785_2_gram24_right.bind (run row27785Orientation.signs 3 0x9043a0414031)) = box27785_2_gram28_run0 := by decide +kernel

private theorem box27785_2_gram28_run : box27785_2_gram24_right.bind (run row27785Orientation.signs 3 0x9043a0414031) = box27785_2_gram28_run0 :=
  box27785_2_gram28_run0_eq

private def box27785_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram28_run0 0 0 4 8 (-72340997554159) false).map Grid.toRows)
private def box27785_2_gram28_left : Option (Grid 12) := box27785_2_gram28_leftRows.map Grid.ofRows
private theorem box27785_2_gram28_left_eq : splitChild? row27785Orientation.signs box27785_2_gram28_run0 0 0 4 8 (-72340997554159) false = box27785_2_gram28_left := by decide +kernel

private def box27785_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram28_run0 0 0 4 8 (-72340997554159) true).map Grid.toRows)
private def box27785_2_gram28_right : Option (Grid 12) := box27785_2_gram28_rightRows.map Grid.ofRows
private theorem box27785_2_gram28_right_eq : splitChild? row27785Orientation.signs box27785_2_gram28_run0 0 0 4 8 (-72340997554159) true = box27785_2_gram28_right := by decide +kernel

private def box27785_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram28_left.bind (run row27785Orientation.signs 16 0xb7a8ba84ba7475a3b490a940a28775a4a784b3847384b184b084a084b0838043))).map Grid.toRows)
private def box27785_2_gram29_run0 : Option (Grid 12) := box27785_2_gram29_run0Rows.map Grid.ofRows
private theorem box27785_2_gram29_run0_eq : (box27785_2_gram28_left.bind (run row27785Orientation.signs 16 0xb7a8ba84ba7475a3b490a940a28775a4a784b3847384b184b084a084b0838043)) = box27785_2_gram29_run0 := by decide +kernel

private theorem box27785_2_gram29_run : box27785_2_gram28_left.bind (run row27785Orientation.signs 16 0xb7a8ba84ba7475a3b490a940a28775a4a784b3847384b184b084a084b0838043) = box27785_2_gram29_run0 :=
  box27785_2_gram29_run0_eq

private def box27785_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram29_run0 0 0 3 4 (113409288803904) false).map Grid.toRows)
private def box27785_2_gram29_left : Option (Grid 12) := box27785_2_gram29_leftRows.map Grid.ofRows
private theorem box27785_2_gram29_left_eq : splitChild? row27785Orientation.signs box27785_2_gram29_run0 0 0 3 4 (113409288803904) false = box27785_2_gram29_left := by decide +kernel

private def box27785_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram29_run0 0 0 3 4 (113409288803904) true).map Grid.toRows)
private def box27785_2_gram29_right : Option (Grid 12) := box27785_2_gram29_rightRows.map Grid.ofRows
private theorem box27785_2_gram29_right_eq : splitChild? row27785Orientation.signs box27785_2_gram29_run0 0 0 3 4 (113409288803904) true = box27785_2_gram29_right := by decide +kernel

private def box27785_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram29_left.bind (run row27785Orientation.signs 32 0x715275323270215052b675a471a47384a18454a352a3a1938193a2739843b571b271218082703270984075a473a471a470a450a4a384a08454a3b193a1939143804354314031))).map Grid.toRows)
private def box27785_2_gram30_run0 : Option (Grid 12) := box27785_2_gram30_run0Rows.map Grid.ofRows
private theorem box27785_2_gram30_run0_eq : (box27785_2_gram29_left.bind (run row27785Orientation.signs 32 0x715275323270215052b675a471a47384a18454a352a3a1938193a2739843b571b271218082703270984075a473a471a470a450a4a384a08454a3b193a1939143804354314031)) = box27785_2_gram30_run0 := by decide +kernel

private def box27785_2_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram30_run0.bind (run row27785Orientation.signs 3 0x715275323270))).map Grid.toRows)
private def box27785_2_gram30_run32 : Option (Grid 12) := box27785_2_gram30_run32Rows.map Grid.ofRows
private theorem box27785_2_gram30_run32_eq : (box27785_2_gram30_run0.bind (run row27785Orientation.signs 3 0x715275323270)) = box27785_2_gram30_run32 := by decide +kernel

private theorem box27785_2_gram30_run : box27785_2_gram29_left.bind (run row27785Orientation.signs 35 0x715275323270215052b675a471a47384a18454a352a3a1938193a2739843b571b271218082703270984075a473a471a470a450a4a384a08454a3b193a1939143804354314031) = box27785_2_gram30_run32 :=
  run_from_eq row27785Orientation.signs 32 3 0x715275323270215052b675a471a47384a18454a352a3a1938193a2739843b571b271218082703270984075a473a471a470a450a4a384a08454a3b193a1939143804354314031 box27785_2_gram30_run0_eq (box27785_2_gram30_run32_eq)

def box27785_2_gram30 : Tree 12 := .close 35 0x715275323270215052b675a471a47384a18454a352a3a1938193a2739843b571b271218082703270984075a473a471a470a450a4a384a08454a3b193a1939143804354314031
private theorem box27785_2_gram30_checked : box27785_2_gram30.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box27785_2_gram30_run (by decide +kernel)

private def box27785_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram29_right.bind (run row27785Orientation.signs 32 0x52b652a3a273a253b571b27132a0213052b6b193a273a2537532b57132a0a3b8b7a852b6b394ba84a2735273b571b490327071a470a47384b184b084a084b193a193819398439143b043a043904380434031))).map Grid.toRows)
private def box27785_2_gram31_run0 : Option (Grid 12) := box27785_2_gram31_run0Rows.map Grid.ofRows
private theorem box27785_2_gram31_run0_eq : (box27785_2_gram29_right.bind (run row27785Orientation.signs 32 0x52b652a3a273a253b571b27132a0213052b6b193a273a2537532b57132a0a3b8b7a852b6b394ba84a2735273b571b490327071a470a47384b184b084a084b193a193819398439143b043a043904380434031)) = box27785_2_gram31_run0 := by decide +kernel

private def box27785_2_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram31_run0.bind (run row27785Orientation.signs 9 0x52b652a3a273a253b571b27132a0213052b6))).map Grid.toRows)
private def box27785_2_gram31_run32 : Option (Grid 12) := box27785_2_gram31_run32Rows.map Grid.ofRows
private theorem box27785_2_gram31_run32_eq : (box27785_2_gram31_run0.bind (run row27785Orientation.signs 9 0x52b652a3a273a253b571b27132a0213052b6)) = box27785_2_gram31_run32 := by decide +kernel

private theorem box27785_2_gram31_run : box27785_2_gram29_right.bind (run row27785Orientation.signs 41 0x52b652a3a273a253b571b27132a0213052b6b193a273a2537532b57132a0a3b8b7a852b6b394ba84a2735273b571b490327071a470a47384b184b084a084b193a193819398439143b043a043904380434031) = box27785_2_gram31_run32 :=
  run_from_eq row27785Orientation.signs 32 9 0x52b652a3a273a253b571b27132a0213052b6b193a273a2537532b57132a0a3b8b7a852b6b394ba84a2735273b571b490327071a470a47384b184b084a084b193a193819398439143b043a043904380434031 box27785_2_gram31_run0_eq (box27785_2_gram31_run32_eq)

def box27785_2_gram31 : Tree 12 := .close 41 0x52b652a3a273a253b571b27132a0213052b6b193a273a2537532b57132a0a3b8b7a852b6b394ba84a2735273b571b490327071a470a47384b184b084a084b193a193819398439143b043a043904380434031
private theorem box27785_2_gram31_checked : box27785_2_gram31.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box27785_2_gram31_run (by decide +kernel)

def box27785_2_gram29 : Tree 12 := .split 16 0xb7a8ba84ba7475a3b490a940a28775a4a784b3847384b184b084a084b0838043 3 4 (113409288803904) box27785_2_gram30 box27785_2_gram31
private theorem box27785_2_gram29_checked : box27785_2_gram29.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram28_left = true :=
  Tree.checkToFrom_split_eq box27785_2_gram29_run box27785_2_gram29_left_eq box27785_2_gram29_right_eq box27785_2_gram30_checked box27785_2_gram31_checked

private def box27785_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram28_right.bind (run row27785Orientation.signs 8 0x984075a4a7847384b184a18481438043))).map Grid.toRows)
private def box27785_2_gram32_run0 : Option (Grid 12) := box27785_2_gram32_run0Rows.map Grid.ofRows
private theorem box27785_2_gram32_run0_eq : (box27785_2_gram28_right.bind (run row27785Orientation.signs 8 0x984075a4a7847384b184a18481438043)) = box27785_2_gram32_run0 := by decide +kernel

private theorem box27785_2_gram32_run : box27785_2_gram28_right.bind (run row27785Orientation.signs 8 0x984075a4a7847384b184a18481438043) = box27785_2_gram32_run0 :=
  box27785_2_gram32_run0_eq

private def box27785_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram32_run0 0 0 3 4 (113409288803904) false).map Grid.toRows)
private def box27785_2_gram32_left : Option (Grid 12) := box27785_2_gram32_leftRows.map Grid.ofRows
private theorem box27785_2_gram32_left_eq : splitChild? row27785Orientation.signs box27785_2_gram32_run0 0 0 3 4 (113409288803904) false = box27785_2_gram32_left := by decide +kernel

private def box27785_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram32_run0 0 0 3 4 (113409288803904) true).map Grid.toRows)
private def box27785_2_gram32_right : Option (Grid 12) := box27785_2_gram32_rightRows.map Grid.ofRows
private theorem box27785_2_gram32_right_eq : splitChild? row27785Orientation.signs box27785_2_gram32_run0 0 0 3 4 (113409288803904) true = box27785_2_gram32_right := by decide +kernel

private def box27785_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram32_left.bind (run row27785Orientation.signs 23 0x21b6617571a475a3a19376b2b27121808270b19861a573a471a470a4a3847384a084b193a1939843914381438043))).map Grid.toRows)
private def box27785_2_gram33_run0 : Option (Grid 12) := box27785_2_gram33_run0Rows.map Grid.ofRows
private theorem box27785_2_gram33_run0_eq : (box27785_2_gram32_left.bind (run row27785Orientation.signs 23 0x21b6617571a475a3a19376b2b27121808270b19861a573a471a470a4a3847384a084b193a1939843914381438043)) = box27785_2_gram33_run0 := by decide +kernel

private theorem box27785_2_gram33_run : box27785_2_gram32_left.bind (run row27785Orientation.signs 23 0x21b6617571a475a3a19376b2b27121808270b19861a573a471a470a4a3847384a084b193a1939843914381438043) = box27785_2_gram33_run0 :=
  box27785_2_gram33_run0_eq

def box27785_2_gram33 : Tree 12 := .close 23 0x21b6617571a475a3a19376b2b27121808270b19861a573a471a470a4a3847384a084b193a1939843914381438043
private theorem box27785_2_gram33_checked : box27785_2_gram33.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box27785_2_gram33_run (by decide +kernel)

private def box27785_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram32_right.bind (run row27785Orientation.signs 32 0xb265b27452a342a3a273a253b562b571b27132a0b490b7a852b675a352a3ba93b193a273b571b271218082703270ba40a940b398b198b09873a471a470a4a3847384b084a08475a3b193a1938193b08398439143a04390438043a3414031))).map Grid.toRows)
private def box27785_2_gram34_run0 : Option (Grid 12) := box27785_2_gram34_run0Rows.map Grid.ofRows
private theorem box27785_2_gram34_run0_eq : (box27785_2_gram32_right.bind (run row27785Orientation.signs 32 0xb265b27452a342a3a273a253b562b571b27132a0b490b7a852b675a352a3ba93b193a273b571b271218082703270ba40a940b398b198b09873a471a470a4a3847384b084a08475a3b193a1938193b08398439143a04390438043a3414031)) = box27785_2_gram34_run0 := by decide +kernel

private def box27785_2_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram34_run0.bind (run row27785Orientation.signs 15 0xb265b27452a342a3a273a253b562b571b27132a0b490b7a852b675a352a3))).map Grid.toRows)
private def box27785_2_gram34_run32 : Option (Grid 12) := box27785_2_gram34_run32Rows.map Grid.ofRows
private theorem box27785_2_gram34_run32_eq : (box27785_2_gram34_run0.bind (run row27785Orientation.signs 15 0xb265b27452a342a3a273a253b562b571b27132a0b490b7a852b675a352a3)) = box27785_2_gram34_run32 := by decide +kernel

private theorem box27785_2_gram34_run : box27785_2_gram32_right.bind (run row27785Orientation.signs 47 0xb265b27452a342a3a273a253b562b571b27132a0b490b7a852b675a352a3ba93b193a273b571b271218082703270ba40a940b398b198b09873a471a470a4a3847384b084a08475a3b193a1938193b08398439143a04390438043a3414031) = box27785_2_gram34_run32 :=
  run_from_eq row27785Orientation.signs 32 15 0xb265b27452a342a3a273a253b562b571b27132a0b490b7a852b675a352a3ba93b193a273b571b271218082703270ba40a940b398b198b09873a471a470a4a3847384b084a08475a3b193a1938193b08398439143a04390438043a3414031 box27785_2_gram34_run0_eq (box27785_2_gram34_run32_eq)

def box27785_2_gram34 : Tree 12 := .close 47 0xb265b27452a342a3a273a253b562b571b27132a0b490b7a852b675a352a3ba93b193a273b571b271218082703270ba40a940b398b198b09873a471a470a4a3847384b084a08475a3b193a1938193b08398439143a04390438043a3414031
private theorem box27785_2_gram34_checked : box27785_2_gram34.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box27785_2_gram34_run (by decide +kernel)

def box27785_2_gram32 : Tree 12 := .split 8 0x984075a4a7847384b184a18481438043 3 4 (113409288803904) box27785_2_gram33 box27785_2_gram34
private theorem box27785_2_gram32_checked : box27785_2_gram32.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram28_right = true :=
  Tree.checkToFrom_split_eq box27785_2_gram32_run box27785_2_gram32_left_eq box27785_2_gram32_right_eq box27785_2_gram33_checked box27785_2_gram34_checked

def box27785_2_gram28 : Tree 12 := .split 3 0x9043a0414031 4 8 (-72340997554159) box27785_2_gram29 box27785_2_gram32
private theorem box27785_2_gram28_checked : box27785_2_gram28.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram24_right = true :=
  Tree.checkToFrom_split_eq box27785_2_gram28_run box27785_2_gram28_left_eq box27785_2_gram28_right_eq box27785_2_gram29_checked box27785_2_gram32_checked

def box27785_2_gram24 : Tree 12 := .split 3 0xa184a187a784 3 4 (103244077464414) box27785_2_gram25 box27785_2_gram28
private theorem box27785_2_gram24_checked : box27785_2_gram24.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box27785_2_gram24_run box27785_2_gram24_left_eq box27785_2_gram24_right_eq box27785_2_gram25_checked box27785_2_gram28_checked

def box27785_2_gram16 : Tree 12 := .split 1 0xb384 4 8 (-83658491080213) box27785_2_gram17 box27785_2_gram24
private theorem box27785_2_gram16_checked : box27785_2_gram16.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box27785_2_gram16_run box27785_2_gram16_left_eq box27785_2_gram16_right_eq box27785_2_gram17_checked box27785_2_gram24_checked

def box27785_2_gram14 : Tree 12 := .split 1 0xa784 3 4 (82913654785435) box27785_2_gram15 box27785_2_gram16
private theorem box27785_2_gram14_checked : box27785_2_gram14.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box27785_2_gram14_run box27785_2_gram14_left_eq box27785_2_gram14_right_eq box27785_2_gram15_checked box27785_2_gram16_checked

private def box27785_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram13_right.bind (run row27785Orientation.signs 4 0xa487a78484a7a784))).map Grid.toRows)
private def box27785_2_gram35_run0 : Option (Grid 12) := box27785_2_gram35_run0Rows.map Grid.ofRows
private theorem box27785_2_gram35_run0_eq : (box27785_2_gram13_right.bind (run row27785Orientation.signs 4 0xa487a78484a7a784)) = box27785_2_gram35_run0 := by decide +kernel

private theorem box27785_2_gram35_run : box27785_2_gram13_right.bind (run row27785Orientation.signs 4 0xa487a78484a7a784) = box27785_2_gram35_run0 :=
  box27785_2_gram35_run0_eq

def box27785_2_gram35 : Tree 12 := .close 4 0xa487a78484a7a784
private theorem box27785_2_gram35_checked : box27785_2_gram35.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box27785_2_gram35_run (by decide +kernel)

def box27785_2_gram13 : Tree 12 := .split 1 0x5431 4 8 (-61023504028104) box27785_2_gram14 box27785_2_gram35
private theorem box27785_2_gram13_checked : box27785_2_gram13.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box27785_2_gram13_run box27785_2_gram13_left_eq box27785_2_gram13_right_eq box27785_2_gram14_checked box27785_2_gram35_checked

private def box27785_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram12_right.bind (run row27785Orientation.signs 1 0x54a3))).map Grid.toRows)
private def box27785_2_gram36_run0 : Option (Grid 12) := box27785_2_gram36_run0Rows.map Grid.ofRows
private theorem box27785_2_gram36_run0_eq : (box27785_2_gram12_right.bind (run row27785Orientation.signs 1 0x54a3)) = box27785_2_gram36_run0 := by decide +kernel

private theorem box27785_2_gram36_run : box27785_2_gram12_right.bind (run row27785Orientation.signs 1 0x54a3) = box27785_2_gram36_run0 :=
  box27785_2_gram36_run0_eq

private def box27785_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram36_run0 0 0 4 8 (-61023504028104) false).map Grid.toRows)
private def box27785_2_gram36_left : Option (Grid 12) := box27785_2_gram36_leftRows.map Grid.ofRows
private theorem box27785_2_gram36_left_eq : splitChild? row27785Orientation.signs box27785_2_gram36_run0 0 0 4 8 (-61023504028104) false = box27785_2_gram36_left := by decide +kernel

private def box27785_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram36_run0 0 0 4 8 (-61023504028104) true).map Grid.toRows)
private def box27785_2_gram36_right : Option (Grid 12) := box27785_2_gram36_rightRows.map Grid.ofRows
private theorem box27785_2_gram36_right_eq : splitChild? row27785Orientation.signs box27785_2_gram36_run0 0 0 4 8 (-61023504028104) true = box27785_2_gram36_right := by decide +kernel

private def box27785_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram36_left.bind (run row27785Orientation.signs 2 0xa784b384))).map Grid.toRows)
private def box27785_2_gram37_run0 : Option (Grid 12) := box27785_2_gram37_run0Rows.map Grid.ofRows
private theorem box27785_2_gram37_run0_eq : (box27785_2_gram36_left.bind (run row27785Orientation.signs 2 0xa784b384)) = box27785_2_gram37_run0 := by decide +kernel

private theorem box27785_2_gram37_run : box27785_2_gram36_left.bind (run row27785Orientation.signs 2 0xa784b384) = box27785_2_gram37_run0 :=
  box27785_2_gram37_run0_eq

private def box27785_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram37_run0 0 0 3 4 (146686017577317) false).map Grid.toRows)
private def box27785_2_gram37_left : Option (Grid 12) := box27785_2_gram37_leftRows.map Grid.ofRows
private theorem box27785_2_gram37_left_eq : splitChild? row27785Orientation.signs box27785_2_gram37_run0 0 0 3 4 (146686017577317) false = box27785_2_gram37_left := by decide +kernel

private def box27785_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram37_run0 0 0 3 4 (146686017577317) true).map Grid.toRows)
private def box27785_2_gram37_right : Option (Grid 12) := box27785_2_gram37_rightRows.map Grid.ofRows
private theorem box27785_2_gram37_right_eq : splitChild? row27785Orientation.signs box27785_2_gram37_run0 0 0 3 4 (146686017577317) true = box27785_2_gram37_right := by decide +kernel

private def box27785_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram37_left.bind (run row27785Orientation.signs 13 0xb490a197b08397b4b394ba74b490a193b0839143904380434031))).map Grid.toRows)
private def box27785_2_gram38_run0 : Option (Grid 12) := box27785_2_gram38_run0Rows.map Grid.ofRows
private theorem box27785_2_gram38_run0_eq : (box27785_2_gram37_left.bind (run row27785Orientation.signs 13 0xb490a197b08397b4b394ba74b490a193b0839143904380434031)) = box27785_2_gram38_run0 := by decide +kernel

private theorem box27785_2_gram38_run : box27785_2_gram37_left.bind (run row27785Orientation.signs 13 0xb490a197b08397b4b394ba74b490a193b0839143904380434031) = box27785_2_gram38_run0 :=
  box27785_2_gram38_run0_eq

private def box27785_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram38_run0 0 0 4 8 (-83658491080213) false).map Grid.toRows)
private def box27785_2_gram38_left : Option (Grid 12) := box27785_2_gram38_leftRows.map Grid.ofRows
private theorem box27785_2_gram38_left_eq : splitChild? row27785Orientation.signs box27785_2_gram38_run0 0 0 4 8 (-83658491080213) false = box27785_2_gram38_left := by decide +kernel

private def box27785_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram38_run0 0 0 4 8 (-83658491080213) true).map Grid.toRows)
private def box27785_2_gram38_right : Option (Grid 12) := box27785_2_gram38_rightRows.map Grid.ofRows
private theorem box27785_2_gram38_right_eq : splitChild? row27785Orientation.signs box27785_2_gram38_run0 0 0 4 8 (-83658491080213) true = box27785_2_gram38_right := by decide +kernel

private def box27785_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram38_left.bind (run row27785Orientation.signs 3 0xb394b384b483))).map Grid.toRows)
private def box27785_2_gram39_run0 : Option (Grid 12) := box27785_2_gram39_run0Rows.map Grid.ofRows
private theorem box27785_2_gram39_run0_eq : (box27785_2_gram38_left.bind (run row27785Orientation.signs 3 0xb394b384b483)) = box27785_2_gram39_run0 := by decide +kernel

private theorem box27785_2_gram39_run : box27785_2_gram38_left.bind (run row27785Orientation.signs 3 0xb394b384b483) = box27785_2_gram39_run0 :=
  box27785_2_gram39_run0_eq

def box27785_2_gram39 : Tree 12 := .close 3 0xb394b384b483
private theorem box27785_2_gram39_checked : box27785_2_gram39.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram38_left = true :=
  Tree.checkToFrom_close_eq box27785_2_gram39_run (by decide +kernel)

private def box27785_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram38_right.bind (run row27785Orientation.signs 11 0x75a39741a041a3b8a28775a471a4ba84a7847384a184))).map Grid.toRows)
private def box27785_2_gram40_run0 : Option (Grid 12) := box27785_2_gram40_run0Rows.map Grid.ofRows
private theorem box27785_2_gram40_run0_eq : (box27785_2_gram38_right.bind (run row27785Orientation.signs 11 0x75a39741a041a3b8a28775a471a4ba84a7847384a184)) = box27785_2_gram40_run0 := by decide +kernel

private theorem box27785_2_gram40_run : box27785_2_gram38_right.bind (run row27785Orientation.signs 11 0x75a39741a041a3b8a28775a471a4ba84a7847384a184) = box27785_2_gram40_run0 :=
  box27785_2_gram40_run0_eq

private def box27785_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram40_run0 0 0 3 4 (135130258860355) false).map Grid.toRows)
private def box27785_2_gram40_left : Option (Grid 12) := box27785_2_gram40_leftRows.map Grid.ofRows
private theorem box27785_2_gram40_left_eq : splitChild? row27785Orientation.signs box27785_2_gram40_run0 0 0 3 4 (135130258860355) false = box27785_2_gram40_left := by decide +kernel

private def box27785_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_2_gram40_run0 0 0 3 4 (135130258860355) true).map Grid.toRows)
private def box27785_2_gram40_right : Option (Grid 12) := box27785_2_gram40_rightRows.map Grid.ofRows
private theorem box27785_2_gram40_right_eq : splitChild? row27785Orientation.signs box27785_2_gram40_run0 0 0 3 4 (135130258860355) true = box27785_2_gram40_right := by decide +kernel

private def box27785_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram40_left.bind (run row27785Orientation.signs 32 0xa743a3527352a25132a0213052b675a352a3a273a253b571b27132a02130a3b8b7a8b193a273a253753232a0ba40a3b852b6b394a2735273b043b571b4903270ba40a3b871a470a4b394719470947384b184a084b193a1938193b08398439143b043a043904380434031))).map Grid.toRows)
private def box27785_2_gram41_run0 : Option (Grid 12) := box27785_2_gram41_run0Rows.map Grid.ofRows
private theorem box27785_2_gram41_run0_eq : (box27785_2_gram40_left.bind (run row27785Orientation.signs 32 0xa743a3527352a25132a0213052b675a352a3a273a253b571b27132a02130a3b8b7a8b193a273a253753232a0ba40a3b852b6b394a2735273b043b571b4903270ba40a3b871a470a4b394719470947384b184a084b193a1938193b08398439143b043a043904380434031)) = box27785_2_gram41_run0 := by decide +kernel

private def box27785_2_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram41_run0.bind (run row27785Orientation.signs 21 0xa743a3527352a25132a0213052b675a352a3a273a253b571b27132a02130a3b8b7a8b193a273a2537532))).map Grid.toRows)
private def box27785_2_gram41_run32 : Option (Grid 12) := box27785_2_gram41_run32Rows.map Grid.ofRows
private theorem box27785_2_gram41_run32_eq : (box27785_2_gram41_run0.bind (run row27785Orientation.signs 21 0xa743a3527352a25132a0213052b675a352a3a273a253b571b27132a02130a3b8b7a8b193a273a2537532)) = box27785_2_gram41_run32 := by decide +kernel

private theorem box27785_2_gram41_run : box27785_2_gram40_left.bind (run row27785Orientation.signs 53 0xa743a3527352a25132a0213052b675a352a3a273a253b571b27132a02130a3b8b7a8b193a273a253753232a0ba40a3b852b6b394a2735273b043b571b4903270ba40a3b871a470a4b394719470947384b184a084b193a1938193b08398439143b043a043904380434031) = box27785_2_gram41_run32 :=
  run_from_eq row27785Orientation.signs 32 21 0xa743a3527352a25132a0213052b675a352a3a273a253b571b27132a02130a3b8b7a8b193a273a253753232a0ba40a3b852b6b394a2735273b043b571b4903270ba40a3b871a470a4b394719470947384b184a084b193a1938193b08398439143b043a043904380434031 box27785_2_gram41_run0_eq (box27785_2_gram41_run32_eq)

def box27785_2_gram41 : Tree 12 := .close 53 0xa743a3527352a25132a0213052b675a352a3a273a253b571b27132a02130a3b8b7a8b193a273a253753232a0ba40a3b852b6b394a2735273b043b571b4903270ba40a3b871a470a4b394719470947384b184a084b193a1938193b08398439143b043a043904380434031
private theorem box27785_2_gram41_checked : box27785_2_gram41.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram40_left = true :=
  Tree.checkToFrom_close_eq box27785_2_gram41_run (by decide +kernel)

private def box27785_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram40_right.bind (run row27785Orientation.signs 32 0xb562b571b271213052b6b26571a4b19452a3b573b273a273a2537532534132a0b490a3b852b6b3947194b3847384b184b084a08475a354a3a1938193b573a27398439143a04390438043a341734153414031))).map Grid.toRows)
private def box27785_2_gram42_run0 : Option (Grid 12) := box27785_2_gram42_run0Rows.map Grid.ofRows
private theorem box27785_2_gram42_run0_eq : (box27785_2_gram40_right.bind (run row27785Orientation.signs 32 0xb562b571b271213052b6b26571a4b19452a3b573b273a273a2537532534132a0b490a3b852b6b3947194b3847384b184b084a08475a354a3a1938193b573a27398439143a04390438043a341734153414031)) = box27785_2_gram42_run0 := by decide +kernel

private def box27785_2_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram42_run0.bind (run row27785Orientation.signs 9 0xb562b571b271213052b6b26571a4b19452a3))).map Grid.toRows)
private def box27785_2_gram42_run32 : Option (Grid 12) := box27785_2_gram42_run32Rows.map Grid.ofRows
private theorem box27785_2_gram42_run32_eq : (box27785_2_gram42_run0.bind (run row27785Orientation.signs 9 0xb562b571b271213052b6b26571a4b19452a3)) = box27785_2_gram42_run32 := by decide +kernel

private theorem box27785_2_gram42_run : box27785_2_gram40_right.bind (run row27785Orientation.signs 41 0xb562b571b271213052b6b26571a4b19452a3b573b273a273a2537532534132a0b490a3b852b6b3947194b3847384b184b084a08475a354a3a1938193b573a27398439143a04390438043a341734153414031) = box27785_2_gram42_run32 :=
  run_from_eq row27785Orientation.signs 32 9 0xb562b571b271213052b6b26571a4b19452a3b573b273a273a2537532534132a0b490a3b852b6b3947194b3847384b184b084a08475a354a3a1938193b573a27398439143a04390438043a341734153414031 box27785_2_gram42_run0_eq (box27785_2_gram42_run32_eq)

def box27785_2_gram42 : Tree 12 := .close 41 0xb562b571b271213052b6b26571a4b19452a3b573b273a273a2537532534132a0b490a3b852b6b3947194b3847384b184b084a08475a354a3a1938193b573a27398439143a04390438043a341734153414031
private theorem box27785_2_gram42_checked : box27785_2_gram42.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram40_right = true :=
  Tree.checkToFrom_close_eq box27785_2_gram42_run (by decide +kernel)

def box27785_2_gram40 : Tree 12 := .split 11 0x75a39741a041a3b8a28775a471a4ba84a7847384a184 3 4 (135130258860355) box27785_2_gram41 box27785_2_gram42
private theorem box27785_2_gram40_checked : box27785_2_gram40.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram38_right = true :=
  Tree.checkToFrom_split_eq box27785_2_gram40_run box27785_2_gram40_left_eq box27785_2_gram40_right_eq box27785_2_gram41_checked box27785_2_gram42_checked

def box27785_2_gram38 : Tree 12 := .split 13 0xb490a197b08397b4b394ba74b490a193b0839143904380434031 4 8 (-83658491080213) box27785_2_gram39 box27785_2_gram40
private theorem box27785_2_gram38_checked : box27785_2_gram38.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram37_left = true :=
  Tree.checkToFrom_split_eq box27785_2_gram38_run box27785_2_gram38_left_eq box27785_2_gram38_right_eq box27785_2_gram39_checked box27785_2_gram40_checked

private def box27785_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram37_right.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_2_gram43_run0 : Option (Grid 12) := box27785_2_gram43_run0Rows.map Grid.ofRows
private theorem box27785_2_gram43_run0_eq : (box27785_2_gram37_right.bind (run row27785Orientation.signs 1 0x8043)) = box27785_2_gram43_run0 := by decide +kernel

private theorem box27785_2_gram43_run : box27785_2_gram37_right.bind (run row27785Orientation.signs 1 0x8043) = box27785_2_gram43_run0 :=
  box27785_2_gram43_run0_eq

def box27785_2_gram43 : Tree 12 := .close 1 0x8043
private theorem box27785_2_gram43_checked : box27785_2_gram43.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram37_right = true :=
  Tree.checkToFrom_close_eq box27785_2_gram43_run (by decide +kernel)

def box27785_2_gram37 : Tree 12 := .split 2 0xa784b384 3 4 (146686017577317) box27785_2_gram38 box27785_2_gram43
private theorem box27785_2_gram37_checked : box27785_2_gram37.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram36_left = true :=
  Tree.checkToFrom_split_eq box27785_2_gram37_run box27785_2_gram37_left_eq box27785_2_gram37_right_eq box27785_2_gram38_checked box27785_2_gram43_checked

private def box27785_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_2_gram36_right.bind (run row27785Orientation.signs 4 0xa487a78484a7a784))).map Grid.toRows)
private def box27785_2_gram44_run0 : Option (Grid 12) := box27785_2_gram44_run0Rows.map Grid.ofRows
private theorem box27785_2_gram44_run0_eq : (box27785_2_gram36_right.bind (run row27785Orientation.signs 4 0xa487a78484a7a784)) = box27785_2_gram44_run0 := by decide +kernel

private theorem box27785_2_gram44_run : box27785_2_gram36_right.bind (run row27785Orientation.signs 4 0xa487a78484a7a784) = box27785_2_gram44_run0 :=
  box27785_2_gram44_run0_eq

def box27785_2_gram44 : Tree 12 := .close 4 0xa487a78484a7a784
private theorem box27785_2_gram44_checked : box27785_2_gram44.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram36_right = true :=
  Tree.checkToFrom_close_eq box27785_2_gram44_run (by decide +kernel)

def box27785_2_gram36 : Tree 12 := .split 1 0x54a3 4 8 (-61023504028104) box27785_2_gram37 box27785_2_gram44
private theorem box27785_2_gram36_checked : box27785_2_gram36.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box27785_2_gram36_run box27785_2_gram36_left_eq box27785_2_gram36_right_eq box27785_2_gram37_checked box27785_2_gram44_checked

def box27785_2_gram12 : Tree 12 := .split 0 0x0 3 4 (123574500143394) box27785_2_gram13 box27785_2_gram36
theorem box27785_2_gram12_checked : box27785_2_gram12.checkToFrom row27785Orientation.signs (fun _ => false) box27785_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27785_2_gram12_run box27785_2_gram12_left_eq box27785_2_gram12_right_eq box27785_2_gram13_checked box27785_2_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
