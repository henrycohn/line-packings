module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.Bounds

/-! # Gram checks for row 30300 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram22_right.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_6_gram36_run0 : Option (Grid 12) := box30300_6_gram36_run0Rows.map Grid.ofRows
private theorem box30300_6_gram36_run0_eq : (box30300_6_gram22_right.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_6_gram36_run0 := by decide +kernel

private theorem box30300_6_gram36_run : box30300_6_gram22_right.bind (run row30300Orientation.signs 2 0x21949154) = box30300_6_gram36_run0 :=
  box30300_6_gram36_run0_eq

private def box30300_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram36_run0 0 0 5 6 (84361777975328) false).map Grid.toRows)
private def box30300_6_gram36_left : Option (Grid 12) := box30300_6_gram36_leftRows.map Grid.ofRows
private theorem box30300_6_gram36_left_eq : splitChild? row30300Orientation.signs box30300_6_gram36_run0 0 0 5 6 (84361777975328) false = box30300_6_gram36_left := by decide +kernel

private def box30300_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram36_run0 0 0 5 6 (84361777975328) true).map Grid.toRows)
private def box30300_6_gram36_right : Option (Grid 12) := box30300_6_gram36_rightRows.map Grid.ofRows
private theorem box30300_6_gram36_right_eq : splitChild? row30300Orientation.signs box30300_6_gram36_run0 0 0 5 6 (84361777975328) true = box30300_6_gram36_right := by decide +kernel

private theorem box30300_6_gram37_run : box30300_6_gram36_left.bind (run row30300Orientation.signs 0 0x0) = box30300_6_gram36_left :=
  run_from_zero row30300Orientation.signs 0 box30300_6_gram36_left

private def box30300_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram36_left 0 0 4 5 (101574657136443) false).map Grid.toRows)
private def box30300_6_gram37_left : Option (Grid 12) := box30300_6_gram37_leftRows.map Grid.ofRows
private theorem box30300_6_gram37_left_eq : splitChild? row30300Orientation.signs box30300_6_gram36_left 0 0 4 5 (101574657136443) false = box30300_6_gram37_left := by decide +kernel

private def box30300_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram36_left 0 0 4 5 (101574657136443) true).map Grid.toRows)
private def box30300_6_gram37_right : Option (Grid 12) := box30300_6_gram37_rightRows.map Grid.ofRows
private theorem box30300_6_gram37_right_eq : splitChild? row30300Orientation.signs box30300_6_gram36_left 0 0 4 5 (101574657136443) true = box30300_6_gram37_right := by decide +kernel

private def box30300_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram37_left.bind (run row30300Orientation.signs 23 0x32103165b194a954a9415320312053a8a195216561949654a3619651a94150213120a68521658564a95491546154))).map Grid.toRows)
private def box30300_6_gram38_run0 : Option (Grid 12) := box30300_6_gram38_run0Rows.map Grid.ofRows
private theorem box30300_6_gram38_run0_eq : (box30300_6_gram37_left.bind (run row30300Orientation.signs 23 0x32103165b194a954a9415320312053a8a195216561949654a3619651a94150213120a68521658564a95491546154)) = box30300_6_gram38_run0 := by decide +kernel

private theorem box30300_6_gram38_run : box30300_6_gram37_left.bind (run row30300Orientation.signs 23 0x32103165b194a954a9415320312053a8a195216561949654a3619651a94150213120a68521658564a95491546154) = box30300_6_gram38_run0 :=
  box30300_6_gram38_run0_eq

private def box30300_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram38_run0 0 0 5 6 (73645499660436) false).map Grid.toRows)
private def box30300_6_gram38_left : Option (Grid 12) := box30300_6_gram38_leftRows.map Grid.ofRows
private theorem box30300_6_gram38_left_eq : splitChild? row30300Orientation.signs box30300_6_gram38_run0 0 0 5 6 (73645499660436) false = box30300_6_gram38_left := by decide +kernel

private def box30300_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram38_run0 0 0 5 6 (73645499660436) true).map Grid.toRows)
private def box30300_6_gram38_right : Option (Grid 12) := box30300_6_gram38_rightRows.map Grid.ofRows
private theorem box30300_6_gram38_right_eq : splitChild? row30300Orientation.signs box30300_6_gram38_run0 0 0 5 6 (73645499660436) true = box30300_6_gram38_right := by decide +kernel

private def box30300_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram38_left.bind (run row30300Orientation.signs 23 0xb3a7a365a683ba736352ba61b361a36153613120321053a8b3a731a6b196a195a685b1652165619485649654a361))).map Grid.toRows)
private def box30300_6_gram39_run0 : Option (Grid 12) := box30300_6_gram39_run0Rows.map Grid.ofRows
private theorem box30300_6_gram39_run0_eq : (box30300_6_gram38_left.bind (run row30300Orientation.signs 23 0xb3a7a365a683ba736352ba61b361a36153613120321053a8b3a731a6b196a195a685b1652165619485649654a361)) = box30300_6_gram39_run0 := by decide +kernel

private theorem box30300_6_gram39_run : box30300_6_gram38_left.bind (run row30300Orientation.signs 23 0xb3a7a365a683ba736352ba61b361a36153613120321053a8b3a731a6b196a195a685b1652165619485649654a361) = box30300_6_gram39_run0 :=
  box30300_6_gram39_run0_eq

def box30300_6_gram39 : Tree 12 := .close 23 0xb3a7a365a683ba736352ba61b361a36153613120321053a8b3a731a6b196a195a685b1652165619485649654a361
private theorem box30300_6_gram39_checked : box30300_6_gram39.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram39_run (by decide +kernel)

private def box30300_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram38_right.bind (run row30300Orientation.signs 18 0xa253536232106385a365a2653165a254536263523120321053a8a6853165216585645362))).map Grid.toRows)
private def box30300_6_gram40_run0 : Option (Grid 12) := box30300_6_gram40_run0Rows.map Grid.ofRows
private theorem box30300_6_gram40_run0_eq : (box30300_6_gram38_right.bind (run row30300Orientation.signs 18 0xa253536232106385a365a2653165a254536263523120321053a8a6853165216585645362)) = box30300_6_gram40_run0 := by decide +kernel

private theorem box30300_6_gram40_run : box30300_6_gram38_right.bind (run row30300Orientation.signs 18 0xa253536232106385a365a2653165a254536263523120321053a8a6853165216585645362) = box30300_6_gram40_run0 :=
  box30300_6_gram40_run0_eq

def box30300_6_gram40 : Tree 12 := .close 18 0xa253536232106385a365a2653165a254536263523120321053a8a6853165216585645362
private theorem box30300_6_gram40_checked : box30300_6_gram40.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram40_run (by decide +kernel)

def box30300_6_gram38 : Tree 12 := .split 23 0x32103165b194a954a9415320312053a8a195216561949654a3619651a94150213120a68521658564a95491546154 5 6 (73645499660436) box30300_6_gram39 box30300_6_gram40
private theorem box30300_6_gram38_checked : box30300_6_gram38.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram38_run box30300_6_gram38_left_eq box30300_6_gram38_right_eq box30300_6_gram39_checked box30300_6_gram40_checked

private def box30300_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram37_right.bind (run row30300Orientation.signs 19 0xa195a941a195a941a195a941a195a941a195a941a195a94131202165b194a954a65491546154))).map Grid.toRows)
private def box30300_6_gram41_run0 : Option (Grid 12) := box30300_6_gram41_run0Rows.map Grid.ofRows
private theorem box30300_6_gram41_run0_eq : (box30300_6_gram37_right.bind (run row30300Orientation.signs 19 0xa195a941a195a941a195a941a195a941a195a941a195a94131202165b194a954a65491546154)) = box30300_6_gram41_run0 := by decide +kernel

private theorem box30300_6_gram41_run : box30300_6_gram37_right.bind (run row30300Orientation.signs 19 0xa195a941a195a941a195a941a195a941a195a941a195a94131202165b194a954a65491546154) = box30300_6_gram41_run0 :=
  box30300_6_gram41_run0_eq

private def box30300_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram41_run0 0 0 5 6 (73645499660436) false).map Grid.toRows)
private def box30300_6_gram41_left : Option (Grid 12) := box30300_6_gram41_leftRows.map Grid.ofRows
private theorem box30300_6_gram41_left_eq : splitChild? row30300Orientation.signs box30300_6_gram41_run0 0 0 5 6 (73645499660436) false = box30300_6_gram41_left := by decide +kernel

private def box30300_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram41_run0 0 0 5 6 (73645499660436) true).map Grid.toRows)
private def box30300_6_gram41_right : Option (Grid 12) := box30300_6_gram41_rightRows.map Grid.ofRows
private theorem box30300_6_gram41_right_eq : splitChild? row30300Orientation.signs box30300_6_gram41_run0 0 0 5 6 (73645499660436) true = box30300_6_gram41_right := by decide +kernel

private def box30300_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram41_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b365a365ba735362973293613120321093b7b3a772b697b5b3856385316572a4a2549254ba61a361536153203120321093b853a8b598b29874b631a6b49676a5a685746582654265816521656194986485649654a3619651))).map Grid.toRows)
private def box30300_6_gram42_run0 : Option (Grid 12) := box30300_6_gram42_run0Rows.map Grid.ofRows
private theorem box30300_6_gram42_run0_eq : (box30300_6_gram41_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b365a365ba735362973293613120321093b7b3a772b697b5b3856385316572a4a2549254ba61a361536153203120321093b853a8b598b29874b631a6b49676a5a685746582654265816521656194986485649654a3619651)) = box30300_6_gram42_run0 := by decide +kernel

private def box30300_6_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram42_run0.bind (run row30300Orientation.signs 17 0x32103298319893b7b3a7b365a365ba735362973293613120321093b7b3a772b697b5))).map Grid.toRows)
private def box30300_6_gram42_run32 : Option (Grid 12) := box30300_6_gram42_run32Rows.map Grid.ofRows
private theorem box30300_6_gram42_run32_eq : (box30300_6_gram42_run0.bind (run row30300Orientation.signs 17 0x32103298319893b7b3a7b365a365ba735362973293613120321093b7b3a772b697b5)) = box30300_6_gram42_run32 := by decide +kernel

private theorem box30300_6_gram42_run : box30300_6_gram41_left.bind (run row30300Orientation.signs 49 0x32103298319893b7b3a7b365a365ba735362973293613120321093b7b3a772b697b5b3856385316572a4a2549254ba61a361536153203120321093b853a8b598b29874b631a6b49676a5a685746582654265816521656194986485649654a3619651) = box30300_6_gram42_run32 :=
  run_from_eq row30300Orientation.signs 32 17 0x32103298319893b7b3a7b365a365ba735362973293613120321093b7b3a772b697b5b3856385316572a4a2549254ba61a361536153203120321093b853a8b598b29874b631a6b49676a5a685746582654265816521656194986485649654a3619651 box30300_6_gram42_run0_eq (box30300_6_gram42_run32_eq)

def box30300_6_gram42 : Tree 12 := .close 49 0x32103298319893b7b3a7b365a365ba735362973293613120321093b7b3a772b697b5b3856385316572a4a2549254ba61a361536153203120321093b853a8b598b29874b631a6b49676a5a685746582654265816521656194986485649654a3619651
private theorem box30300_6_gram42_checked : box30300_6_gram42.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram42_run (by decide +kernel)

private def box30300_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram41_right.bind (run row30300Orientation.signs 20 0xa361a6b1ba615320312093b82165b1946194965496514251502153a8b46521658564a6546154a361))).map Grid.toRows)
private def box30300_6_gram43_run0 : Option (Grid 12) := box30300_6_gram43_run0Rows.map Grid.ofRows
private theorem box30300_6_gram43_run0_eq : (box30300_6_gram41_right.bind (run row30300Orientation.signs 20 0xa361a6b1ba615320312093b82165b1946194965496514251502153a8b46521658564a6546154a361)) = box30300_6_gram43_run0 := by decide +kernel

private theorem box30300_6_gram43_run : box30300_6_gram41_right.bind (run row30300Orientation.signs 20 0xa361a6b1ba615320312093b82165b1946194965496514251502153a8b46521658564a6546154a361) = box30300_6_gram43_run0 :=
  box30300_6_gram43_run0_eq

private def box30300_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram43_run0 0 0 4 5 (107396839211476) false).map Grid.toRows)
private def box30300_6_gram43_left : Option (Grid 12) := box30300_6_gram43_leftRows.map Grid.ofRows
private theorem box30300_6_gram43_left_eq : splitChild? row30300Orientation.signs box30300_6_gram43_run0 0 0 4 5 (107396839211476) false = box30300_6_gram43_left := by decide +kernel

private def box30300_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram43_run0 0 0 4 5 (107396839211476) true).map Grid.toRows)
private def box30300_6_gram43_right : Option (Grid 12) := box30300_6_gram43_rightRows.map Grid.ofRows
private theorem box30300_6_gram43_right_eq : splitChild? row30300Orientation.signs box30300_6_gram43_run0 0 0 4 5 (107396839211476) true = box30300_6_gram43_right := by decide +kernel

private def box30300_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram43_left.bind (run row30300Orientation.signs 26 0x32103298319893b7b3a797b5b38592548154a36193615361312075ba53a8b598a685826542658165216561949864856496549154))).map Grid.toRows)
private def box30300_6_gram44_run0 : Option (Grid 12) := box30300_6_gram44_run0Rows.map Grid.ofRows
private theorem box30300_6_gram44_run0_eq : (box30300_6_gram43_left.bind (run row30300Orientation.signs 26 0x32103298319893b7b3a797b5b38592548154a36193615361312075ba53a8b598a685826542658165216561949864856496549154)) = box30300_6_gram44_run0 := by decide +kernel

private theorem box30300_6_gram44_run : box30300_6_gram43_left.bind (run row30300Orientation.signs 26 0x32103298319893b7b3a797b5b38592548154a36193615361312075ba53a8b598a685826542658165216561949864856496549154) = box30300_6_gram44_run0 :=
  box30300_6_gram44_run0_eq

def box30300_6_gram44 : Tree 12 := .close 26 0x32103298319893b7b3a797b5b38592548154a36193615361312075ba53a8b598a685826542658165216561949864856496549154
private theorem box30300_6_gram44_checked : box30300_6_gram44.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram43_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram44_run (by decide +kernel)

private def box30300_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram43_right.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a797b5b385219492548154a36193615361312075ba63a853a8b598a19581958265426531652165619498648564a954a65496549154))).map Grid.toRows)
private def box30300_6_gram45_run0 : Option (Grid 12) := box30300_6_gram45_run0Rows.map Grid.ofRows
private theorem box30300_6_gram45_run0_eq : (box30300_6_gram43_right.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a797b5b385219492548154a36193615361312075ba63a853a8b598a19581958265426531652165619498648564a954a65496549154)) = box30300_6_gram45_run0 := by decide +kernel

private def box30300_6_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram45_run0.bind (run row30300Orientation.signs 2 0x93212130))).map Grid.toRows)
private def box30300_6_gram45_run32 : Option (Grid 12) := box30300_6_gram45_run32Rows.map Grid.ofRows
private theorem box30300_6_gram45_run32_eq : (box30300_6_gram45_run0.bind (run row30300Orientation.signs 2 0x93212130)) = box30300_6_gram45_run32 := by decide +kernel

private theorem box30300_6_gram45_run : box30300_6_gram43_right.bind (run row30300Orientation.signs 34 0x93212130312032103298319893b7b3a797b5b385219492548154a36193615361312075ba63a853a8b598a19581958265426531652165619498648564a954a65496549154) = box30300_6_gram45_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0x93212130312032103298319893b7b3a797b5b385219492548154a36193615361312075ba63a853a8b598a19581958265426531652165619498648564a954a65496549154 box30300_6_gram45_run0_eq (box30300_6_gram45_run32_eq)

def box30300_6_gram45 : Tree 12 := .close 34 0x93212130312032103298319893b7b3a797b5b385219492548154a36193615361312075ba63a853a8b598a19581958265426531652165619498648564a954a65496549154
private theorem box30300_6_gram45_checked : box30300_6_gram45.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram43_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram45_run (by decide +kernel)

def box30300_6_gram43 : Tree 12 := .split 20 0xa361a6b1ba615320312093b82165b1946194965496514251502153a8b46521658564a6546154a361 4 5 (107396839211476) box30300_6_gram44 box30300_6_gram45
private theorem box30300_6_gram43_checked : box30300_6_gram43.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram41_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram43_run box30300_6_gram43_left_eq box30300_6_gram43_right_eq box30300_6_gram44_checked box30300_6_gram45_checked

def box30300_6_gram41 : Tree 12 := .split 19 0xa195a941a195a941a195a941a195a941a195a941a195a94131202165b194a954a65491546154 5 6 (73645499660436) box30300_6_gram42 box30300_6_gram43
private theorem box30300_6_gram41_checked : box30300_6_gram41.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram37_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram41_run box30300_6_gram41_left_eq box30300_6_gram41_right_eq box30300_6_gram42_checked box30300_6_gram43_checked

def box30300_6_gram37 : Tree 12 := .split 0 0x0 4 5 (101574657136443) box30300_6_gram38 box30300_6_gram41
private theorem box30300_6_gram37_checked : box30300_6_gram37.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram37_run box30300_6_gram37_left_eq box30300_6_gram37_right_eq box30300_6_gram38_checked box30300_6_gram41_checked

private def box30300_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram36_right.bind (run row30300Orientation.signs 1 0xa654))).map Grid.toRows)
private def box30300_6_gram46_run0 : Option (Grid 12) := box30300_6_gram46_run0Rows.map Grid.ofRows
private theorem box30300_6_gram46_run0_eq : (box30300_6_gram36_right.bind (run row30300Orientation.signs 1 0xa654)) = box30300_6_gram46_run0 := by decide +kernel

private theorem box30300_6_gram46_run : box30300_6_gram36_right.bind (run row30300Orientation.signs 1 0xa654) = box30300_6_gram46_run0 :=
  box30300_6_gram46_run0_eq

private def box30300_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram46_run0 0 0 4 5 (101574657136443) false).map Grid.toRows)
private def box30300_6_gram46_left : Option (Grid 12) := box30300_6_gram46_leftRows.map Grid.ofRows
private theorem box30300_6_gram46_left_eq : splitChild? row30300Orientation.signs box30300_6_gram46_run0 0 0 4 5 (101574657136443) false = box30300_6_gram46_left := by decide +kernel

private def box30300_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram46_run0 0 0 4 5 (101574657136443) true).map Grid.toRows)
private def box30300_6_gram46_right : Option (Grid 12) := box30300_6_gram46_rightRows.map Grid.ofRows
private theorem box30300_6_gram46_right_eq : splitChild? row30300Orientation.signs box30300_6_gram46_run0 0 0 4 5 (101574657136443) true = box30300_6_gram46_right := by decide +kernel

private def box30300_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram46_left.bind (run row30300Orientation.signs 7 0xa954a941a195a941b194a9549154))).map Grid.toRows)
private def box30300_6_gram47_run0 : Option (Grid 12) := box30300_6_gram47_run0Rows.map Grid.ofRows
private theorem box30300_6_gram47_run0_eq : (box30300_6_gram46_left.bind (run row30300Orientation.signs 7 0xa954a941a195a941b194a9549154)) = box30300_6_gram47_run0 := by decide +kernel

private theorem box30300_6_gram47_run : box30300_6_gram46_left.bind (run row30300Orientation.signs 7 0xa954a941a195a941b194a9549154) = box30300_6_gram47_run0 :=
  box30300_6_gram47_run0_eq

private def box30300_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram47_run0 0 0 5 6 (95078056290220) false).map Grid.toRows)
private def box30300_6_gram47_left : Option (Grid 12) := box30300_6_gram47_leftRows.map Grid.ofRows
private theorem box30300_6_gram47_left_eq : splitChild? row30300Orientation.signs box30300_6_gram47_run0 0 0 5 6 (95078056290220) false = box30300_6_gram47_left := by decide +kernel

private def box30300_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram47_run0 0 0 5 6 (95078056290220) true).map Grid.toRows)
private def box30300_6_gram47_right : Option (Grid 12) := box30300_6_gram47_rightRows.map Grid.ofRows
private theorem box30300_6_gram47_right_eq : splitChild? row30300Orientation.signs box30300_6_gram47_run0 0 0 5 6 (95078056290220) true = box30300_6_gram47_right := by decide +kernel

private def box30300_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram47_left.bind (run row30300Orientation.signs 26 0xa342438232104365316553613165ba615320312093b853a8216561949654a254a361965150213120a19582654265216585646154))).map Grid.toRows)
private def box30300_6_gram48_run0 : Option (Grid 12) := box30300_6_gram48_run0Rows.map Grid.ofRows
private theorem box30300_6_gram48_run0_eq : (box30300_6_gram47_left.bind (run row30300Orientation.signs 26 0xa342438232104365316553613165ba615320312093b853a8216561949654a254a361965150213120a19582654265216585646154)) = box30300_6_gram48_run0 := by decide +kernel

private theorem box30300_6_gram48_run : box30300_6_gram47_left.bind (run row30300Orientation.signs 26 0xa342438232104365316553613165ba615320312093b853a8216561949654a254a361965150213120a19582654265216585646154) = box30300_6_gram48_run0 :=
  box30300_6_gram48_run0_eq

private def box30300_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram48_run0 0 0 4 5 (95752475061410) false).map Grid.toRows)
private def box30300_6_gram48_left : Option (Grid 12) := box30300_6_gram48_leftRows.map Grid.ofRows
private theorem box30300_6_gram48_left_eq : splitChild? row30300Orientation.signs box30300_6_gram48_run0 0 0 4 5 (95752475061410) false = box30300_6_gram48_left := by decide +kernel

private def box30300_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram48_run0 0 0 4 5 (95752475061410) true).map Grid.toRows)
private def box30300_6_gram48_right : Option (Grid 12) := box30300_6_gram48_rightRows.map Grid.ofRows
private theorem box30300_6_gram48_right_eq : splitChild? row30300Orientation.signs box30300_6_gram48_run0 0 0 4 5 (95752475061410) true = box30300_6_gram48_right := by decide +kernel

private def box30300_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram48_left.bind (run row30300Orientation.signs 11 0x856353626352321053a831a6a195a6858564a9546154))).map Grid.toRows)
private def box30300_6_gram49_run0 : Option (Grid 12) := box30300_6_gram49_run0Rows.map Grid.ofRows
private theorem box30300_6_gram49_run0_eq : (box30300_6_gram48_left.bind (run row30300Orientation.signs 11 0x856353626352321053a831a6a195a6858564a9546154)) = box30300_6_gram49_run0 := by decide +kernel

private theorem box30300_6_gram49_run : box30300_6_gram48_left.bind (run row30300Orientation.signs 11 0x856353626352321053a831a6a195a6858564a9546154) = box30300_6_gram49_run0 :=
  box30300_6_gram49_run0_eq

def box30300_6_gram49 : Tree 12 := .close 11 0x856353626352321053a831a6a195a6858564a9546154
private theorem box30300_6_gram49_checked : box30300_6_gram49.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram48_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram49_run (by decide +kernel)

private def box30300_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram48_right.bind (run row30300Orientation.signs 31 0x21303298319893b7b3a797b5b385a365925481545362ba619361321075ba63a853a8b598b1968196a6858265426531652165619498648564a65496549154))).map Grid.toRows)
private def box30300_6_gram50_run0 : Option (Grid 12) := box30300_6_gram50_run0Rows.map Grid.ofRows
private theorem box30300_6_gram50_run0_eq : (box30300_6_gram48_right.bind (run row30300Orientation.signs 31 0x21303298319893b7b3a797b5b385a365925481545362ba619361321075ba63a853a8b598b1968196a6858265426531652165619498648564a65496549154)) = box30300_6_gram50_run0 := by decide +kernel

private theorem box30300_6_gram50_run : box30300_6_gram48_right.bind (run row30300Orientation.signs 31 0x21303298319893b7b3a797b5b385a365925481545362ba619361321075ba63a853a8b598b1968196a6858265426531652165619498648564a65496549154) = box30300_6_gram50_run0 :=
  box30300_6_gram50_run0_eq

def box30300_6_gram50 : Tree 12 := .close 31 0x21303298319893b7b3a797b5b385a365925481545362ba619361321075ba63a853a8b598b1968196a6858265426531652165619498648564a65496549154
private theorem box30300_6_gram50_checked : box30300_6_gram50.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram48_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram50_run (by decide +kernel)

def box30300_6_gram48 : Tree 12 := .split 26 0xa342438232104365316553613165ba615320312093b853a8216561949654a254a361965150213120a19582654265216585646154 4 5 (95752475061410) box30300_6_gram49 box30300_6_gram50
private theorem box30300_6_gram48_checked : box30300_6_gram48.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram47_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram48_run box30300_6_gram48_left_eq box30300_6_gram48_right_eq box30300_6_gram49_checked box30300_6_gram50_checked

private def box30300_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram47_right.bind (run row30300Orientation.signs 13 0xa6b1b36131208196b194b286a195b465826521658564a6549654))).map Grid.toRows)
private def box30300_6_gram51_run0 : Option (Grid 12) := box30300_6_gram51_run0Rows.map Grid.ofRows
private theorem box30300_6_gram51_run0_eq : (box30300_6_gram47_right.bind (run row30300Orientation.signs 13 0xa6b1b36131208196b194b286a195b465826521658564a6549654)) = box30300_6_gram51_run0 := by decide +kernel

private theorem box30300_6_gram51_run : box30300_6_gram47_right.bind (run row30300Orientation.signs 13 0xa6b1b36131208196b194b286a195b465826521658564a6549654) = box30300_6_gram51_run0 :=
  box30300_6_gram51_run0_eq

private def box30300_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram51_run0 0 0 4 5 (95752475061410) false).map Grid.toRows)
private def box30300_6_gram51_left : Option (Grid 12) := box30300_6_gram51_leftRows.map Grid.ofRows
private theorem box30300_6_gram51_left_eq : splitChild? row30300Orientation.signs box30300_6_gram51_run0 0 0 4 5 (95752475061410) false = box30300_6_gram51_left := by decide +kernel

private def box30300_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram51_run0 0 0 4 5 (95752475061410) true).map Grid.toRows)
private def box30300_6_gram51_right : Option (Grid 12) := box30300_6_gram51_rightRows.map Grid.ofRows
private theorem box30300_6_gram51_right_eq : splitChild? row30300Orientation.signs box30300_6_gram51_run0 0 0 4 5 (95752475061410) true = box30300_6_gram51_right := by decide +kernel

private def box30300_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram51_left.bind (run row30300Orientation.signs 16 0x536163a853a853989854a3619361312093b8a19521658564a954965491546154))).map Grid.toRows)
private def box30300_6_gram52_run0 : Option (Grid 12) := box30300_6_gram52_run0Rows.map Grid.ofRows
private theorem box30300_6_gram52_run0_eq : (box30300_6_gram51_left.bind (run row30300Orientation.signs 16 0x536163a853a853989854a3619361312093b8a19521658564a954965491546154)) = box30300_6_gram52_run0 := by decide +kernel

private theorem box30300_6_gram52_run : box30300_6_gram51_left.bind (run row30300Orientation.signs 16 0x536163a853a853989854a3619361312093b8a19521658564a954965491546154) = box30300_6_gram52_run0 :=
  box30300_6_gram52_run0_eq

private def box30300_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram52_run0 0 0 5 6 (100436195447666) false).map Grid.toRows)
private def box30300_6_gram52_left : Option (Grid 12) := box30300_6_gram52_leftRows.map Grid.ofRows
private theorem box30300_6_gram52_left_eq : splitChild? row30300Orientation.signs box30300_6_gram52_run0 0 0 5 6 (100436195447666) false = box30300_6_gram52_left := by decide +kernel

private def box30300_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram52_run0 0 0 5 6 (100436195447666) true).map Grid.toRows)
private def box30300_6_gram52_right : Option (Grid 12) := box30300_6_gram52_rightRows.map Grid.ofRows
private theorem box30300_6_gram52_right_eq : splitChild? row30300Orientation.signs box30300_6_gram52_run0 0 0 5 6 (100436195447666) true = box30300_6_gram52_right := by decide +kernel

private def box30300_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram52_left.bind (run row30300Orientation.signs 17 0x54324351325153213120321053a832a831a6a685a285436582654265216585646154))).map Grid.toRows)
private def box30300_6_gram53_run0 : Option (Grid 12) := box30300_6_gram53_run0Rows.map Grid.ofRows
private theorem box30300_6_gram53_run0_eq : (box30300_6_gram52_left.bind (run row30300Orientation.signs 17 0x54324351325153213120321053a832a831a6a685a285436582654265216585646154)) = box30300_6_gram53_run0 := by decide +kernel

private theorem box30300_6_gram53_run : box30300_6_gram52_left.bind (run row30300Orientation.signs 17 0x54324351325153213120321053a832a831a6a685a285436582654265216585646154) = box30300_6_gram53_run0 :=
  box30300_6_gram53_run0_eq

def box30300_6_gram53 : Tree 12 := .close 17 0x54324351325153213120321053a832a831a6a685a285436582654265216585646154
private theorem box30300_6_gram53_checked : box30300_6_gram53.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram52_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram53_run (by decide +kernel)

private def box30300_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram52_right.bind (run row30300Orientation.signs 25 0x32103298319893b7b3a797b5b385a365925481545362ba61321063a853a8b598826542653165216598648564a65496546154))).map Grid.toRows)
private def box30300_6_gram54_run0 : Option (Grid 12) := box30300_6_gram54_run0Rows.map Grid.ofRows
private theorem box30300_6_gram54_run0_eq : (box30300_6_gram52_right.bind (run row30300Orientation.signs 25 0x32103298319893b7b3a797b5b385a365925481545362ba61321063a853a8b598826542653165216598648564a65496546154)) = box30300_6_gram54_run0 := by decide +kernel

private theorem box30300_6_gram54_run : box30300_6_gram52_right.bind (run row30300Orientation.signs 25 0x32103298319893b7b3a797b5b385a365925481545362ba61321063a853a8b598826542653165216598648564a65496546154) = box30300_6_gram54_run0 :=
  box30300_6_gram54_run0_eq

def box30300_6_gram54 : Tree 12 := .close 25 0x32103298319893b7b3a797b5b385a365925481545362ba61321063a853a8b598826542653165216598648564a65496546154
private theorem box30300_6_gram54_checked : box30300_6_gram54.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram52_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram54_run (by decide +kernel)

def box30300_6_gram52 : Tree 12 := .split 16 0x536163a853a853989854a3619361312093b8a19521658564a954965491546154 5 6 (100436195447666) box30300_6_gram53 box30300_6_gram54
private theorem box30300_6_gram52_checked : box30300_6_gram52.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram51_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram52_run box30300_6_gram52_left_eq box30300_6_gram52_right_eq box30300_6_gram53_checked box30300_6_gram54_checked

private def box30300_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram51_right.bind (run row30300Orientation.signs 32 0x549343924382536293615361312032103298319893b7b3a7a36553629761b3619361713032103196709676a19061905163a893b7b3a797b571a5a19575a492546052a6b1b361a3615061a941312075ba96b863a842b6a1957465b265216575a4b594b1946184b86498548154a6b1ba61a361a941312093b853a8a195b465746582652165b19461848564a954a654965491548154))).map Grid.toRows)
private def box30300_6_gram55_run0 : Option (Grid 12) := box30300_6_gram55_run0Rows.map Grid.ofRows
private theorem box30300_6_gram55_run0_eq : (box30300_6_gram51_right.bind (run row30300Orientation.signs 32 0x549343924382536293615361312032103298319893b7b3a7a36553629761b3619361713032103196709676a19061905163a893b7b3a797b571a5a19575a492546052a6b1b361a3615061a941312075ba96b863a842b6a1957465b265216575a4b594b1946184b86498548154a6b1ba61a361a941312093b853a8a195b465746582652165b19461848564a954a654965491548154)) = box30300_6_gram55_run0 := by decide +kernel

private def box30300_6_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram55_run0.bind (run row30300Orientation.signs 32 0x549343924382536293615361312032103298319893b7b3a7a36553629761b3619361713032103196709676a19061905163a893b7b3a797b571a5a19575a492546052a6b1b361a3615061a941312075ba96b863a8))).map Grid.toRows)
private def box30300_6_gram55_run32 : Option (Grid 12) := box30300_6_gram55_run32Rows.map Grid.ofRows
private theorem box30300_6_gram55_run32_eq : (box30300_6_gram55_run0.bind (run row30300Orientation.signs 32 0x549343924382536293615361312032103298319893b7b3a7a36553629761b3619361713032103196709676a19061905163a893b7b3a797b571a5a19575a492546052a6b1b361a3615061a941312075ba96b863a8)) = box30300_6_gram55_run32 := by decide +kernel

private def box30300_6_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram55_run32.bind (run row30300Orientation.signs 10 0x5493439243825362936153613120321032983198))).map Grid.toRows)
private def box30300_6_gram55_run64 : Option (Grid 12) := box30300_6_gram55_run64Rows.map Grid.ofRows
private theorem box30300_6_gram55_run64_eq : (box30300_6_gram55_run32.bind (run row30300Orientation.signs 10 0x5493439243825362936153613120321032983198)) = box30300_6_gram55_run64 := by decide +kernel

private theorem box30300_6_gram55_run : box30300_6_gram51_right.bind (run row30300Orientation.signs 74 0x549343924382536293615361312032103298319893b7b3a7a36553629761b3619361713032103196709676a19061905163a893b7b3a797b571a5a19575a492546052a6b1b361a3615061a941312075ba96b863a842b6a1957465b265216575a4b594b1946184b86498548154a6b1ba61a361a941312093b853a8a195b465746582652165b19461848564a954a654965491548154) = box30300_6_gram55_run64 :=
  run_from_eq row30300Orientation.signs 32 42 0x549343924382536293615361312032103298319893b7b3a7a36553629761b3619361713032103196709676a19061905163a893b7b3a797b571a5a19575a492546052a6b1b361a3615061a941312075ba96b863a842b6a1957465b265216575a4b594b1946184b86498548154a6b1ba61a361a941312093b853a8a195b465746582652165b19461848564a954a654965491548154 box30300_6_gram55_run0_eq (run_from_eq row30300Orientation.signs 32 10 0x549343924382536293615361312032103298319893b7b3a7a36553629761b3619361713032103196709676a19061905163a893b7b3a797b571a5a19575a492546052a6b1b361a3615061a941312075ba96b863a8 box30300_6_gram55_run32_eq (box30300_6_gram55_run64_eq))

def box30300_6_gram55 : Tree 12 := .close 74 0x549343924382536293615361312032103298319893b7b3a7a36553629761b3619361713032103196709676a19061905163a893b7b3a797b571a5a19575a492546052a6b1b361a3615061a941312075ba96b863a842b6a1957465b265216575a4b594b1946184b86498548154a6b1ba61a361a941312093b853a8a195b465746582652165b19461848564a954a654965491548154
private theorem box30300_6_gram55_checked : box30300_6_gram55.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram51_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram55_run (by decide +kernel)

def box30300_6_gram51 : Tree 12 := .split 13 0xa6b1b36131208196b194b286a195b465826521658564a6549654 4 5 (95752475061410) box30300_6_gram52 box30300_6_gram55
private theorem box30300_6_gram51_checked : box30300_6_gram51.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram47_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram51_run box30300_6_gram51_left_eq box30300_6_gram51_right_eq box30300_6_gram52_checked box30300_6_gram55_checked

def box30300_6_gram47 : Tree 12 := .split 7 0xa954a941a195a941b194a9549154 5 6 (95078056290220) box30300_6_gram48 box30300_6_gram51
private theorem box30300_6_gram47_checked : box30300_6_gram47.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram46_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram47_run box30300_6_gram47_left_eq box30300_6_gram47_right_eq box30300_6_gram48_checked box30300_6_gram51_checked

private def box30300_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram46_right.bind (run row30300Orientation.signs 32 0x71a575baa195a6b1ba61a941a195a954a941a195a941a195a941a195a9413120a1952165b594b1946184a9418196b286b46582658564a954a654965491548154))).map Grid.toRows)
private def box30300_6_gram56_run0 : Option (Grid 12) := box30300_6_gram56_run0Rows.map Grid.ofRows
private theorem box30300_6_gram56_run0_eq : (box30300_6_gram46_right.bind (run row30300Orientation.signs 32 0x71a575baa195a6b1ba61a941a195a954a941a195a941a195a941a195a9413120a1952165b594b1946184a9418196b286b46582658564a954a654965491548154)) = box30300_6_gram56_run0 := by decide +kernel

private theorem box30300_6_gram56_run : box30300_6_gram46_right.bind (run row30300Orientation.signs 32 0x71a575baa195a6b1ba61a941a195a954a941a195a941a195a941a195a9413120a1952165b594b1946184a9418196b286b46582658564a954a654965491548154) = box30300_6_gram56_run0 :=
  box30300_6_gram56_run0_eq

private def box30300_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram56_run0 0 0 5 6 (95078056290220) false).map Grid.toRows)
private def box30300_6_gram56_left : Option (Grid 12) := box30300_6_gram56_leftRows.map Grid.ofRows
private theorem box30300_6_gram56_left_eq : splitChild? row30300Orientation.signs box30300_6_gram56_run0 0 0 5 6 (95078056290220) false = box30300_6_gram56_left := by decide +kernel

private def box30300_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram56_run0 0 0 5 6 (95078056290220) true).map Grid.toRows)
private def box30300_6_gram56_right : Option (Grid 12) := box30300_6_gram56_rightRows.map Grid.ofRows
private theorem box30300_6_gram56_right_eq : splitChild? row30300Orientation.signs box30300_6_gram56_run0 0 0 5 6 (95078056290220) true = box30300_6_gram56_right := by decide +kernel

private def box30300_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram56_left.bind (run row30300Orientation.signs 5 0x93b8a361312021658564))).map Grid.toRows)
private def box30300_6_gram57_run0 : Option (Grid 12) := box30300_6_gram57_run0Rows.map Grid.ofRows
private theorem box30300_6_gram57_run0_eq : (box30300_6_gram56_left.bind (run row30300Orientation.signs 5 0x93b8a361312021658564)) = box30300_6_gram57_run0 := by decide +kernel

private theorem box30300_6_gram57_run : box30300_6_gram56_left.bind (run row30300Orientation.signs 5 0x93b8a361312021658564) = box30300_6_gram57_run0 :=
  box30300_6_gram57_run0_eq

private def box30300_6_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram57_run0 0 0 4 5 (107396839211476) false).map Grid.toRows)
private def box30300_6_gram57_left : Option (Grid 12) := box30300_6_gram57_leftRows.map Grid.ofRows
private theorem box30300_6_gram57_left_eq : splitChild? row30300Orientation.signs box30300_6_gram57_run0 0 0 4 5 (107396839211476) false = box30300_6_gram57_left := by decide +kernel

private def box30300_6_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram57_run0 0 0 4 5 (107396839211476) true).map Grid.toRows)
private def box30300_6_gram57_right : Option (Grid 12) := box30300_6_gram57_rightRows.map Grid.ofRows
private theorem box30300_6_gram57_right_eq : splitChild? row30300Orientation.signs box30300_6_gram57_run0 0 0 4 5 (107396839211476) true = box30300_6_gram57_right := by decide +kernel

private def box30300_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram57_left.bind (run row30300Orientation.signs 32 0x93b7b361b3a7319697b571a5a195746575a4a6b176a1a3619051a94175ba63a893b7b3a797b571a5a195746575a45042a6b1ba61b361a3614051a941502175ba96b863a8a195746575a4a6b1ba61a361a941312042b6a1957465b2652165b594b194a9549854965491546154))).map Grid.toRows)
private def box30300_6_gram58_run0 : Option (Grid 12) := box30300_6_gram58_run0Rows.map Grid.ofRows
private theorem box30300_6_gram58_run0_eq : (box30300_6_gram57_left.bind (run row30300Orientation.signs 32 0x93b7b361b3a7319697b571a5a195746575a4a6b176a1a3619051a94175ba63a893b7b3a797b571a5a195746575a45042a6b1ba61b361a3614051a941502175ba96b863a8a195746575a4a6b1ba61a361a941312042b6a1957465b2652165b594b194a9549854965491546154)) = box30300_6_gram58_run0 := by decide +kernel

private def box30300_6_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram58_run0.bind (run row30300Orientation.signs 22 0x93b7b361b3a7319697b571a5a195746575a4a6b176a1a3619051a94175ba63a893b7b3a797b571a5a1957465))).map Grid.toRows)
private def box30300_6_gram58_run32 : Option (Grid 12) := box30300_6_gram58_run32Rows.map Grid.ofRows
private theorem box30300_6_gram58_run32_eq : (box30300_6_gram58_run0.bind (run row30300Orientation.signs 22 0x93b7b361b3a7319697b571a5a195746575a4a6b176a1a3619051a94175ba63a893b7b3a797b571a5a1957465)) = box30300_6_gram58_run32 := by decide +kernel

private theorem box30300_6_gram58_run : box30300_6_gram57_left.bind (run row30300Orientation.signs 54 0x93b7b361b3a7319697b571a5a195746575a4a6b176a1a3619051a94175ba63a893b7b3a797b571a5a195746575a45042a6b1ba61b361a3614051a941502175ba96b863a8a195746575a4a6b1ba61a361a941312042b6a1957465b2652165b594b194a9549854965491546154) = box30300_6_gram58_run32 :=
  run_from_eq row30300Orientation.signs 32 22 0x93b7b361b3a7319697b571a5a195746575a4a6b176a1a3619051a94175ba63a893b7b3a797b571a5a195746575a45042a6b1ba61b361a3614051a941502175ba96b863a8a195746575a4a6b1ba61a361a941312042b6a1957465b2652165b594b194a9549854965491546154 box30300_6_gram58_run0_eq (box30300_6_gram58_run32_eq)

private def box30300_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram58_run32 0 0 5 6 (89719917132774) false).map Grid.toRows)
private def box30300_6_gram58_left : Option (Grid 12) := box30300_6_gram58_leftRows.map Grid.ofRows
private theorem box30300_6_gram58_left_eq : splitChild? row30300Orientation.signs box30300_6_gram58_run32 0 0 5 6 (89719917132774) false = box30300_6_gram58_left := by decide +kernel

private def box30300_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram58_run32 0 0 5 6 (89719917132774) true).map Grid.toRows)
private def box30300_6_gram58_right : Option (Grid 12) := box30300_6_gram58_rightRows.map Grid.ofRows
private theorem box30300_6_gram58_right_eq : splitChild? row30300Orientation.signs box30300_6_gram58_run32 0 0 5 6 (89719917132774) true = box30300_6_gram58_right := by decide +kernel

private def box30300_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram58_left.bind (run row30300Orientation.signs 22 0x93b7b3a79761b361a361936171303120321031a6b196709671a5a195a985a685216561949864856496546052))).map Grid.toRows)
private def box30300_6_gram59_run0 : Option (Grid 12) := box30300_6_gram59_run0Rows.map Grid.ofRows
private theorem box30300_6_gram59_run0_eq : (box30300_6_gram58_left.bind (run row30300Orientation.signs 22 0x93b7b3a79761b361a361936171303120321031a6b196709671a5a195a985a685216561949864856496546052)) = box30300_6_gram59_run0 := by decide +kernel

private theorem box30300_6_gram59_run : box30300_6_gram58_left.bind (run row30300Orientation.signs 22 0x93b7b3a79761b361a361936171303120321031a6b196709671a5a195a985a685216561949864856496546052) = box30300_6_gram59_run0 :=
  box30300_6_gram59_run0_eq

def box30300_6_gram59 : Tree 12 := .close 22 0x93b7b3a79761b361a361936171303120321031a6b196709671a5a195a985a685216561949864856496546052
private theorem box30300_6_gram59_checked : box30300_6_gram59.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram58_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram59_run (by decide +kernel)

private def box30300_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram58_right.bind (run row30300Orientation.signs 32 0x9143439243829361312032103298319893b7b3a7216561849854925481549761b361a36193617130312063a83196709697b582654265b165216575a48564a654965461546052))).map Grid.toRows)
private def box30300_6_gram60_run0 : Option (Grid 12) := box30300_6_gram60_run0Rows.map Grid.ofRows
private theorem box30300_6_gram60_run0_eq : (box30300_6_gram58_right.bind (run row30300Orientation.signs 32 0x9143439243829361312032103298319893b7b3a7216561849854925481549761b361a36193617130312063a83196709697b582654265b165216575a48564a654965461546052)) = box30300_6_gram60_run0 := by decide +kernel

private def box30300_6_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram60_run0.bind (run row30300Orientation.signs 3 0x914343924382))).map Grid.toRows)
private def box30300_6_gram60_run32 : Option (Grid 12) := box30300_6_gram60_run32Rows.map Grid.ofRows
private theorem box30300_6_gram60_run32_eq : (box30300_6_gram60_run0.bind (run row30300Orientation.signs 3 0x914343924382)) = box30300_6_gram60_run32 := by decide +kernel

private theorem box30300_6_gram60_run : box30300_6_gram58_right.bind (run row30300Orientation.signs 35 0x9143439243829361312032103298319893b7b3a7216561849854925481549761b361a36193617130312063a83196709697b582654265b165216575a48564a654965461546052) = box30300_6_gram60_run32 :=
  run_from_eq row30300Orientation.signs 32 3 0x9143439243829361312032103298319893b7b3a7216561849854925481549761b361a36193617130312063a83196709697b582654265b165216575a48564a654965461546052 box30300_6_gram60_run0_eq (box30300_6_gram60_run32_eq)

def box30300_6_gram60 : Tree 12 := .close 35 0x9143439243829361312032103298319893b7b3a7216561849854925481549761b361a36193617130312063a83196709697b582654265b165216575a48564a654965461546052
private theorem box30300_6_gram60_checked : box30300_6_gram60.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram58_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram60_run (by decide +kernel)

def box30300_6_gram58 : Tree 12 := .split 54 0x93b7b361b3a7319697b571a5a195746575a4a6b176a1a3619051a94175ba63a893b7b3a797b571a5a195746575a45042a6b1ba61b361a3614051a941502175ba96b863a8a195746575a4a6b1ba61a361a941312042b6a1957465b2652165b594b194a9549854965491546154 5 6 (89719917132774) box30300_6_gram59 box30300_6_gram60
private theorem box30300_6_gram58_checked : box30300_6_gram58.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram57_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram58_run box30300_6_gram58_left_eq box30300_6_gram58_right_eq box30300_6_gram59_checked box30300_6_gram60_checked

private def box30300_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram57_right.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a7319697329761b361a36193619251329032403120321063a872a893b772b631a6b37697b592a571a5a195b265a265216575a471a4b594b1942194618498548154876343929042a6b176a1b361936190514051a9415021312075ba63a842b692a571a5a195b4657465b2658265b1652165b594b1946194219461848564a954a6549654a254915481545042))).map Grid.toRows)
private def box30300_6_gram61_run0 : Option (Grid 12) := box30300_6_gram61_run0Rows.map Grid.ofRows
private theorem box30300_6_gram61_run0_eq : (box30300_6_gram57_right.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a7319697329761b361a36193619251329032403120321063a872a893b772b631a6b37697b592a571a5a195b265a265216575a471a4b594b1942194618498548154876343929042a6b176a1b361936190514051a9415021312075ba63a842b692a571a5a195b4657465b2658265b1652165b594b1946194219461848564a954a6549654a254915481545042)) = box30300_6_gram61_run0 := by decide +kernel

private def box30300_6_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram61_run0.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a7319697329761b361a36193619251329032403120321063a872a893b772b631a6b37697b592a571a5a195b265a265216575a471a4b594b1942194618498548154876343929042a6b176a1))).map Grid.toRows)
private def box30300_6_gram61_run32 : Option (Grid 12) := box30300_6_gram61_run32Rows.map Grid.ofRows
private theorem box30300_6_gram61_run32_eq : (box30300_6_gram61_run0.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a7319697329761b361a36193619251329032403120321063a872a893b772b631a6b37697b592a571a5a195b265a265216575a471a4b594b1942194618498548154876343929042a6b176a1)) = box30300_6_gram61_run32 := by decide +kernel

private def box30300_6_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram61_run32.bind (run row30300Orientation.signs 12 0x9321213031203298319893b7b3a7319697329761b361a361))).map Grid.toRows)
private def box30300_6_gram61_run64 : Option (Grid 12) := box30300_6_gram61_run64Rows.map Grid.ofRows
private theorem box30300_6_gram61_run64_eq : (box30300_6_gram61_run32.bind (run row30300Orientation.signs 12 0x9321213031203298319893b7b3a7319697329761b361a361)) = box30300_6_gram61_run64 := by decide +kernel

private theorem box30300_6_gram61_run : box30300_6_gram57_right.bind (run row30300Orientation.signs 76 0x9321213031203298319893b7b3a7319697329761b361a36193619251329032403120321063a872a893b772b631a6b37697b592a571a5a195b265a265216575a471a4b594b1942194618498548154876343929042a6b176a1b361936190514051a9415021312075ba63a842b692a571a5a195b4657465b2658265b1652165b594b1946194219461848564a954a6549654a254915481545042) = box30300_6_gram61_run64 :=
  run_from_eq row30300Orientation.signs 32 44 0x9321213031203298319893b7b3a7319697329761b361a36193619251329032403120321063a872a893b772b631a6b37697b592a571a5a195b265a265216575a471a4b594b1942194618498548154876343929042a6b176a1b361936190514051a9415021312075ba63a842b692a571a5a195b4657465b2658265b1652165b594b1946194219461848564a954a6549654a254915481545042 box30300_6_gram61_run0_eq (run_from_eq row30300Orientation.signs 32 12 0x9321213031203298319893b7b3a7319697329761b361a36193619251329032403120321063a872a893b772b631a6b37697b592a571a5a195b265a265216575a471a4b594b1942194618498548154876343929042a6b176a1 box30300_6_gram61_run32_eq (box30300_6_gram61_run64_eq))

def box30300_6_gram61 : Tree 12 := .close 76 0x9321213031203298319893b7b3a7319697329761b361a36193619251329032403120321063a872a893b772b631a6b37697b592a571a5a195b265a265216575a471a4b594b1942194618498548154876343929042a6b176a1b361936190514051a9415021312075ba63a842b692a571a5a195b4657465b2658265b1652165b594b1946194219461848564a954a6549654a254915481545042
private theorem box30300_6_gram61_checked : box30300_6_gram61.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram57_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram61_run (by decide +kernel)

def box30300_6_gram57 : Tree 12 := .split 5 0x93b8a361312021658564 4 5 (107396839211476) box30300_6_gram58 box30300_6_gram61
private theorem box30300_6_gram57_checked : box30300_6_gram57.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram56_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram57_run box30300_6_gram57_left_eq box30300_6_gram57_right_eq box30300_6_gram58_checked box30300_6_gram61_checked

private def box30300_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram56_right.bind (run row30300Orientation.signs 32 0x954343924382536293613120321063a85398329893b753b73196b37697b575a4a6b176a1b3619361316075ba96b863a893b742b6b37697b571a592857465b265216575a4b594b1946184b864985481546052504276a1ba61b361a361312075ba93b863a8b59842b6b4657465b2658265b165216598648564a6549654b561a361))).map Grid.toRows)
private def box30300_6_gram62_run0 : Option (Grid 12) := box30300_6_gram62_run0Rows.map Grid.ofRows
private theorem box30300_6_gram62_run0_eq : (box30300_6_gram56_right.bind (run row30300Orientation.signs 32 0x954343924382536293613120321063a85398329893b753b73196b37697b575a4a6b176a1b3619361316075ba96b863a893b742b6b37697b571a592857465b265216575a4b594b1946184b864985481546052504276a1ba61b361a361312075ba93b863a8b59842b6b4657465b2658265b165216598648564a6549654b561a361)) = box30300_6_gram62_run0 := by decide +kernel

private def box30300_6_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram62_run0.bind (run row30300Orientation.signs 32 0x954343924382536293613120321063a85398329893b753b73196b37697b575a4a6b176a1b3619361316075ba96b863a893b742b6b37697b571a592857465b265))).map Grid.toRows)
private def box30300_6_gram62_run32 : Option (Grid 12) := box30300_6_gram62_run32Rows.map Grid.ofRows
private theorem box30300_6_gram62_run32_eq : (box30300_6_gram62_run0.bind (run row30300Orientation.signs 32 0x954343924382536293613120321063a85398329893b753b73196b37697b575a4a6b176a1b3619361316075ba96b863a893b742b6b37697b571a592857465b265)) = box30300_6_gram62_run32 := by decide +kernel

private theorem box30300_6_gram62_run : box30300_6_gram56_right.bind (run row30300Orientation.signs 64 0x954343924382536293613120321063a85398329893b753b73196b37697b575a4a6b176a1b3619361316075ba96b863a893b742b6b37697b571a592857465b265216575a4b594b1946184b864985481546052504276a1ba61b361a361312075ba93b863a8b59842b6b4657465b2658265b165216598648564a6549654b561a361) = box30300_6_gram62_run32 :=
  run_from_eq row30300Orientation.signs 32 32 0x954343924382536293613120321063a85398329893b753b73196b37697b575a4a6b176a1b3619361316075ba96b863a893b742b6b37697b571a592857465b265216575a4b594b1946184b864985481546052504276a1ba61b361a361312075ba93b863a8b59842b6b4657465b2658265b165216598648564a6549654b561a361 box30300_6_gram62_run0_eq (box30300_6_gram62_run32_eq)

def box30300_6_gram62 : Tree 12 := .close 64 0x954343924382536293613120321063a85398329893b753b73196b37697b575a4a6b176a1b3619361316075ba96b863a893b742b6b37697b571a592857465b265216575a4b594b1946184b864985481546052504276a1ba61b361a361312075ba93b863a8b59842b6b4657465b2658265b165216598648564a6549654b561a361
private theorem box30300_6_gram62_checked : box30300_6_gram62.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram56_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram62_run (by decide +kernel)

def box30300_6_gram56 : Tree 12 := .split 32 0x71a575baa195a6b1ba61a941a195a954a941a195a941a195a941a195a9413120a1952165b594b1946184a9418196b286b46582658564a954a654965491548154 5 6 (95078056290220) box30300_6_gram57 box30300_6_gram62
private theorem box30300_6_gram56_checked : box30300_6_gram56.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram46_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram56_run box30300_6_gram56_left_eq box30300_6_gram56_right_eq box30300_6_gram57_checked box30300_6_gram62_checked

def box30300_6_gram46 : Tree 12 := .split 1 0xa654 4 5 (101574657136443) box30300_6_gram47 box30300_6_gram56
private theorem box30300_6_gram46_checked : box30300_6_gram46.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram36_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram46_run box30300_6_gram46_left_eq box30300_6_gram46_right_eq box30300_6_gram47_checked box30300_6_gram56_checked

def box30300_6_gram36 : Tree 12 := .split 2 0x21949154 5 6 (84361777975328) box30300_6_gram37 box30300_6_gram46
theorem box30300_6_gram36_checked : box30300_6_gram36.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram36_run box30300_6_gram36_left_eq box30300_6_gram36_right_eq box30300_6_gram37_checked box30300_6_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
