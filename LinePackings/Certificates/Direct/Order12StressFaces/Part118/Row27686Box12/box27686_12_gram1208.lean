module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1207_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_12_gram1208_run0 : Option (Grid 12) := box27686_12_gram1208_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1208_run0_eq : (box27686_12_gram1207_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_12_gram1208_run0 := by decide +kernel

private theorem box27686_12_gram1208_run : box27686_12_gram1207_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_12_gram1208_run0 :=
  box27686_12_gram1208_run0_eq

private def box27686_12_gram1208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1208_run0 0 0 1 7 (-36714209002398) false).map Grid.toRows)
private def box27686_12_gram1208_left : Option (Grid 12) := box27686_12_gram1208_leftRows.map Grid.ofRows
private theorem box27686_12_gram1208_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1208_run0 0 0 1 7 (-36714209002398) false = box27686_12_gram1208_left := by decide +kernel

private def box27686_12_gram1208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1208_run0 0 0 1 7 (-36714209002398) true).map Grid.toRows)
private def box27686_12_gram1208_right : Option (Grid 12) := box27686_12_gram1208_rightRows.map Grid.ofRows
private theorem box27686_12_gram1208_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1208_run0 0 0 1 7 (-36714209002398) true = box27686_12_gram1208_right := by decide +kernel

private def box27686_12_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1208_left.bind (run row27686Orientation.signs 25 0xa871873171a88174874184909840817387a1408184719031849084a7918381738073914387a19871a4714371973187317031))).map Grid.toRows)
private def box27686_12_gram1209_run0 : Option (Grid 12) := box27686_12_gram1209_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1209_run0_eq : (box27686_12_gram1208_left.bind (run row27686Orientation.signs 25 0xa871873171a88174874184909840817387a1408184719031849084a7918381738073914387a19871a4714371973187317031)) = box27686_12_gram1209_run0 := by decide +kernel

private theorem box27686_12_gram1209_run : box27686_12_gram1208_left.bind (run row27686Orientation.signs 25 0xa871873171a88174874184909840817387a1408184719031849084a7918381738073914387a19871a4714371973187317031) = box27686_12_gram1209_run0 :=
  box27686_12_gram1209_run0_eq

def box27686_12_gram1209 : Tree 12 := .close 25 0xa871873171a88174874184909840817387a1408184719031849084a7918381738073914387a19871a4714371973187317031
private theorem box27686_12_gram1209_checked : box27686_12_gram1209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1208_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1209_run (by decide +kernel)

private def box27686_12_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1208_right.bind (run row27686Orientation.signs 7 0xa0819230a273a0738073a3717031))).map Grid.toRows)
private def box27686_12_gram1210_run0 : Option (Grid 12) := box27686_12_gram1210_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1210_run0_eq : (box27686_12_gram1208_right.bind (run row27686Orientation.signs 7 0xa0819230a273a0738073a3717031)) = box27686_12_gram1210_run0 := by decide +kernel

private theorem box27686_12_gram1210_run : box27686_12_gram1208_right.bind (run row27686Orientation.signs 7 0xa0819230a273a0738073a3717031) = box27686_12_gram1210_run0 :=
  box27686_12_gram1210_run0_eq

private def box27686_12_gram1210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1210_run0 0 0 3 7 (122232113791020) false).map Grid.toRows)
private def box27686_12_gram1210_left : Option (Grid 12) := box27686_12_gram1210_leftRows.map Grid.ofRows
private theorem box27686_12_gram1210_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1210_run0 0 0 3 7 (122232113791020) false = box27686_12_gram1210_left := by decide +kernel

private def box27686_12_gram1210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1210_run0 0 0 3 7 (122232113791020) true).map Grid.toRows)
private def box27686_12_gram1210_right : Option (Grid 12) := box27686_12_gram1210_rightRows.map Grid.ofRows
private theorem box27686_12_gram1210_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1210_run0 0 0 3 7 (122232113791020) true = box27686_12_gram1210_right := by decide +kernel

private def box27686_12_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1210_left.bind (run row27686Orientation.signs 3 0x217370313270))).map Grid.toRows)
private def box27686_12_gram1211_run0 : Option (Grid 12) := box27686_12_gram1211_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1211_run0_eq : (box27686_12_gram1210_left.bind (run row27686Orientation.signs 3 0x217370313270)) = box27686_12_gram1211_run0 := by decide +kernel

private theorem box27686_12_gram1211_run : box27686_12_gram1210_left.bind (run row27686Orientation.signs 3 0x217370313270) = box27686_12_gram1211_run0 :=
  box27686_12_gram1211_run0_eq

private def box27686_12_gram1211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1211_run0 0 0 1 10 (78228204475852) false).map Grid.toRows)
private def box27686_12_gram1211_left : Option (Grid 12) := box27686_12_gram1211_leftRows.map Grid.ofRows
private theorem box27686_12_gram1211_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1211_run0 0 0 1 10 (78228204475852) false = box27686_12_gram1211_left := by decide +kernel

private def box27686_12_gram1211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1211_run0 0 0 1 10 (78228204475852) true).map Grid.toRows)
private def box27686_12_gram1211_right : Option (Grid 12) := box27686_12_gram1211_rightRows.map Grid.ofRows
private theorem box27686_12_gram1211_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1211_run0 0 0 1 10 (78228204475852) true = box27686_12_gram1211_right := by decide +kernel

private def box27686_12_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1211_left.bind (run row27686Orientation.signs 32 0x6472b0624297b197b78192a021a0b197b781a27121a0b183607287a1a08170814081a971a27198319731903121a08490a9806320b3989783918381738073607287a184a1a0817081a2719831903132709183817321a09830b0a8a983b7838473a073807387a175a1a471a371a271))).map Grid.toRows)
private def box27686_12_gram1212_run0 : Option (Grid 12) := box27686_12_gram1212_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1212_run0_eq : (box27686_12_gram1211_left.bind (run row27686Orientation.signs 32 0x6472b0624297b197b78192a021a0b197b781a27121a0b183607287a1a08170814081a971a27198319731903121a08490a9806320b3989783918381738073607287a184a1a0817081a2719831903132709183817321a09830b0a8a983b7838473a073807387a175a1a471a371a271)) = box27686_12_gram1212_run0 := by decide +kernel

private def box27686_12_gram1212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1212_run0.bind (run row27686Orientation.signs 23 0x6472b0624297b197b78192a021a0b197b781a27121a0b183607287a1a08170814081a971a27198319731903121a0))).map Grid.toRows)
private def box27686_12_gram1212_run32 : Option (Grid 12) := box27686_12_gram1212_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1212_run32_eq : (box27686_12_gram1212_run0.bind (run row27686Orientation.signs 23 0x6472b0624297b197b78192a021a0b197b781a27121a0b183607287a1a08170814081a971a27198319731903121a0)) = box27686_12_gram1212_run32 := by decide +kernel

private theorem box27686_12_gram1212_run : box27686_12_gram1211_left.bind (run row27686Orientation.signs 55 0x6472b0624297b197b78192a021a0b197b781a27121a0b183607287a1a08170814081a971a27198319731903121a08490a9806320b3989783918381738073607287a184a1a0817081a2719831903132709183817321a09830b0a8a983b7838473a073807387a175a1a471a371a271) = box27686_12_gram1212_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x6472b0624297b197b78192a021a0b197b781a27121a0b183607287a1a08170814081a971a27198319731903121a08490a9806320b3989783918381738073607287a184a1a0817081a2719831903132709183817321a09830b0a8a983b7838473a073807387a175a1a471a371a271 box27686_12_gram1212_run0_eq (box27686_12_gram1212_run32_eq)

private def box27686_12_gram1212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1212_run32 0 0 1 7 (-28389158544188) false).map Grid.toRows)
private def box27686_12_gram1212_left : Option (Grid 12) := box27686_12_gram1212_leftRows.map Grid.ofRows
private theorem box27686_12_gram1212_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1212_run32 0 0 1 7 (-28389158544188) false = box27686_12_gram1212_left := by decide +kernel

private def box27686_12_gram1212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1212_run32 0 0 1 7 (-28389158544188) true).map Grid.toRows)
private def box27686_12_gram1212_right : Option (Grid 12) := box27686_12_gram1212_rightRows.map Grid.ofRows
private theorem box27686_12_gram1212_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1212_run32 0 0 1 7 (-28389158544188) true = box27686_12_gram1212_right := by decide +kernel

private def box27686_12_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1212_left.bind (run row27686Orientation.signs 32 0x80b990b880739843b07287a1b781b2817081847143718271874121a08490b1809840b09843a782a7b297b197978391838173a073807387a184a1b781a471a371a271974187317031))).map Grid.toRows)
private def box27686_12_gram1213_run0 : Option (Grid 12) := box27686_12_gram1213_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1213_run0_eq : (box27686_12_gram1212_left.bind (run row27686Orientation.signs 32 0x80b990b880739843b07287a1b781b2817081847143718271874121a08490b1809840b09843a782a7b297b197978391838173a073807387a184a1b781a471a371a271974187317031)) = box27686_12_gram1213_run0 := by decide +kernel

private def box27686_12_gram1213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1213_run0.bind (run row27686Orientation.signs 4 0x80b990b880739843))).map Grid.toRows)
private def box27686_12_gram1213_run32 : Option (Grid 12) := box27686_12_gram1213_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1213_run32_eq : (box27686_12_gram1213_run0.bind (run row27686Orientation.signs 4 0x80b990b880739843)) = box27686_12_gram1213_run32 := by decide +kernel

private theorem box27686_12_gram1213_run : box27686_12_gram1212_left.bind (run row27686Orientation.signs 36 0x80b990b880739843b07287a1b781b2817081847143718271874121a08490b1809840b09843a782a7b297b197978391838173a073807387a184a1b781a471a371a271974187317031) = box27686_12_gram1213_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x80b990b880739843b07287a1b781b2817081847143718271874121a08490b1809840b09843a782a7b297b197978391838173a073807387a184a1b781a471a371a271974187317031 box27686_12_gram1213_run0_eq (box27686_12_gram1213_run32_eq)

def box27686_12_gram1213 : Tree 12 := .close 36 0x80b990b880739843b07287a1b781b2817081847143718271874121a08490b1809840b09843a782a7b297b197978391838173a073807387a184a1b781a471a371a271974187317031
private theorem box27686_12_gram1213_checked : box27686_12_gram1213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1212_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1213_run (by decide +kernel)

private def box27686_12_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1212_right.bind (run row27686Orientation.signs 32 0x8064649296726472607292a0768086b960a996b84297a685967260728571a271765192a021a0864042a7a983a07380736453607287a175a184a1a971a4715471a371637153714371a271765197317031))).map Grid.toRows)
private def box27686_12_gram1214_run0 : Option (Grid 12) := box27686_12_gram1214_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1214_run0_eq : (box27686_12_gram1212_right.bind (run row27686Orientation.signs 32 0x8064649296726472607292a0768086b960a996b84297a685967260728571a271765192a021a0864042a7a983a07380736453607287a175a184a1a971a4715471a371637153714371a271765197317031)) = box27686_12_gram1214_run0 := by decide +kernel

private def box27686_12_gram1214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1214_run0.bind (run row27686Orientation.signs 8 0x8064649296726472607292a0768086b9))).map Grid.toRows)
private def box27686_12_gram1214_run32 : Option (Grid 12) := box27686_12_gram1214_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1214_run32_eq : (box27686_12_gram1214_run0.bind (run row27686Orientation.signs 8 0x8064649296726472607292a0768086b9)) = box27686_12_gram1214_run32 := by decide +kernel

private theorem box27686_12_gram1214_run : box27686_12_gram1212_right.bind (run row27686Orientation.signs 40 0x8064649296726472607292a0768086b960a996b84297a685967260728571a271765192a021a0864042a7a983a07380736453607287a175a184a1a971a4715471a371637153714371a271765197317031) = box27686_12_gram1214_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x8064649296726472607292a0768086b960a996b84297a685967260728571a271765192a021a0864042a7a983a07380736453607287a175a184a1a971a4715471a371637153714371a271765197317031 box27686_12_gram1214_run0_eq (box27686_12_gram1214_run32_eq)

def box27686_12_gram1214 : Tree 12 := .close 40 0x8064649296726472607292a0768086b960a996b84297a685967260728571a271765192a021a0864042a7a983a07380736453607287a175a184a1a971a4715471a371637153714371a271765197317031
private theorem box27686_12_gram1214_checked : box27686_12_gram1214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1212_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1214_run (by decide +kernel)

def box27686_12_gram1212 : Tree 12 := .split 55 0x6472b0624297b197b78192a021a0b197b781a27121a0b183607287a1a08170814081a971a27198319731903121a08490a9806320b3989783918381738073607287a184a1a0817081a2719831903132709183817321a09830b0a8a983b7838473a073807387a175a1a471a371a271 1 7 (-28389158544188) box27686_12_gram1213 box27686_12_gram1214
private theorem box27686_12_gram1212_checked : box27686_12_gram1212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1211_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1212_run box27686_12_gram1212_left_eq box27686_12_gram1212_right_eq box27686_12_gram1213_checked box27686_12_gram1214_checked

private def box27686_12_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1211_right.bind (run row27686Orientation.signs 6 0x4031983043a784738173a471))).map Grid.toRows)
private def box27686_12_gram1215_run0 : Option (Grid 12) := box27686_12_gram1215_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1215_run0_eq : (box27686_12_gram1211_right.bind (run row27686Orientation.signs 6 0x4031983043a784738173a471)) = box27686_12_gram1215_run0 := by decide +kernel

private theorem box27686_12_gram1215_run : box27686_12_gram1211_right.bind (run row27686Orientation.signs 6 0x4031983043a784738173a471) = box27686_12_gram1215_run0 :=
  box27686_12_gram1215_run0_eq

private def box27686_12_gram1215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1215_run0 0 0 1 7 (-28389158544188) false).map Grid.toRows)
private def box27686_12_gram1215_left : Option (Grid 12) := box27686_12_gram1215_leftRows.map Grid.ofRows
private theorem box27686_12_gram1215_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1215_run0 0 0 1 7 (-28389158544188) false = box27686_12_gram1215_left := by decide +kernel

private def box27686_12_gram1215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1215_run0 0 0 1 7 (-28389158544188) true).map Grid.toRows)
private def box27686_12_gram1215_right : Option (Grid 12) := box27686_12_gram1215_rightRows.map Grid.ofRows
private theorem box27686_12_gram1215_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1215_run0 0 0 1 7 (-28389158544188) true = box27686_12_gram1215_right := by decide +kernel

private def box27686_12_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1215_left.bind (run row27686Orientation.signs 32 0x7680762086b960a996b8a685967287a185719741854192a08490a980a94098408640608491838173807364536472637287a142a1a08140818471547153714371a2717651903121a084903270984043a791838173a07380739143607287a175a184a1a471a3716371a27187317031))).map Grid.toRows)
private def box27686_12_gram1216_run0 : Option (Grid 12) := box27686_12_gram1216_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1216_run0_eq : (box27686_12_gram1215_left.bind (run row27686Orientation.signs 32 0x7680762086b960a996b8a685967287a185719741854192a08490a980a94098408640608491838173807364536472637287a142a1a08140818471547153714371a2717651903121a084903270984043a791838173a07380739143607287a175a184a1a471a3716371a27187317031)) = box27686_12_gram1216_run0 := by decide +kernel

private def box27686_12_gram1216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1216_run0.bind (run row27686Orientation.signs 23 0x7680762086b960a996b8a685967287a185719741854192a08490a980a94098408640608491838173807364536472))).map Grid.toRows)
private def box27686_12_gram1216_run32 : Option (Grid 12) := box27686_12_gram1216_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1216_run32_eq : (box27686_12_gram1216_run0.bind (run row27686Orientation.signs 23 0x7680762086b960a996b8a685967287a185719741854192a08490a980a94098408640608491838173807364536472)) = box27686_12_gram1216_run32 := by decide +kernel

private theorem box27686_12_gram1216_run : box27686_12_gram1215_left.bind (run row27686Orientation.signs 55 0x7680762086b960a996b8a685967287a185719741854192a08490a980a94098408640608491838173807364536472637287a142a1a08140818471547153714371a2717651903121a084903270984043a791838173a07380739143607287a175a184a1a471a3716371a27187317031) = box27686_12_gram1216_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x7680762086b960a996b8a685967287a185719741854192a08490a980a94098408640608491838173807364536472637287a142a1a08140818471547153714371a2717651903121a084903270984043a791838173a07380739143607287a175a184a1a471a3716371a27187317031 box27686_12_gram1216_run0_eq (box27686_12_gram1216_run32_eq)

def box27686_12_gram1216 : Tree 12 := .close 55 0x7680762086b960a996b8a685967287a185719741854192a08490a980a94098408640608491838173807364536472637287a142a1a08140818471547153714371a2717651903121a084903270984043a791838173a07380739143607287a175a184a1a471a3716371a27187317031
private theorem box27686_12_gram1216_checked : box27686_12_gram1216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1215_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1216_run (by decide +kernel)

private def box27686_12_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1215_right.bind (run row27686Orientation.signs 32 0x864064537692967292a0634096b86453a971a2719731903184908640634021a79783807364539143607287a184a1a27198314390632021a77653914364726072a271765140516320612042738173217387a150a15471537132709830a9838173a07380735073a072607287a175a1a471a3716371437176517031))).map Grid.toRows)
private def box27686_12_gram1217_run0 : Option (Grid 12) := box27686_12_gram1217_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1217_run0_eq : (box27686_12_gram1215_right.bind (run row27686Orientation.signs 32 0x864064537692967292a0634096b86453a971a2719731903184908640634021a79783807364539143607287a184a1a27198314390632021a77653914364726072a271765140516320612042738173217387a150a15471537132709830a9838173a07380735073a072607287a175a1a471a3716371437176517031)) = box27686_12_gram1217_run0 := by decide +kernel

private def box27686_12_gram1217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1217_run0.bind (run row27686Orientation.signs 29 0x864064537692967292a0634096b86453a971a2719731903184908640634021a79783807364539143607287a184a1a27198314390632021a77653))).map Grid.toRows)
private def box27686_12_gram1217_run32 : Option (Grid 12) := box27686_12_gram1217_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1217_run32_eq : (box27686_12_gram1217_run0.bind (run row27686Orientation.signs 29 0x864064537692967292a0634096b86453a971a2719731903184908640634021a79783807364539143607287a184a1a27198314390632021a77653)) = box27686_12_gram1217_run32 := by decide +kernel

private theorem box27686_12_gram1217_run : box27686_12_gram1215_right.bind (run row27686Orientation.signs 61 0x864064537692967292a0634096b86453a971a2719731903184908640634021a79783807364539143607287a184a1a27198314390632021a77653914364726072a271765140516320612042738173217387a150a15471537132709830a9838173a07380735073a072607287a175a1a471a3716371437176517031) = box27686_12_gram1217_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x864064537692967292a0634096b86453a971a2719731903184908640634021a79783807364539143607287a184a1a27198314390632021a77653914364726072a271765140516320612042738173217387a150a15471537132709830a9838173a07380735073a072607287a175a1a471a3716371437176517031 box27686_12_gram1217_run0_eq (box27686_12_gram1217_run32_eq)

private def box27686_12_gram1217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1217_run32 0 0 3 7 (116235177880837) false).map Grid.toRows)
private def box27686_12_gram1217_left : Option (Grid 12) := box27686_12_gram1217_leftRows.map Grid.ofRows
private theorem box27686_12_gram1217_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1217_run32 0 0 3 7 (116235177880837) false = box27686_12_gram1217_left := by decide +kernel

private def box27686_12_gram1217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1217_run32 0 0 3 7 (116235177880837) true).map Grid.toRows)
private def box27686_12_gram1217_right : Option (Grid 12) := box27686_12_gram1217_rightRows.map Grid.ofRows
private theorem box27686_12_gram1217_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1217_run32 0 0 3 7 (116235177880837) true = box27686_12_gram1217_right := by decide +kernel

private def box27686_12_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1217_left.bind (run row27686Orientation.signs 25 0x87636372763263717680637086b996b880737692967287a1983192a0327086408173a07380736453a0726072a37153717031))).map Grid.toRows)
private def box27686_12_gram1218_run0 : Option (Grid 12) := box27686_12_gram1218_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1218_run0_eq : (box27686_12_gram1217_left.bind (run row27686Orientation.signs 25 0x87636372763263717680637086b996b880737692967287a1983192a0327086408173a07380736453a0726072a37153717031)) = box27686_12_gram1218_run0 := by decide +kernel

private theorem box27686_12_gram1218_run : box27686_12_gram1217_left.bind (run row27686Orientation.signs 25 0x87636372763263717680637086b996b880737692967287a1983192a0327086408173a07380736453a0726072a37153717031) = box27686_12_gram1218_run0 :=
  box27686_12_gram1218_run0_eq

def box27686_12_gram1218 : Tree 12 := .close 25 0x87636372763263717680637086b996b880737692967287a1983192a0327086408173a07380736453a0726072a37153717031
private theorem box27686_12_gram1218_checked : box27686_12_gram1218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1217_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1218_run (by decide +kernel)

private def box27686_12_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1217_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68675857396726352763287a152a18571527198319731762192a0a9806370327098302130612086b996b832a781732173a07380739143904376929672a0726072a9719871a371637153714371973170313270))).map Grid.toRows)
private def box27686_12_gram1219_run0 : Option (Grid 12) := box27686_12_gram1219_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1219_run0_eq : (box27686_12_gram1217_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68675857396726352763287a152a18571527198319731762192a0a9806370327098302130612086b996b832a781732173a07380739143904376929672a0726072a9719871a371637153714371973170313270)) = box27686_12_gram1219_run0 := by decide +kernel

private def box27686_12_gram1219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1219_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b68675857396726352763287a152a185715271))).map Grid.toRows)
private def box27686_12_gram1219_run32 : Option (Grid 12) := box27686_12_gram1219_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1219_run32_eq : (box27686_12_gram1219_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b68675857396726352763287a152a185715271)) = box27686_12_gram1219_run32 := by decide +kernel

private theorem box27686_12_gram1219_run : box27686_12_gram1217_right.bind (run row27686Orientation.signs 45 0x63b996b8b39898b68675857396726352763287a152a18571527198319731762192a0a9806370327098302130612086b996b832a781732173a07380739143904376929672a0726072a9719871a371637153714371973170313270) = box27686_12_gram1219_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b68675857396726352763287a152a18571527198319731762192a0a9806370327098302130612086b996b832a781732173a07380739143904376929672a0726072a9719871a371637153714371973170313270 box27686_12_gram1219_run0_eq (box27686_12_gram1219_run32_eq)

def box27686_12_gram1219 : Tree 12 := .close 45 0x63b996b8b39898b68675857396726352763287a152a18571527198319731762192a0a9806370327098302130612086b996b832a781732173a07380739143904376929672a0726072a9719871a371637153714371973170313270
private theorem box27686_12_gram1219_checked : box27686_12_gram1219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1217_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1219_run (by decide +kernel)

def box27686_12_gram1217 : Tree 12 := .split 61 0x864064537692967292a0634096b86453a971a2719731903184908640634021a79783807364539143607287a184a1a27198314390632021a77653914364726072a271765140516320612042738173217387a150a15471537132709830a9838173a07380735073a072607287a175a1a471a3716371437176517031 3 7 (116235177880837) box27686_12_gram1218 box27686_12_gram1219
private theorem box27686_12_gram1217_checked : box27686_12_gram1217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1215_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1217_run box27686_12_gram1217_left_eq box27686_12_gram1217_right_eq box27686_12_gram1218_checked box27686_12_gram1219_checked

def box27686_12_gram1215 : Tree 12 := .split 6 0x4031983043a784738173a471 1 7 (-28389158544188) box27686_12_gram1216 box27686_12_gram1217
private theorem box27686_12_gram1215_checked : box27686_12_gram1215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1211_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1215_run box27686_12_gram1215_left_eq box27686_12_gram1215_right_eq box27686_12_gram1216_checked box27686_12_gram1217_checked

def box27686_12_gram1211 : Tree 12 := .split 3 0x217370313270 1 10 (78228204475852) box27686_12_gram1212 box27686_12_gram1215
private theorem box27686_12_gram1211_checked : box27686_12_gram1211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1210_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1211_run box27686_12_gram1211_left_eq box27686_12_gram1211_right_eq box27686_12_gram1212_checked box27686_12_gram1215_checked

private def box27686_12_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1210_right.bind (run row27686Orientation.signs 32 0xb197b781b197b781b197b781b197b781b297b1979783b1839183817387a13270b398817387a1b7817081827198319731903192a0a980b1802180b098b197b783978391838173807387a1b781a081a971a2718271983197319031a9802180b0a882a7918382738173a073807391439871a3714371973187317031))).map Grid.toRows)
private def box27686_12_gram1220_run0 : Option (Grid 12) := box27686_12_gram1220_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1220_run0_eq : (box27686_12_gram1210_right.bind (run row27686Orientation.signs 32 0xb197b781b197b781b197b781b197b781b297b1979783b1839183817387a13270b398817387a1b7817081827198319731903192a0a980b1802180b098b197b783978391838173807387a1b781a081a971a2718271983197319031a9802180b0a882a7918382738173a073807391439871a3714371973187317031)) = box27686_12_gram1220_run0 := by decide +kernel

private def box27686_12_gram1220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1220_run0.bind (run row27686Orientation.signs 29 0xb197b781b197b781b197b781b197b781b297b1979783b1839183817387a13270b398817387a1b7817081827198319731903192a0a980b1802180))).map Grid.toRows)
private def box27686_12_gram1220_run32 : Option (Grid 12) := box27686_12_gram1220_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1220_run32_eq : (box27686_12_gram1220_run0.bind (run row27686Orientation.signs 29 0xb197b781b197b781b197b781b197b781b297b1979783b1839183817387a13270b398817387a1b7817081827198319731903192a0a980b1802180)) = box27686_12_gram1220_run32 := by decide +kernel

private theorem box27686_12_gram1220_run : box27686_12_gram1210_right.bind (run row27686Orientation.signs 61 0xb197b781b197b781b197b781b197b781b297b1979783b1839183817387a13270b398817387a1b7817081827198319731903192a0a980b1802180b098b197b783978391838173807387a1b781a081a971a2718271983197319031a9802180b0a882a7918382738173a073807391439871a3714371973187317031) = box27686_12_gram1220_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xb197b781b197b781b197b781b197b781b297b1979783b1839183817387a13270b398817387a1b7817081827198319731903192a0a980b1802180b098b197b783978391838173807387a1b781a081a971a2718271983197319031a9802180b0a882a7918382738173a073807391439871a3714371973187317031 box27686_12_gram1220_run0_eq (box27686_12_gram1220_run32_eq)

private def box27686_12_gram1220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1220_run32 0 0 1 10 (78228204475852) false).map Grid.toRows)
private def box27686_12_gram1220_left : Option (Grid 12) := box27686_12_gram1220_leftRows.map Grid.ofRows
private theorem box27686_12_gram1220_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1220_run32 0 0 1 10 (78228204475852) false = box27686_12_gram1220_left := by decide +kernel

private def box27686_12_gram1220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1220_run32 0 0 1 10 (78228204475852) true).map Grid.toRows)
private def box27686_12_gram1220_right : Option (Grid 12) := box27686_12_gram1220_rightRows.map Grid.ofRows
private theorem box27686_12_gram1220_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1220_run32 0 0 1 10 (78228204475852) true = box27686_12_gram1220_right := by decide +kernel

private def box27686_12_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1220_left.bind (run row27686Orientation.signs 22 0x907397b2b792b781b28192a082a0a980b1802180b098b19797839183718381738073b07287a1b781b281a081))).map Grid.toRows)
private def box27686_12_gram1221_run0 : Option (Grid 12) := box27686_12_gram1221_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1221_run0_eq : (box27686_12_gram1220_left.bind (run row27686Orientation.signs 22 0x907397b2b792b781b28192a082a0a980b1802180b098b19797839183718381738073b07287a1b781b281a081)) = box27686_12_gram1221_run0 := by decide +kernel

private theorem box27686_12_gram1221_run : box27686_12_gram1220_left.bind (run row27686Orientation.signs 22 0x907397b2b792b781b28192a082a0a980b1802180b098b19797839183718381738073b07287a1b781b281a081) = box27686_12_gram1221_run0 :=
  box27686_12_gram1221_run0_eq

def box27686_12_gram1221 : Tree 12 := .close 22 0x907397b2b792b781b28192a082a0a980b1802180b098b19797839183718381738073b07287a1b781b281a081
private theorem box27686_12_gram1221_checked : box27686_12_gram1221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1220_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1221_run (by decide +kernel)

private def box27686_12_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1220_right.bind (run row27686Orientation.signs 32 0x917397b2b762b2a192a0ba8076b9b197b7929672b072b781b281a081a2718271765192a0a980213032a7b197978391838173807387a175a1a081ba71a971a371a271))).map Grid.toRows)
private def box27686_12_gram1222_run0 : Option (Grid 12) := box27686_12_gram1222_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1222_run0_eq : (box27686_12_gram1220_right.bind (run row27686Orientation.signs 32 0x917397b2b762b2a192a0ba8076b9b197b7929672b072b781b281a081a2718271765192a0a980213032a7b197978391838173807387a175a1a081ba71a971a371a271)) = box27686_12_gram1222_run0 := by decide +kernel

private def box27686_12_gram1222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1222_run0.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_12_gram1222_run32 : Option (Grid 12) := box27686_12_gram1222_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1222_run32_eq : (box27686_12_gram1222_run0.bind (run row27686Orientation.signs 1 0x9173)) = box27686_12_gram1222_run32 := by decide +kernel

private theorem box27686_12_gram1222_run : box27686_12_gram1220_right.bind (run row27686Orientation.signs 33 0x917397b2b762b2a192a0ba8076b9b197b7929672b072b781b281a081a2718271765192a0a980213032a7b197978391838173807387a175a1a081ba71a971a371a271) = box27686_12_gram1222_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x917397b2b762b2a192a0ba8076b9b197b7929672b072b781b281a081a2718271765192a0a980213032a7b197978391838173807387a175a1a081ba71a971a371a271 box27686_12_gram1222_run0_eq (box27686_12_gram1222_run32_eq)

def box27686_12_gram1222 : Tree 12 := .close 33 0x917397b2b762b2a192a0ba8076b9b197b7929672b072b781b281a081a2718271765192a0a980213032a7b197978391838173807387a175a1a081ba71a971a371a271
private theorem box27686_12_gram1222_checked : box27686_12_gram1222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1220_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1222_run (by decide +kernel)

def box27686_12_gram1220 : Tree 12 := .split 61 0xb197b781b197b781b197b781b197b781b297b1979783b1839183817387a13270b398817387a1b7817081827198319731903192a0a980b1802180b098b197b783978391838173807387a1b781a081a971a2718271983197319031a9802180b0a882a7918382738173a073807391439871a3714371973187317031 1 10 (78228204475852) box27686_12_gram1221 box27686_12_gram1222
private theorem box27686_12_gram1220_checked : box27686_12_gram1220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1210_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1220_run box27686_12_gram1220_left_eq box27686_12_gram1220_right_eq box27686_12_gram1221_checked box27686_12_gram1222_checked

def box27686_12_gram1210 : Tree 12 := .split 7 0xa0819230a273a0738073a3717031 3 7 (122232113791020) box27686_12_gram1211 box27686_12_gram1220
private theorem box27686_12_gram1210_checked : box27686_12_gram1210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1208_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1210_run box27686_12_gram1210_left_eq box27686_12_gram1210_right_eq box27686_12_gram1211_checked box27686_12_gram1220_checked

def box27686_12_gram1208 : Tree 12 := .split 1 0x87a1 1 7 (-36714209002398) box27686_12_gram1209 box27686_12_gram1210
theorem box27686_12_gram1208_checked : box27686_12_gram1208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1207_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1208_run box27686_12_gram1208_left_eq box27686_12_gram1208_right_eq box27686_12_gram1209_checked box27686_12_gram1210_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
