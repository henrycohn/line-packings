module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1249_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_13_gram1250_run0 : Option (Grid 12) := box27686_13_gram1250_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1250_run0_eq : (box27686_13_gram1249_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_13_gram1250_run0 := by decide +kernel

private theorem box27686_13_gram1250_run : box27686_13_gram1249_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_13_gram1250_run0 :=
  box27686_13_gram1250_run0_eq

private def box27686_13_gram1250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1250_run0 0 0 1 7 (-37020257933287) false).map Grid.toRows)
private def box27686_13_gram1250_left : Option (Grid 12) := box27686_13_gram1250_leftRows.map Grid.ofRows
private theorem box27686_13_gram1250_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1250_run0 0 0 1 7 (-37020257933287) false = box27686_13_gram1250_left := by decide +kernel

private def box27686_13_gram1250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1250_run0 0 0 1 7 (-37020257933287) true).map Grid.toRows)
private def box27686_13_gram1250_right : Option (Grid 12) := box27686_13_gram1250_rightRows.map Grid.ofRows
private theorem box27686_13_gram1250_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1250_run0 0 0 1 7 (-37020257933287) true = box27686_13_gram1250_right := by decide +kernel

private def box27686_13_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1250_left.bind (run row27686Orientation.signs 26 0x718387a1817487a1849098408173807387a17081408184719031849084a7918381738073914387a19871a4714371973187317031))).map Grid.toRows)
private def box27686_13_gram1251_run0 : Option (Grid 12) := box27686_13_gram1251_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1251_run0_eq : (box27686_13_gram1250_left.bind (run row27686Orientation.signs 26 0x718387a1817487a1849098408173807387a17081408184719031849084a7918381738073914387a19871a4714371973187317031)) = box27686_13_gram1251_run0 := by decide +kernel

private theorem box27686_13_gram1251_run : box27686_13_gram1250_left.bind (run row27686Orientation.signs 26 0x718387a1817487a1849098408173807387a17081408184719031849084a7918381738073914387a19871a4714371973187317031) = box27686_13_gram1251_run0 :=
  box27686_13_gram1251_run0_eq

def box27686_13_gram1251 : Tree 12 := .close 26 0x718387a1817487a1849098408173807387a17081408184719031849084a7918381738073914387a19871a4714371973187317031
private theorem box27686_13_gram1251_checked : box27686_13_gram1251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1250_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1251_run (by decide +kernel)

private def box27686_13_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1250_right.bind (run row27686Orientation.signs 3 0x9230a273a371))).map Grid.toRows)
private def box27686_13_gram1252_run0 : Option (Grid 12) := box27686_13_gram1252_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1252_run0_eq : (box27686_13_gram1250_right.bind (run row27686Orientation.signs 3 0x9230a273a371)) = box27686_13_gram1252_run0 := by decide +kernel

private theorem box27686_13_gram1252_run : box27686_13_gram1250_right.bind (run row27686Orientation.signs 3 0x9230a273a371) = box27686_13_gram1252_run0 :=
  box27686_13_gram1252_run0_eq

private def box27686_13_gram1252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1252_run0 0 0 3 7 (122514847646283) false).map Grid.toRows)
private def box27686_13_gram1252_left : Option (Grid 12) := box27686_13_gram1252_leftRows.map Grid.ofRows
private theorem box27686_13_gram1252_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1252_run0 0 0 3 7 (122514847646283) false = box27686_13_gram1252_left := by decide +kernel

private def box27686_13_gram1252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1252_run0 0 0 3 7 (122514847646283) true).map Grid.toRows)
private def box27686_13_gram1252_right : Option (Grid 12) := box27686_13_gram1252_rightRows.map Grid.ofRows
private theorem box27686_13_gram1252_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1252_run0 0 0 3 7 (122514847646283) true = box27686_13_gram1252_right := by decide +kernel

private def box27686_13_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1252_left.bind (run row27686Orientation.signs 3 0x217332707031))).map Grid.toRows)
private def box27686_13_gram1253_run0 : Option (Grid 12) := box27686_13_gram1253_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1253_run0_eq : (box27686_13_gram1252_left.bind (run row27686Orientation.signs 3 0x217332707031)) = box27686_13_gram1253_run0 := by decide +kernel

private theorem box27686_13_gram1253_run : box27686_13_gram1252_left.bind (run row27686Orientation.signs 3 0x217332707031) = box27686_13_gram1253_run0 :=
  box27686_13_gram1253_run0_eq

private def box27686_13_gram1253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1253_run0 0 0 1 10 (78657869258930) false).map Grid.toRows)
private def box27686_13_gram1253_left : Option (Grid 12) := box27686_13_gram1253_leftRows.map Grid.ofRows
private theorem box27686_13_gram1253_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1253_run0 0 0 1 10 (78657869258930) false = box27686_13_gram1253_left := by decide +kernel

private def box27686_13_gram1253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1253_run0 0 0 1 10 (78657869258930) true).map Grid.toRows)
private def box27686_13_gram1253_right : Option (Grid 12) := box27686_13_gram1253_rightRows.map Grid.ofRows
private theorem box27686_13_gram1253_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1253_run0 0 0 1 10 (78657869258930) true = box27686_13_gram1253_right := by decide +kernel

private def box27686_13_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1253_left.bind (run row27686Orientation.signs 32 0xb1976472b78192a021a0b197b781a27121a04297b197b781a27192a021a06320b1834081a27184904390a9803270b3989783607287a184a1a08170814081a971983197319031a98091838173807387a184a19830b0a8b78384738173a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_13_gram1254_run0 : Option (Grid 12) := box27686_13_gram1254_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1254_run0_eq : (box27686_13_gram1253_left.bind (run row27686Orientation.signs 32 0xb1976472b78192a021a0b197b781a27121a04297b197b781a27192a021a06320b1834081a27184904390a9803270b3989783607287a184a1a08170814081a971983197319031a98091838173807387a184a19830b0a8b78384738173a073807387a175a1a471a371)) = box27686_13_gram1254_run0 := by decide +kernel

private def box27686_13_gram1254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1254_run0.bind (run row27686Orientation.signs 20 0xb1976472b78192a021a0b197b781a27121a04297b197b781a27192a021a06320b1834081a2718490))).map Grid.toRows)
private def box27686_13_gram1254_run32 : Option (Grid 12) := box27686_13_gram1254_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1254_run32_eq : (box27686_13_gram1254_run0.bind (run row27686Orientation.signs 20 0xb1976472b78192a021a0b197b781a27121a04297b197b781a27192a021a06320b1834081a2718490)) = box27686_13_gram1254_run32 := by decide +kernel

private theorem box27686_13_gram1254_run : box27686_13_gram1253_left.bind (run row27686Orientation.signs 52 0xb1976472b78192a021a0b197b781a27121a04297b197b781a27192a021a06320b1834081a27184904390a9803270b3989783607287a184a1a08170814081a971983197319031a98091838173807387a184a19830b0a8b78384738173a073807387a175a1a471a371) = box27686_13_gram1254_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb1976472b78192a021a0b197b781a27121a04297b197b781a27192a021a06320b1834081a27184904390a9803270b3989783607287a184a1a08170814081a971983197319031a98091838173807387a184a19830b0a8b78384738173a073807387a175a1a471a371 box27686_13_gram1254_run0_eq (box27686_13_gram1254_run32_eq)

private def box27686_13_gram1254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1254_run32 0 0 1 7 (-28812685135175) false).map Grid.toRows)
private def box27686_13_gram1254_left : Option (Grid 12) := box27686_13_gram1254_leftRows.map Grid.ofRows
private theorem box27686_13_gram1254_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1254_run32 0 0 1 7 (-28812685135175) false = box27686_13_gram1254_left := by decide +kernel

private def box27686_13_gram1254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1254_run32 0 0 1 7 (-28812685135175) true).map Grid.toRows)
private def box27686_13_gram1254_right : Option (Grid 12) := box27686_13_gram1254_rightRows.map Grid.ofRows
private theorem box27686_13_gram1254_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1254_run32 0 0 1 7 (-28812685135175) true = box27686_13_gram1254_right := by decide +kernel

private def box27686_13_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1254_left.bind (run row27686Orientation.signs 32 0x762076b960b8b0986084978380736453b79296726472b072607287a142a1b781b2817081408184715471827197418741903192a021a08490a98098408640b297b1979783918382738173a073807376536453647287a175a184a154a142a1b781a971a471a37163714371a271974187317031))).map Grid.toRows)
private def box27686_13_gram1255_run0 : Option (Grid 12) := box27686_13_gram1255_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1255_run0_eq : (box27686_13_gram1254_left.bind (run row27686Orientation.signs 32 0x762076b960b8b0986084978380736453b79296726472b072607287a142a1b781b2817081408184715471827197418741903192a021a08490a98098408640b297b1979783918382738173a073807376536453647287a175a184a154a142a1b781a971a471a37163714371a271974187317031)) = box27686_13_gram1255_run0 := by decide +kernel

private def box27686_13_gram1255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1255_run0.bind (run row27686Orientation.signs 25 0x762076b960b8b0986084978380736453b79296726472b072607287a142a1b781b28170814081847154718271974187419031))).map Grid.toRows)
private def box27686_13_gram1255_run32 : Option (Grid 12) := box27686_13_gram1255_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1255_run32_eq : (box27686_13_gram1255_run0.bind (run row27686Orientation.signs 25 0x762076b960b8b0986084978380736453b79296726472b072607287a142a1b781b28170814081847154718271974187419031)) = box27686_13_gram1255_run32 := by decide +kernel

private theorem box27686_13_gram1255_run : box27686_13_gram1254_left.bind (run row27686Orientation.signs 57 0x762076b960b8b0986084978380736453b79296726472b072607287a142a1b781b2817081408184715471827197418741903192a021a08490a98098408640b297b1979783918382738173a073807376536453647287a175a184a154a142a1b781a971a471a37163714371a271974187317031) = box27686_13_gram1255_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x762076b960b8b0986084978380736453b79296726472b072607287a142a1b781b2817081408184715471827197418741903192a021a08490a98098408640b297b1979783918382738173a073807376536453647287a175a184a154a142a1b781a971a471a37163714371a271974187317031 box27686_13_gram1255_run0_eq (box27686_13_gram1255_run32_eq)

def box27686_13_gram1255 : Tree 12 := .close 57 0x762076b960b8b0986084978380736453b79296726472b072607287a142a1b781b2817081408184715471827197418741903192a021a08490a98098408640b297b1979783918382738173a073807376536453647287a175a184a154a142a1b781a971a471a37163714371a271974187317031
private theorem box27686_13_gram1255_checked : box27686_13_gram1255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1254_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1255_run (by decide +kernel)

private def box27686_13_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1254_right.bind (run row27686Orientation.signs 32 0x31203287218782b6864086b996b8b2976453b7929672b781408154716371537192a086406320b297b1976175a9839783a07380736453607287a175a184a1b781a971a4715471a371637153714371a271765197317031))).map Grid.toRows)
private def box27686_13_gram1256_run0 : Option (Grid 12) := box27686_13_gram1256_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1256_run0_eq : (box27686_13_gram1254_right.bind (run row27686Orientation.signs 32 0x31203287218782b6864086b996b8b2976453b7929672b781408154716371537192a086406320b297b1976175a9839783a07380736453607287a175a184a1b781a971a4715471a371637153714371a271765197317031)) = box27686_13_gram1256_run0 := by decide +kernel

private def box27686_13_gram1256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1256_run0.bind (run row27686Orientation.signs 11 0x31203287218782b6864086b996b8b2976453b7929672))).map Grid.toRows)
private def box27686_13_gram1256_run32 : Option (Grid 12) := box27686_13_gram1256_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1256_run32_eq : (box27686_13_gram1256_run0.bind (run row27686Orientation.signs 11 0x31203287218782b6864086b996b8b2976453b7929672)) = box27686_13_gram1256_run32 := by decide +kernel

private theorem box27686_13_gram1256_run : box27686_13_gram1254_right.bind (run row27686Orientation.signs 43 0x31203287218782b6864086b996b8b2976453b7929672b781408154716371537192a086406320b297b1976175a9839783a07380736453607287a175a184a1b781a971a4715471a371637153714371a271765197317031) = box27686_13_gram1256_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x31203287218782b6864086b996b8b2976453b7929672b781408154716371537192a086406320b297b1976175a9839783a07380736453607287a175a184a1b781a971a4715471a371637153714371a271765197317031 box27686_13_gram1256_run0_eq (box27686_13_gram1256_run32_eq)

def box27686_13_gram1256 : Tree 12 := .close 43 0x31203287218782b6864086b996b8b2976453b7929672b781408154716371537192a086406320b297b1976175a9839783a07380736453607287a175a184a1b781a971a4715471a371637153714371a271765197317031
private theorem box27686_13_gram1256_checked : box27686_13_gram1256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1254_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1256_run (by decide +kernel)

def box27686_13_gram1254 : Tree 12 := .split 52 0xb1976472b78192a021a0b197b781a27121a04297b197b781a27192a021a06320b1834081a27184904390a9803270b3989783607287a184a1a08170814081a971983197319031a98091838173807387a184a19830b0a8b78384738173a073807387a175a1a471a371 1 7 (-28812685135175) box27686_13_gram1255 box27686_13_gram1256
private theorem box27686_13_gram1254_checked : box27686_13_gram1254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1253_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1254_run box27686_13_gram1254_left_eq box27686_13_gram1254_right_eq box27686_13_gram1255_checked box27686_13_gram1256_checked

private def box27686_13_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1253_right.bind (run row27686Orientation.signs 8 0xa081983084738173a073807387a175a1))).map Grid.toRows)
private def box27686_13_gram1257_run0 : Option (Grid 12) := box27686_13_gram1257_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1257_run0_eq : (box27686_13_gram1253_right.bind (run row27686Orientation.signs 8 0xa081983084738173a073807387a175a1)) = box27686_13_gram1257_run0 := by decide +kernel

private theorem box27686_13_gram1257_run : box27686_13_gram1253_right.bind (run row27686Orientation.signs 8 0xa081983084738173a073807387a175a1) = box27686_13_gram1257_run0 :=
  box27686_13_gram1257_run0_eq

private def box27686_13_gram1257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1257_run0 0 0 1 7 (-28812685135175) false).map Grid.toRows)
private def box27686_13_gram1257_left : Option (Grid 12) := box27686_13_gram1257_leftRows.map Grid.ofRows
private theorem box27686_13_gram1257_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1257_run0 0 0 1 7 (-28812685135175) false = box27686_13_gram1257_left := by decide +kernel

private def box27686_13_gram1257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1257_run0 0 0 1 7 (-28812685135175) true).map Grid.toRows)
private def box27686_13_gram1257_right : Option (Grid 12) := box27686_13_gram1257_rightRows.map Grid.ofRows
private theorem box27686_13_gram1257_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1257_run0 0 0 1 7 (-28812685135175) true = box27686_13_gram1257_right := by decide +kernel

private def box27686_13_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1257_left.bind (run row27686Orientation.signs 32 0x64a06490a6809680a4806480867087609840a620762086b960a996b8a685967287a1a0814081857184718541903192a08490a980a940984086406084918381738073975364536472637287a142a1a08140818471547153714371a27176519541903121a084903270984043a791838173a07380739143607287a175a184a1a4715471a37163714371a271327187317031))).map Grid.toRows)
private def box27686_13_gram1258_run0 : Option (Grid 12) := box27686_13_gram1258_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1258_run0_eq : (box27686_13_gram1257_left.bind (run row27686Orientation.signs 32 0x64a06490a6809680a4806480867087609840a620762086b960a996b8a685967287a1a0814081857184718541903192a08490a980a940984086406084918381738073975364536472637287a142a1a08140818471547153714371a27176519541903121a084903270984043a791838173a07380739143607287a175a184a1a4715471a37163714371a271327187317031)) = box27686_13_gram1258_run0 := by decide +kernel

private def box27686_13_gram1258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1258_run0.bind (run row27686Orientation.signs 32 0x64a06490a6809680a4806480867087609840a620762086b960a996b8a685967287a1a0814081857184718541903192a08490a980a940984086406084918381738073975364536472637287a142a1a081))).map Grid.toRows)
private def box27686_13_gram1258_run32 : Option (Grid 12) := box27686_13_gram1258_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1258_run32_eq : (box27686_13_gram1258_run0.bind (run row27686Orientation.signs 32 0x64a06490a6809680a4806480867087609840a620762086b960a996b8a685967287a1a0814081857184718541903192a08490a980a940984086406084918381738073975364536472637287a142a1a081)) = box27686_13_gram1258_run32 := by decide +kernel

private def box27686_13_gram1258_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1258_run32.bind (run row27686Orientation.signs 8 0x64a06490a6809680a480648086708760))).map Grid.toRows)
private def box27686_13_gram1258_run64 : Option (Grid 12) := box27686_13_gram1258_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1258_run64_eq : (box27686_13_gram1258_run32.bind (run row27686Orientation.signs 8 0x64a06490a6809680a480648086708760)) = box27686_13_gram1258_run64 := by decide +kernel

private theorem box27686_13_gram1258_run : box27686_13_gram1257_left.bind (run row27686Orientation.signs 72 0x64a06490a6809680a4806480867087609840a620762086b960a996b8a685967287a1a0814081857184718541903192a08490a980a940984086406084918381738073975364536472637287a142a1a08140818471547153714371a27176519541903121a084903270984043a791838173a07380739143607287a175a184a1a4715471a37163714371a271327187317031) = box27686_13_gram1258_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x64a06490a6809680a4806480867087609840a620762086b960a996b8a685967287a1a0814081857184718541903192a08490a980a940984086406084918381738073975364536472637287a142a1a08140818471547153714371a27176519541903121a084903270984043a791838173a07380739143607287a175a184a1a4715471a37163714371a271327187317031 box27686_13_gram1258_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x64a06490a6809680a4806480867087609840a620762086b960a996b8a685967287a1a0814081857184718541903192a08490a980a940984086406084918381738073975364536472637287a142a1a081 box27686_13_gram1258_run32_eq (box27686_13_gram1258_run64_eq))

def box27686_13_gram1258 : Tree 12 := .close 72 0x64a06490a6809680a4806480867087609840a620762086b960a996b8a685967287a1a0814081857184718541903192a08490a980a940984086406084918381738073975364536472637287a142a1a08140818471547153714371a27176519541903121a084903270984043a791838173a07380739143607287a175a184a1a4715471a37163714371a271327187317031
private theorem box27686_13_gram1258_checked : box27686_13_gram1258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1257_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1258_run (by decide +kernel)

private def box27686_13_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1257_right.bind (run row27686Orientation.signs 32 0x96b8864064537692967292a0637096b876929672a27192a021a04390864096b821a79783a971a271405121a08640632080736453647287a184a150a154715371a2714051983197319031503121a08490327098306320a98342738173a073807350739143a072607287a175a184a1a4715471a371637153714371a27176517031))).map Grid.toRows)
private def box27686_13_gram1259_run0 : Option (Grid 12) := box27686_13_gram1259_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1259_run0_eq : (box27686_13_gram1257_right.bind (run row27686Orientation.signs 32 0x96b8864064537692967292a0637096b876929672a27192a021a04390864096b821a79783a971a271405121a08640632080736453647287a184a150a154715371a2714051983197319031503121a08490327098306320a98342738173a073807350739143a072607287a175a184a1a4715471a371637153714371a27176517031)) = box27686_13_gram1259_run0 := by decide +kernel

private def box27686_13_gram1259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1259_run0.bind (run row27686Orientation.signs 32 0x96b8864064537692967292a0637096b876929672a27192a021a04390864096b821a79783a971a271405121a08640632080736453647287a184a150a154715371))).map Grid.toRows)
private def box27686_13_gram1259_run32 : Option (Grid 12) := box27686_13_gram1259_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1259_run32_eq : (box27686_13_gram1259_run0.bind (run row27686Orientation.signs 32 0x96b8864064537692967292a0637096b876929672a27192a021a04390864096b821a79783a971a271405121a08640632080736453647287a184a150a154715371)) = box27686_13_gram1259_run32 := by decide +kernel

private theorem box27686_13_gram1259_run : box27686_13_gram1257_right.bind (run row27686Orientation.signs 64 0x96b8864064537692967292a0637096b876929672a27192a021a04390864096b821a79783a971a271405121a08640632080736453647287a184a150a154715371a2714051983197319031503121a08490327098306320a98342738173a073807350739143a072607287a175a184a1a4715471a371637153714371a27176517031) = box27686_13_gram1259_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x96b8864064537692967292a0637096b876929672a27192a021a04390864096b821a79783a971a271405121a08640632080736453647287a184a150a154715371a2714051983197319031503121a08490327098306320a98342738173a073807350739143a072607287a175a184a1a4715471a371637153714371a27176517031 box27686_13_gram1259_run0_eq (box27686_13_gram1259_run32_eq)

private def box27686_13_gram1259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1259_run32 0 0 3 7 (116524912871943) false).map Grid.toRows)
private def box27686_13_gram1259_left : Option (Grid 12) := box27686_13_gram1259_leftRows.map Grid.ofRows
private theorem box27686_13_gram1259_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1259_run32 0 0 3 7 (116524912871943) false = box27686_13_gram1259_left := by decide +kernel

private def box27686_13_gram1259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1259_run32 0 0 3 7 (116524912871943) true).map Grid.toRows)
private def box27686_13_gram1259_right : Option (Grid 12) := box27686_13_gram1259_rightRows.map Grid.ofRows
private theorem box27686_13_gram1259_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1259_run32 0 0 3 7 (116524912871943) true = box27686_13_gram1259_right := by decide +kernel

private def box27686_13_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1259_left.bind (run row27686Orientation.signs 27 0x876363726371762121a0768086b996b8617561737692967292a06370327086409830a9839783a07380736453a0726072a37153717031))).map Grid.toRows)
private def box27686_13_gram1260_run0 : Option (Grid 12) := box27686_13_gram1260_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1260_run0_eq : (box27686_13_gram1259_left.bind (run row27686Orientation.signs 27 0x876363726371762121a0768086b996b8617561737692967292a06370327086409830a9839783a07380736453a0726072a37153717031)) = box27686_13_gram1260_run0 := by decide +kernel

private theorem box27686_13_gram1260_run : box27686_13_gram1259_left.bind (run row27686Orientation.signs 27 0x876363726371762121a0768086b996b8617561737692967292a06370327086409830a9839783a07380736453a0726072a37153717031) = box27686_13_gram1260_run0 :=
  box27686_13_gram1260_run0_eq

def box27686_13_gram1260 : Tree 12 := .close 27 0x876363726371762121a0768086b996b8617561737692967292a06370327086409830a9839783a07380736453a0726072a37153717031
private theorem box27686_13_gram1260_checked : box27686_13_gram1260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1259_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1260_run (by decide +kernel)

private def box27686_13_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1259_right.bind (run row27686Orientation.signs 28 0x86b996b898b686758573967287a185719831762192a02130612086b996b832a781732173a07376929672a07260729871a371537197317031))).map Grid.toRows)
private def box27686_13_gram1261_run0 : Option (Grid 12) := box27686_13_gram1261_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1261_run0_eq : (box27686_13_gram1259_right.bind (run row27686Orientation.signs 28 0x86b996b898b686758573967287a185719831762192a02130612086b996b832a781732173a07376929672a07260729871a371537197317031)) = box27686_13_gram1261_run0 := by decide +kernel

private theorem box27686_13_gram1261_run : box27686_13_gram1259_right.bind (run row27686Orientation.signs 28 0x86b996b898b686758573967287a185719831762192a02130612086b996b832a781732173a07376929672a07260729871a371537197317031) = box27686_13_gram1261_run0 :=
  box27686_13_gram1261_run0_eq

def box27686_13_gram1261 : Tree 12 := .close 28 0x86b996b898b686758573967287a185719831762192a02130612086b996b832a781732173a07376929672a07260729871a371537197317031
private theorem box27686_13_gram1261_checked : box27686_13_gram1261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1259_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1261_run (by decide +kernel)

def box27686_13_gram1259 : Tree 12 := .split 64 0x96b8864064537692967292a0637096b876929672a27192a021a04390864096b821a79783a971a271405121a08640632080736453647287a184a150a154715371a2714051983197319031503121a08490327098306320a98342738173a073807350739143a072607287a175a184a1a4715471a371637153714371a27176517031 3 7 (116524912871943) box27686_13_gram1260 box27686_13_gram1261
private theorem box27686_13_gram1259_checked : box27686_13_gram1259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1257_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1259_run box27686_13_gram1259_left_eq box27686_13_gram1259_right_eq box27686_13_gram1260_checked box27686_13_gram1261_checked

def box27686_13_gram1257 : Tree 12 := .split 8 0xa081983084738173a073807387a175a1 1 7 (-28812685135175) box27686_13_gram1258 box27686_13_gram1259
private theorem box27686_13_gram1257_checked : box27686_13_gram1257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1253_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1257_run box27686_13_gram1257_left_eq box27686_13_gram1257_right_eq box27686_13_gram1258_checked box27686_13_gram1259_checked

def box27686_13_gram1253 : Tree 12 := .split 3 0x217332707031 1 10 (78657869258930) box27686_13_gram1254 box27686_13_gram1257
private theorem box27686_13_gram1253_checked : box27686_13_gram1253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1252_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1253_run box27686_13_gram1253_left_eq box27686_13_gram1253_right_eq box27686_13_gram1254_checked box27686_13_gram1257_checked

private def box27686_13_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1252_right.bind (run row27686Orientation.signs 32 0xb197b1838173807387a1b781a980218032706320b398b1837081827198319731903121803270b398b197b7839783918381738073607287a1b78198319731b0a882a7918382738173a073807391435043987163714371973187317031))).map Grid.toRows)
private def box27686_13_gram1262_run0 : Option (Grid 12) := box27686_13_gram1262_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1262_run0_eq : (box27686_13_gram1252_right.bind (run row27686Orientation.signs 32 0xb197b1838173807387a1b781a980218032706320b398b1837081827198319731903121803270b398b197b7839783918381738073607287a1b78198319731b0a882a7918382738173a073807391435043987163714371973187317031)) = box27686_13_gram1262_run0 := by decide +kernel

private def box27686_13_gram1262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1262_run0.bind (run row27686Orientation.signs 14 0xb197b1838173807387a1b781a980218032706320b398b18370818271))).map Grid.toRows)
private def box27686_13_gram1262_run32 : Option (Grid 12) := box27686_13_gram1262_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1262_run32_eq : (box27686_13_gram1262_run0.bind (run row27686Orientation.signs 14 0xb197b1838173807387a1b781a980218032706320b398b18370818271)) = box27686_13_gram1262_run32 := by decide +kernel

private theorem box27686_13_gram1262_run : box27686_13_gram1252_right.bind (run row27686Orientation.signs 46 0xb197b1838173807387a1b781a980218032706320b398b1837081827198319731903121803270b398b197b7839783918381738073607287a1b78198319731b0a882a7918382738173a073807391435043987163714371973187317031) = box27686_13_gram1262_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb197b1838173807387a1b781a980218032706320b398b1837081827198319731903121803270b398b197b7839783918381738073607287a1b78198319731b0a882a7918382738173a073807391435043987163714371973187317031 box27686_13_gram1262_run0_eq (box27686_13_gram1262_run32_eq)

private def box27686_13_gram1262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1262_run32 0 0 1 10 (78657869258930) false).map Grid.toRows)
private def box27686_13_gram1262_left : Option (Grid 12) := box27686_13_gram1262_leftRows.map Grid.ofRows
private theorem box27686_13_gram1262_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1262_run32 0 0 1 10 (78657869258930) false = box27686_13_gram1262_left := by decide +kernel

private def box27686_13_gram1262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1262_run32 0 0 1 10 (78657869258930) true).map Grid.toRows)
private def box27686_13_gram1262_right : Option (Grid 12) := box27686_13_gram1262_rightRows.map Grid.ofRows
private theorem box27686_13_gram1262_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1262_run32 0 0 1 10 (78657869258930) true = box27686_13_gram1262_right := by decide +kernel

private def box27686_13_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1262_left.bind (run row27686Orientation.signs 11 0x90b8b072b781b2812180b19797839183817387a1b781))).map Grid.toRows)
private def box27686_13_gram1263_run0 : Option (Grid 12) := box27686_13_gram1263_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1263_run0_eq : (box27686_13_gram1262_left.bind (run row27686Orientation.signs 11 0x90b8b072b781b2812180b19797839183817387a1b781)) = box27686_13_gram1263_run0 := by decide +kernel

private theorem box27686_13_gram1263_run : box27686_13_gram1262_left.bind (run row27686Orientation.signs 11 0x90b8b072b781b2812180b19797839183817387a1b781) = box27686_13_gram1263_run0 :=
  box27686_13_gram1263_run0_eq

def box27686_13_gram1263 : Tree 12 := .close 11 0x90b8b072b781b2812180b19797839183817387a1b781
private theorem box27686_13_gram1263_checked : box27686_13_gram1263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1262_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1263_run (by decide +kernel)

private def box27686_13_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1262_right.bind (run row27686Orientation.signs 32 0x60b8b098609896b798b697b6b065867380736043b79276929672647263726072b78163715031403192a04390a980327086b976b9b5974297b19797836453b7927692967287a150a1b781a0817081a97195715371a2717651983197319031403192a0a980213043a732a7b197978391838173807387a175a154a1b781a081a971a471a371a271))).map Grid.toRows)
private def box27686_13_gram1264_run0 : Option (Grid 12) := box27686_13_gram1264_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1264_run0_eq : (box27686_13_gram1262_right.bind (run row27686Orientation.signs 32 0x60b8b098609896b798b697b6b065867380736043b79276929672647263726072b78163715031403192a04390a980327086b976b9b5974297b19797836453b7927692967287a150a1b781a0817081a97195715371a2717651983197319031403192a0a980213043a732a7b197978391838173807387a175a154a1b781a081a971a471a371a271)) = box27686_13_gram1264_run0 := by decide +kernel

private def box27686_13_gram1264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1264_run0.bind (run row27686Orientation.signs 32 0x60b8b098609896b798b697b6b065867380736043b79276929672647263726072b78163715031403192a04390a980327086b976b9b5974297b19797836453b7927692967287a1))).map Grid.toRows)
private def box27686_13_gram1264_run32 : Option (Grid 12) := box27686_13_gram1264_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1264_run32_eq : (box27686_13_gram1264_run0.bind (run row27686Orientation.signs 32 0x60b8b098609896b798b697b6b065867380736043b79276929672647263726072b78163715031403192a04390a980327086b976b9b5974297b19797836453b7927692967287a1)) = box27686_13_gram1264_run32 := by decide +kernel

private def box27686_13_gram1264_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1264_run32.bind (run row27686Orientation.signs 3 0x60b8b0986098))).map Grid.toRows)
private def box27686_13_gram1264_run64 : Option (Grid 12) := box27686_13_gram1264_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1264_run64_eq : (box27686_13_gram1264_run32.bind (run row27686Orientation.signs 3 0x60b8b0986098)) = box27686_13_gram1264_run64 := by decide +kernel

private theorem box27686_13_gram1264_run : box27686_13_gram1262_right.bind (run row27686Orientation.signs 67 0x60b8b098609896b798b697b6b065867380736043b79276929672647263726072b78163715031403192a04390a980327086b976b9b5974297b19797836453b7927692967287a150a1b781a0817081a97195715371a2717651983197319031403192a0a980213043a732a7b197978391838173807387a175a154a1b781a081a971a471a371a271) = box27686_13_gram1264_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x60b8b098609896b798b697b6b065867380736043b79276929672647263726072b78163715031403192a04390a980327086b976b9b5974297b19797836453b7927692967287a150a1b781a0817081a97195715371a2717651983197319031403192a0a980213043a732a7b197978391838173807387a175a154a1b781a081a971a471a371a271 box27686_13_gram1264_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x60b8b098609896b798b697b6b065867380736043b79276929672647263726072b78163715031403192a04390a980327086b976b9b5974297b19797836453b7927692967287a1 box27686_13_gram1264_run32_eq (box27686_13_gram1264_run64_eq))

def box27686_13_gram1264 : Tree 12 := .close 67 0x60b8b098609896b798b697b6b065867380736043b79276929672647263726072b78163715031403192a04390a980327086b976b9b5974297b19797836453b7927692967287a150a1b781a0817081a97195715371a2717651983197319031403192a0a980213043a732a7b197978391838173807387a175a154a1b781a081a971a471a371a271
private theorem box27686_13_gram1264_checked : box27686_13_gram1264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1262_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1264_run (by decide +kernel)

def box27686_13_gram1262 : Tree 12 := .split 46 0xb197b1838173807387a1b781a980218032706320b398b1837081827198319731903121803270b398b197b7839783918381738073607287a1b78198319731b0a882a7918382738173a073807391435043987163714371973187317031 1 10 (78657869258930) box27686_13_gram1263 box27686_13_gram1264
private theorem box27686_13_gram1262_checked : box27686_13_gram1262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1252_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1262_run box27686_13_gram1262_left_eq box27686_13_gram1262_right_eq box27686_13_gram1263_checked box27686_13_gram1264_checked

def box27686_13_gram1252 : Tree 12 := .split 3 0x9230a273a371 3 7 (122514847646283) box27686_13_gram1253 box27686_13_gram1262
private theorem box27686_13_gram1252_checked : box27686_13_gram1252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1250_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1252_run box27686_13_gram1252_left_eq box27686_13_gram1252_right_eq box27686_13_gram1253_checked box27686_13_gram1262_checked

def box27686_13_gram1250 : Tree 12 := .split 1 0x87a1 1 7 (-37020257933287) box27686_13_gram1251 box27686_13_gram1252
theorem box27686_13_gram1250_checked : box27686_13_gram1250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1249_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1250_run box27686_13_gram1250_left_eq box27686_13_gram1250_right_eq box27686_13_gram1251_checked box27686_13_gram1252_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
