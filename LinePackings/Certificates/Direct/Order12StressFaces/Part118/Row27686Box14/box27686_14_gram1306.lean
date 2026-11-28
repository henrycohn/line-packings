module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1305_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_14_gram1306_run0 : Option (Grid 12) := box27686_14_gram1306_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1306_run0_eq : (box27686_14_gram1305_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_14_gram1306_run0 := by decide +kernel

private theorem box27686_14_gram1306_run : box27686_14_gram1305_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_14_gram1306_run0 :=
  box27686_14_gram1306_run0_eq

private def box27686_14_gram1306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1306_run0 0 0 1 7 (-37325438983388) false).map Grid.toRows)
private def box27686_14_gram1306_left : Option (Grid 12) := box27686_14_gram1306_leftRows.map Grid.ofRows
private theorem box27686_14_gram1306_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1306_run0 0 0 1 7 (-37325438983388) false = box27686_14_gram1306_left := by decide +kernel

private def box27686_14_gram1306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1306_run0 0 0 1 7 (-37325438983388) true).map Grid.toRows)
private def box27686_14_gram1306_right : Option (Grid 12) := box27686_14_gram1306_rightRows.map Grid.ofRows
private theorem box27686_14_gram1306_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1306_run0 0 0 1 7 (-37325438983388) true = box27686_14_gram1306_right := by decide +kernel

private def box27686_14_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1306_left.bind (run row27686Orientation.signs 32 0x409884a7a487807387a1a47187317184817487a184718741849098408173807387a17081408184719031849084a7918381738073914387a19871a4714371973187317031))).map Grid.toRows)
private def box27686_14_gram1307_run0 : Option (Grid 12) := box27686_14_gram1307_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1307_run0_eq : (box27686_14_gram1306_left.bind (run row27686Orientation.signs 32 0x409884a7a487807387a1a47187317184817487a184718741849098408173807387a17081408184719031849084a7918381738073914387a19871a4714371973187317031)) = box27686_14_gram1307_run0 := by decide +kernel

private def box27686_14_gram1307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1307_run0.bind (run row27686Orientation.signs 2 0x409884a7))).map Grid.toRows)
private def box27686_14_gram1307_run32 : Option (Grid 12) := box27686_14_gram1307_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1307_run32_eq : (box27686_14_gram1307_run0.bind (run row27686Orientation.signs 2 0x409884a7)) = box27686_14_gram1307_run32 := by decide +kernel

private theorem box27686_14_gram1307_run : box27686_14_gram1306_left.bind (run row27686Orientation.signs 34 0x409884a7a487807387a1a47187317184817487a184718741849098408173807387a17081408184719031849084a7918381738073914387a19871a4714371973187317031) = box27686_14_gram1307_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x409884a7a487807387a1a47187317184817487a184718741849098408173807387a17081408184719031849084a7918381738073914387a19871a4714371973187317031 box27686_14_gram1307_run0_eq (box27686_14_gram1307_run32_eq)

def box27686_14_gram1307 : Tree 12 := .close 34 0x409884a7a487807387a1a47187317184817487a184718741849098408173807387a17081408184719031849084a7918381738073914387a19871a4714371973187317031
private theorem box27686_14_gram1307_checked : box27686_14_gram1307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1306_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1307_run (by decide +kernel)

private def box27686_14_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1306_right.bind (run row27686Orientation.signs 6 0xa081a273a0738073a3717031))).map Grid.toRows)
private def box27686_14_gram1308_run0 : Option (Grid 12) := box27686_14_gram1308_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1308_run0_eq : (box27686_14_gram1306_right.bind (run row27686Orientation.signs 6 0xa081a273a0738073a3717031)) = box27686_14_gram1308_run0 := by decide +kernel

private theorem box27686_14_gram1308_run : box27686_14_gram1306_right.bind (run row27686Orientation.signs 6 0xa081a273a0738073a3717031) = box27686_14_gram1308_run0 :=
  box27686_14_gram1308_run0_eq

private def box27686_14_gram1308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1308_run0 0 0 3 7 (122798047402152) false).map Grid.toRows)
private def box27686_14_gram1308_left : Option (Grid 12) := box27686_14_gram1308_leftRows.map Grid.ofRows
private theorem box27686_14_gram1308_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1308_run0 0 0 3 7 (122798047402152) false = box27686_14_gram1308_left := by decide +kernel

private def box27686_14_gram1308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1308_run0 0 0 3 7 (122798047402152) true).map Grid.toRows)
private def box27686_14_gram1308_right : Option (Grid 12) := box27686_14_gram1308_rightRows.map Grid.ofRows
private theorem box27686_14_gram1308_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1308_run0 0 0 3 7 (122798047402152) true = box27686_14_gram1308_right := by decide +kernel

private def box27686_14_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1308_left.bind (run row27686Orientation.signs 4 0x9230217370313270))).map Grid.toRows)
private def box27686_14_gram1309_run0 : Option (Grid 12) := box27686_14_gram1309_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1309_run0_eq : (box27686_14_gram1308_left.bind (run row27686Orientation.signs 4 0x9230217370313270)) = box27686_14_gram1309_run0 := by decide +kernel

private theorem box27686_14_gram1309_run : box27686_14_gram1308_left.bind (run row27686Orientation.signs 4 0x9230217370313270) = box27686_14_gram1309_run0 :=
  box27686_14_gram1309_run0_eq

private def box27686_14_gram1309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1309_run0 0 0 1 10 (79087867400195) false).map Grid.toRows)
private def box27686_14_gram1309_left : Option (Grid 12) := box27686_14_gram1309_leftRows.map Grid.ofRows
private theorem box27686_14_gram1309_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1309_run0 0 0 1 10 (79087867400195) false = box27686_14_gram1309_left := by decide +kernel

private def box27686_14_gram1309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1309_run0 0 0 1 10 (79087867400195) true).map Grid.toRows)
private def box27686_14_gram1309_right : Option (Grid 12) := box27686_14_gram1309_rightRows.map Grid.ofRows
private theorem box27686_14_gram1309_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1309_run0 0 0 1 10 (79087867400195) true = box27686_14_gram1309_right := by decide +kernel

private def box27686_14_gram1310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1309_left.bind (run row27686Orientation.signs 32 0x64724297b197b78192a0b183a27121a084904390a9806320b3984081a971a27198319731903121a0a980327084a1a081b193b7839783918381738073607287a19830b3a8b0a884738173807387a175a1a471a371a271))).map Grid.toRows)
private def box27686_14_gram1310_run0 : Option (Grid 12) := box27686_14_gram1310_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1310_run0_eq : (box27686_14_gram1309_left.bind (run row27686Orientation.signs 32 0x64724297b197b78192a0b183a27121a084904390a9806320b3984081a971a27198319731903121a0a980327084a1a081b193b7839783918381738073607287a19830b3a8b0a884738173807387a175a1a471a371a271)) = box27686_14_gram1310_run0 := by decide +kernel

private def box27686_14_gram1310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1310_run0.bind (run row27686Orientation.signs 11 0x64724297b197b78192a0b183a27121a084904390a980))).map Grid.toRows)
private def box27686_14_gram1310_run32 : Option (Grid 12) := box27686_14_gram1310_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1310_run32_eq : (box27686_14_gram1310_run0.bind (run row27686Orientation.signs 11 0x64724297b197b78192a0b183a27121a084904390a980)) = box27686_14_gram1310_run32 := by decide +kernel

private theorem box27686_14_gram1310_run : box27686_14_gram1309_left.bind (run row27686Orientation.signs 43 0x64724297b197b78192a0b183a27121a084904390a9806320b3984081a971a27198319731903121a0a980327084a1a081b193b7839783918381738073607287a19830b3a8b0a884738173807387a175a1a471a371a271) = box27686_14_gram1310_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x64724297b197b78192a0b183a27121a084904390a9806320b3984081a971a27198319731903121a0a980327084a1a081b193b7839783918381738073607287a19830b3a8b0a884738173807387a175a1a471a371a271 box27686_14_gram1310_run0_eq (box27686_14_gram1310_run32_eq)

private def box27686_14_gram1310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1310_run32 0 0 1 7 (-29236020228084) false).map Grid.toRows)
private def box27686_14_gram1310_left : Option (Grid 12) := box27686_14_gram1310_leftRows.map Grid.ofRows
private theorem box27686_14_gram1310_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1310_run32 0 0 1 7 (-29236020228084) false = box27686_14_gram1310_left := by decide +kernel

private def box27686_14_gram1310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1310_run32 0 0 1 7 (-29236020228084) true).map Grid.toRows)
private def box27686_14_gram1310_right : Option (Grid 12) := box27686_14_gram1310_rightRows.map Grid.ofRows
private theorem box27686_14_gram1310_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1310_run32 0 0 1 7 (-29236020228084) true = box27686_14_gram1310_right := by decide +kernel

private def box27686_14_gram1311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1310_left.bind (run row27686Orientation.signs 31 0x80b990b8b072b781b2818271874121a08490b1809840b09882a7b297b197978391838173a0738073984387a184a1b781a471a3714371a271973187317031))).map Grid.toRows)
private def box27686_14_gram1311_run0 : Option (Grid 12) := box27686_14_gram1311_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1311_run0_eq : (box27686_14_gram1310_left.bind (run row27686Orientation.signs 31 0x80b990b8b072b781b2818271874121a08490b1809840b09882a7b297b197978391838173a0738073984387a184a1b781a471a3714371a271973187317031)) = box27686_14_gram1311_run0 := by decide +kernel

private theorem box27686_14_gram1311_run : box27686_14_gram1310_left.bind (run row27686Orientation.signs 31 0x80b990b8b072b781b2818271874121a08490b1809840b09882a7b297b197978391838173a0738073984387a184a1b781a471a3714371a271973187317031) = box27686_14_gram1311_run0 :=
  box27686_14_gram1311_run0_eq

def box27686_14_gram1311 : Tree 12 := .close 31 0x80b990b8b072b781b2818271874121a08490b1809840b09882a7b297b197978391838173a0738073984387a184a1b781a471a3714371a271973187317031
private theorem box27686_14_gram1311_checked : box27686_14_gram1311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1310_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1311_run (by decide +kernel)

private def box27686_14_gram1312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1310_right.bind (run row27686Orientation.signs 32 0x7680762086b996b860b860a8a6859672b072b78192a0864086b996b8b297b1976453b7929672b7814081857154715371a27192a021a086406320b098b297b197a9839783a07380736453607287a175a184a1b781a971a4715471a371637153714371a271765197317031))).map Grid.toRows)
private def box27686_14_gram1312_run0 : Option (Grid 12) := box27686_14_gram1312_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1312_run0_eq : (box27686_14_gram1310_right.bind (run row27686Orientation.signs 32 0x7680762086b996b860b860a8a6859672b072b78192a0864086b996b8b297b1976453b7929672b7814081857154715371a27192a021a086406320b098b297b197a9839783a07380736453607287a175a184a1b781a971a4715471a371637153714371a271765197317031)) = box27686_14_gram1312_run0 := by decide +kernel

private def box27686_14_gram1312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1312_run0.bind (run row27686Orientation.signs 21 0x7680762086b996b860b860a8a6859672b072b78192a0864086b996b8b297b1976453b7929672b7814081))).map Grid.toRows)
private def box27686_14_gram1312_run32 : Option (Grid 12) := box27686_14_gram1312_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1312_run32_eq : (box27686_14_gram1312_run0.bind (run row27686Orientation.signs 21 0x7680762086b996b860b860a8a6859672b072b78192a0864086b996b8b297b1976453b7929672b7814081)) = box27686_14_gram1312_run32 := by decide +kernel

private theorem box27686_14_gram1312_run : box27686_14_gram1310_right.bind (run row27686Orientation.signs 53 0x7680762086b996b860b860a8a6859672b072b78192a0864086b996b8b297b1976453b7929672b7814081857154715371a27192a021a086406320b098b297b197a9839783a07380736453607287a175a184a1b781a971a4715471a371637153714371a271765197317031) = box27686_14_gram1312_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x7680762086b996b860b860a8a6859672b072b78192a0864086b996b8b297b1976453b7929672b7814081857154715371a27192a021a086406320b098b297b197a9839783a07380736453607287a175a184a1b781a971a4715471a371637153714371a271765197317031 box27686_14_gram1312_run0_eq (box27686_14_gram1312_run32_eq)

def box27686_14_gram1312 : Tree 12 := .close 53 0x7680762086b996b860b860a8a6859672b072b78192a0864086b996b8b297b1976453b7929672b7814081857154715371a27192a021a086406320b098b297b197a9839783a07380736453607287a175a184a1b781a971a4715471a371637153714371a271765197317031
private theorem box27686_14_gram1312_checked : box27686_14_gram1312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1310_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1312_run (by decide +kernel)

def box27686_14_gram1310 : Tree 12 := .split 43 0x64724297b197b78192a0b183a27121a084904390a9806320b3984081a971a27198319731903121a0a980327084a1a081b193b7839783918381738073607287a19830b3a8b0a884738173807387a175a1a471a371a271 1 7 (-29236020228084) box27686_14_gram1311 box27686_14_gram1312
private theorem box27686_14_gram1310_checked : box27686_14_gram1310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1309_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1310_run box27686_14_gram1310_left_eq box27686_14_gram1310_right_eq box27686_14_gram1311_checked box27686_14_gram1312_checked

private def box27686_14_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1309_right.bind (run row27686Orientation.signs 9 0x8473817387a121a098308173a073a371a271))).map Grid.toRows)
private def box27686_14_gram1313_run0 : Option (Grid 12) := box27686_14_gram1313_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1313_run0_eq : (box27686_14_gram1309_right.bind (run row27686Orientation.signs 9 0x8473817387a121a098308173a073a371a271)) = box27686_14_gram1313_run0 := by decide +kernel

private theorem box27686_14_gram1313_run : box27686_14_gram1309_right.bind (run row27686Orientation.signs 9 0x8473817387a121a098308173a073a371a271) = box27686_14_gram1313_run0 :=
  box27686_14_gram1313_run0_eq

private def box27686_14_gram1313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1313_run0 0 0 1 7 (-29236020228084) false).map Grid.toRows)
private def box27686_14_gram1313_left : Option (Grid 12) := box27686_14_gram1313_leftRows.map Grid.ofRows
private theorem box27686_14_gram1313_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1313_run0 0 0 1 7 (-29236020228084) false = box27686_14_gram1313_left := by decide +kernel

private def box27686_14_gram1313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1313_run0 0 0 1 7 (-29236020228084) true).map Grid.toRows)
private def box27686_14_gram1313_right : Option (Grid 12) := box27686_14_gram1313_rightRows.map Grid.ofRows
private theorem box27686_14_gram1313_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1313_run0 0 0 1 7 (-29236020228084) true = box27686_14_gram1313_right := by decide +kernel

private def box27686_14_gram1314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1313_left.bind (run row27686Orientation.signs 32 0x763276416341649096806480637086b960a996b8a68580737692967287a1857185419731903192a08490a980a940984086406084978391838173807364536472637287a142a1a08140818471547153714371a2717651903121a084903270984043a791838173a07380739143607287a175a184a1a471a37163714371a271327187317031))).map Grid.toRows)
private def box27686_14_gram1314_run0 : Option (Grid 12) := box27686_14_gram1314_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1314_run0_eq : (box27686_14_gram1313_left.bind (run row27686Orientation.signs 32 0x763276416341649096806480637086b960a996b8a68580737692967287a1857185419731903192a08490a980a940984086406084978391838173807364536472637287a142a1a08140818471547153714371a2717651903121a084903270984043a791838173a07380739143607287a175a184a1a471a37163714371a271327187317031)) = box27686_14_gram1314_run0 := by decide +kernel

private def box27686_14_gram1314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1314_run0.bind (run row27686Orientation.signs 32 0x763276416341649096806480637086b960a996b8a68580737692967287a1857185419731903192a08490a980a940984086406084978391838173807364536472637287a1))).map Grid.toRows)
private def box27686_14_gram1314_run32 : Option (Grid 12) := box27686_14_gram1314_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1314_run32_eq : (box27686_14_gram1314_run0.bind (run row27686Orientation.signs 32 0x763276416341649096806480637086b960a996b8a68580737692967287a1857185419731903192a08490a980a940984086406084978391838173807364536472637287a1)) = box27686_14_gram1314_run32 := by decide +kernel

private def box27686_14_gram1314_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1314_run32.bind (run row27686Orientation.signs 2 0x76327641))).map Grid.toRows)
private def box27686_14_gram1314_run64 : Option (Grid 12) := box27686_14_gram1314_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1314_run64_eq : (box27686_14_gram1314_run32.bind (run row27686Orientation.signs 2 0x76327641)) = box27686_14_gram1314_run64 := by decide +kernel

private theorem box27686_14_gram1314_run : box27686_14_gram1313_left.bind (run row27686Orientation.signs 66 0x763276416341649096806480637086b960a996b8a68580737692967287a1857185419731903192a08490a980a940984086406084978391838173807364536472637287a142a1a08140818471547153714371a2717651903121a084903270984043a791838173a07380739143607287a175a184a1a471a37163714371a271327187317031) = box27686_14_gram1314_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x763276416341649096806480637086b960a996b8a68580737692967287a1857185419731903192a08490a980a940984086406084978391838173807364536472637287a142a1a08140818471547153714371a2717651903121a084903270984043a791838173a07380739143607287a175a184a1a471a37163714371a271327187317031 box27686_14_gram1314_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x763276416341649096806480637086b960a996b8a68580737692967287a1857185419731903192a08490a980a940984086406084978391838173807364536472637287a1 box27686_14_gram1314_run32_eq (box27686_14_gram1314_run64_eq))

def box27686_14_gram1314 : Tree 12 := .close 66 0x763276416341649096806480637086b960a996b8a68580737692967287a1857185419731903192a08490a980a940984086406084978391838173807364536472637287a142a1a08140818471547153714371a2717651903121a084903270984043a791838173a07380739143607287a175a184a1a471a37163714371a271327187317031
private theorem box27686_14_gram1314_checked : box27686_14_gram1314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1313_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1314_run (by decide +kernel)

private def box27686_14_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1313_right.bind (run row27686Orientation.signs 32 0x769296b821a786406453967292a0637076929672a27192a021a096b897839043849043908640647287a184a1a971a271405198319731632042738173217350736453914350a154715371327098306320a983a0738073a072607287a175a1a471a3716371437176517031))).map Grid.toRows)
private def box27686_14_gram1315_run0 : Option (Grid 12) := box27686_14_gram1315_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1315_run0_eq : (box27686_14_gram1313_right.bind (run row27686Orientation.signs 32 0x769296b821a786406453967292a0637076929672a27192a021a096b897839043849043908640647287a184a1a971a271405198319731632042738173217350736453914350a154715371327098306320a983a0738073a072607287a175a1a471a3716371437176517031)) = box27686_14_gram1315_run0 := by decide +kernel

private def box27686_14_gram1315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1315_run0.bind (run row27686Orientation.signs 21 0x769296b821a786406453967292a0637076929672a27192a021a096b897839043849043908640647287a1))).map Grid.toRows)
private def box27686_14_gram1315_run32 : Option (Grid 12) := box27686_14_gram1315_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1315_run32_eq : (box27686_14_gram1315_run0.bind (run row27686Orientation.signs 21 0x769296b821a786406453967292a0637076929672a27192a021a096b897839043849043908640647287a1)) = box27686_14_gram1315_run32 := by decide +kernel

private theorem box27686_14_gram1315_run : box27686_14_gram1313_right.bind (run row27686Orientation.signs 53 0x769296b821a786406453967292a0637076929672a27192a021a096b897839043849043908640647287a184a1a971a271405198319731632042738173217350736453914350a154715371327098306320a983a0738073a072607287a175a1a471a3716371437176517031) = box27686_14_gram1315_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x769296b821a786406453967292a0637076929672a27192a021a096b897839043849043908640647287a184a1a971a271405198319731632042738173217350736453914350a154715371327098306320a983a0738073a072607287a175a1a471a3716371437176517031 box27686_14_gram1315_run0_eq (box27686_14_gram1315_run32_eq)

private def box27686_14_gram1315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1315_run32 0 0 3 7 (116815147042269) false).map Grid.toRows)
private def box27686_14_gram1315_left : Option (Grid 12) := box27686_14_gram1315_leftRows.map Grid.ofRows
private theorem box27686_14_gram1315_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1315_run32 0 0 3 7 (116815147042269) false = box27686_14_gram1315_left := by decide +kernel

private def box27686_14_gram1315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1315_run32 0 0 3 7 (116815147042269) true).map Grid.toRows)
private def box27686_14_gram1315_right : Option (Grid 12) := box27686_14_gram1315_rightRows.map Grid.ofRows
private theorem box27686_14_gram1315_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1315_run32 0 0 3 7 (116815147042269) true = box27686_14_gram1315_right := by decide +kernel

private def box27686_14_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1315_left.bind (run row27686Orientation.signs 26 0x826186b996b821a78675617596728571a27182719831762192a082a021a061a5a98385738173a073a653a072a371537170316370))).map Grid.toRows)
private def box27686_14_gram1316_run0 : Option (Grid 12) := box27686_14_gram1316_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1316_run0_eq : (box27686_14_gram1315_left.bind (run row27686Orientation.signs 26 0x826186b996b821a78675617596728571a27182719831762192a082a021a061a5a98385738173a073a653a072a371537170316370)) = box27686_14_gram1316_run0 := by decide +kernel

private theorem box27686_14_gram1316_run : box27686_14_gram1315_left.bind (run row27686Orientation.signs 26 0x826186b996b821a78675617596728571a27182719831762192a082a021a061a5a98385738173a073a653a072a371537170316370) = box27686_14_gram1316_run0 :=
  box27686_14_gram1316_run0_eq

def box27686_14_gram1316 : Tree 12 := .close 26 0x826186b996b821a78675617596728571a27182719831762192a082a021a061a5a98385738173a073a653a072a371537170316370
private theorem box27686_14_gram1316_checked : box27686_14_gram1316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1315_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1316_run (by decide +kernel)

private def box27686_14_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1315_right.bind (run row27686Orientation.signs 26 0x86b996b898b686758573967287a185719831762192a0a980213086b932a761a58173a073a6539672a072a3715371973170316370))).map Grid.toRows)
private def box27686_14_gram1317_run0 : Option (Grid 12) := box27686_14_gram1317_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1317_run0_eq : (box27686_14_gram1315_right.bind (run row27686Orientation.signs 26 0x86b996b898b686758573967287a185719831762192a0a980213086b932a761a58173a073a6539672a072a3715371973170316370)) = box27686_14_gram1317_run0 := by decide +kernel

private theorem box27686_14_gram1317_run : box27686_14_gram1315_right.bind (run row27686Orientation.signs 26 0x86b996b898b686758573967287a185719831762192a0a980213086b932a761a58173a073a6539672a072a3715371973170316370) = box27686_14_gram1317_run0 :=
  box27686_14_gram1317_run0_eq

def box27686_14_gram1317 : Tree 12 := .close 26 0x86b996b898b686758573967287a185719831762192a0a980213086b932a761a58173a073a6539672a072a3715371973170316370
private theorem box27686_14_gram1317_checked : box27686_14_gram1317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1315_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1317_run (by decide +kernel)

def box27686_14_gram1315 : Tree 12 := .split 53 0x769296b821a786406453967292a0637076929672a27192a021a096b897839043849043908640647287a184a1a971a271405198319731632042738173217350736453914350a154715371327098306320a983a0738073a072607287a175a1a471a3716371437176517031 3 7 (116815147042269) box27686_14_gram1316 box27686_14_gram1317
private theorem box27686_14_gram1315_checked : box27686_14_gram1315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1313_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1315_run box27686_14_gram1315_left_eq box27686_14_gram1315_right_eq box27686_14_gram1316_checked box27686_14_gram1317_checked

def box27686_14_gram1313 : Tree 12 := .split 9 0x8473817387a121a098308173a073a371a271 1 7 (-29236020228084) box27686_14_gram1314 box27686_14_gram1315
private theorem box27686_14_gram1313_checked : box27686_14_gram1313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1309_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1313_run box27686_14_gram1313_left_eq box27686_14_gram1313_right_eq box27686_14_gram1314_checked box27686_14_gram1315_checked

def box27686_14_gram1309 : Tree 12 := .split 4 0x9230217370313270 1 10 (79087867400195) box27686_14_gram1310 box27686_14_gram1313
private theorem box27686_14_gram1309_checked : box27686_14_gram1309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1308_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1309_run box27686_14_gram1309_left_eq box27686_14_gram1309_right_eq box27686_14_gram1310_checked box27686_14_gram1313_checked

private def box27686_14_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1308_right.bind (run row27686Orientation.signs 32 0xb197b18321803270b398b297b781827198319731903192a0a980b180b098b197b783978391838173807387a1b781a0817081a971a2719831a9802180b0a882a792879183827381738073914398714371973187317031))).map Grid.toRows)
private def box27686_14_gram1318_run0 : Option (Grid 12) := box27686_14_gram1318_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1318_run0_eq : (box27686_14_gram1308_right.bind (run row27686Orientation.signs 32 0xb197b18321803270b398b297b781827198319731903192a0a980b180b098b197b783978391838173807387a1b781a0817081a971a2719831a9802180b0a882a792879183827381738073914398714371973187317031)) = box27686_14_gram1318_run0 := by decide +kernel

private def box27686_14_gram1318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1318_run0.bind (run row27686Orientation.signs 11 0xb197b18321803270b398b297b7818271983197319031))).map Grid.toRows)
private def box27686_14_gram1318_run32 : Option (Grid 12) := box27686_14_gram1318_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1318_run32_eq : (box27686_14_gram1318_run0.bind (run row27686Orientation.signs 11 0xb197b18321803270b398b297b7818271983197319031)) = box27686_14_gram1318_run32 := by decide +kernel

private theorem box27686_14_gram1318_run : box27686_14_gram1308_right.bind (run row27686Orientation.signs 43 0xb197b18321803270b398b297b781827198319731903192a0a980b180b098b197b783978391838173807387a1b781a0817081a971a2719831a9802180b0a882a792879183827381738073914398714371973187317031) = box27686_14_gram1318_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb197b18321803270b398b297b781827198319731903192a0a980b180b098b197b783978391838173807387a1b781a0817081a971a2719831a9802180b0a882a792879183827381738073914398714371973187317031 box27686_14_gram1318_run0_eq (box27686_14_gram1318_run32_eq)

private def box27686_14_gram1318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1318_run32 0 0 1 10 (79087867400195) false).map Grid.toRows)
private def box27686_14_gram1318_left : Option (Grid 12) := box27686_14_gram1318_leftRows.map Grid.ofRows
private theorem box27686_14_gram1318_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1318_run32 0 0 1 10 (79087867400195) false = box27686_14_gram1318_left := by decide +kernel

private def box27686_14_gram1318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1318_run32 0 0 1 10 (79087867400195) true).map Grid.toRows)
private def box27686_14_gram1318_right : Option (Grid 12) := box27686_14_gram1318_rightRows.map Grid.ofRows
private theorem box27686_14_gram1318_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1318_run32 0 0 1 10 (79087867400195) true = box27686_14_gram1318_right := by decide +kernel

private def box27686_14_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1318_left.bind (run row27686Orientation.signs 8 0x90b8b072b781b281b1979183817387a1))).map Grid.toRows)
private def box27686_14_gram1319_run0 : Option (Grid 12) := box27686_14_gram1319_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1319_run0_eq : (box27686_14_gram1318_left.bind (run row27686Orientation.signs 8 0x90b8b072b781b281b1979183817387a1)) = box27686_14_gram1319_run0 := by decide +kernel

private theorem box27686_14_gram1319_run : box27686_14_gram1318_left.bind (run row27686Orientation.signs 8 0x90b8b072b781b281b1979183817387a1) = box27686_14_gram1319_run0 :=
  box27686_14_gram1319_run0_eq

def box27686_14_gram1319 : Tree 12 := .close 8 0x90b8b072b781b281b1979183817387a1
private theorem box27686_14_gram1319_checked : box27686_14_gram1319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1318_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1319_run (by decide +kernel)

private def box27686_14_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1318_right.bind (run row27686Orientation.signs 32 0x60b8b098609896b798b68673b792769296726372b0726072b781637192a0a980327086b976b9b197b79276929672b781b281a0817081a271765198319731903192a0a980213032a7b197978391838173807387a175a1b781a081a971a371a271))).map Grid.toRows)
private def box27686_14_gram1320_run0 : Option (Grid 12) := box27686_14_gram1320_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1320_run0_eq : (box27686_14_gram1318_right.bind (run row27686Orientation.signs 32 0x60b8b098609896b798b68673b792769296726372b0726072b781637192a0a980327086b976b9b197b79276929672b781b281a0817081a271765198319731903192a0a980213032a7b197978391838173807387a175a1b781a081a971a371a271)) = box27686_14_gram1320_run0 := by decide +kernel

private def box27686_14_gram1320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1320_run0.bind (run row27686Orientation.signs 16 0x60b8b098609896b798b68673b792769296726372b0726072b781637192a0a980))).map Grid.toRows)
private def box27686_14_gram1320_run32 : Option (Grid 12) := box27686_14_gram1320_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1320_run32_eq : (box27686_14_gram1320_run0.bind (run row27686Orientation.signs 16 0x60b8b098609896b798b68673b792769296726372b0726072b781637192a0a980)) = box27686_14_gram1320_run32 := by decide +kernel

private theorem box27686_14_gram1320_run : box27686_14_gram1318_right.bind (run row27686Orientation.signs 48 0x60b8b098609896b798b68673b792769296726372b0726072b781637192a0a980327086b976b9b197b79276929672b781b281a0817081a271765198319731903192a0a980213032a7b197978391838173807387a175a1b781a081a971a371a271) = box27686_14_gram1320_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x60b8b098609896b798b68673b792769296726372b0726072b781637192a0a980327086b976b9b197b79276929672b781b281a0817081a271765198319731903192a0a980213032a7b197978391838173807387a175a1b781a081a971a371a271 box27686_14_gram1320_run0_eq (box27686_14_gram1320_run32_eq)

def box27686_14_gram1320 : Tree 12 := .close 48 0x60b8b098609896b798b68673b792769296726372b0726072b781637192a0a980327086b976b9b197b79276929672b781b281a0817081a271765198319731903192a0a980213032a7b197978391838173807387a175a1b781a081a971a371a271
private theorem box27686_14_gram1320_checked : box27686_14_gram1320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1318_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1320_run (by decide +kernel)

def box27686_14_gram1318 : Tree 12 := .split 43 0xb197b18321803270b398b297b781827198319731903192a0a980b180b098b197b783978391838173807387a1b781a0817081a971a2719831a9802180b0a882a792879183827381738073914398714371973187317031 1 10 (79087867400195) box27686_14_gram1319 box27686_14_gram1320
private theorem box27686_14_gram1318_checked : box27686_14_gram1318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1308_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1318_run box27686_14_gram1318_left_eq box27686_14_gram1318_right_eq box27686_14_gram1319_checked box27686_14_gram1320_checked

def box27686_14_gram1308 : Tree 12 := .split 6 0xa081a273a0738073a3717031 3 7 (122798047402152) box27686_14_gram1309 box27686_14_gram1318
private theorem box27686_14_gram1308_checked : box27686_14_gram1308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1306_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1308_run box27686_14_gram1308_left_eq box27686_14_gram1308_right_eq box27686_14_gram1309_checked box27686_14_gram1318_checked

def box27686_14_gram1306 : Tree 12 := .split 1 0x87a1 1 7 (-37325438983388) box27686_14_gram1307 box27686_14_gram1308
theorem box27686_14_gram1306_checked : box27686_14_gram1306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1305_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1306_run box27686_14_gram1306_left_eq box27686_14_gram1306_right_eq box27686_14_gram1307_checked box27686_14_gram1308_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
