module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1365_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_15_gram1366_run0 : Option (Grid 12) := box27686_15_gram1366_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1366_run0_eq : (box27686_15_gram1365_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_15_gram1366_run0 := by decide +kernel

private theorem box27686_15_gram1366_run : box27686_15_gram1365_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_15_gram1366_run0 :=
  box27686_15_gram1366_run0_eq

private def box27686_15_gram1366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1366_run0 0 0 1 7 (-37629730633206) false).map Grid.toRows)
private def box27686_15_gram1366_left : Option (Grid 12) := box27686_15_gram1366_leftRows.map Grid.ofRows
private theorem box27686_15_gram1366_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1366_run0 0 0 1 7 (-37629730633206) false = box27686_15_gram1366_left := by decide +kernel

private def box27686_15_gram1366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1366_run0 0 0 1 7 (-37629730633206) true).map Grid.toRows)
private def box27686_15_gram1366_right : Option (Grid 12) := box27686_15_gram1366_rightRows.map Grid.ofRows
private theorem box27686_15_gram1366_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1366_run0 0 0 1 7 (-37629730633206) true = box27686_15_gram1366_right := by decide +kernel

private def box27686_15_gram1367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1366_left.bind (run row27686Orientation.signs 32 0x8174817387a1738187318490718481748173807387a14081849081744081847190318490984091838173807387a17081408184719031849084a7918381738073914387a19871a4714371973187317031))).map Grid.toRows)
private def box27686_15_gram1367_run0 : Option (Grid 12) := box27686_15_gram1367_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1367_run0_eq : (box27686_15_gram1366_left.bind (run row27686Orientation.signs 32 0x8174817387a1738187318490718481748173807387a14081849081744081847190318490984091838173807387a17081408184719031849084a7918381738073914387a19871a4714371973187317031)) = box27686_15_gram1367_run0 := by decide +kernel

private def box27686_15_gram1367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1367_run0.bind (run row27686Orientation.signs 8 0x8174817387a173818731849071848174))).map Grid.toRows)
private def box27686_15_gram1367_run32 : Option (Grid 12) := box27686_15_gram1367_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1367_run32_eq : (box27686_15_gram1367_run0.bind (run row27686Orientation.signs 8 0x8174817387a173818731849071848174)) = box27686_15_gram1367_run32 := by decide +kernel

private theorem box27686_15_gram1367_run : box27686_15_gram1366_left.bind (run row27686Orientation.signs 40 0x8174817387a1738187318490718481748173807387a14081849081744081847190318490984091838173807387a17081408184719031849084a7918381738073914387a19871a4714371973187317031) = box27686_15_gram1367_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x8174817387a1738187318490718481748173807387a14081849081744081847190318490984091838173807387a17081408184719031849084a7918381738073914387a19871a4714371973187317031 box27686_15_gram1367_run0_eq (box27686_15_gram1367_run32_eq)

def box27686_15_gram1367 : Tree 12 := .close 40 0x8174817387a1738187318490718481748173807387a14081849081744081847190318490984091838173807387a17081408184719031849084a7918381738073914387a19871a4714371973187317031
private theorem box27686_15_gram1367_checked : box27686_15_gram1367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1366_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1367_run (by decide +kernel)

private def box27686_15_gram1368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1366_right.bind (run row27686Orientation.signs 6 0xa081a273a0738073a3717031))).map Grid.toRows)
private def box27686_15_gram1368_run0 : Option (Grid 12) := box27686_15_gram1368_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1368_run0_eq : (box27686_15_gram1366_right.bind (run row27686Orientation.signs 6 0xa081a273a0738073a3717031)) = box27686_15_gram1368_run0 := by decide +kernel

private theorem box27686_15_gram1368_run : box27686_15_gram1366_right.bind (run row27686Orientation.signs 6 0xa081a273a0738073a3717031) = box27686_15_gram1368_run0 :=
  box27686_15_gram1368_run0_eq

private def box27686_15_gram1368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1368_run0 0 0 3 7 (123081713476176) false).map Grid.toRows)
private def box27686_15_gram1368_left : Option (Grid 12) := box27686_15_gram1368_leftRows.map Grid.ofRows
private theorem box27686_15_gram1368_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1368_run0 0 0 3 7 (123081713476176) false = box27686_15_gram1368_left := by decide +kernel

private def box27686_15_gram1368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1368_run0 0 0 3 7 (123081713476176) true).map Grid.toRows)
private def box27686_15_gram1368_right : Option (Grid 12) := box27686_15_gram1368_rightRows.map Grid.ofRows
private theorem box27686_15_gram1368_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1368_run0 0 0 3 7 (123081713476176) true = box27686_15_gram1368_right := by decide +kernel

private def box27686_15_gram1369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1368_left.bind (run row27686Orientation.signs 4 0x9230217370313270))).map Grid.toRows)
private def box27686_15_gram1369_run0 : Option (Grid 12) := box27686_15_gram1369_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1369_run0_eq : (box27686_15_gram1368_left.bind (run row27686Orientation.signs 4 0x9230217370313270)) = box27686_15_gram1369_run0 := by decide +kernel

private theorem box27686_15_gram1369_run : box27686_15_gram1368_left.bind (run row27686Orientation.signs 4 0x9230217370313270) = box27686_15_gram1369_run0 :=
  box27686_15_gram1369_run0_eq

private def box27686_15_gram1369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1369_run0 0 0 1 10 (79518198899637) false).map Grid.toRows)
private def box27686_15_gram1369_left : Option (Grid 12) := box27686_15_gram1369_leftRows.map Grid.ofRows
private theorem box27686_15_gram1369_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1369_run0 0 0 1 10 (79518198899637) false = box27686_15_gram1369_left := by decide +kernel

private def box27686_15_gram1369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1369_run0 0 0 1 10 (79518198899637) true).map Grid.toRows)
private def box27686_15_gram1369_right : Option (Grid 12) := box27686_15_gram1369_rightRows.map Grid.ofRows
private theorem box27686_15_gram1369_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1369_run0 0 0 1 10 (79518198899637) true = box27686_15_gram1369_right := by decide +kernel

private def box27686_15_gram1370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1369_left.bind (run row27686Orientation.signs 32 0xb1976472b78121a04297b197b781a27192a021a0b183a27121a084904390a98032706320b3989783607287a1a08170814081a971a27198319731903121a0a980327091838173807387a184a19830b0a8b78384738173a073807387a175a1a471a371a271))).map Grid.toRows)
private def box27686_15_gram1370_run0 : Option (Grid 12) := box27686_15_gram1370_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1370_run0_eq : (box27686_15_gram1369_left.bind (run row27686Orientation.signs 32 0xb1976472b78121a04297b197b781a27192a021a0b183a27121a084904390a98032706320b3989783607287a1a08170814081a971a27198319731903121a0a980327091838173807387a184a19830b0a8b78384738173a073807387a175a1a471a371a271)) = box27686_15_gram1370_run0 := by decide +kernel

private def box27686_15_gram1370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1370_run0.bind (run row27686Orientation.signs 18 0xb1976472b78121a04297b197b781a27192a021a0b183a27121a084904390a98032706320))).map Grid.toRows)
private def box27686_15_gram1370_run32 : Option (Grid 12) := box27686_15_gram1370_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1370_run32_eq : (box27686_15_gram1370_run0.bind (run row27686Orientation.signs 18 0xb1976472b78121a04297b197b781a27192a021a0b183a27121a084904390a98032706320)) = box27686_15_gram1370_run32 := by decide +kernel

private theorem box27686_15_gram1370_run : box27686_15_gram1369_left.bind (run row27686Orientation.signs 50 0xb1976472b78121a04297b197b781a27192a021a0b183a27121a084904390a98032706320b3989783607287a1a08170814081a971a27198319731903121a0a980327091838173807387a184a19830b0a8b78384738173a073807387a175a1a471a371a271) = box27686_15_gram1370_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xb1976472b78121a04297b197b781a27192a021a0b183a27121a084904390a98032706320b3989783607287a1a08170814081a971a27198319731903121a0a980327091838173807387a184a19830b0a8b78384738173a073807387a175a1a471a371a271 box27686_15_gram1370_run0_eq (box27686_15_gram1370_run32_eq)

private def box27686_15_gram1370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1370_run32 0 0 1 7 (-29659153063163) false).map Grid.toRows)
private def box27686_15_gram1370_left : Option (Grid 12) := box27686_15_gram1370_leftRows.map Grid.ofRows
private theorem box27686_15_gram1370_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1370_run32 0 0 1 7 (-29659153063163) false = box27686_15_gram1370_left := by decide +kernel

private def box27686_15_gram1370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1370_run32 0 0 1 7 (-29659153063163) true).map Grid.toRows)
private def box27686_15_gram1370_right : Option (Grid 12) := box27686_15_gram1370_rightRows.map Grid.ofRows
private theorem box27686_15_gram1370_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1370_run32 0 0 1 7 (-29659153063163) true = box27686_15_gram1370_right := by decide +kernel

private def box27686_15_gram1371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1370_left.bind (run row27686Orientation.signs 28 0x80b990b89843b072b781b2818471827121a0b180b09882a7b297b19791838173a0738073984387a184a1b781a471a3714371973187317031))).map Grid.toRows)
private def box27686_15_gram1371_run0 : Option (Grid 12) := box27686_15_gram1371_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1371_run0_eq : (box27686_15_gram1370_left.bind (run row27686Orientation.signs 28 0x80b990b89843b072b781b2818471827121a0b180b09882a7b297b19791838173a0738073984387a184a1b781a471a3714371973187317031)) = box27686_15_gram1371_run0 := by decide +kernel

private theorem box27686_15_gram1371_run : box27686_15_gram1370_left.bind (run row27686Orientation.signs 28 0x80b990b89843b072b781b2818471827121a0b180b09882a7b297b19791838173a0738073984387a184a1b781a471a3714371973187317031) = box27686_15_gram1371_run0 :=
  box27686_15_gram1371_run0_eq

def box27686_15_gram1371 : Tree 12 := .close 28 0x80b990b89843b072b781b2818471827121a0b180b09882a7b297b19791838173a0738073984387a184a1b781a471a3714371973187317031
private theorem box27686_15_gram1371_checked : box27686_15_gram1371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1370_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1371_run (by decide +kernel)

private def box27686_15_gram1372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1370_right.bind (run row27686Orientation.signs 32 0x7680762086b996b860b860a8a6859672b072b78192a0864086b996b8b297b1976453b7929672b78140818571547163715371a27192a021a086406320b098b297b1976175a9839783a07380736453607287a175a184a1b781a971a4715471a371637153714371a271765197317031))).map Grid.toRows)
private def box27686_15_gram1372_run0 : Option (Grid 12) := box27686_15_gram1372_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1372_run0_eq : (box27686_15_gram1370_right.bind (run row27686Orientation.signs 32 0x7680762086b996b860b860a8a6859672b072b78192a0864086b996b8b297b1976453b7929672b78140818571547163715371a27192a021a086406320b098b297b1976175a9839783a07380736453607287a175a184a1b781a971a4715471a371637153714371a271765197317031)) = box27686_15_gram1372_run0 := by decide +kernel

private def box27686_15_gram1372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1372_run0.bind (run row27686Orientation.signs 23 0x7680762086b996b860b860a8a6859672b072b78192a0864086b996b8b297b1976453b7929672b781408185715471))).map Grid.toRows)
private def box27686_15_gram1372_run32 : Option (Grid 12) := box27686_15_gram1372_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1372_run32_eq : (box27686_15_gram1372_run0.bind (run row27686Orientation.signs 23 0x7680762086b996b860b860a8a6859672b072b78192a0864086b996b8b297b1976453b7929672b781408185715471)) = box27686_15_gram1372_run32 := by decide +kernel

private theorem box27686_15_gram1372_run : box27686_15_gram1370_right.bind (run row27686Orientation.signs 55 0x7680762086b996b860b860a8a6859672b072b78192a0864086b996b8b297b1976453b7929672b78140818571547163715371a27192a021a086406320b098b297b1976175a9839783a07380736453607287a175a184a1b781a971a4715471a371637153714371a271765197317031) = box27686_15_gram1372_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x7680762086b996b860b860a8a6859672b072b78192a0864086b996b8b297b1976453b7929672b78140818571547163715371a27192a021a086406320b098b297b1976175a9839783a07380736453607287a175a184a1b781a971a4715471a371637153714371a271765197317031 box27686_15_gram1372_run0_eq (box27686_15_gram1372_run32_eq)

def box27686_15_gram1372 : Tree 12 := .close 55 0x7680762086b996b860b860a8a6859672b072b78192a0864086b996b8b297b1976453b7929672b78140818571547163715371a27192a021a086406320b098b297b1976175a9839783a07380736453607287a175a184a1b781a971a4715471a371637153714371a271765197317031
private theorem box27686_15_gram1372_checked : box27686_15_gram1372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1370_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1372_run (by decide +kernel)

def box27686_15_gram1370 : Tree 12 := .split 50 0xb1976472b78121a04297b197b781a27192a021a0b183a27121a084904390a98032706320b3989783607287a1a08170814081a971a27198319731903121a0a980327091838173807387a184a19830b0a8b78384738173a073807387a175a1a471a371a271 1 7 (-29659153063163) box27686_15_gram1371 box27686_15_gram1372
private theorem box27686_15_gram1370_checked : box27686_15_gram1370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1369_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1370_run box27686_15_gram1370_left_eq box27686_15_gram1370_right_eq box27686_15_gram1371_checked box27686_15_gram1372_checked

private def box27686_15_gram1373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1369_right.bind (run row27686Orientation.signs 19 0xa081405121a0847387a15471a27121a0983043a78173a0738073507387a175a1a471a371a271))).map Grid.toRows)
private def box27686_15_gram1373_run0 : Option (Grid 12) := box27686_15_gram1373_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1373_run0_eq : (box27686_15_gram1369_right.bind (run row27686Orientation.signs 19 0xa081405121a0847387a15471a27121a0983043a78173a0738073507387a175a1a471a371a271)) = box27686_15_gram1373_run0 := by decide +kernel

private theorem box27686_15_gram1373_run : box27686_15_gram1369_right.bind (run row27686Orientation.signs 19 0xa081405121a0847387a15471a27121a0983043a78173a0738073507387a175a1a471a371a271) = box27686_15_gram1373_run0 :=
  box27686_15_gram1373_run0_eq

private def box27686_15_gram1373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1373_run0 0 0 1 7 (-29659153063163) false).map Grid.toRows)
private def box27686_15_gram1373_left : Option (Grid 12) := box27686_15_gram1373_leftRows.map Grid.ofRows
private theorem box27686_15_gram1373_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1373_run0 0 0 1 7 (-29659153063163) false = box27686_15_gram1373_left := by decide +kernel

private def box27686_15_gram1373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1373_run0 0 0 1 7 (-29659153063163) true).map Grid.toRows)
private def box27686_15_gram1373_right : Option (Grid 12) := box27686_15_gram1373_rightRows.map Grid.ofRows
private theorem box27686_15_gram1373_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1373_run0 0 0 1 7 (-29659153063163) true = box27686_15_gram1373_right := by decide +kernel

private def box27686_15_gram1374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1373_left.bind (run row27686Orientation.signs 32 0x7062768086b960a996b8a685967285718541973192a08490a980a94098408640608491838173807364536472637287a142a1a08140818471547153714371a2717651903184a021a084903270983043a791838173a07380739143607287a175a1a471a3716371a271327187317031))).map Grid.toRows)
private def box27686_15_gram1374_run0 : Option (Grid 12) := box27686_15_gram1374_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1374_run0_eq : (box27686_15_gram1373_left.bind (run row27686Orientation.signs 32 0x7062768086b960a996b8a685967285718541973192a08490a980a94098408640608491838173807364536472637287a142a1a08140818471547153714371a2717651903184a021a084903270983043a791838173a07380739143607287a175a1a471a3716371a271327187317031)) = box27686_15_gram1374_run0 := by decide +kernel

private def box27686_15_gram1374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1374_run0.bind (run row27686Orientation.signs 23 0x7062768086b960a996b8a685967285718541973192a08490a980a940984086406084918381738073645364726372))).map Grid.toRows)
private def box27686_15_gram1374_run32 : Option (Grid 12) := box27686_15_gram1374_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1374_run32_eq : (box27686_15_gram1374_run0.bind (run row27686Orientation.signs 23 0x7062768086b960a996b8a685967285718541973192a08490a980a940984086406084918381738073645364726372)) = box27686_15_gram1374_run32 := by decide +kernel

private theorem box27686_15_gram1374_run : box27686_15_gram1373_left.bind (run row27686Orientation.signs 55 0x7062768086b960a996b8a685967285718541973192a08490a980a94098408640608491838173807364536472637287a142a1a08140818471547153714371a2717651903184a021a084903270983043a791838173a07380739143607287a175a1a471a3716371a271327187317031) = box27686_15_gram1374_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x7062768086b960a996b8a685967285718541973192a08490a980a94098408640608491838173807364536472637287a142a1a08140818471547153714371a2717651903184a021a084903270983043a791838173a07380739143607287a175a1a471a3716371a271327187317031 box27686_15_gram1374_run0_eq (box27686_15_gram1374_run32_eq)

def box27686_15_gram1374 : Tree 12 := .close 55 0x7062768086b960a996b8a685967285718541973192a08490a980a94098408640608491838173807364536472637287a142a1a08140818471547153714371a2717651903184a021a084903270983043a791838173a07380739143607287a175a1a471a3716371a271327187317031
private theorem box27686_15_gram1374_checked : box27686_15_gram1374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1373_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1374_run (by decide +kernel)

private def box27686_15_gram1375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1373_right.bind (run row27686Orientation.signs 32 0x769296b8864064536370769296b8967292a086406453914390436472a271405121a0632097834273807387a184a150a1a97154715371a2719831973121a0849043903270a9838173a07391439043a072607275a184a1a471a37163714371a27176517031))).map Grid.toRows)
private def box27686_15_gram1375_run0 : Option (Grid 12) := box27686_15_gram1375_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1375_run0_eq : (box27686_15_gram1373_right.bind (run row27686Orientation.signs 32 0x769296b8864064536370769296b8967292a086406453914390436472a271405121a0632097834273807387a184a150a1a97154715371a2719831973121a0849043903270a9838173a07391439043a072607275a184a1a471a37163714371a27176517031)) = box27686_15_gram1375_run0 := by decide +kernel

private def box27686_15_gram1375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1375_run0.bind (run row27686Orientation.signs 18 0x769296b8864064536370769296b8967292a086406453914390436472a271405121a06320))).map Grid.toRows)
private def box27686_15_gram1375_run32 : Option (Grid 12) := box27686_15_gram1375_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1375_run32_eq : (box27686_15_gram1375_run0.bind (run row27686Orientation.signs 18 0x769296b8864064536370769296b8967292a086406453914390436472a271405121a06320)) = box27686_15_gram1375_run32 := by decide +kernel

private theorem box27686_15_gram1375_run : box27686_15_gram1373_right.bind (run row27686Orientation.signs 50 0x769296b8864064536370769296b8967292a086406453914390436472a271405121a0632097834273807387a184a150a1a97154715371a2719831973121a0849043903270a9838173a07391439043a072607275a184a1a471a37163714371a27176517031) = box27686_15_gram1375_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x769296b8864064536370769296b8967292a086406453914390436472a271405121a0632097834273807387a184a150a1a97154715371a2719831973121a0849043903270a9838173a07391439043a072607275a184a1a471a37163714371a27176517031 box27686_15_gram1375_run0_eq (box27686_15_gram1375_run32_eq)

private def box27686_15_gram1375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1375_run32 0 0 3 7 (117105880839190) false).map Grid.toRows)
private def box27686_15_gram1375_left : Option (Grid 12) := box27686_15_gram1375_leftRows.map Grid.ofRows
private theorem box27686_15_gram1375_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1375_run32 0 0 3 7 (117105880839190) false = box27686_15_gram1375_left := by decide +kernel

private def box27686_15_gram1375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1375_run32 0 0 3 7 (117105880839190) true).map Grid.toRows)
private def box27686_15_gram1375_right : Option (Grid 12) := box27686_15_gram1375_rightRows.map Grid.ofRows
private theorem box27686_15_gram1375_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1375_run32 0 0 3 7 (117105880839190) true = box27686_15_gram1375_right := by decide +kernel

private def box27686_15_gram1376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1375_left.bind (run row27686Orientation.signs 29 0x8261862186b996b886756175857382739672763285719831762192a021a06370327032a761a5a9838173a073a653a0726072a371537170316370))).map Grid.toRows)
private def box27686_15_gram1376_run0 : Option (Grid 12) := box27686_15_gram1376_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1376_run0_eq : (box27686_15_gram1375_left.bind (run row27686Orientation.signs 29 0x8261862186b996b886756175857382739672763285719831762192a021a06370327032a761a5a9838173a073a653a0726072a371537170316370)) = box27686_15_gram1376_run0 := by decide +kernel

private theorem box27686_15_gram1376_run : box27686_15_gram1375_left.bind (run row27686Orientation.signs 29 0x8261862186b996b886756175857382739672763285719831762192a021a06370327032a761a5a9838173a073a653a0726072a371537170316370) = box27686_15_gram1376_run0 :=
  box27686_15_gram1376_run0_eq

def box27686_15_gram1376 : Tree 12 := .close 29 0x8261862186b996b886756175857382739672763285719831762192a021a06370327032a761a5a9838173a073a653a0726072a371537170316370
private theorem box27686_15_gram1376_checked : box27686_15_gram1376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1375_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1376_run (by decide +kernel)

private def box27686_15_gram1377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1375_right.bind (run row27686Orientation.signs 32 0x86b996b898b686758573967287a1857198319731762192a0a9809830213086b996b832a761a58173a0738073a653914390439672a072a9719871a37153714371973170316370))).map Grid.toRows)
private def box27686_15_gram1377_run0 : Option (Grid 12) := box27686_15_gram1377_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1377_run0_eq : (box27686_15_gram1375_right.bind (run row27686Orientation.signs 32 0x86b996b898b686758573967287a1857198319731762192a0a9809830213086b996b832a761a58173a0738073a653914390439672a072a9719871a37153714371973170316370)) = box27686_15_gram1377_run0 := by decide +kernel

private def box27686_15_gram1377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1377_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_15_gram1377_run32 : Option (Grid 12) := box27686_15_gram1377_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1377_run32_eq : (box27686_15_gram1377_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_15_gram1377_run32 := by decide +kernel

private theorem box27686_15_gram1377_run : box27686_15_gram1375_right.bind (run row27686Orientation.signs 35 0x86b996b898b686758573967287a1857198319731762192a0a9809830213086b996b832a761a58173a0738073a653914390439672a072a9719871a37153714371973170316370) = box27686_15_gram1377_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b898b686758573967287a1857198319731762192a0a9809830213086b996b832a761a58173a0738073a653914390439672a072a9719871a37153714371973170316370 box27686_15_gram1377_run0_eq (box27686_15_gram1377_run32_eq)

def box27686_15_gram1377 : Tree 12 := .close 35 0x86b996b898b686758573967287a1857198319731762192a0a9809830213086b996b832a761a58173a0738073a653914390439672a072a9719871a37153714371973170316370
private theorem box27686_15_gram1377_checked : box27686_15_gram1377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1375_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1377_run (by decide +kernel)

def box27686_15_gram1375 : Tree 12 := .split 50 0x769296b8864064536370769296b8967292a086406453914390436472a271405121a0632097834273807387a184a150a1a97154715371a2719831973121a0849043903270a9838173a07391439043a072607275a184a1a471a37163714371a27176517031 3 7 (117105880839190) box27686_15_gram1376 box27686_15_gram1377
private theorem box27686_15_gram1375_checked : box27686_15_gram1375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1373_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1375_run box27686_15_gram1375_left_eq box27686_15_gram1375_right_eq box27686_15_gram1376_checked box27686_15_gram1377_checked

def box27686_15_gram1373 : Tree 12 := .split 19 0xa081405121a0847387a15471a27121a0983043a78173a0738073507387a175a1a471a371a271 1 7 (-29659153063163) box27686_15_gram1374 box27686_15_gram1375
private theorem box27686_15_gram1373_checked : box27686_15_gram1373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1369_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1373_run box27686_15_gram1373_left_eq box27686_15_gram1373_right_eq box27686_15_gram1374_checked box27686_15_gram1375_checked

def box27686_15_gram1369 : Tree 12 := .split 4 0x9230217370313270 1 10 (79518198899637) box27686_15_gram1370 box27686_15_gram1373
private theorem box27686_15_gram1369_checked : box27686_15_gram1369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1368_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1369_run box27686_15_gram1369_left_eq box27686_15_gram1369_right_eq box27686_15_gram1370_checked box27686_15_gram1373_checked

private def box27686_15_gram1378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1368_right.bind (run row27686Orientation.signs 32 0xb197b781b197b781b197b7819031439021806320b1979783b1839183817380733270b398b297607287a1b7817081827198319731903192a0a980b1802180b098b197b783978391838173807387a1b781a081a971a271827198319731a98021809830b0a882a79273827381738073914350436371437187317031))).map Grid.toRows)
private def box27686_15_gram1378_run0 : Option (Grid 12) := box27686_15_gram1378_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1378_run0_eq : (box27686_15_gram1368_right.bind (run row27686Orientation.signs 32 0xb197b781b197b781b197b7819031439021806320b1979783b1839183817380733270b398b297607287a1b7817081827198319731903192a0a980b1802180b098b197b783978391838173807387a1b781a081a971a271827198319731a98021809830b0a882a79273827381738073914350436371437187317031)) = box27686_15_gram1378_run0 := by decide +kernel

private def box27686_15_gram1378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1378_run0.bind (run row27686Orientation.signs 29 0xb197b781b197b781b197b7819031439021806320b1979783b1839183817380733270b398b297607287a1b7817081827198319731903192a0a980))).map Grid.toRows)
private def box27686_15_gram1378_run32 : Option (Grid 12) := box27686_15_gram1378_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1378_run32_eq : (box27686_15_gram1378_run0.bind (run row27686Orientation.signs 29 0xb197b781b197b781b197b7819031439021806320b1979783b1839183817380733270b398b297607287a1b7817081827198319731903192a0a980)) = box27686_15_gram1378_run32 := by decide +kernel

private theorem box27686_15_gram1378_run : box27686_15_gram1368_right.bind (run row27686Orientation.signs 61 0xb197b781b197b781b197b7819031439021806320b1979783b1839183817380733270b398b297607287a1b7817081827198319731903192a0a980b1802180b098b197b783978391838173807387a1b781a081a971a271827198319731a98021809830b0a882a79273827381738073914350436371437187317031) = box27686_15_gram1378_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xb197b781b197b781b197b7819031439021806320b1979783b1839183817380733270b398b297607287a1b7817081827198319731903192a0a980b1802180b098b197b783978391838173807387a1b781a081a971a271827198319731a98021809830b0a882a79273827381738073914350436371437187317031 box27686_15_gram1378_run0_eq (box27686_15_gram1378_run32_eq)

private def box27686_15_gram1378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1378_run32 0 0 1 10 (79518198899637) false).map Grid.toRows)
private def box27686_15_gram1378_left : Option (Grid 12) := box27686_15_gram1378_leftRows.map Grid.ofRows
private theorem box27686_15_gram1378_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1378_run32 0 0 1 10 (79518198899637) false = box27686_15_gram1378_left := by decide +kernel

private def box27686_15_gram1378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1378_run32 0 0 1 10 (79518198899637) true).map Grid.toRows)
private def box27686_15_gram1378_right : Option (Grid 12) := box27686_15_gram1378_rightRows.map Grid.ofRows
private theorem box27686_15_gram1378_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1378_run32 0 0 1 10 (79518198899637) true = box27686_15_gram1378_right := by decide +kernel

private def box27686_15_gram1379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1378_left.bind (run row27686Orientation.signs 8 0x90b8b072b781b281b1979183817387a1))).map Grid.toRows)
private def box27686_15_gram1379_run0 : Option (Grid 12) := box27686_15_gram1379_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1379_run0_eq : (box27686_15_gram1378_left.bind (run row27686Orientation.signs 8 0x90b8b072b781b281b1979183817387a1)) = box27686_15_gram1379_run0 := by decide +kernel

private theorem box27686_15_gram1379_run : box27686_15_gram1378_left.bind (run row27686Orientation.signs 8 0x90b8b072b781b281b1979183817387a1) = box27686_15_gram1379_run0 :=
  box27686_15_gram1379_run0_eq

def box27686_15_gram1379 : Tree 12 := .close 8 0x90b8b072b781b281b1979183817387a1
private theorem box27686_15_gram1379_checked : box27686_15_gram1379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1378_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1379_run (by decide +kernel)

private def box27686_15_gram1380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1378_right.bind (run row27686Orientation.signs 32 0x60b8b09898b6b06586738073604376929672647263726072b56250a1b2817081637182719831503192a04390a980327086b976b9b5974297b1979783918381736453b7927692967287a152a1b781b281a0817081a971957154715371a271827152717651983197319031403192a0a980213043a732a7b197978391838173807387a175a1b781a081a971a471a371a271))).map Grid.toRows)
private def box27686_15_gram1380_run0 : Option (Grid 12) := box27686_15_gram1380_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1380_run0_eq : (box27686_15_gram1378_right.bind (run row27686Orientation.signs 32 0x60b8b09898b6b06586738073604376929672647263726072b56250a1b2817081637182719831503192a04390a980327086b976b9b5974297b1979783918381736453b7927692967287a152a1b781b281a0817081a971957154715371a271827152717651983197319031403192a0a980213043a732a7b197978391838173807387a175a1b781a081a971a471a371a271)) = box27686_15_gram1380_run0 := by decide +kernel

private def box27686_15_gram1380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1380_run0.bind (run row27686Orientation.signs 32 0x60b8b09898b6b06586738073604376929672647263726072b56250a1b2817081637182719831503192a04390a980327086b976b9b5974297b1979783918381736453b7927692967287a152a1b781b281))).map Grid.toRows)
private def box27686_15_gram1380_run32 : Option (Grid 12) := box27686_15_gram1380_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1380_run32_eq : (box27686_15_gram1380_run0.bind (run row27686Orientation.signs 32 0x60b8b09898b6b06586738073604376929672647263726072b56250a1b2817081637182719831503192a04390a980327086b976b9b5974297b1979783918381736453b7927692967287a152a1b781b281)) = box27686_15_gram1380_run32 := by decide +kernel

private def box27686_15_gram1380_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1380_run32.bind (run row27686Orientation.signs 8 0x60b8b09898b6b0658673807360437692))).map Grid.toRows)
private def box27686_15_gram1380_run64 : Option (Grid 12) := box27686_15_gram1380_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1380_run64_eq : (box27686_15_gram1380_run32.bind (run row27686Orientation.signs 8 0x60b8b09898b6b0658673807360437692)) = box27686_15_gram1380_run64 := by decide +kernel

private theorem box27686_15_gram1380_run : box27686_15_gram1378_right.bind (run row27686Orientation.signs 72 0x60b8b09898b6b06586738073604376929672647263726072b56250a1b2817081637182719831503192a04390a980327086b976b9b5974297b1979783918381736453b7927692967287a152a1b781b281a0817081a971957154715371a271827152717651983197319031403192a0a980213043a732a7b197978391838173807387a175a1b781a081a971a471a371a271) = box27686_15_gram1380_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x60b8b09898b6b06586738073604376929672647263726072b56250a1b2817081637182719831503192a04390a980327086b976b9b5974297b1979783918381736453b7927692967287a152a1b781b281a0817081a971957154715371a271827152717651983197319031403192a0a980213043a732a7b197978391838173807387a175a1b781a081a971a471a371a271 box27686_15_gram1380_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x60b8b09898b6b06586738073604376929672647263726072b56250a1b2817081637182719831503192a04390a980327086b976b9b5974297b1979783918381736453b7927692967287a152a1b781b281 box27686_15_gram1380_run32_eq (box27686_15_gram1380_run64_eq))

def box27686_15_gram1380 : Tree 12 := .close 72 0x60b8b09898b6b06586738073604376929672647263726072b56250a1b2817081637182719831503192a04390a980327086b976b9b5974297b1979783918381736453b7927692967287a152a1b781b281a0817081a971957154715371a271827152717651983197319031403192a0a980213043a732a7b197978391838173807387a175a1b781a081a971a471a371a271
private theorem box27686_15_gram1380_checked : box27686_15_gram1380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1378_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1380_run (by decide +kernel)

def box27686_15_gram1378 : Tree 12 := .split 61 0xb197b781b197b781b197b7819031439021806320b1979783b1839183817380733270b398b297607287a1b7817081827198319731903192a0a980b1802180b098b197b783978391838173807387a1b781a081a971a271827198319731a98021809830b0a882a79273827381738073914350436371437187317031 1 10 (79518198899637) box27686_15_gram1379 box27686_15_gram1380
private theorem box27686_15_gram1378_checked : box27686_15_gram1378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1368_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1378_run box27686_15_gram1378_left_eq box27686_15_gram1378_right_eq box27686_15_gram1379_checked box27686_15_gram1380_checked

def box27686_15_gram1368 : Tree 12 := .split 6 0xa081a273a0738073a3717031 3 7 (123081713476176) box27686_15_gram1369 box27686_15_gram1378
private theorem box27686_15_gram1368_checked : box27686_15_gram1368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1366_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1368_run box27686_15_gram1368_left_eq box27686_15_gram1368_right_eq box27686_15_gram1369_checked box27686_15_gram1378_checked

def box27686_15_gram1366 : Tree 12 := .split 1 0x87a1 1 7 (-37629730633206) box27686_15_gram1367 box27686_15_gram1368
theorem box27686_15_gram1366_checked : box27686_15_gram1366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1365_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1366_run box27686_15_gram1366_left_eq box27686_15_gram1366_right_eq box27686_15_gram1367_checked box27686_15_gram1368_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
