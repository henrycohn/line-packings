module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram1360_run : box27686_26_gram1350_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1350_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1350_right

private def box27686_26_gram1360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1350_right 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram1360_left : Option (Grid 12) := box27686_26_gram1360_leftRows.map Grid.ofRows
private theorem box27686_26_gram1360_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1350_right 0 0 1 7 (-38946335238856) false = box27686_26_gram1360_left := by decide +kernel

private def box27686_26_gram1360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1350_right 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram1360_right : Option (Grid 12) := box27686_26_gram1360_rightRows.map Grid.ofRows
private theorem box27686_26_gram1360_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1350_right 0 0 1 7 (-38946335238856) true = box27686_26_gram1360_right := by decide +kernel

private def box27686_26_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1360_left.bind (run row27686Orientation.signs 32 0x80944081847190318490719491748193978391838173807387a140819741873198409174819397839183817387a1917481939783984387a184a18490983084a743a791748173807387a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram1361_run0 : Option (Grid 12) := box27686_26_gram1361_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1361_run0_eq : (box27686_26_gram1360_left.bind (run row27686Orientation.signs 32 0x80944081847190318490719491748193978391838173807387a140819741873198409174819397839183817387a1917481939783984387a184a18490983084a743a791748173807387a1a471a37143717031)) = box27686_26_gram1361_run0 := by decide +kernel

private def box27686_26_gram1361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1361_run0.bind (run row27686Orientation.signs 9 0x809440818471903184907194917481939783))).map Grid.toRows)
private def box27686_26_gram1361_run32 : Option (Grid 12) := box27686_26_gram1361_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1361_run32_eq : (box27686_26_gram1361_run0.bind (run row27686Orientation.signs 9 0x809440818471903184907194917481939783)) = box27686_26_gram1361_run32 := by decide +kernel

private theorem box27686_26_gram1361_run : box27686_26_gram1360_left.bind (run row27686Orientation.signs 41 0x80944081847190318490719491748193978391838173807387a140819741873198409174819397839183817387a1917481939783984387a184a18490983084a743a791748173807387a1a471a37143717031) = box27686_26_gram1361_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x80944081847190318490719491748193978391838173807387a140819741873198409174819397839183817387a1917481939783984387a184a18490983084a743a791748173807387a1a471a37143717031 box27686_26_gram1361_run0_eq (box27686_26_gram1361_run32_eq)

def box27686_26_gram1361 : Tree 12 := .close 41 0x80944081847190318490719491748193978391838173807387a140819741873198409174819397839183817387a1917481939783984387a184a18490983084a743a791748173807387a1a471a37143717031
private theorem box27686_26_gram1361_checked : box27686_26_gram1361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1360_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1361_run (by decide +kernel)

private def box27686_26_gram1362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1360_right.bind (run row27686Orientation.signs 4 0x7653637275a17031))).map Grid.toRows)
private def box27686_26_gram1362_run0 : Option (Grid 12) := box27686_26_gram1362_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1362_run0_eq : (box27686_26_gram1360_right.bind (run row27686Orientation.signs 4 0x7653637275a17031)) = box27686_26_gram1362_run0 := by decide +kernel

private theorem box27686_26_gram1362_run : box27686_26_gram1360_right.bind (run row27686Orientation.signs 4 0x7653637275a17031) = box27686_26_gram1362_run0 :=
  box27686_26_gram1362_run0_eq

private def box27686_26_gram1362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1362_run0 0 0 3 7 (96753532718449) false).map Grid.toRows)
private def box27686_26_gram1362_left : Option (Grid 12) := box27686_26_gram1362_leftRows.map Grid.ofRows
private theorem box27686_26_gram1362_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1362_run0 0 0 3 7 (96753532718449) false = box27686_26_gram1362_left := by decide +kernel

private def box27686_26_gram1362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1362_run0 0 0 3 7 (96753532718449) true).map Grid.toRows)
private def box27686_26_gram1362_right : Option (Grid 12) := box27686_26_gram1362_rightRows.map Grid.ofRows
private theorem box27686_26_gram1362_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1362_run0 0 0 3 7 (96753532718449) true = box27686_26_gram1362_right := by decide +kernel

private def box27686_26_gram1363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1362_left.bind (run row27686Orientation.signs 7 0x6370327076536372607270313270))).map Grid.toRows)
private def box27686_26_gram1363_run0 : Option (Grid 12) := box27686_26_gram1363_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1363_run0_eq : (box27686_26_gram1362_left.bind (run row27686Orientation.signs 7 0x6370327076536372607270313270)) = box27686_26_gram1363_run0 := by decide +kernel

private theorem box27686_26_gram1363_run : box27686_26_gram1362_left.bind (run row27686Orientation.signs 7 0x6370327076536372607270313270) = box27686_26_gram1363_run0 :=
  box27686_26_gram1363_run0_eq

private def box27686_26_gram1363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1363_run0 0 0 1 10 (67296380554154) false).map Grid.toRows)
private def box27686_26_gram1363_left : Option (Grid 12) := box27686_26_gram1363_leftRows.map Grid.ofRows
private theorem box27686_26_gram1363_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1363_run0 0 0 1 10 (67296380554154) false = box27686_26_gram1363_left := by decide +kernel

private def box27686_26_gram1363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1363_run0 0 0 1 10 (67296380554154) true).map Grid.toRows)
private def box27686_26_gram1363_right : Option (Grid 12) := box27686_26_gram1363_rightRows.map Grid.ofRows
private theorem box27686_26_gram1363_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1363_run0 0 0 1 10 (67296380554154) true = box27686_26_gram1363_right := by decide +kernel

private def box27686_26_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1363_left.bind (run row27686Orientation.signs 24 0x91838173763287a1637081736073763287a163714031983043a764a5a675617581738073a65387a175a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1364_run0 : Option (Grid 12) := box27686_26_gram1364_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1364_run0_eq : (box27686_26_gram1363_left.bind (run row27686Orientation.signs 24 0x91838173763287a1637081736073763287a163714031983043a764a5a675617581738073a65387a175a154a1a471a371)) = box27686_26_gram1364_run0 := by decide +kernel

private theorem box27686_26_gram1364_run : box27686_26_gram1363_left.bind (run row27686Orientation.signs 24 0x91838173763287a1637081736073763287a163714031983043a764a5a675617581738073a65387a175a154a1a471a371) = box27686_26_gram1364_run0 :=
  box27686_26_gram1364_run0_eq

private def box27686_26_gram1364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1364_run0 0 0 1 7 (-33314313670592) false).map Grid.toRows)
private def box27686_26_gram1364_left : Option (Grid 12) := box27686_26_gram1364_leftRows.map Grid.ofRows
private theorem box27686_26_gram1364_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1364_run0 0 0 1 7 (-33314313670592) false = box27686_26_gram1364_left := by decide +kernel

private def box27686_26_gram1364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1364_run0 0 0 1 7 (-33314313670592) true).map Grid.toRows)
private def box27686_26_gram1364_right : Option (Grid 12) := box27686_26_gram1364_rightRows.map Grid.ofRows
private theorem box27686_26_gram1364_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1364_run0 0 0 1 7 (-33314313670592) true = box27686_26_gram1364_right := by decide +kernel

private def box27686_26_gram1365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1364_left.bind (run row27686Orientation.signs 32 0x98b69675978386739843763287a184714371954197316370327096b863a843a7a6756084917497839183867381738073a65364536072763287a175a184a1a4715471a3716371537143719831703184906370))).map Grid.toRows)
private def box27686_26_gram1365_run0 : Option (Grid 12) := box27686_26_gram1365_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1365_run0_eq : (box27686_26_gram1364_left.bind (run row27686Orientation.signs 32 0x98b69675978386739843763287a184714371954197316370327096b863a843a7a6756084917497839183867381738073a65364536072763287a175a184a1a4715471a3716371537143719831703184906370)) = box27686_26_gram1365_run0 := by decide +kernel

private def box27686_26_gram1365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1365_run0.bind (run row27686Orientation.signs 9 0x98b69675978386739843763287a184714371))).map Grid.toRows)
private def box27686_26_gram1365_run32 : Option (Grid 12) := box27686_26_gram1365_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1365_run32_eq : (box27686_26_gram1365_run0.bind (run row27686Orientation.signs 9 0x98b69675978386739843763287a184714371)) = box27686_26_gram1365_run32 := by decide +kernel

private theorem box27686_26_gram1365_run : box27686_26_gram1364_left.bind (run row27686Orientation.signs 41 0x98b69675978386739843763287a184714371954197316370327096b863a843a7a6756084917497839183867381738073a65364536072763287a175a184a1a4715471a3716371537143719831703184906370) = box27686_26_gram1365_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b69675978386739843763287a184714371954197316370327096b863a843a7a6756084917497839183867381738073a65364536072763287a175a184a1a4715471a3716371537143719831703184906370 box27686_26_gram1365_run0_eq (box27686_26_gram1365_run32_eq)

def box27686_26_gram1365 : Tree 12 := .close 41 0x98b69675978386739843763287a184714371954197316370327096b863a843a7a6756084917497839183867381738073a65364536072763287a175a184a1a4715471a3716371537143719831703184906370
private theorem box27686_26_gram1365_checked : box27686_26_gram1365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1364_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1365_run (by decide +kernel)

private def box27686_26_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1364_right.bind (run row27686Orientation.signs 32 0x98b69675978386736352763287a195419831637096b863a860875286a68591838673857382738173a6536352763287a185a16370327098408573527381738073607287a175a184a154a1a471a3716371537170318490))).map Grid.toRows)
private def box27686_26_gram1366_run0 : Option (Grid 12) := box27686_26_gram1366_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1366_run0_eq : (box27686_26_gram1364_right.bind (run row27686Orientation.signs 32 0x98b69675978386736352763287a195419831637096b863a860875286a68591838673857382738173a6536352763287a185a16370327098408573527381738073607287a175a184a154a1a471a3716371537170318490)) = box27686_26_gram1366_run0 := by decide +kernel

private def box27686_26_gram1366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1366_run0.bind (run row27686Orientation.signs 11 0x98b69675978386736352763287a195419831637096b8))).map Grid.toRows)
private def box27686_26_gram1366_run32 : Option (Grid 12) := box27686_26_gram1366_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1366_run32_eq : (box27686_26_gram1366_run0.bind (run row27686Orientation.signs 11 0x98b69675978386736352763287a195419831637096b8)) = box27686_26_gram1366_run32 := by decide +kernel

private theorem box27686_26_gram1366_run : box27686_26_gram1364_right.bind (run row27686Orientation.signs 43 0x98b69675978386736352763287a195419831637096b863a860875286a68591838673857382738173a6536352763287a185a16370327098408573527381738073607287a175a184a154a1a471a3716371537170318490) = box27686_26_gram1366_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b69675978386736352763287a195419831637096b863a860875286a68591838673857382738173a6536352763287a185a16370327098408573527381738073607287a175a184a154a1a471a3716371537170318490 box27686_26_gram1366_run0_eq (box27686_26_gram1366_run32_eq)

def box27686_26_gram1366 : Tree 12 := .close 43 0x98b69675978386736352763287a195419831637096b863a860875286a68591838673857382738173a6536352763287a185a16370327098408573527381738073607287a175a184a154a1a471a3716371537170318490
private theorem box27686_26_gram1366_checked : box27686_26_gram1366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1364_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1366_run (by decide +kernel)

def box27686_26_gram1364 : Tree 12 := .split 24 0x91838173763287a1637081736073763287a163714031983043a764a5a675617581738073a65387a175a154a1a471a371 1 7 (-33314313670592) box27686_26_gram1365 box27686_26_gram1366
private theorem box27686_26_gram1364_checked : box27686_26_gram1364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1363_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1364_run box27686_26_gram1364_left_eq box27686_26_gram1364_right_eq box27686_26_gram1365_checked box27686_26_gram1366_checked

private def box27686_26_gram1367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1363_right.bind (run row27686Orientation.signs 18 0x983064a5527381738073a65387a153714051a67561758173507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1367_run0 : Option (Grid 12) := box27686_26_gram1367_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1367_run0_eq : (box27686_26_gram1363_right.bind (run row27686Orientation.signs 18 0x983064a5527381738073a65387a153714051a67561758173507387a175a154a1a471a371)) = box27686_26_gram1367_run0 := by decide +kernel

private theorem box27686_26_gram1367_run : box27686_26_gram1363_right.bind (run row27686Orientation.signs 18 0x983064a5527381738073a65387a153714051a67561758173507387a175a154a1a471a371) = box27686_26_gram1367_run0 :=
  box27686_26_gram1367_run0_eq

private def box27686_26_gram1367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1367_run0 0 0 1 7 (-33314313670592) false).map Grid.toRows)
private def box27686_26_gram1367_left : Option (Grid 12) := box27686_26_gram1367_leftRows.map Grid.ofRows
private theorem box27686_26_gram1367_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1367_run0 0 0 1 7 (-33314313670592) false = box27686_26_gram1367_left := by decide +kernel

private def box27686_26_gram1367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1367_run0 0 0 1 7 (-33314313670592) true).map Grid.toRows)
private def box27686_26_gram1367_right : Option (Grid 12) := box27686_26_gram1367_rightRows.map Grid.ofRows
private theorem box27686_26_gram1367_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1367_run0 0 0 1 7 (-33314313670592) true = box27686_26_gram1367_right := by decide +kernel

private def box27686_26_gram1368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1367_left.bind (run row27686Orientation.signs 32 0x409898b69675867380739753763287a18471637140519541903163703270984096b86175608491749783918386738173645360726352763287a175a184a154a1a47163715371437170318490))).map Grid.toRows)
private def box27686_26_gram1368_run0 : Option (Grid 12) := box27686_26_gram1368_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1368_run0_eq : (box27686_26_gram1367_left.bind (run row27686Orientation.signs 32 0x409898b69675867380739753763287a18471637140519541903163703270984096b86175608491749783918386738173645360726352763287a175a184a154a1a47163715371437170318490)) = box27686_26_gram1368_run0 := by decide +kernel

private def box27686_26_gram1368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1368_run0.bind (run row27686Orientation.signs 6 0x409898b69675867380739753))).map Grid.toRows)
private def box27686_26_gram1368_run32 : Option (Grid 12) := box27686_26_gram1368_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1368_run32_eq : (box27686_26_gram1368_run0.bind (run row27686Orientation.signs 6 0x409898b69675867380739753)) = box27686_26_gram1368_run32 := by decide +kernel

private theorem box27686_26_gram1368_run : box27686_26_gram1367_left.bind (run row27686Orientation.signs 38 0x409898b69675867380739753763287a18471637140519541903163703270984096b86175608491749783918386738173645360726352763287a175a184a154a1a47163715371437170318490) = box27686_26_gram1368_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x409898b69675867380739753763287a18471637140519541903163703270984096b86175608491749783918386738173645360726352763287a175a184a154a1a47163715371437170318490 box27686_26_gram1368_run0_eq (box27686_26_gram1368_run32_eq)

def box27686_26_gram1368 : Tree 12 := .close 38 0x409898b69675867380739753763287a18471637140519541903163703270984096b86175608491749783918386738173645360726352763287a175a184a154a1a47163715371437170318490
private theorem box27686_26_gram1368_checked : box27686_26_gram1368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1367_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1368_run (by decide +kernel)

private def box27686_26_gram1369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1367_right.bind (run row27686Orientation.signs 32 0x98b6967597838673635276329541983196b863a85286a6858673857382738173a65391436352763287a185a1547163713270857352738173635287a175a1a371537143717031))).map Grid.toRows)
private def box27686_26_gram1369_run0 : Option (Grid 12) := box27686_26_gram1369_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1369_run0_eq : (box27686_26_gram1367_right.bind (run row27686Orientation.signs 32 0x98b6967597838673635276329541983196b863a85286a6858673857382738173a65391436352763287a185a1547163713270857352738173635287a175a1a371537143717031)) = box27686_26_gram1369_run0 := by decide +kernel

private def box27686_26_gram1369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1369_run0.bind (run row27686Orientation.signs 3 0x98b696759783))).map Grid.toRows)
private def box27686_26_gram1369_run32 : Option (Grid 12) := box27686_26_gram1369_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1369_run32_eq : (box27686_26_gram1369_run0.bind (run row27686Orientation.signs 3 0x98b696759783)) = box27686_26_gram1369_run32 := by decide +kernel

private theorem box27686_26_gram1369_run : box27686_26_gram1367_right.bind (run row27686Orientation.signs 35 0x98b6967597838673635276329541983196b863a85286a6858673857382738173a65391436352763287a185a1547163713270857352738173635287a175a1a371537143717031) = box27686_26_gram1369_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x98b6967597838673635276329541983196b863a85286a6858673857382738173a65391436352763287a185a1547163713270857352738173635287a175a1a371537143717031 box27686_26_gram1369_run0_eq (box27686_26_gram1369_run32_eq)

def box27686_26_gram1369 : Tree 12 := .close 35 0x98b6967597838673635276329541983196b863a85286a6858673857382738173a65391436352763287a185a1547163713270857352738173635287a175a1a371537143717031
private theorem box27686_26_gram1369_checked : box27686_26_gram1369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1367_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1369_run (by decide +kernel)

def box27686_26_gram1367 : Tree 12 := .split 18 0x983064a5527381738073a65387a153714051a67561758173507387a175a154a1a471a371 1 7 (-33314313670592) box27686_26_gram1368 box27686_26_gram1369
private theorem box27686_26_gram1367_checked : box27686_26_gram1367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1363_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1367_run box27686_26_gram1367_left_eq box27686_26_gram1367_right_eq box27686_26_gram1368_checked box27686_26_gram1369_checked

def box27686_26_gram1363 : Tree 12 := .split 7 0x6370327076536372607270313270 1 10 (67296380554154) box27686_26_gram1364 box27686_26_gram1367
private theorem box27686_26_gram1363_checked : box27686_26_gram1363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1362_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1363_run box27686_26_gram1363_left_eq box27686_26_gram1363_right_eq box27686_26_gram1364_checked box27686_26_gram1367_checked

private def box27686_26_gram1370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1362_right.bind (run row27686Orientation.signs 10 0x2173327098308073765363726072537170313270))).map Grid.toRows)
private def box27686_26_gram1370_run0 : Option (Grid 12) := box27686_26_gram1370_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1370_run0_eq : (box27686_26_gram1362_right.bind (run row27686Orientation.signs 10 0x2173327098308073765363726072537170313270)) = box27686_26_gram1370_run0 := by decide +kernel

private theorem box27686_26_gram1370_run : box27686_26_gram1362_right.bind (run row27686Orientation.signs 10 0x2173327098308073765363726072537170313270) = box27686_26_gram1370_run0 :=
  box27686_26_gram1370_run0_eq

private def box27686_26_gram1370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1370_run0 0 0 1 10 (67296380554154) false).map Grid.toRows)
private def box27686_26_gram1370_left : Option (Grid 12) := box27686_26_gram1370_leftRows.map Grid.ofRows
private theorem box27686_26_gram1370_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1370_run0 0 0 1 10 (67296380554154) false = box27686_26_gram1370_left := by decide +kernel

private def box27686_26_gram1370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1370_run0 0 0 1 10 (67296380554154) true).map Grid.toRows)
private def box27686_26_gram1370_right : Option (Grid 12) := box27686_26_gram1370_rightRows.map Grid.ofRows
private theorem box27686_26_gram1370_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1370_run0 0 0 1 10 (67296380554154) true = box27686_26_gram1370_right := by decide +kernel

private def box27686_26_gram1371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1370_left.bind (run row27686Orientation.signs 15 0x60878073763287a198318490637091838173763287a163716175817375a1))).map Grid.toRows)
private def box27686_26_gram1371_run0 : Option (Grid 12) := box27686_26_gram1371_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1371_run0_eq : (box27686_26_gram1370_left.bind (run row27686Orientation.signs 15 0x60878073763287a198318490637091838173763287a163716175817375a1)) = box27686_26_gram1371_run0 := by decide +kernel

private theorem box27686_26_gram1371_run : box27686_26_gram1370_left.bind (run row27686Orientation.signs 15 0x60878073763287a198318490637091838173763287a163716175817375a1) = box27686_26_gram1371_run0 :=
  box27686_26_gram1371_run0_eq

private def box27686_26_gram1371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1371_run0 0 0 1 7 (-33314313670592) false).map Grid.toRows)
private def box27686_26_gram1371_left : Option (Grid 12) := box27686_26_gram1371_leftRows.map Grid.ofRows
private theorem box27686_26_gram1371_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1371_run0 0 0 1 7 (-33314313670592) false = box27686_26_gram1371_left := by decide +kernel

private def box27686_26_gram1371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1371_run0 0 0 1 7 (-33314313670592) true).map Grid.toRows)
private def box27686_26_gram1371_right : Option (Grid 12) := box27686_26_gram1371_rightRows.map Grid.ofRows
private theorem box27686_26_gram1371_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1371_run0 0 0 1 7 (-33314313670592) true = box27686_26_gram1371_right := by decide +kernel

private def box27686_26_gram1372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1371_left.bind (run row27686Orientation.signs 32 0x98b6967597838673984376328471437195416370327096b863a843a7a67591749783918386738173a6536072763287a175a184a154a1a471a371637170316370))).map Grid.toRows)
private def box27686_26_gram1372_run0 : Option (Grid 12) := box27686_26_gram1372_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1372_run0_eq : (box27686_26_gram1371_left.bind (run row27686Orientation.signs 32 0x98b6967597838673984376328471437195416370327096b863a843a7a67591749783918386738173a6536072763287a175a184a154a1a471a371637170316370)) = box27686_26_gram1372_run0 := by decide +kernel

private theorem box27686_26_gram1372_run : box27686_26_gram1371_left.bind (run row27686Orientation.signs 32 0x98b6967597838673984376328471437195416370327096b863a843a7a67591749783918386738173a6536072763287a175a184a154a1a471a371637170316370) = box27686_26_gram1372_run0 :=
  box27686_26_gram1372_run0_eq

def box27686_26_gram1372 : Tree 12 := .close 32 0x98b6967597838673984376328471437195416370327096b863a843a7a67591749783918386738173a6536072763287a175a184a154a1a471a371637170316370
private theorem box27686_26_gram1372_checked : box27686_26_gram1372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1371_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1372_run (by decide +kernel)

private def box27686_26_gram1373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1371_right.bind (run row27686Orientation.signs 32 0x98b6967597838673763287a195419831637096b863a8a675918386738173a653763254716370327063a8a67586736073a6536072763287a175a1a3716371537170316370))).map Grid.toRows)
private def box27686_26_gram1373_run0 : Option (Grid 12) := box27686_26_gram1373_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1373_run0_eq : (box27686_26_gram1371_right.bind (run row27686Orientation.signs 32 0x98b6967597838673763287a195419831637096b863a8a675918386738173a653763254716370327063a8a67586736073a6536072763287a175a1a3716371537170316370)) = box27686_26_gram1373_run0 := by decide +kernel

private def box27686_26_gram1373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1373_run0.bind (run row27686Orientation.signs 2 0x98b69675))).map Grid.toRows)
private def box27686_26_gram1373_run32 : Option (Grid 12) := box27686_26_gram1373_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1373_run32_eq : (box27686_26_gram1373_run0.bind (run row27686Orientation.signs 2 0x98b69675)) = box27686_26_gram1373_run32 := by decide +kernel

private theorem box27686_26_gram1373_run : box27686_26_gram1371_right.bind (run row27686Orientation.signs 34 0x98b6967597838673763287a195419831637096b863a8a675918386738173a653763254716370327063a8a67586736073a6536072763287a175a1a3716371537170316370) = box27686_26_gram1373_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x98b6967597838673763287a195419831637096b863a8a675918386738173a653763254716370327063a8a67586736073a6536072763287a175a1a3716371537170316370 box27686_26_gram1373_run0_eq (box27686_26_gram1373_run32_eq)

def box27686_26_gram1373 : Tree 12 := .close 34 0x98b6967597838673763287a195419831637096b863a8a675918386738173a653763254716370327063a8a67586736073a6536072763287a175a1a3716371537170316370
private theorem box27686_26_gram1373_checked : box27686_26_gram1373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1371_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1373_run (by decide +kernel)

def box27686_26_gram1371 : Tree 12 := .split 15 0x60878073763287a198318490637091838173763287a163716175817375a1 1 7 (-33314313670592) box27686_26_gram1372 box27686_26_gram1373
private theorem box27686_26_gram1371_checked : box27686_26_gram1371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1370_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1371_run box27686_26_gram1371_left_eq box27686_26_gram1371_right_eq box27686_26_gram1372_checked box27686_26_gram1373_checked

private def box27686_26_gram1374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1370_right.bind (run row27686Orientation.signs 19 0x8490637061a5817380736073a653763287a19831637091838173763287a16371617575a1a371))).map Grid.toRows)
private def box27686_26_gram1374_run0 : Option (Grid 12) := box27686_26_gram1374_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1374_run0_eq : (box27686_26_gram1370_right.bind (run row27686Orientation.signs 19 0x8490637061a5817380736073a653763287a19831637091838173763287a16371617575a1a371)) = box27686_26_gram1374_run0 := by decide +kernel

private theorem box27686_26_gram1374_run : box27686_26_gram1370_right.bind (run row27686Orientation.signs 19 0x8490637061a5817380736073a653763287a19831637091838173763287a16371617575a1a371) = box27686_26_gram1374_run0 :=
  box27686_26_gram1374_run0_eq

private def box27686_26_gram1374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1374_run0 0 0 1 7 (-33314313670592) false).map Grid.toRows)
private def box27686_26_gram1374_left : Option (Grid 12) := box27686_26_gram1374_leftRows.map Grid.ofRows
private theorem box27686_26_gram1374_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1374_run0 0 0 1 7 (-33314313670592) false = box27686_26_gram1374_left := by decide +kernel

private def box27686_26_gram1374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1374_run0 0 0 1 7 (-33314313670592) true).map Grid.toRows)
private def box27686_26_gram1374_right : Option (Grid 12) := box27686_26_gram1374_rightRows.map Grid.ofRows
private theorem box27686_26_gram1374_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1374_run0 0 0 1 7 (-33314313670592) true = box27686_26_gram1374_right := by decide +kernel

private def box27686_26_gram1375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1374_left.bind (run row27686Orientation.signs 32 0x98b69675978386739753984387a184716371537143719541762121a0637096b843a76175608491749783918386738173a0738073645364726072763287a175a184a154a142a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_26_gram1375_run0 : Option (Grid 12) := box27686_26_gram1375_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1375_run0_eq : (box27686_26_gram1374_left.bind (run row27686Orientation.signs 32 0x98b69675978386739753984387a184716371537143719541762121a0637096b843a76175608491749783918386738173a0738073645364726072763287a175a184a154a142a1a4715471a371637153714371a2717031)) = box27686_26_gram1375_run0 := by decide +kernel

private def box27686_26_gram1375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1375_run0.bind (run row27686Orientation.signs 11 0x98b69675978386739753984387a18471637153714371))).map Grid.toRows)
private def box27686_26_gram1375_run32 : Option (Grid 12) := box27686_26_gram1375_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1375_run32_eq : (box27686_26_gram1375_run0.bind (run row27686Orientation.signs 11 0x98b69675978386739753984387a18471637153714371)) = box27686_26_gram1375_run32 := by decide +kernel

private theorem box27686_26_gram1375_run : box27686_26_gram1374_left.bind (run row27686Orientation.signs 43 0x98b69675978386739753984387a184716371537143719541762121a0637096b843a76175608491749783918386738173a0738073645364726072763287a175a184a154a142a1a4715471a371637153714371a2717031) = box27686_26_gram1375_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b69675978386739753984387a184716371537143719541762121a0637096b843a76175608491749783918386738173a0738073645364726072763287a175a184a154a142a1a4715471a371637153714371a2717031 box27686_26_gram1375_run0_eq (box27686_26_gram1375_run32_eq)

def box27686_26_gram1375 : Tree 12 := .close 43 0x98b69675978386739753984387a184716371537143719541762121a0637096b843a76175608491749783918386738173a0738073645364726072763287a175a184a154a142a1a4715471a371637153714371a2717031
private theorem box27686_26_gram1375_checked : box27686_26_gram1375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1374_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1375_run (by decide +kernel)

private def box27686_26_gram1376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1374_right.bind (run row27686Orientation.signs 32 0x98b69675867195419831762186b996b8967561759783867381732173763287a1957154716371983163703270617597838173607391436072763287a175a143717031))).map Grid.toRows)
private def box27686_26_gram1376_run0 : Option (Grid 12) := box27686_26_gram1376_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1376_run0_eq : (box27686_26_gram1374_right.bind (run row27686Orientation.signs 32 0x98b69675867195419831762186b996b8967561759783867381732173763287a1957154716371983163703270617597838173607391436072763287a175a143717031)) = box27686_26_gram1376_run0 := by decide +kernel

private def box27686_26_gram1376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1376_run0.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_26_gram1376_run32 : Option (Grid 12) := box27686_26_gram1376_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1376_run32_eq : (box27686_26_gram1376_run0.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_26_gram1376_run32 := by decide +kernel

private theorem box27686_26_gram1376_run : box27686_26_gram1374_right.bind (run row27686Orientation.signs 33 0x98b69675867195419831762186b996b8967561759783867381732173763287a1957154716371983163703270617597838173607391436072763287a175a143717031) = box27686_26_gram1376_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x98b69675867195419831762186b996b8967561759783867381732173763287a1957154716371983163703270617597838173607391436072763287a175a143717031 box27686_26_gram1376_run0_eq (box27686_26_gram1376_run32_eq)

def box27686_26_gram1376 : Tree 12 := .close 33 0x98b69675867195419831762186b996b8967561759783867381732173763287a1957154716371983163703270617597838173607391436072763287a175a143717031
private theorem box27686_26_gram1376_checked : box27686_26_gram1376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1374_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1376_run (by decide +kernel)

def box27686_26_gram1374 : Tree 12 := .split 19 0x8490637061a5817380736073a653763287a19831637091838173763287a16371617575a1a371 1 7 (-33314313670592) box27686_26_gram1375 box27686_26_gram1376
private theorem box27686_26_gram1374_checked : box27686_26_gram1374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1370_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1374_run box27686_26_gram1374_left_eq box27686_26_gram1374_right_eq box27686_26_gram1375_checked box27686_26_gram1376_checked

def box27686_26_gram1370 : Tree 12 := .split 10 0x2173327098308073765363726072537170313270 1 10 (67296380554154) box27686_26_gram1371 box27686_26_gram1374
private theorem box27686_26_gram1370_checked : box27686_26_gram1370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1362_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1370_run box27686_26_gram1370_left_eq box27686_26_gram1370_right_eq box27686_26_gram1371_checked box27686_26_gram1374_checked

def box27686_26_gram1362 : Tree 12 := .split 4 0x7653637275a17031 3 7 (96753532718449) box27686_26_gram1363 box27686_26_gram1370
private theorem box27686_26_gram1362_checked : box27686_26_gram1362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1360_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1362_run box27686_26_gram1362_left_eq box27686_26_gram1362_right_eq box27686_26_gram1363_checked box27686_26_gram1370_checked

def box27686_26_gram1360 : Tree 12 := .split 0 0x0 1 7 (-38946335238856) box27686_26_gram1361 box27686_26_gram1362
theorem box27686_26_gram1360_checked : box27686_26_gram1360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1350_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1360_run box27686_26_gram1360_left_eq box27686_26_gram1360_right_eq box27686_26_gram1361_checked box27686_26_gram1362_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
