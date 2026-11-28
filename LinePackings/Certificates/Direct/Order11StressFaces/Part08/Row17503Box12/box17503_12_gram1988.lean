module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_12_gram1988_run : box17503_12_gram1987_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1987_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1987_left

private def box17503_12_gram1988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1987_left 0 0 8 10 (-25825980293136) false).map Grid.toRows)
private def box17503_12_gram1988_left : Option (Grid 11) := box17503_12_gram1988_leftRows.map Grid.ofRows
private theorem box17503_12_gram1988_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1987_left 0 0 8 10 (-25825980293136) false = box17503_12_gram1988_left := by decide +kernel

private def box17503_12_gram1988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1987_left 0 0 8 10 (-25825980293136) true).map Grid.toRows)
private def box17503_12_gram1988_right : Option (Grid 11) := box17503_12_gram1988_rightRows.map Grid.ofRows
private theorem box17503_12_gram1988_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1987_left 0 0 8 10 (-25825980293136) true = box17503_12_gram1988_right := by decide +kernel

private def box17503_12_gram1989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1988_left.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
private def box17503_12_gram1989_run0 : Option (Grid 11) := box17503_12_gram1989_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1989_run0_eq : (box17503_12_gram1988_left.bind (run row17503Orientation.signs 1 0xa083)) = box17503_12_gram1989_run0 := by decide +kernel

private theorem box17503_12_gram1989_run : box17503_12_gram1988_left.bind (run row17503Orientation.signs 1 0xa083) = box17503_12_gram1989_run0 :=
  box17503_12_gram1989_run0_eq

private def box17503_12_gram1989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1989_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram1989_left : Option (Grid 11) := box17503_12_gram1989_leftRows.map Grid.ofRows
private theorem box17503_12_gram1989_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1989_run0 0 0 1 8 (127412003606019) false = box17503_12_gram1989_left := by decide +kernel

private def box17503_12_gram1989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1989_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram1989_right : Option (Grid 11) := box17503_12_gram1989_rightRows.map Grid.ofRows
private theorem box17503_12_gram1989_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1989_run0 0 0 1 8 (127412003606019) true = box17503_12_gram1989_right := by decide +kernel

private def box17503_12_gram1990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1989_left.bind (run row17503Orientation.signs 8 0x9084904184a0918484a140a1a0818031))).map Grid.toRows)
private def box17503_12_gram1990_run0 : Option (Grid 11) := box17503_12_gram1990_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1990_run0_eq : (box17503_12_gram1989_left.bind (run row17503Orientation.signs 8 0x9084904184a0918484a140a1a0818031)) = box17503_12_gram1990_run0 := by decide +kernel

private theorem box17503_12_gram1990_run : box17503_12_gram1989_left.bind (run row17503Orientation.signs 8 0x9084904184a0918484a140a1a0818031) = box17503_12_gram1990_run0 :=
  box17503_12_gram1990_run0_eq

private def box17503_12_gram1990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1990_run0 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram1990_left : Option (Grid 11) := box17503_12_gram1990_leftRows.map Grid.ofRows
private theorem box17503_12_gram1990_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1990_run0 0 0 1 10 (162524551325042) false = box17503_12_gram1990_left := by decide +kernel

private def box17503_12_gram1990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1990_run0 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram1990_right : Option (Grid 11) := box17503_12_gram1990_rightRows.map Grid.ofRows
private theorem box17503_12_gram1990_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1990_run0 0 0 1 10 (162524551325042) true = box17503_12_gram1990_right := by decide +kernel

private def box17503_12_gram1991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1990_left.bind (run row17503Orientation.signs 8 0x8041403184908410431040989052923132a021a09580a2859381908182a0a2859184438184a082a0a250a31050a840a1a081))).map Grid.toRows)
private def box17503_12_gram1991_run0 : Option (Grid 11) := box17503_12_gram1991_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1991_run0_eq : (box17503_12_gram1990_left.bind (run row17503Orientation.signs 8 0x8041403184908410431040989052923132a021a09580a2859381908182a0a2859184438184a082a0a250a31050a840a1a081)) = box17503_12_gram1991_run0 := by decide +kernel

private def box17503_12_gram1991_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1991_run0.bind (run row17503Orientation.signs 8 0x8041403184908410431040989052923132a021a09580a2859381908182a0a2859184))).map Grid.toRows)
private def box17503_12_gram1991_run8 : Option (Grid 11) := box17503_12_gram1991_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1991_run8_eq : (box17503_12_gram1991_run0.bind (run row17503Orientation.signs 8 0x8041403184908410431040989052923132a021a09580a2859381908182a0a2859184)) = box17503_12_gram1991_run8 := by decide +kernel

private def box17503_12_gram1991_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1991_run8.bind (run row17503Orientation.signs 8 0x8041403184908410431040989052923132a0))).map Grid.toRows)
private def box17503_12_gram1991_run16 : Option (Grid 11) := box17503_12_gram1991_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1991_run16_eq : (box17503_12_gram1991_run8.bind (run row17503Orientation.signs 8 0x8041403184908410431040989052923132a0)) = box17503_12_gram1991_run16 := by decide +kernel

private def box17503_12_gram1991_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1991_run16.bind (run row17503Orientation.signs 1 0x8041))).map Grid.toRows)
private def box17503_12_gram1991_run24 : Option (Grid 11) := box17503_12_gram1991_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1991_run24_eq : (box17503_12_gram1991_run16.bind (run row17503Orientation.signs 1 0x8041)) = box17503_12_gram1991_run24 := by decide +kernel

private theorem box17503_12_gram1991_run : box17503_12_gram1990_left.bind (run row17503Orientation.signs 25 0x8041403184908410431040989052923132a021a09580a2859381908182a0a2859184438184a082a0a250a31050a840a1a081) = box17503_12_gram1991_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8041403184908410431040989052923132a021a09580a2859381908182a0a2859184438184a082a0a250a31050a840a1a081 box17503_12_gram1991_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8041403184908410431040989052923132a021a09580a2859381908182a0a2859184 box17503_12_gram1991_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8041403184908410431040989052923132a0 box17503_12_gram1991_run16_eq (box17503_12_gram1991_run24_eq)))

def box17503_12_gram1991 : Tree 11 := .close 25 0x8041403184908410431040989052923132a021a09580a2859381908182a0a2859184438184a082a0a250a31050a840a1a081
private theorem box17503_12_gram1991_checked : box17503_12_gram1991.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1990_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1991_run (by decide +kernel)

private def box17503_12_gram1992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1990_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94121a09180a2859052923182a021a032404298a2859582923182a042a032a021a09580a2859381908182a0a2859184438184a082a0a250a310431050a840a1a041))).map Grid.toRows)
private def box17503_12_gram1992_run0 : Option (Grid 11) := box17503_12_gram1992_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1992_run0_eq : (box17503_12_gram1990_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94121a09180a2859052923182a021a032404298a2859582923182a042a032a021a09580a2859381908182a0a2859184438184a082a0a250a310431050a840a1a041)) = box17503_12_gram1992_run0 := by decide +kernel

private def box17503_12_gram1992_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1992_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94121a09180a2859052923182a021a032404298a2859582923182a042a032a021a09580a2859381908182a0a28591844381))).map Grid.toRows)
private def box17503_12_gram1992_run8 : Option (Grid 11) := box17503_12_gram1992_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1992_run8_eq : (box17503_12_gram1992_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94121a09180a2859052923182a021a032404298a2859582923182a042a032a021a09580a2859381908182a0a28591844381)) = box17503_12_gram1992_run8 := by decide +kernel

private def box17503_12_gram1992_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1992_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94121a09180a2859052923182a021a032404298a2859582923182a042a032a021a0))).map Grid.toRows)
private def box17503_12_gram1992_run16 : Option (Grid 11) := box17503_12_gram1992_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1992_run16_eq : (box17503_12_gram1992_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94121a09180a2859052923182a021a032404298a2859582923182a042a032a021a0)) = box17503_12_gram1992_run16 := by decide +kernel

private def box17503_12_gram1992_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1992_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94121a09180a2859052923182a021a03240))).map Grid.toRows)
private def box17503_12_gram1992_run24 : Option (Grid 11) := box17503_12_gram1992_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1992_run24_eq : (box17503_12_gram1992_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94121a09180a2859052923182a021a03240)) = box17503_12_gram1992_run24 := by decide +kernel

private def box17503_12_gram1992_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1992_run24.bind (run row17503Orientation.signs 5 0x809490a2905292a1a941))).map Grid.toRows)
private def box17503_12_gram1992_run32 : Option (Grid 11) := box17503_12_gram1992_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1992_run32_eq : (box17503_12_gram1992_run24.bind (run row17503Orientation.signs 5 0x809490a2905292a1a941)) = box17503_12_gram1992_run32 := by decide +kernel

private theorem box17503_12_gram1992_run : box17503_12_gram1990_right.bind (run row17503Orientation.signs 37 0x809490a2905292a1a94121a09180a2859052923182a021a032404298a2859582923182a042a032a021a09580a2859381908182a0a2859184438184a082a0a250a310431050a840a1a041) = box17503_12_gram1992_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x809490a2905292a1a94121a09180a2859052923182a021a032404298a2859582923182a042a032a021a09580a2859381908182a0a2859184438184a082a0a250a310431050a840a1a041 box17503_12_gram1992_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x809490a2905292a1a94121a09180a2859052923182a021a032404298a2859582923182a042a032a021a09580a2859381908182a0a28591844381 box17503_12_gram1992_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a1a94121a09180a2859052923182a021a032404298a2859582923182a042a032a021a0 box17503_12_gram1992_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a1a94121a09180a2859052923182a021a03240 box17503_12_gram1992_run24_eq (box17503_12_gram1992_run32_eq))))

def box17503_12_gram1992 : Tree 11 := .close 37 0x809490a2905292a1a94121a09180a2859052923182a021a032404298a2859582923182a042a032a021a09580a2859381908182a0a2859184438184a082a0a250a310431050a840a1a041
private theorem box17503_12_gram1992_checked : box17503_12_gram1992.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1990_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1992_run (by decide +kernel)

def box17503_12_gram1990 : Tree 11 := .split 8 0x9084904184a0918484a140a1a0818031 1 10 (162524551325042) box17503_12_gram1991 box17503_12_gram1992
private theorem box17503_12_gram1990_checked : box17503_12_gram1990.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1989_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1990_run box17503_12_gram1990_left_eq box17503_12_gram1990_right_eq box17503_12_gram1991_checked box17503_12_gram1992_checked

private def box17503_12_gram1993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1989_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_12_gram1993_run0 : Option (Grid 11) := box17503_12_gram1993_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1993_run0_eq : (box17503_12_gram1989_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_12_gram1993_run0 := by decide +kernel

private theorem box17503_12_gram1993_run : box17503_12_gram1989_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_12_gram1993_run0 :=
  box17503_12_gram1993_run0_eq

private def box17503_12_gram1993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1993_run0 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram1993_left : Option (Grid 11) := box17503_12_gram1993_leftRows.map Grid.ofRows
private theorem box17503_12_gram1993_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1993_run0 0 0 1 10 (162524551325042) false = box17503_12_gram1993_left := by decide +kernel

private def box17503_12_gram1993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1993_run0 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram1993_right : Option (Grid 11) := box17503_12_gram1993_rightRows.map Grid.ofRows
private theorem box17503_12_gram1993_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1993_run0 0 0 1 10 (162524551325042) true = box17503_12_gram1993_right := by decide +kernel

private def box17503_12_gram1994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1993_left.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a081))).map Grid.toRows)
private def box17503_12_gram1994_run0 : Option (Grid 11) := box17503_12_gram1994_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1994_run0_eq : (box17503_12_gram1993_left.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a081)) = box17503_12_gram1994_run0 := by decide +kernel

private theorem box17503_12_gram1994_run : box17503_12_gram1993_left.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a081) = box17503_12_gram1994_run0 :=
  box17503_12_gram1994_run0_eq

private def box17503_12_gram1994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1994_run0 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram1994_left : Option (Grid 11) := box17503_12_gram1994_leftRows.map Grid.ofRows
private theorem box17503_12_gram1994_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1994_run0 0 0 8 10 (-38253123114219) false = box17503_12_gram1994_left := by decide +kernel

private def box17503_12_gram1994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1994_run0 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram1994_right : Option (Grid 11) := box17503_12_gram1994_rightRows.map Grid.ofRows
private theorem box17503_12_gram1994_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1994_run0 0 0 8 10 (-38253123114219) true = box17503_12_gram1994_right := by decide +kernel

private def box17503_12_gram1995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1994_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_12_gram1995_run0 : Option (Grid 11) := box17503_12_gram1995_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1995_run0_eq : (box17503_12_gram1994_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8)) = box17503_12_gram1995_run0 := by decide +kernel

private theorem box17503_12_gram1995_run : box17503_12_gram1994_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8) = box17503_12_gram1995_run0 :=
  box17503_12_gram1995_run0_eq

private def box17503_12_gram1995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1995_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1995_left : Option (Grid 11) := box17503_12_gram1995_leftRows.map Grid.ofRows
private theorem box17503_12_gram1995_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1995_run0 0 0 1 8 (139477666303064) false = box17503_12_gram1995_left := by decide +kernel

private def box17503_12_gram1995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1995_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1995_right : Option (Grid 11) := box17503_12_gram1995_rightRows.map Grid.ofRows
private theorem box17503_12_gram1995_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1995_run0 0 0 1 8 (139477666303064) true = box17503_12_gram1995_right := by decide +kernel

private def box17503_12_gram1996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1995_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408184a082a053a850a8a381a0818031))).map Grid.toRows)
private def box17503_12_gram1996_run0 : Option (Grid 11) := box17503_12_gram1996_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1996_run0_eq : (box17503_12_gram1995_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408184a082a053a850a8a381a0818031)) = box17503_12_gram1996_run0 := by decide +kernel

private def box17503_12_gram1996_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1996_run0.bind (run row17503Orientation.signs 7 0x809490529285954354a193814381))).map Grid.toRows)
private def box17503_12_gram1996_run8 : Option (Grid 11) := box17503_12_gram1996_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1996_run8_eq : (box17503_12_gram1996_run0.bind (run row17503Orientation.signs 7 0x809490529285954354a193814381)) = box17503_12_gram1996_run8 := by decide +kernel

private theorem box17503_12_gram1996_run : box17503_12_gram1995_left.bind (run row17503Orientation.signs 15 0x809490529285954354a193814381408184a082a053a850a8a381a0818031) = box17503_12_gram1996_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490529285954354a193814381408184a082a053a850a8a381a0818031 box17503_12_gram1996_run0_eq (box17503_12_gram1996_run8_eq)

def box17503_12_gram1996 : Tree 11 := .close 15 0x809490529285954354a193814381408184a082a053a850a8a381a0818031
private theorem box17503_12_gram1996_checked : box17503_12_gram1996.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1995_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1996_run (by decide +kernel)

private def box17503_12_gram1997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1995_right.bind (run row17503Orientation.signs 8 0x409890529285954354a193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1997_run0 : Option (Grid 11) := box17503_12_gram1997_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1997_run0_eq : (box17503_12_gram1995_right.bind (run row17503Orientation.signs 8 0x409890529285954354a193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_12_gram1997_run0 := by decide +kernel

private def box17503_12_gram1997_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1997_run0.bind (run row17503Orientation.signs 8 0x409890529285954354a193814381408182a0))).map Grid.toRows)
private def box17503_12_gram1997_run8 : Option (Grid 11) := box17503_12_gram1997_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1997_run8_eq : (box17503_12_gram1997_run0.bind (run row17503Orientation.signs 8 0x409890529285954354a193814381408182a0)) = box17503_12_gram1997_run8 := by decide +kernel

private def box17503_12_gram1997_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1997_run8.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_12_gram1997_run16 : Option (Grid 11) := box17503_12_gram1997_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1997_run16_eq : (box17503_12_gram1997_run8.bind (run row17503Orientation.signs 1 0x4098)) = box17503_12_gram1997_run16 := by decide +kernel

private theorem box17503_12_gram1997_run : box17503_12_gram1995_right.bind (run row17503Orientation.signs 17 0x409890529285954354a193814381408182a053a851a850a8918484a1a381a0818031) = box17503_12_gram1997_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x409890529285954354a193814381408182a053a851a850a8918484a1a381a0818031 box17503_12_gram1997_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x409890529285954354a193814381408182a0 box17503_12_gram1997_run8_eq (box17503_12_gram1997_run16_eq))

def box17503_12_gram1997 : Tree 11 := .close 17 0x409890529285954354a193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_12_gram1997_checked : box17503_12_gram1997.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1995_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1997_run (by decide +kernel)

def box17503_12_gram1995 : Tree 11 := .split 8 0xa28582a0a28582a0a28582a0a25151a8 1 8 (139477666303064) box17503_12_gram1996 box17503_12_gram1997
private theorem box17503_12_gram1995_checked : box17503_12_gram1995.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1994_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1995_run box17503_12_gram1995_left_eq box17503_12_gram1995_right_eq box17503_12_gram1996_checked box17503_12_gram1997_checked

private def box17503_12_gram1998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1994_right.bind (run row17503Orientation.signs 8 0x32a84298928582a0a28582a0a28582a0a28582a09580a28582a091849084a25184a095a851a850a8a381a081))).map Grid.toRows)
private def box17503_12_gram1998_run0 : Option (Grid 11) := box17503_12_gram1998_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1998_run0_eq : (box17503_12_gram1994_right.bind (run row17503Orientation.signs 8 0x32a84298928582a0a28582a0a28582a0a28582a09580a28582a091849084a25184a095a851a850a8a381a081)) = box17503_12_gram1998_run0 := by decide +kernel

private def box17503_12_gram1998_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1998_run0.bind (run row17503Orientation.signs 8 0x32a84298928582a0a28582a0a28582a0a28582a09580a28582a09184))).map Grid.toRows)
private def box17503_12_gram1998_run8 : Option (Grid 11) := box17503_12_gram1998_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1998_run8_eq : (box17503_12_gram1998_run0.bind (run row17503Orientation.signs 8 0x32a84298928582a0a28582a0a28582a0a28582a09580a28582a09184)) = box17503_12_gram1998_run8 := by decide +kernel

private def box17503_12_gram1998_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1998_run8.bind (run row17503Orientation.signs 6 0x32a84298928582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram1998_run16 : Option (Grid 11) := box17503_12_gram1998_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1998_run16_eq : (box17503_12_gram1998_run8.bind (run row17503Orientation.signs 6 0x32a84298928582a0a28582a0)) = box17503_12_gram1998_run16 := by decide +kernel

private theorem box17503_12_gram1998_run : box17503_12_gram1994_right.bind (run row17503Orientation.signs 22 0x32a84298928582a0a28582a0a28582a0a28582a09580a28582a091849084a25184a095a851a850a8a381a081) = box17503_12_gram1998_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x32a84298928582a0a28582a0a28582a0a28582a09580a28582a091849084a25184a095a851a850a8a381a081 box17503_12_gram1998_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x32a84298928582a0a28582a0a28582a0a28582a09580a28582a09184 box17503_12_gram1998_run8_eq (box17503_12_gram1998_run16_eq))

private def box17503_12_gram1998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1998_run16 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1998_left : Option (Grid 11) := box17503_12_gram1998_leftRows.map Grid.ofRows
private theorem box17503_12_gram1998_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1998_run16 0 0 1 8 (139477666303064) false = box17503_12_gram1998_left := by decide +kernel

private def box17503_12_gram1998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1998_run16 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1998_right : Option (Grid 11) := box17503_12_gram1998_rightRows.map Grid.ofRows
private theorem box17503_12_gram1998_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1998_run16 0 0 1 8 (139477666303064) true = box17503_12_gram1998_right := by decide +kernel

private def box17503_12_gram1999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1998_left.bind (run row17503Orientation.signs 8 0x93429381923142a021a0918032404298a285918490849052938143814081923184a082a042a032a021a0958050a8a285918484a140a1a3819381a08190818031))).map Grid.toRows)
private def box17503_12_gram1999_run0 : Option (Grid 11) := box17503_12_gram1999_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1999_run0_eq : (box17503_12_gram1998_left.bind (run row17503Orientation.signs 8 0x93429381923142a021a0918032404298a285918490849052938143814081923184a082a042a032a021a0958050a8a285918484a140a1a3819381a08190818031)) = box17503_12_gram1999_run0 := by decide +kernel

private def box17503_12_gram1999_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1999_run0.bind (run row17503Orientation.signs 8 0x93429381923142a021a0918032404298a285918490849052938143814081923184a082a042a032a021a0958050a8a285))).map Grid.toRows)
private def box17503_12_gram1999_run8 : Option (Grid 11) := box17503_12_gram1999_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1999_run8_eq : (box17503_12_gram1999_run0.bind (run row17503Orientation.signs 8 0x93429381923142a021a0918032404298a285918490849052938143814081923184a082a042a032a021a0958050a8a285)) = box17503_12_gram1999_run8 := by decide +kernel

private def box17503_12_gram1999_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1999_run8.bind (run row17503Orientation.signs 8 0x93429381923142a021a0918032404298a2859184908490529381438140819231))).map Grid.toRows)
private def box17503_12_gram1999_run16 : Option (Grid 11) := box17503_12_gram1999_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1999_run16_eq : (box17503_12_gram1999_run8.bind (run row17503Orientation.signs 8 0x93429381923142a021a0918032404298a2859184908490529381438140819231)) = box17503_12_gram1999_run16 := by decide +kernel

private def box17503_12_gram1999_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1999_run16.bind (run row17503Orientation.signs 8 0x93429381923142a021a0918032404298))).map Grid.toRows)
private def box17503_12_gram1999_run24 : Option (Grid 11) := box17503_12_gram1999_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1999_run24_eq : (box17503_12_gram1999_run16.bind (run row17503Orientation.signs 8 0x93429381923142a021a0918032404298)) = box17503_12_gram1999_run24 := by decide +kernel

private theorem box17503_12_gram1999_run : box17503_12_gram1998_left.bind (run row17503Orientation.signs 32 0x93429381923142a021a0918032404298a285918490849052938143814081923184a082a042a032a021a0958050a8a285918484a140a1a3819381a08190818031) = box17503_12_gram1999_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x93429381923142a021a0918032404298a285918490849052938143814081923184a082a042a032a021a0958050a8a285918484a140a1a3819381a08190818031 box17503_12_gram1999_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x93429381923142a021a0918032404298a285918490849052938143814081923184a082a042a032a021a0958050a8a285 box17503_12_gram1999_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x93429381923142a021a0918032404298a2859184908490529381438140819231 box17503_12_gram1999_run16_eq (box17503_12_gram1999_run24_eq)))

def box17503_12_gram1999 : Tree 11 := .close 32 0x93429381923142a021a0918032404298a285918490849052938143814081923184a082a042a032a021a0958050a8a285918484a140a1a3819381a08190818031
private theorem box17503_12_gram1999_checked : box17503_12_gram1999.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1998_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1999_run (by decide +kernel)

private def box17503_12_gram2000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1998_right.bind (run row17503Orientation.signs 8 0x84104098905292859543958254a19381408184a082a053a851a850a8a2859184924384a1a38193814381a081803142a0))).map Grid.toRows)
private def box17503_12_gram2000_run0 : Option (Grid 11) := box17503_12_gram2000_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2000_run0_eq : (box17503_12_gram1998_right.bind (run row17503Orientation.signs 8 0x84104098905292859543958254a19381408184a082a053a851a850a8a2859184924384a1a38193814381a081803142a0)) = box17503_12_gram2000_run0 := by decide +kernel

private def box17503_12_gram2000_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2000_run0.bind (run row17503Orientation.signs 8 0x84104098905292859543958254a19381408184a082a053a851a850a8a2859184))).map Grid.toRows)
private def box17503_12_gram2000_run8 : Option (Grid 11) := box17503_12_gram2000_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2000_run8_eq : (box17503_12_gram2000_run0.bind (run row17503Orientation.signs 8 0x84104098905292859543958254a19381408184a082a053a851a850a8a2859184)) = box17503_12_gram2000_run8 := by decide +kernel

private def box17503_12_gram2000_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2000_run8.bind (run row17503Orientation.signs 8 0x84104098905292859543958254a19381))).map Grid.toRows)
private def box17503_12_gram2000_run16 : Option (Grid 11) := box17503_12_gram2000_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2000_run16_eq : (box17503_12_gram2000_run8.bind (run row17503Orientation.signs 8 0x84104098905292859543958254a19381)) = box17503_12_gram2000_run16 := by decide +kernel

private theorem box17503_12_gram2000_run : box17503_12_gram1998_right.bind (run row17503Orientation.signs 24 0x84104098905292859543958254a19381408184a082a053a851a850a8a2859184924384a1a38193814381a081803142a0) = box17503_12_gram2000_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x84104098905292859543958254a19381408184a082a053a851a850a8a2859184924384a1a38193814381a081803142a0 box17503_12_gram2000_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x84104098905292859543958254a19381408184a082a053a851a850a8a2859184 box17503_12_gram2000_run8_eq (box17503_12_gram2000_run16_eq))

def box17503_12_gram2000 : Tree 11 := .close 24 0x84104098905292859543958254a19381408184a082a053a851a850a8a2859184924384a1a38193814381a081803142a0
private theorem box17503_12_gram2000_checked : box17503_12_gram2000.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1998_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2000_run (by decide +kernel)

def box17503_12_gram1998 : Tree 11 := .split 22 0x32a84298928582a0a28582a0a28582a0a28582a09580a28582a091849084a25184a095a851a850a8a381a081 1 8 (139477666303064) box17503_12_gram1999 box17503_12_gram2000
private theorem box17503_12_gram1998_checked : box17503_12_gram1998.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1994_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1998_run box17503_12_gram1998_left_eq box17503_12_gram1998_right_eq box17503_12_gram1999_checked box17503_12_gram2000_checked

def box17503_12_gram1994 : Tree 11 := .split 6 0x904151a4918484a140a1a081 8 10 (-38253123114219) box17503_12_gram1995 box17503_12_gram1998
private theorem box17503_12_gram1994_checked : box17503_12_gram1994.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1993_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1994_run box17503_12_gram1994_left_eq box17503_12_gram1994_right_eq box17503_12_gram1995_checked box17503_12_gram1998_checked

private def box17503_12_gram2001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1993_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_12_gram2001_run0 : Option (Grid 11) := box17503_12_gram2001_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2001_run0_eq : (box17503_12_gram1993_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_12_gram2001_run0 := by decide +kernel

private theorem box17503_12_gram2001_run : box17503_12_gram1993_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_12_gram2001_run0 :=
  box17503_12_gram2001_run0_eq

private def box17503_12_gram2001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2001_run0 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram2001_left : Option (Grid 11) := box17503_12_gram2001_leftRows.map Grid.ofRows
private theorem box17503_12_gram2001_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2001_run0 0 0 8 10 (-38253123114219) false = box17503_12_gram2001_left := by decide +kernel

private def box17503_12_gram2001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2001_run0 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram2001_right : Option (Grid 11) := box17503_12_gram2001_rightRows.map Grid.ofRows
private theorem box17503_12_gram2001_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2001_run0 0 0 8 10 (-38253123114219) true = box17503_12_gram2001_right := by decide +kernel

private def box17503_12_gram2002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2001_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_12_gram2002_run0 : Option (Grid 11) := box17503_12_gram2002_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2002_run0_eq : (box17503_12_gram2001_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8)) = box17503_12_gram2002_run0 := by decide +kernel

private theorem box17503_12_gram2002_run : box17503_12_gram2001_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8) = box17503_12_gram2002_run0 :=
  box17503_12_gram2002_run0_eq

private def box17503_12_gram2002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2002_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram2002_left : Option (Grid 11) := box17503_12_gram2002_leftRows.map Grid.ofRows
private theorem box17503_12_gram2002_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2002_run0 0 0 1 8 (139477666303064) false = box17503_12_gram2002_left := by decide +kernel

private def box17503_12_gram2002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2002_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram2002_right : Option (Grid 11) := box17503_12_gram2002_rightRows.map Grid.ofRows
private theorem box17503_12_gram2002_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2002_run0 0 0 1 8 (139477666303064) true = box17503_12_gram2002_right := by decide +kernel

private def box17503_12_gram2003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2002_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram2003_run0 : Option (Grid 11) := box17503_12_gram2003_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2003_run0_eq : (box17503_12_gram2002_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_12_gram2003_run0 := by decide +kernel

private def box17503_12_gram2003_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2003_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081))).map Grid.toRows)
private def box17503_12_gram2003_run8 : Option (Grid 11) := box17503_12_gram2003_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2003_run8_eq : (box17503_12_gram2003_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081)) = box17503_12_gram2003_run8 := by decide +kernel

private def box17503_12_gram2003_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2003_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285))).map Grid.toRows)
private def box17503_12_gram2003_run16 : Option (Grid 11) := box17503_12_gram2003_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2003_run16_eq : (box17503_12_gram2003_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285)) = box17503_12_gram2003_run16 := by decide +kernel

private theorem box17503_12_gram2003_run : box17503_12_gram2002_left.bind (run row17503Orientation.signs 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031) = box17503_12_gram2003_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031 box17503_12_gram2003_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a8a2859285a943954354a1a981938143814081 box17503_12_gram2003_run8_eq (box17503_12_gram2003_run16_eq))

def box17503_12_gram2003 : Tree 11 := .close 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_12_gram2003_checked : box17503_12_gram2003.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2002_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2003_run (by decide +kernel)

private def box17503_12_gram2004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2002_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram2004_run0 : Option (Grid 11) := box17503_12_gram2004_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2004_run0_eq : (box17503_12_gram2002_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_12_gram2004_run0 := by decide +kernel

private def box17503_12_gram2004_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2004_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_12_gram2004_run8 : Option (Grid 11) := box17503_12_gram2004_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2004_run8_eq : (box17503_12_gram2004_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a0)) = box17503_12_gram2004_run8 := by decide +kernel

private def box17503_12_gram2004_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2004_run8.bind (run row17503Orientation.signs 5 0x8094905292a8a2859285))).map Grid.toRows)
private def box17503_12_gram2004_run16 : Option (Grid 11) := box17503_12_gram2004_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2004_run16_eq : (box17503_12_gram2004_run8.bind (run row17503Orientation.signs 5 0x8094905292a8a2859285)) = box17503_12_gram2004_run16 := by decide +kernel

private theorem box17503_12_gram2004_run : box17503_12_gram2002_right.bind (run row17503Orientation.signs 21 0x8094905292a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a381a0818031) = box17503_12_gram2004_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8094905292a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a381a0818031 box17503_12_gram2004_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a8a2859285a943954354a1a98193814381408182a0 box17503_12_gram2004_run8_eq (box17503_12_gram2004_run16_eq))

def box17503_12_gram2004 : Tree 11 := .close 21 0x8094905292a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_12_gram2004_checked : box17503_12_gram2004.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2002_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2004_run (by decide +kernel)

def box17503_12_gram2002 : Tree 11 := .split 8 0xa28582a0a28582a0a28582a0a25151a8 1 8 (139477666303064) box17503_12_gram2003 box17503_12_gram2004
private theorem box17503_12_gram2002_checked : box17503_12_gram2002.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2001_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2002_run box17503_12_gram2002_left_eq box17503_12_gram2002_right_eq box17503_12_gram2003_checked box17503_12_gram2004_checked

private def box17503_12_gram2005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2001_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8a081))).map Grid.toRows)
private def box17503_12_gram2005_run0 : Option (Grid 11) := box17503_12_gram2005_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2005_run0_eq : (box17503_12_gram2001_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8a081)) = box17503_12_gram2005_run0 := by decide +kernel

private def box17503_12_gram2005_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2005_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_12_gram2005_run8 : Option (Grid 11) := box17503_12_gram2005_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2005_run8_eq : (box17503_12_gram2005_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_12_gram2005_run8 := by decide +kernel

private theorem box17503_12_gram2005_run : box17503_12_gram2001_right.bind (run row17503Orientation.signs 9 0xa28582a0a28582a0a28582a0a25151a8a081) = box17503_12_gram2005_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a25151a8a081 box17503_12_gram2005_run0_eq (box17503_12_gram2005_run8_eq)

private def box17503_12_gram2005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2005_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram2005_left : Option (Grid 11) := box17503_12_gram2005_leftRows.map Grid.ofRows
private theorem box17503_12_gram2005_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2005_run8 0 0 1 8 (139477666303064) false = box17503_12_gram2005_left := by decide +kernel

private def box17503_12_gram2005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2005_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram2005_right : Option (Grid 11) := box17503_12_gram2005_rightRows.map Grid.ofRows
private theorem box17503_12_gram2005_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2005_run8 0 0 1 8 (139477666303064) true = box17503_12_gram2005_right := by decide +kernel

private def box17503_12_gram2006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2005_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram2006_run0 : Option (Grid 11) := box17503_12_gram2006_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2006_run0_eq : (box17503_12_gram2005_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a0818031)) = box17503_12_gram2006_run0 := by decide +kernel

private def box17503_12_gram2006_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2006_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a9819381438182a053a8))).map Grid.toRows)
private def box17503_12_gram2006_run8 : Option (Grid 11) := box17503_12_gram2006_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2006_run8_eq : (box17503_12_gram2006_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a9819381438182a053a8)) = box17503_12_gram2006_run8 := by decide +kernel

private def box17503_12_gram2006_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2006_run8.bind (run row17503Orientation.signs 5 0x8094905292a8a2859285))).map Grid.toRows)
private def box17503_12_gram2006_run16 : Option (Grid 11) := box17503_12_gram2006_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2006_run16_eq : (box17503_12_gram2006_run8.bind (run row17503Orientation.signs 5 0x8094905292a8a2859285)) = box17503_12_gram2006_run16 := by decide +kernel

private theorem box17503_12_gram2006_run : box17503_12_gram2005_left.bind (run row17503Orientation.signs 21 0x8094905292a8a2859285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a0818031) = box17503_12_gram2006_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8094905292a8a2859285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a0818031 box17503_12_gram2006_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a8a2859285a943954354a1a9819381438182a053a8 box17503_12_gram2006_run8_eq (box17503_12_gram2006_run16_eq))

def box17503_12_gram2006 : Tree 11 := .close 21 0x8094905292a8a2859285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a0818031
private theorem box17503_12_gram2006_checked : box17503_12_gram2006.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2005_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2006_run (by decide +kernel)

private def box17503_12_gram2007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2005_right.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram2007_run0 : Option (Grid 11) := box17503_12_gram2007_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2007_run0_eq : (box17503_12_gram2005_right.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_12_gram2007_run0 := by decide +kernel

private def box17503_12_gram2007_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2007_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943954354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_12_gram2007_run8 : Option (Grid 11) := box17503_12_gram2007_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2007_run8_eq : (box17503_12_gram2007_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943954354a1a98193814381408182a0)) = box17503_12_gram2007_run8 := by decide +kernel

private def box17503_12_gram2007_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2007_run8.bind (run row17503Orientation.signs 6 0x43104098905292a8a2859285))).map Grid.toRows)
private def box17503_12_gram2007_run16 : Option (Grid 11) := box17503_12_gram2007_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2007_run16_eq : (box17503_12_gram2007_run8.bind (run row17503Orientation.signs 6 0x43104098905292a8a2859285)) = box17503_12_gram2007_run16 := by decide +kernel

private theorem box17503_12_gram2007_run : box17503_12_gram2005_right.bind (run row17503Orientation.signs 22 0x43104098905292a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a381a0818031) = box17503_12_gram2007_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x43104098905292a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a381a0818031 box17503_12_gram2007_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x43104098905292a8a2859285a943954354a1a98193814381408182a0 box17503_12_gram2007_run8_eq (box17503_12_gram2007_run16_eq))

def box17503_12_gram2007 : Tree 11 := .close 22 0x43104098905292a8a2859285a943954354a1a98193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_12_gram2007_checked : box17503_12_gram2007.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2005_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2007_run (by decide +kernel)

def box17503_12_gram2005 : Tree 11 := .split 9 0xa28582a0a28582a0a28582a0a25151a8a081 1 8 (139477666303064) box17503_12_gram2006 box17503_12_gram2007
private theorem box17503_12_gram2005_checked : box17503_12_gram2005.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2001_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2005_run box17503_12_gram2005_left_eq box17503_12_gram2005_right_eq box17503_12_gram2006_checked box17503_12_gram2007_checked

def box17503_12_gram2001 : Tree 11 := .split 2 0x51a4a041 8 10 (-38253123114219) box17503_12_gram2002 box17503_12_gram2005
private theorem box17503_12_gram2001_checked : box17503_12_gram2001.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1993_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2001_run box17503_12_gram2001_left_eq box17503_12_gram2001_right_eq box17503_12_gram2002_checked box17503_12_gram2005_checked

def box17503_12_gram1993 : Tree 11 := .split 2 0xa0818031 1 10 (162524551325042) box17503_12_gram1994 box17503_12_gram2001
private theorem box17503_12_gram1993_checked : box17503_12_gram1993.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1989_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1993_run box17503_12_gram1993_left_eq box17503_12_gram1993_right_eq box17503_12_gram1994_checked box17503_12_gram2001_checked

def box17503_12_gram1989 : Tree 11 := .split 1 0xa083 1 8 (127412003606019) box17503_12_gram1990 box17503_12_gram1993
private theorem box17503_12_gram1989_checked : box17503_12_gram1989.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1988_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1989_run box17503_12_gram1989_left_eq box17503_12_gram1989_right_eq box17503_12_gram1990_checked box17503_12_gram1993_checked

private def box17503_12_gram2008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1988_right.bind (run row17503Orientation.signs 1 0x40a1))).map Grid.toRows)
private def box17503_12_gram2008_run0 : Option (Grid 11) := box17503_12_gram2008_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2008_run0_eq : (box17503_12_gram1988_right.bind (run row17503Orientation.signs 1 0x40a1)) = box17503_12_gram2008_run0 := by decide +kernel

private theorem box17503_12_gram2008_run : box17503_12_gram1988_right.bind (run row17503Orientation.signs 1 0x40a1) = box17503_12_gram2008_run0 :=
  box17503_12_gram2008_run0_eq

private def box17503_12_gram2008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2008_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram2008_left : Option (Grid 11) := box17503_12_gram2008_leftRows.map Grid.ofRows
private theorem box17503_12_gram2008_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2008_run0 0 0 1 8 (127412003606019) false = box17503_12_gram2008_left := by decide +kernel

private def box17503_12_gram2008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2008_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram2008_right : Option (Grid 11) := box17503_12_gram2008_rightRows.map Grid.ofRows
private theorem box17503_12_gram2008_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2008_run0 0 0 1 8 (127412003606019) true = box17503_12_gram2008_right := by decide +kernel

private def box17503_12_gram2009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2008_left.bind (run row17503Orientation.signs 8 0x93a89184a943a34184314310403143104031431093814381a941403184a0431091844381403184a04381408184a0a981a08140818031))).map Grid.toRows)
private def box17503_12_gram2009_run0 : Option (Grid 11) := box17503_12_gram2009_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2009_run0_eq : (box17503_12_gram2008_left.bind (run row17503Orientation.signs 8 0x93a89184a943a34184314310403143104031431093814381a941403184a0431091844381403184a04381408184a0a981a08140818031)) = box17503_12_gram2009_run0 := by decide +kernel

private def box17503_12_gram2009_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2009_run0.bind (run row17503Orientation.signs 8 0x93a89184a943a34184314310403143104031431093814381a941403184a04310918443814031))).map Grid.toRows)
private def box17503_12_gram2009_run8 : Option (Grid 11) := box17503_12_gram2009_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2009_run8_eq : (box17503_12_gram2009_run0.bind (run row17503Orientation.signs 8 0x93a89184a943a34184314310403143104031431093814381a941403184a04310918443814031)) = box17503_12_gram2009_run8 := by decide +kernel

private def box17503_12_gram2009_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2009_run8.bind (run row17503Orientation.signs 8 0x93a89184a943a3418431431040314310403143109381))).map Grid.toRows)
private def box17503_12_gram2009_run16 : Option (Grid 11) := box17503_12_gram2009_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2009_run16_eq : (box17503_12_gram2009_run8.bind (run row17503Orientation.signs 8 0x93a89184a943a3418431431040314310403143109381)) = box17503_12_gram2009_run16 := by decide +kernel

private def box17503_12_gram2009_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2009_run16.bind (run row17503Orientation.signs 3 0x93a89184a943))).map Grid.toRows)
private def box17503_12_gram2009_run24 : Option (Grid 11) := box17503_12_gram2009_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2009_run24_eq : (box17503_12_gram2009_run16.bind (run row17503Orientation.signs 3 0x93a89184a943)) = box17503_12_gram2009_run24 := by decide +kernel

private theorem box17503_12_gram2009_run : box17503_12_gram2008_left.bind (run row17503Orientation.signs 27 0x93a89184a943a34184314310403143104031431093814381a941403184a0431091844381403184a04381408184a0a981a08140818031) = box17503_12_gram2009_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x93a89184a943a34184314310403143104031431093814381a941403184a0431091844381403184a04381408184a0a981a08140818031 box17503_12_gram2009_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x93a89184a943a34184314310403143104031431093814381a941403184a04310918443814031 box17503_12_gram2009_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x93a89184a943a3418431431040314310403143109381 box17503_12_gram2009_run16_eq (box17503_12_gram2009_run24_eq)))

private def box17503_12_gram2009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2009_run24 0 0 8 10 (-13398837472053) false).map Grid.toRows)
private def box17503_12_gram2009_left : Option (Grid 11) := box17503_12_gram2009_leftRows.map Grid.ofRows
private theorem box17503_12_gram2009_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2009_run24 0 0 8 10 (-13398837472053) false = box17503_12_gram2009_left := by decide +kernel

private def box17503_12_gram2009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2009_run24 0 0 8 10 (-13398837472053) true).map Grid.toRows)
private def box17503_12_gram2009_right : Option (Grid 11) := box17503_12_gram2009_rightRows.map Grid.ofRows
private theorem box17503_12_gram2009_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2009_run24 0 0 8 10 (-13398837472053) true = box17503_12_gram2009_right := by decide +kernel

private def box17503_12_gram2010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2009_left.bind (run row17503Orientation.signs 8 0x80949052923132a09580a25095a850a89031))).map Grid.toRows)
private def box17503_12_gram2010_run0 : Option (Grid 11) := box17503_12_gram2010_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2010_run0_eq : (box17503_12_gram2009_left.bind (run row17503Orientation.signs 8 0x80949052923132a09580a25095a850a89031)) = box17503_12_gram2010_run0 := by decide +kernel

private def box17503_12_gram2010_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2010_run0.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_12_gram2010_run8 : Option (Grid 11) := box17503_12_gram2010_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2010_run8_eq : (box17503_12_gram2010_run0.bind (run row17503Orientation.signs 1 0x8094)) = box17503_12_gram2010_run8 := by decide +kernel

private theorem box17503_12_gram2010_run : box17503_12_gram2009_left.bind (run row17503Orientation.signs 9 0x80949052923132a09580a25095a850a89031) = box17503_12_gram2010_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x80949052923132a09580a25095a850a89031 box17503_12_gram2010_run0_eq (box17503_12_gram2010_run8_eq)

def box17503_12_gram2010 : Tree 11 := .close 9 0x80949052923132a09580a25095a850a89031
private theorem box17503_12_gram2010_checked : box17503_12_gram2010.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2009_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2010_run (by decide +kernel)

private def box17503_12_gram2011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2009_right.bind (run row17503Orientation.signs 8 0x6073706363926092923190312130321070a8918484a021a0a28587a3a081))).map Grid.toRows)
private def box17503_12_gram2011_run0 : Option (Grid 11) := box17503_12_gram2011_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2011_run0_eq : (box17503_12_gram2009_right.bind (run row17503Orientation.signs 8 0x6073706363926092923190312130321070a8918484a021a0a28587a3a081)) = box17503_12_gram2011_run0 := by decide +kernel

private def box17503_12_gram2011_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2011_run0.bind (run row17503Orientation.signs 7 0x6073706363926092923190312130))).map Grid.toRows)
private def box17503_12_gram2011_run8 : Option (Grid 11) := box17503_12_gram2011_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2011_run8_eq : (box17503_12_gram2011_run0.bind (run row17503Orientation.signs 7 0x6073706363926092923190312130)) = box17503_12_gram2011_run8 := by decide +kernel

private theorem box17503_12_gram2011_run : box17503_12_gram2009_right.bind (run row17503Orientation.signs 15 0x6073706363926092923190312130321070a8918484a021a0a28587a3a081) = box17503_12_gram2011_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x6073706363926092923190312130321070a8918484a021a0a28587a3a081 box17503_12_gram2011_run0_eq (box17503_12_gram2011_run8_eq)

def box17503_12_gram2011 : Tree 11 := .close 15 0x6073706363926092923190312130321070a8918484a021a0a28587a3a081
private theorem box17503_12_gram2011_checked : box17503_12_gram2011.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2009_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2011_run (by decide +kernel)

def box17503_12_gram2009 : Tree 11 := .split 27 0x93a89184a943a34184314310403143104031431093814381a941403184a0431091844381403184a04381408184a0a981a08140818031 8 10 (-13398837472053) box17503_12_gram2010 box17503_12_gram2011
private theorem box17503_12_gram2009_checked : box17503_12_gram2009.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2008_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2009_run box17503_12_gram2009_left_eq box17503_12_gram2009_right_eq box17503_12_gram2010_checked box17503_12_gram2011_checked

private def box17503_12_gram2012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2008_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_12_gram2012_run0 : Option (Grid 11) := box17503_12_gram2012_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2012_run0_eq : (box17503_12_gram2008_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_12_gram2012_run0 := by decide +kernel

private theorem box17503_12_gram2012_run : box17503_12_gram2008_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_12_gram2012_run0 :=
  box17503_12_gram2012_run0_eq

private def box17503_12_gram2012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2012_run0 0 0 8 10 (-13398837472053) false).map Grid.toRows)
private def box17503_12_gram2012_left : Option (Grid 11) := box17503_12_gram2012_leftRows.map Grid.ofRows
private theorem box17503_12_gram2012_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2012_run0 0 0 8 10 (-13398837472053) false = box17503_12_gram2012_left := by decide +kernel

private def box17503_12_gram2012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2012_run0 0 0 8 10 (-13398837472053) true).map Grid.toRows)
private def box17503_12_gram2012_right : Option (Grid 11) := box17503_12_gram2012_rightRows.map Grid.ofRows
private theorem box17503_12_gram2012_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2012_run0 0 0 8 10 (-13398837472053) true = box17503_12_gram2012_right := by decide +kernel

private def box17503_12_gram2013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2012_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_12_gram2013_run0 : Option (Grid 11) := box17503_12_gram2013_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2013_run0_eq : (box17503_12_gram2012_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_12_gram2013_run0 := by decide +kernel

private theorem box17503_12_gram2013_run : box17503_12_gram2012_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_12_gram2013_run0 :=
  box17503_12_gram2013_run0_eq

private def box17503_12_gram2013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2013_run0 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram2013_left : Option (Grid 11) := box17503_12_gram2013_leftRows.map Grid.ofRows
private theorem box17503_12_gram2013_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2013_run0 0 0 1 10 (162524551325042) false = box17503_12_gram2013_left := by decide +kernel

private def box17503_12_gram2013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2013_run0 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram2013_right : Option (Grid 11) := box17503_12_gram2013_rightRows.map Grid.ofRows
private theorem box17503_12_gram2013_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2013_run0 0 0 1 10 (162524551325042) true = box17503_12_gram2013_right := by decide +kernel

private def box17503_12_gram2014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2013_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25184a051a8918484a140a1a081))).map Grid.toRows)
private def box17503_12_gram2014_run0 : Option (Grid 11) := box17503_12_gram2014_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2014_run0_eq : (box17503_12_gram2013_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25184a051a8918484a140a1a081)) = box17503_12_gram2014_run0 := by decide +kernel

private def box17503_12_gram2014_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2014_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_12_gram2014_run8 : Option (Grid 11) := box17503_12_gram2014_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2014_run8_eq : (box17503_12_gram2014_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285)) = box17503_12_gram2014_run8 := by decide +kernel

private def box17503_12_gram2014_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2014_run8.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_12_gram2014_run16 : Option (Grid 11) := box17503_12_gram2014_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2014_run16_eq : (box17503_12_gram2014_run8.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_12_gram2014_run16 := by decide +kernel

private theorem box17503_12_gram2014_run : box17503_12_gram2013_left.bind (run row17503Orientation.signs 21 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25184a051a8918484a140a1a081) = box17503_12_gram2014_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25184a051a8918484a140a1a081 box17503_12_gram2014_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285 box17503_12_gram2014_run8_eq (box17503_12_gram2014_run16_eq))

private def box17503_12_gram2014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2014_run16 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram2014_left : Option (Grid 11) := box17503_12_gram2014_leftRows.map Grid.ofRows
private theorem box17503_12_gram2014_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2014_run16 0 0 1 8 (139477666303064) false = box17503_12_gram2014_left := by decide +kernel

private def box17503_12_gram2014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2014_run16 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram2014_right : Option (Grid 11) := box17503_12_gram2014_rightRows.map Grid.ofRows
private theorem box17503_12_gram2014_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2014_run16 0 0 1 8 (139477666303064) true = box17503_12_gram2014_right := by decide +kernel

private def box17503_12_gram2015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2014_left.bind (run row17503Orientation.signs 8 0x409880949062603290814081923184a032a021a0a380a285918484a140a19381a081803182a0))).map Grid.toRows)
private def box17503_12_gram2015_run0 : Option (Grid 11) := box17503_12_gram2015_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2015_run0_eq : (box17503_12_gram2014_left.bind (run row17503Orientation.signs 8 0x409880949062603290814081923184a032a021a0a380a285918484a140a19381a081803182a0)) = box17503_12_gram2015_run0 := by decide +kernel

private def box17503_12_gram2015_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2015_run0.bind (run row17503Orientation.signs 8 0x409880949062603290814081923184a032a021a0a380))).map Grid.toRows)
private def box17503_12_gram2015_run8 : Option (Grid 11) := box17503_12_gram2015_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2015_run8_eq : (box17503_12_gram2015_run0.bind (run row17503Orientation.signs 8 0x409880949062603290814081923184a032a021a0a380)) = box17503_12_gram2015_run8 := by decide +kernel

private def box17503_12_gram2015_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2015_run8.bind (run row17503Orientation.signs 3 0x409880949062))).map Grid.toRows)
private def box17503_12_gram2015_run16 : Option (Grid 11) := box17503_12_gram2015_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2015_run16_eq : (box17503_12_gram2015_run8.bind (run row17503Orientation.signs 3 0x409880949062)) = box17503_12_gram2015_run16 := by decide +kernel

private theorem box17503_12_gram2015_run : box17503_12_gram2014_left.bind (run row17503Orientation.signs 19 0x409880949062603290814081923184a032a021a0a380a285918484a140a19381a081803182a0) = box17503_12_gram2015_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x409880949062603290814081923184a032a021a0a380a285918484a140a19381a081803182a0 box17503_12_gram2015_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x409880949062603290814081923184a032a021a0a380 box17503_12_gram2015_run8_eq (box17503_12_gram2015_run16_eq))

def box17503_12_gram2015 : Tree 11 := .close 19 0x409880949062603290814081923184a032a021a0a380a285918484a140a19381a081803182a0
private theorem box17503_12_gram2015_checked : box17503_12_gram2015.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2014_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2015_run (by decide +kernel)

private def box17503_12_gram2016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2014_right.bind (run row17503Orientation.signs 8 0x84104098906260329081923140313240213093a842989184a98143814081923184a082a042a032a8a2859184a3819381a0814081803182a0))).map Grid.toRows)
private def box17503_12_gram2016_run0 : Option (Grid 11) := box17503_12_gram2016_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2016_run0_eq : (box17503_12_gram2014_right.bind (run row17503Orientation.signs 8 0x84104098906260329081923140313240213093a842989184a98143814081923184a082a042a032a8a2859184a3819381a0814081803182a0)) = box17503_12_gram2016_run0 := by decide +kernel

private def box17503_12_gram2016_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2016_run0.bind (run row17503Orientation.signs 8 0x84104098906260329081923140313240213093a842989184a98143814081923184a082a042a032a8))).map Grid.toRows)
private def box17503_12_gram2016_run8 : Option (Grid 11) := box17503_12_gram2016_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2016_run8_eq : (box17503_12_gram2016_run0.bind (run row17503Orientation.signs 8 0x84104098906260329081923140313240213093a842989184a98143814081923184a082a042a032a8)) = box17503_12_gram2016_run8 := by decide +kernel

private def box17503_12_gram2016_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2016_run8.bind (run row17503Orientation.signs 8 0x84104098906260329081923140313240213093a842989184))).map Grid.toRows)
private def box17503_12_gram2016_run16 : Option (Grid 11) := box17503_12_gram2016_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2016_run16_eq : (box17503_12_gram2016_run8.bind (run row17503Orientation.signs 8 0x84104098906260329081923140313240213093a842989184)) = box17503_12_gram2016_run16 := by decide +kernel

private def box17503_12_gram2016_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2016_run16.bind (run row17503Orientation.signs 4 0x8410409890626032))).map Grid.toRows)
private def box17503_12_gram2016_run24 : Option (Grid 11) := box17503_12_gram2016_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2016_run24_eq : (box17503_12_gram2016_run16.bind (run row17503Orientation.signs 4 0x8410409890626032)) = box17503_12_gram2016_run24 := by decide +kernel

private theorem box17503_12_gram2016_run : box17503_12_gram2014_right.bind (run row17503Orientation.signs 28 0x84104098906260329081923140313240213093a842989184a98143814081923184a082a042a032a8a2859184a3819381a0814081803182a0) = box17503_12_gram2016_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x84104098906260329081923140313240213093a842989184a98143814081923184a082a042a032a8a2859184a3819381a0814081803182a0 box17503_12_gram2016_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x84104098906260329081923140313240213093a842989184a98143814081923184a082a042a032a8 box17503_12_gram2016_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x84104098906260329081923140313240213093a842989184 box17503_12_gram2016_run16_eq (box17503_12_gram2016_run24_eq)))

def box17503_12_gram2016 : Tree 11 := .close 28 0x84104098906260329081923140313240213093a842989184a98143814081923184a082a042a032a8a2859184a3819381a0814081803182a0
private theorem box17503_12_gram2016_checked : box17503_12_gram2016.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2014_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2016_run (by decide +kernel)

def box17503_12_gram2014 : Tree 11 := .split 21 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25184a051a8918484a140a1a081 1 8 (139477666303064) box17503_12_gram2015 box17503_12_gram2016
private theorem box17503_12_gram2014_checked : box17503_12_gram2014.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2013_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2014_run box17503_12_gram2014_left_eq box17503_12_gram2014_right_eq box17503_12_gram2015_checked box17503_12_gram2016_checked

private def box17503_12_gram2017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2013_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a851a454a1a041))).map Grid.toRows)
private def box17503_12_gram2017_run0 : Option (Grid 11) := box17503_12_gram2017_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2017_run0_eq : (box17503_12_gram2013_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a851a454a1a041)) = box17503_12_gram2017_run0 := by decide +kernel

private def box17503_12_gram2017_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2017_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_12_gram2017_run8 : Option (Grid 11) := box17503_12_gram2017_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2017_run8_eq : (box17503_12_gram2017_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285)) = box17503_12_gram2017_run8 := by decide +kernel

private theorem box17503_12_gram2017_run : box17503_12_gram2013_right.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a851a454a1a041) = box17503_12_gram2017_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a851a454a1a041 box17503_12_gram2017_run0_eq (box17503_12_gram2017_run8_eq)

private def box17503_12_gram2017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2017_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram2017_left : Option (Grid 11) := box17503_12_gram2017_leftRows.map Grid.ofRows
private theorem box17503_12_gram2017_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2017_run8 0 0 1 8 (139477666303064) false = box17503_12_gram2017_left := by decide +kernel

private def box17503_12_gram2017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2017_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram2017_right : Option (Grid 11) := box17503_12_gram2017_rightRows.map Grid.ofRows
private theorem box17503_12_gram2017_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2017_run8 0 0 1 8 (139477666303064) true = box17503_12_gram2017_right := by decide +kernel

private def box17503_12_gram2018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2017_left.bind (run row17503Orientation.signs 8 0x8094906260329231403121a03240431093a84298a2859184a943a981938143814081923184a082a042a032a021a0a285918484a140a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_12_gram2018_run0 : Option (Grid 11) := box17503_12_gram2018_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2018_run0_eq : (box17503_12_gram2017_left.bind (run row17503Orientation.signs 8 0x8094906260329231403121a03240431093a84298a2859184a943a981938143814081923184a082a042a032a021a0a285918484a140a1a3819381a081803182a0)) = box17503_12_gram2018_run0 := by decide +kernel

private def box17503_12_gram2018_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2018_run0.bind (run row17503Orientation.signs 8 0x8094906260329231403121a03240431093a84298a2859184a943a981938143814081923184a082a042a032a021a0a285))).map Grid.toRows)
private def box17503_12_gram2018_run8 : Option (Grid 11) := box17503_12_gram2018_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2018_run8_eq : (box17503_12_gram2018_run0.bind (run row17503Orientation.signs 8 0x8094906260329231403121a03240431093a84298a2859184a943a981938143814081923184a082a042a032a021a0a285)) = box17503_12_gram2018_run8 := by decide +kernel

private def box17503_12_gram2018_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2018_run8.bind (run row17503Orientation.signs 8 0x8094906260329231403121a03240431093a84298a2859184a943a98193814381))).map Grid.toRows)
private def box17503_12_gram2018_run16 : Option (Grid 11) := box17503_12_gram2018_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2018_run16_eq : (box17503_12_gram2018_run8.bind (run row17503Orientation.signs 8 0x8094906260329231403121a03240431093a84298a2859184a943a98193814381)) = box17503_12_gram2018_run16 := by decide +kernel

private def box17503_12_gram2018_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2018_run16.bind (run row17503Orientation.signs 8 0x8094906260329231403121a032404310))).map Grid.toRows)
private def box17503_12_gram2018_run24 : Option (Grid 11) := box17503_12_gram2018_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2018_run24_eq : (box17503_12_gram2018_run16.bind (run row17503Orientation.signs 8 0x8094906260329231403121a032404310)) = box17503_12_gram2018_run24 := by decide +kernel

private theorem box17503_12_gram2018_run : box17503_12_gram2017_left.bind (run row17503Orientation.signs 32 0x8094906260329231403121a03240431093a84298a2859184a943a981938143814081923184a082a042a032a021a0a285918484a140a1a3819381a081803182a0) = box17503_12_gram2018_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x8094906260329231403121a03240431093a84298a2859184a943a981938143814081923184a082a042a032a021a0a285918484a140a1a3819381a081803182a0 box17503_12_gram2018_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x8094906260329231403121a03240431093a84298a2859184a943a981938143814081923184a082a042a032a021a0a285 box17503_12_gram2018_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x8094906260329231403121a03240431093a84298a2859184a943a98193814381 box17503_12_gram2018_run16_eq (box17503_12_gram2018_run24_eq)))

def box17503_12_gram2018 : Tree 11 := .close 32 0x8094906260329231403121a03240431093a84298a2859184a943a981938143814081923184a082a042a032a021a0a285918484a140a1a3819381a081803182a0
private theorem box17503_12_gram2018_checked : box17503_12_gram2018.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2017_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2018_run (by decide +kernel)

private def box17503_12_gram2019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2017_right.bind (run row17503Orientation.signs 8 0xa24121303210a28521a4a293429382a042a03240213093a892a832a84298a2859285a943954354a1a98193814381408182a042a053a8a285918484a140a1a381a081803182a0))).map Grid.toRows)
private def box17503_12_gram2019_run0 : Option (Grid 11) := box17503_12_gram2019_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2019_run0_eq : (box17503_12_gram2017_right.bind (run row17503Orientation.signs 8 0xa24121303210a28521a4a293429382a042a03240213093a892a832a84298a2859285a943954354a1a98193814381408182a042a053a8a285918484a140a1a381a081803182a0)) = box17503_12_gram2019_run0 := by decide +kernel

private def box17503_12_gram2019_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2019_run0.bind (run row17503Orientation.signs 8 0xa24121303210a28521a4a293429382a042a03240213093a892a832a84298a2859285a943954354a1a98193814381408182a042a053a8))).map Grid.toRows)
private def box17503_12_gram2019_run8 : Option (Grid 11) := box17503_12_gram2019_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2019_run8_eq : (box17503_12_gram2019_run0.bind (run row17503Orientation.signs 8 0xa24121303210a28521a4a293429382a042a03240213093a892a832a84298a2859285a943954354a1a98193814381408182a042a053a8)) = box17503_12_gram2019_run8 := by decide +kernel

private def box17503_12_gram2019_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2019_run8.bind (run row17503Orientation.signs 8 0xa24121303210a28521a4a293429382a042a03240213093a892a832a84298a2859285a9439543))).map Grid.toRows)
private def box17503_12_gram2019_run16 : Option (Grid 11) := box17503_12_gram2019_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2019_run16_eq : (box17503_12_gram2019_run8.bind (run row17503Orientation.signs 8 0xa24121303210a28521a4a293429382a042a03240213093a892a832a84298a2859285a9439543)) = box17503_12_gram2019_run16 := by decide +kernel

private def box17503_12_gram2019_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2019_run16.bind (run row17503Orientation.signs 8 0xa24121303210a28521a4a293429382a042a032402130))).map Grid.toRows)
private def box17503_12_gram2019_run24 : Option (Grid 11) := box17503_12_gram2019_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2019_run24_eq : (box17503_12_gram2019_run16.bind (run row17503Orientation.signs 8 0xa24121303210a28521a4a293429382a042a032402130)) = box17503_12_gram2019_run24 := by decide +kernel

private def box17503_12_gram2019_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2019_run24.bind (run row17503Orientation.signs 3 0xa24121303210))).map Grid.toRows)
private def box17503_12_gram2019_run32 : Option (Grid 11) := box17503_12_gram2019_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2019_run32_eq : (box17503_12_gram2019_run24.bind (run row17503Orientation.signs 3 0xa24121303210)) = box17503_12_gram2019_run32 := by decide +kernel

private theorem box17503_12_gram2019_run : box17503_12_gram2017_right.bind (run row17503Orientation.signs 35 0xa24121303210a28521a4a293429382a042a03240213093a892a832a84298a2859285a943954354a1a98193814381408182a042a053a8a285918484a140a1a381a081803182a0) = box17503_12_gram2019_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa24121303210a28521a4a293429382a042a03240213093a892a832a84298a2859285a943954354a1a98193814381408182a042a053a8a285918484a140a1a381a081803182a0 box17503_12_gram2019_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa24121303210a28521a4a293429382a042a03240213093a892a832a84298a2859285a943954354a1a98193814381408182a042a053a8 box17503_12_gram2019_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa24121303210a28521a4a293429382a042a03240213093a892a832a84298a2859285a9439543 box17503_12_gram2019_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa24121303210a28521a4a293429382a042a032402130 box17503_12_gram2019_run24_eq (box17503_12_gram2019_run32_eq))))

def box17503_12_gram2019 : Tree 11 := .close 35 0xa24121303210a28521a4a293429382a042a03240213093a892a832a84298a2859285a943954354a1a98193814381408182a042a053a8a285918484a140a1a381a081803182a0
private theorem box17503_12_gram2019_checked : box17503_12_gram2019.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2017_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2019_run (by decide +kernel)

def box17503_12_gram2017 : Tree 11 := .split 15 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a851a454a1a041 1 8 (139477666303064) box17503_12_gram2018 box17503_12_gram2019
private theorem box17503_12_gram2017_checked : box17503_12_gram2017.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2013_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2017_run box17503_12_gram2017_left_eq box17503_12_gram2017_right_eq box17503_12_gram2018_checked box17503_12_gram2019_checked

def box17503_12_gram2013 : Tree 11 := .split 1 0x51a4 1 10 (162524551325042) box17503_12_gram2014 box17503_12_gram2017
private theorem box17503_12_gram2013_checked : box17503_12_gram2013.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2012_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2013_run box17503_12_gram2013_left_eq box17503_12_gram2013_right_eq box17503_12_gram2014_checked box17503_12_gram2017_checked

private def box17503_12_gram2020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2012_right.bind (run row17503Orientation.signs 6 0x54a884a0a285a081408184a0))).map Grid.toRows)
private def box17503_12_gram2020_run0 : Option (Grid 11) := box17503_12_gram2020_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2020_run0_eq : (box17503_12_gram2012_right.bind (run row17503Orientation.signs 6 0x54a884a0a285a081408184a0)) = box17503_12_gram2020_run0 := by decide +kernel

private theorem box17503_12_gram2020_run : box17503_12_gram2012_right.bind (run row17503Orientation.signs 6 0x54a884a0a285a081408184a0) = box17503_12_gram2020_run0 :=
  box17503_12_gram2020_run0_eq

private def box17503_12_gram2020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2020_run0 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram2020_left : Option (Grid 11) := box17503_12_gram2020_leftRows.map Grid.ofRows
private theorem box17503_12_gram2020_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2020_run0 0 0 1 10 (162524551325042) false = box17503_12_gram2020_left := by decide +kernel

private def box17503_12_gram2020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2020_run0 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram2020_right : Option (Grid 11) := box17503_12_gram2020_rightRows.map Grid.ofRows
private theorem box17503_12_gram2020_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2020_run0 0 0 1 10 (162524551325042) true = box17503_12_gram2020_right := by decide +kernel

private def box17503_12_gram2021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2020_left.bind (run row17503Orientation.signs 8 0xa2512130328551a454a082a0a25151a4918484a053a851a850a840a1a381a081))).map Grid.toRows)
private def box17503_12_gram2021_run0 : Option (Grid 11) := box17503_12_gram2021_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2021_run0_eq : (box17503_12_gram2020_left.bind (run row17503Orientation.signs 8 0xa2512130328551a454a082a0a25151a4918484a053a851a850a840a1a381a081)) = box17503_12_gram2021_run0 := by decide +kernel

private def box17503_12_gram2021_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2021_run0.bind (run row17503Orientation.signs 8 0xa2512130328551a454a082a0a25151a4))).map Grid.toRows)
private def box17503_12_gram2021_run8 : Option (Grid 11) := box17503_12_gram2021_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2021_run8_eq : (box17503_12_gram2021_run0.bind (run row17503Orientation.signs 8 0xa2512130328551a454a082a0a25151a4)) = box17503_12_gram2021_run8 := by decide +kernel

private theorem box17503_12_gram2021_run : box17503_12_gram2020_left.bind (run row17503Orientation.signs 16 0xa2512130328551a454a082a0a25151a4918484a053a851a850a840a1a381a081) = box17503_12_gram2021_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa2512130328551a454a082a0a25151a4918484a053a851a850a840a1a381a081 box17503_12_gram2021_run0_eq (box17503_12_gram2021_run8_eq)

private def box17503_12_gram2021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2021_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram2021_left : Option (Grid 11) := box17503_12_gram2021_leftRows.map Grid.ofRows
private theorem box17503_12_gram2021_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2021_run8 0 0 1 8 (139477666303064) false = box17503_12_gram2021_left := by decide +kernel

private def box17503_12_gram2021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2021_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram2021_right : Option (Grid 11) := box17503_12_gram2021_rightRows.map Grid.ofRows
private theorem box17503_12_gram2021_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2021_run8 0 0 1 8 (139477666303064) true = box17503_12_gram2021_right := by decide +kernel

private def box17503_12_gram2022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2021_left.bind (run row17503Orientation.signs 8 0x4310409890766054659290629781958143819231403184a054a032a021a02130431095a893a870a850a8328591a487a3a94340a1a981a38193814381a081803182a04310))).map Grid.toRows)
private def box17503_12_gram2022_run0 : Option (Grid 11) := box17503_12_gram2022_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2022_run0_eq : (box17503_12_gram2021_left.bind (run row17503Orientation.signs 8 0x4310409890766054659290629781958143819231403184a054a032a021a02130431095a893a870a850a8328591a487a3a94340a1a981a38193814381a081803182a04310)) = box17503_12_gram2022_run0 := by decide +kernel

private def box17503_12_gram2022_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2022_run0.bind (run row17503Orientation.signs 8 0x4310409890766054659290629781958143819231403184a054a032a021a02130431095a893a870a850a8328591a487a3a94340a1))).map Grid.toRows)
private def box17503_12_gram2022_run8 : Option (Grid 11) := box17503_12_gram2022_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2022_run8_eq : (box17503_12_gram2022_run0.bind (run row17503Orientation.signs 8 0x4310409890766054659290629781958143819231403184a054a032a021a02130431095a893a870a850a8328591a487a3a94340a1)) = box17503_12_gram2022_run8 := by decide +kernel

private def box17503_12_gram2022_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2022_run8.bind (run row17503Orientation.signs 8 0x4310409890766054659290629781958143819231403184a054a032a021a02130431095a8))).map Grid.toRows)
private def box17503_12_gram2022_run16 : Option (Grid 11) := box17503_12_gram2022_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2022_run16_eq : (box17503_12_gram2022_run8.bind (run row17503Orientation.signs 8 0x4310409890766054659290629781958143819231403184a054a032a021a02130431095a8)) = box17503_12_gram2022_run16 := by decide +kernel

private def box17503_12_gram2022_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2022_run16.bind (run row17503Orientation.signs 8 0x4310409890766054659290629781958143819231))).map Grid.toRows)
private def box17503_12_gram2022_run24 : Option (Grid 11) := box17503_12_gram2022_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2022_run24_eq : (box17503_12_gram2022_run16.bind (run row17503Orientation.signs 8 0x4310409890766054659290629781958143819231)) = box17503_12_gram2022_run24 := by decide +kernel

private def box17503_12_gram2022_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2022_run24.bind (run row17503Orientation.signs 2 0x43104098))).map Grid.toRows)
private def box17503_12_gram2022_run32 : Option (Grid 11) := box17503_12_gram2022_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2022_run32_eq : (box17503_12_gram2022_run24.bind (run row17503Orientation.signs 2 0x43104098)) = box17503_12_gram2022_run32 := by decide +kernel

private theorem box17503_12_gram2022_run : box17503_12_gram2021_left.bind (run row17503Orientation.signs 34 0x4310409890766054659290629781958143819231403184a054a032a021a02130431095a893a870a850a8328591a487a3a94340a1a981a38193814381a081803182a04310) = box17503_12_gram2022_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x4310409890766054659290629781958143819231403184a054a032a021a02130431095a893a870a850a8328591a487a3a94340a1a981a38193814381a081803182a04310 box17503_12_gram2022_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x4310409890766054659290629781958143819231403184a054a032a021a02130431095a893a870a850a8328591a487a3a94340a1 box17503_12_gram2022_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x4310409890766054659290629781958143819231403184a054a032a021a02130431095a8 box17503_12_gram2022_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x4310409890766054659290629781958143819231 box17503_12_gram2022_run24_eq (box17503_12_gram2022_run32_eq))))

def box17503_12_gram2022 : Tree 11 := .close 34 0x4310409890766054659290629781958143819231403184a054a032a021a02130431095a893a870a850a8328591a487a3a94340a1a981a38193814381a081803182a04310
private theorem box17503_12_gram2022_checked : box17503_12_gram2022.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2021_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2022_run (by decide +kernel)

private def box17503_12_gram2023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2021_right.bind (run row17503Orientation.signs 8 0x90626032329192319031213032109184219384a032a0a38093a83285a943a981a38193814381a081803182a0))).map Grid.toRows)
private def box17503_12_gram2023_run0 : Option (Grid 11) := box17503_12_gram2023_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2023_run0_eq : (box17503_12_gram2021_right.bind (run row17503Orientation.signs 8 0x90626032329192319031213032109184219384a032a0a38093a83285a943a981a38193814381a081803182a0)) = box17503_12_gram2023_run0 := by decide +kernel

private def box17503_12_gram2023_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2023_run0.bind (run row17503Orientation.signs 8 0x90626032329192319031213032109184219384a032a0a38093a83285))).map Grid.toRows)
private def box17503_12_gram2023_run8 : Option (Grid 11) := box17503_12_gram2023_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2023_run8_eq : (box17503_12_gram2023_run0.bind (run row17503Orientation.signs 8 0x90626032329192319031213032109184219384a032a0a38093a83285)) = box17503_12_gram2023_run8 := by decide +kernel

private def box17503_12_gram2023_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2023_run8.bind (run row17503Orientation.signs 6 0x906260323291923190312130))).map Grid.toRows)
private def box17503_12_gram2023_run16 : Option (Grid 11) := box17503_12_gram2023_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2023_run16_eq : (box17503_12_gram2023_run8.bind (run row17503Orientation.signs 6 0x906260323291923190312130)) = box17503_12_gram2023_run16 := by decide +kernel

private theorem box17503_12_gram2023_run : box17503_12_gram2021_right.bind (run row17503Orientation.signs 22 0x90626032329192319031213032109184219384a032a0a38093a83285a943a981a38193814381a081803182a0) = box17503_12_gram2023_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x90626032329192319031213032109184219384a032a0a38093a83285a943a981a38193814381a081803182a0 box17503_12_gram2023_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x90626032329192319031213032109184219384a032a0a38093a83285 box17503_12_gram2023_run8_eq (box17503_12_gram2023_run16_eq))

def box17503_12_gram2023 : Tree 11 := .close 22 0x90626032329192319031213032109184219384a032a0a38093a83285a943a981a38193814381a081803182a0
private theorem box17503_12_gram2023_checked : box17503_12_gram2023.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2021_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2023_run (by decide +kernel)

def box17503_12_gram2021 : Tree 11 := .split 16 0xa2512130328551a454a082a0a25151a4918484a053a851a850a840a1a381a081 1 8 (139477666303064) box17503_12_gram2022 box17503_12_gram2023
private theorem box17503_12_gram2021_checked : box17503_12_gram2021.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2020_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2021_run box17503_12_gram2021_left_eq box17503_12_gram2021_right_eq box17503_12_gram2022_checked box17503_12_gram2023_checked

private def box17503_12_gram2024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2020_right.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a25182a051a454a1a2512130328582a053a851a4918454a1a25184a051a851a4a041))).map Grid.toRows)
private def box17503_12_gram2024_run0 : Option (Grid 11) := box17503_12_gram2024_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2024_run0_eq : (box17503_12_gram2020_right.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a25182a051a454a1a2512130328582a053a851a4918454a1a25184a051a851a4a041)) = box17503_12_gram2024_run0 := by decide +kernel

private def box17503_12_gram2024_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2024_run0.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a25182a051a454a1a2512130328582a053a8))).map Grid.toRows)
private def box17503_12_gram2024_run8 : Option (Grid 11) := box17503_12_gram2024_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2024_run8_eq : (box17503_12_gram2024_run0.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a25182a051a454a1a2512130328582a053a8)) = box17503_12_gram2024_run8 := by decide +kernel

private def box17503_12_gram2024_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2024_run8.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a251))).map Grid.toRows)
private def box17503_12_gram2024_run16 : Option (Grid 11) := box17503_12_gram2024_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2024_run16_eq : (box17503_12_gram2024_run8.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a251)) = box17503_12_gram2024_run16 := by decide +kernel

private def box17503_12_gram2024_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2024_run16.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a02130))).map Grid.toRows)
private def box17503_12_gram2024_run24 : Option (Grid 11) := box17503_12_gram2024_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2024_run24_eq : (box17503_12_gram2024_run16.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a02130)) = box17503_12_gram2024_run24 := by decide +kernel

private def box17503_12_gram2024_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2024_run24.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a02130))).map Grid.toRows)
private def box17503_12_gram2024_run32 : Option (Grid 11) := box17503_12_gram2024_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2024_run32_eq : (box17503_12_gram2024_run24.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a02130)) = box17503_12_gram2024_run32 := by decide +kernel

private def box17503_12_gram2024_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2024_run32.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a02130))).map Grid.toRows)
private def box17503_12_gram2024_run40 : Option (Grid 11) := box17503_12_gram2024_run40Rows.map Grid.ofRows
private theorem box17503_12_gram2024_run40_eq : (box17503_12_gram2024_run32.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a02130)) = box17503_12_gram2024_run40 := by decide +kernel

private theorem box17503_12_gram2024_run : box17503_12_gram2020_right.bind (run row17503Orientation.signs 48 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a25182a051a454a1a2512130328582a053a851a4918454a1a25184a051a851a4a041) = box17503_12_gram2024_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a25182a051a454a1a2512130328582a053a851a4918454a1a25184a051a851a4a041 box17503_12_gram2024_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a25182a051a454a1a2512130328582a053a8 box17503_12_gram2024_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a251 box17503_12_gram2024_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a02130 box17503_12_gram2024_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a02130 box17503_12_gram2024_run32_eq (box17503_12_gram2024_run40_eq)))))

private def box17503_12_gram2024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2024_run40 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram2024_left : Option (Grid 11) := box17503_12_gram2024_leftRows.map Grid.ofRows
private theorem box17503_12_gram2024_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2024_run40 0 0 1 8 (139477666303064) false = box17503_12_gram2024_left := by decide +kernel

private def box17503_12_gram2024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2024_run40 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram2024_right : Option (Grid 11) := box17503_12_gram2024_rightRows.map Grid.ofRows
private theorem box17503_12_gram2024_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2024_run40 0 0 1 8 (139477666303064) true = box17503_12_gram2024_right := by decide +kernel

private def box17503_12_gram2025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2024_left.bind (run row17503Orientation.signs 8 0x90626032329192319031213032109184219384a032a093a8a943a981a38193814381a081))).map Grid.toRows)
private def box17503_12_gram2025_run0 : Option (Grid 11) := box17503_12_gram2025_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2025_run0_eq : (box17503_12_gram2024_left.bind (run row17503Orientation.signs 8 0x90626032329192319031213032109184219384a032a093a8a943a981a38193814381a081)) = box17503_12_gram2025_run0 := by decide +kernel

private def box17503_12_gram2025_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2025_run0.bind (run row17503Orientation.signs 8 0x90626032329192319031213032109184219384a0))).map Grid.toRows)
private def box17503_12_gram2025_run8 : Option (Grid 11) := box17503_12_gram2025_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2025_run8_eq : (box17503_12_gram2025_run0.bind (run row17503Orientation.signs 8 0x90626032329192319031213032109184219384a0)) = box17503_12_gram2025_run8 := by decide +kernel

private def box17503_12_gram2025_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2025_run8.bind (run row17503Orientation.signs 2 0x90626032))).map Grid.toRows)
private def box17503_12_gram2025_run16 : Option (Grid 11) := box17503_12_gram2025_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2025_run16_eq : (box17503_12_gram2025_run8.bind (run row17503Orientation.signs 2 0x90626032)) = box17503_12_gram2025_run16 := by decide +kernel

private theorem box17503_12_gram2025_run : box17503_12_gram2024_left.bind (run row17503Orientation.signs 18 0x90626032329192319031213032109184219384a032a093a8a943a981a38193814381a081) = box17503_12_gram2025_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x90626032329192319031213032109184219384a032a093a8a943a981a38193814381a081 box17503_12_gram2025_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x90626032329192319031213032109184219384a0 box17503_12_gram2025_run8_eq (box17503_12_gram2025_run16_eq))

def box17503_12_gram2025 : Tree 11 := .close 18 0x90626032329192319031213032109184219384a032a093a8a943a981a38193814381a081
private theorem box17503_12_gram2025_checked : box17503_12_gram2025.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2024_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2025_run (by decide +kernel)

private def box17503_12_gram2026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2024_right.bind (run row17503Orientation.signs 8 0x809490626032923140312130321091842193438184a032a0a380213093a832859184a94384a1a981a38193814381a081a251803182a02130))).map Grid.toRows)
private def box17503_12_gram2026_run0 : Option (Grid 11) := box17503_12_gram2026_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2026_run0_eq : (box17503_12_gram2024_right.bind (run row17503Orientation.signs 8 0x809490626032923140312130321091842193438184a032a0a380213093a832859184a94384a1a981a38193814381a081a251803182a02130)) = box17503_12_gram2026_run0 := by decide +kernel

private def box17503_12_gram2026_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2026_run0.bind (run row17503Orientation.signs 8 0x809490626032923140312130321091842193438184a032a0a380213093a832859184a94384a1a981))).map Grid.toRows)
private def box17503_12_gram2026_run8 : Option (Grid 11) := box17503_12_gram2026_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2026_run8_eq : (box17503_12_gram2026_run0.bind (run row17503Orientation.signs 8 0x809490626032923140312130321091842193438184a032a0a380213093a832859184a94384a1a981)) = box17503_12_gram2026_run8 := by decide +kernel

private def box17503_12_gram2026_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2026_run8.bind (run row17503Orientation.signs 8 0x809490626032923140312130321091842193438184a032a0))).map Grid.toRows)
private def box17503_12_gram2026_run16 : Option (Grid 11) := box17503_12_gram2026_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2026_run16_eq : (box17503_12_gram2026_run8.bind (run row17503Orientation.signs 8 0x809490626032923140312130321091842193438184a032a0)) = box17503_12_gram2026_run16 := by decide +kernel

private def box17503_12_gram2026_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2026_run16.bind (run row17503Orientation.signs 4 0x8094906260329231))).map Grid.toRows)
private def box17503_12_gram2026_run24 : Option (Grid 11) := box17503_12_gram2026_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2026_run24_eq : (box17503_12_gram2026_run16.bind (run row17503Orientation.signs 4 0x8094906260329231)) = box17503_12_gram2026_run24 := by decide +kernel

private theorem box17503_12_gram2026_run : box17503_12_gram2024_right.bind (run row17503Orientation.signs 28 0x809490626032923140312130321091842193438184a032a0a380213093a832859184a94384a1a981a38193814381a081a251803182a02130) = box17503_12_gram2026_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x809490626032923140312130321091842193438184a032a0a380213093a832859184a94384a1a981a38193814381a081a251803182a02130 box17503_12_gram2026_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x809490626032923140312130321091842193438184a032a0a380213093a832859184a94384a1a981 box17503_12_gram2026_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x809490626032923140312130321091842193438184a032a0 box17503_12_gram2026_run16_eq (box17503_12_gram2026_run24_eq)))

def box17503_12_gram2026 : Tree 11 := .close 28 0x809490626032923140312130321091842193438184a032a0a380213093a832859184a94384a1a981a38193814381a081a251803182a02130
private theorem box17503_12_gram2026_checked : box17503_12_gram2026.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2024_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2026_run (by decide +kernel)

def box17503_12_gram2024 : Tree 11 := .split 48 0x3285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a021303285a25182a02130328551a454a1a25182a051a454a1a2512130328582a053a851a4918454a1a25184a051a851a4a041 1 8 (139477666303064) box17503_12_gram2025 box17503_12_gram2026
private theorem box17503_12_gram2024_checked : box17503_12_gram2024.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2020_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2024_run box17503_12_gram2024_left_eq box17503_12_gram2024_right_eq box17503_12_gram2025_checked box17503_12_gram2026_checked

def box17503_12_gram2020 : Tree 11 := .split 6 0x54a884a0a285a081408184a0 1 10 (162524551325042) box17503_12_gram2021 box17503_12_gram2024
private theorem box17503_12_gram2020_checked : box17503_12_gram2020.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2012_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2020_run box17503_12_gram2020_left_eq box17503_12_gram2020_right_eq box17503_12_gram2021_checked box17503_12_gram2024_checked

def box17503_12_gram2012 : Tree 11 := .split 2 0xa0818031 8 10 (-13398837472053) box17503_12_gram2013 box17503_12_gram2020
private theorem box17503_12_gram2012_checked : box17503_12_gram2012.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2008_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2012_run box17503_12_gram2012_left_eq box17503_12_gram2012_right_eq box17503_12_gram2013_checked box17503_12_gram2020_checked

def box17503_12_gram2008 : Tree 11 := .split 1 0x40a1 1 8 (127412003606019) box17503_12_gram2009 box17503_12_gram2012
private theorem box17503_12_gram2008_checked : box17503_12_gram2008.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1988_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2008_run box17503_12_gram2008_left_eq box17503_12_gram2008_right_eq box17503_12_gram2009_checked box17503_12_gram2012_checked

def box17503_12_gram1988 : Tree 11 := .split 0 0x0 8 10 (-25825980293136) box17503_12_gram1989 box17503_12_gram2008
theorem box17503_12_gram1988_checked : box17503_12_gram1988.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1987_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1988_run box17503_12_gram1988_left_eq box17503_12_gram1988_right_eq box17503_12_gram1989_checked box17503_12_gram2008_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
