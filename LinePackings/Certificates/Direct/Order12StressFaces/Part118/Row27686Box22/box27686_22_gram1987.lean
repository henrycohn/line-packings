module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1969_right.bind (run row27686Orientation.signs 2 0xa27375a1))).map Grid.toRows)
private def box27686_22_gram1987_run0 : Option (Grid 12) := box27686_22_gram1987_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1987_run0_eq : (box27686_22_gram1969_right.bind (run row27686Orientation.signs 2 0xa27375a1)) = box27686_22_gram1987_run0 := by decide +kernel

private theorem box27686_22_gram1987_run : box27686_22_gram1969_right.bind (run row27686Orientation.signs 2 0xa27375a1) = box27686_22_gram1987_run0 :=
  box27686_22_gram1987_run0_eq

private def box27686_22_gram1987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1987_run0 0 0 1 7 (-39732885683300) false).map Grid.toRows)
private def box27686_22_gram1987_left : Option (Grid 12) := box27686_22_gram1987_leftRows.map Grid.ofRows
private theorem box27686_22_gram1987_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1987_run0 0 0 1 7 (-39732885683300) false = box27686_22_gram1987_left := by decide +kernel

private def box27686_22_gram1987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1987_run0 0 0 1 7 (-39732885683300) true).map Grid.toRows)
private def box27686_22_gram1987_right : Option (Grid 12) := box27686_22_gram1987_rightRows.map Grid.ofRows
private theorem box27686_22_gram1987_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1987_run0 0 0 1 7 (-39732885683300) true = box27686_22_gram1987_right := by decide +kernel

private def box27686_22_gram1988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1987_left.bind (run row27686Orientation.signs 13 0x32102130321021303210a0512130504375a1a471547143713271))).map Grid.toRows)
private def box27686_22_gram1988_run0 : Option (Grid 12) := box27686_22_gram1988_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1988_run0_eq : (box27686_22_gram1987_left.bind (run row27686Orientation.signs 13 0x32102130321021303210a0512130504375a1a471547143713271)) = box27686_22_gram1988_run0 := by decide +kernel

private theorem box27686_22_gram1988_run : box27686_22_gram1987_left.bind (run row27686Orientation.signs 13 0x32102130321021303210a0512130504375a1a471547143713271) = box27686_22_gram1988_run0 :=
  box27686_22_gram1988_run0_eq

private def box27686_22_gram1988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1988_run0 0 0 3 7 (125080467977260) false).map Grid.toRows)
private def box27686_22_gram1988_left : Option (Grid 12) := box27686_22_gram1988_leftRows.map Grid.ofRows
private theorem box27686_22_gram1988_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1988_run0 0 0 3 7 (125080467977260) false = box27686_22_gram1988_left := by decide +kernel

private def box27686_22_gram1988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1988_run0 0 0 3 7 (125080467977260) true).map Grid.toRows)
private def box27686_22_gram1988_right : Option (Grid 12) := box27686_22_gram1988_rightRows.map Grid.ofRows
private theorem box27686_22_gram1988_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1988_run0 0 0 3 7 (125080467977260) true = box27686_22_gram1988_right := by decide +kernel

private def box27686_22_gram1989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1988_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_22_gram1989_run0 : Option (Grid 12) := box27686_22_gram1989_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1989_run0_eq : (box27686_22_gram1988_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_22_gram1989_run0 := by decide +kernel

private theorem box27686_22_gram1989_run : box27686_22_gram1988_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_22_gram1989_run0 :=
  box27686_22_gram1989_run0_eq

private def box27686_22_gram1989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1989_run0 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram1989_left : Option (Grid 12) := box27686_22_gram1989_leftRows.map Grid.ofRows
private theorem box27686_22_gram1989_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1989_run0 0 0 1 10 (105357406632722) false = box27686_22_gram1989_left := by decide +kernel

private def box27686_22_gram1989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1989_run0 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram1989_right : Option (Grid 12) := box27686_22_gram1989_rightRows.map Grid.ofRows
private theorem box27686_22_gram1989_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1989_run0 0 0 1 10 (105357406632722) true = box27686_22_gram1989_right := by decide +kernel

private def box27686_22_gram1990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1989_left.bind (run row27686Orientation.signs 4 0x84a787a175a1a051))).map Grid.toRows)
private def box27686_22_gram1990_run0 : Option (Grid 12) := box27686_22_gram1990_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1990_run0_eq : (box27686_22_gram1989_left.bind (run row27686Orientation.signs 4 0x84a787a175a1a051)) = box27686_22_gram1990_run0 := by decide +kernel

private theorem box27686_22_gram1990_run : box27686_22_gram1989_left.bind (run row27686Orientation.signs 4 0x84a787a175a1a051) = box27686_22_gram1990_run0 :=
  box27686_22_gram1990_run0_eq

private def box27686_22_gram1990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1990_run0 0 0 1 7 (-46851343322401) false).map Grid.toRows)
private def box27686_22_gram1990_left : Option (Grid 12) := box27686_22_gram1990_leftRows.map Grid.ofRows
private theorem box27686_22_gram1990_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1990_run0 0 0 1 7 (-46851343322401) false = box27686_22_gram1990_left := by decide +kernel

private def box27686_22_gram1990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1990_run0 0 0 1 7 (-46851343322401) true).map Grid.toRows)
private def box27686_22_gram1990_right : Option (Grid 12) := box27686_22_gram1990_rightRows.map Grid.ofRows
private theorem box27686_22_gram1990_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1990_run0 0 0 1 7 (-46851343322401) true = box27686_22_gram1990_right := by decide +kernel

private def box27686_22_gram1991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1990_left.bind (run row27686Orientation.signs 32 0x409898b696758675408195718571954185419731762184a084909840213091749783918391738173615287a152a140815471527132709840213084a78173a07380737653637287a175a1a4718471a371537132717651705187317031))).map Grid.toRows)
private def box27686_22_gram1991_run0 : Option (Grid 12) := box27686_22_gram1991_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1991_run0_eq : (box27686_22_gram1990_left.bind (run row27686Orientation.signs 32 0x409898b696758675408195718571954185419731762184a084909840213091749783918391738173615287a152a140815471527132709840213084a78173a07380737653637287a175a1a4718471a371537132717651705187317031)) = box27686_22_gram1991_run0 := by decide +kernel

private def box27686_22_gram1991_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1991_run0.bind (run row27686Orientation.signs 14 0x409898b696758675408195718571954185419731762184a084909840))).map Grid.toRows)
private def box27686_22_gram1991_run32 : Option (Grid 12) := box27686_22_gram1991_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1991_run32_eq : (box27686_22_gram1991_run0.bind (run row27686Orientation.signs 14 0x409898b696758675408195718571954185419731762184a084909840)) = box27686_22_gram1991_run32 := by decide +kernel

private theorem box27686_22_gram1991_run : box27686_22_gram1990_left.bind (run row27686Orientation.signs 46 0x409898b696758675408195718571954185419731762184a084909840213091749783918391738173615287a152a140815471527132709840213084a78173a07380737653637287a175a1a4718471a371537132717651705187317031) = box27686_22_gram1991_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x409898b696758675408195718571954185419731762184a084909840213091749783918391738173615287a152a140815471527132709840213084a78173a07380737653637287a175a1a4718471a371537132717651705187317031 box27686_22_gram1991_run0_eq (box27686_22_gram1991_run32_eq)

def box27686_22_gram1991 : Tree 12 := .close 46 0x409898b696758675408195718571954185419731762184a084909840213091749783918391738173615287a152a140815471527132709840213084a78173a07380737653637287a175a1a4718471a371537132717651705187317031
private theorem box27686_22_gram1991_checked : box27686_22_gram1991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1990_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1991_run (by decide +kernel)

private def box27686_22_gram1992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1990_right.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b896758675617586217621984061a597837692967285419731a62184a092a082a021a08490a980a940984097839043615287a152a1a271527176519541403121a0984043a7a6758173a07380739143607275a18571a4715471a3714371a27187317031))).map Grid.toRows)
private def box27686_22_gram1992_run0 : Option (Grid 12) := box27686_22_gram1992_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1992_run0_eq : (box27686_22_gram1990_right.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b896758675617586217621984061a597837692967285419731a62184a092a082a021a08490a980a940984097839043615287a152a1a271527176519541403121a0984043a7a6758173a07380739143607275a18571a4715471a3714371a27187317031)) = box27686_22_gram1992_run0 := by decide +kernel

private def box27686_22_gram1992_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1992_run0.bind (run row27686Orientation.signs 23 0x76217680618086b960a996b896758675617586217621984061a597837692967285419731a62184a092a082a021a0))).map Grid.toRows)
private def box27686_22_gram1992_run32 : Option (Grid 12) := box27686_22_gram1992_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1992_run32_eq : (box27686_22_gram1992_run0.bind (run row27686Orientation.signs 23 0x76217680618086b960a996b896758675617586217621984061a597837692967285419731a62184a092a082a021a0)) = box27686_22_gram1992_run32 := by decide +kernel

private theorem box27686_22_gram1992_run : box27686_22_gram1990_right.bind (run row27686Orientation.signs 55 0x76217680618086b960a996b896758675617586217621984061a597837692967285419731a62184a092a082a021a08490a980a940984097839043615287a152a1a271527176519541403121a0984043a7a6758173a07380739143607275a18571a4715471a3714371a27187317031) = box27686_22_gram1992_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x76217680618086b960a996b896758675617586217621984061a597837692967285419731a62184a092a082a021a08490a980a940984097839043615287a152a1a271527176519541403121a0984043a7a6758173a07380739143607275a18571a4715471a3714371a27187317031 box27686_22_gram1992_run0_eq (box27686_22_gram1992_run32_eq)

def box27686_22_gram1992 : Tree 12 := .close 55 0x76217680618086b960a996b896758675617586217621984061a597837692967285419731a62184a092a082a021a08490a980a940984097839043615287a152a1a271527176519541403121a0984043a7a6758173a07380739143607275a18571a4715471a3714371a27187317031
private theorem box27686_22_gram1992_checked : box27686_22_gram1992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1990_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1992_run (by decide +kernel)

def box27686_22_gram1990 : Tree 12 := .split 4 0x84a787a175a1a051 1 7 (-46851343322401) box27686_22_gram1991 box27686_22_gram1992
private theorem box27686_22_gram1990_checked : box27686_22_gram1990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1989_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1990_run box27686_22_gram1990_left_eq box27686_22_gram1990_right_eq box27686_22_gram1991_checked box27686_22_gram1992_checked

private def box27686_22_gram1993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1989_right.bind (run row27686Orientation.signs 6 0x327087a1705187a375a1a371))).map Grid.toRows)
private def box27686_22_gram1993_run0 : Option (Grid 12) := box27686_22_gram1993_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1993_run0_eq : (box27686_22_gram1989_right.bind (run row27686Orientation.signs 6 0x327087a1705187a375a1a371)) = box27686_22_gram1993_run0 := by decide +kernel

private theorem box27686_22_gram1993_run : box27686_22_gram1989_right.bind (run row27686Orientation.signs 6 0x327087a1705187a375a1a371) = box27686_22_gram1993_run0 :=
  box27686_22_gram1993_run0_eq

private def box27686_22_gram1993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1993_run0 0 0 1 7 (-46851343322401) false).map Grid.toRows)
private def box27686_22_gram1993_left : Option (Grid 12) := box27686_22_gram1993_leftRows.map Grid.ofRows
private theorem box27686_22_gram1993_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1993_run0 0 0 1 7 (-46851343322401) false = box27686_22_gram1993_left := by decide +kernel

private def box27686_22_gram1993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1993_run0 0 0 1 7 (-46851343322401) true).map Grid.toRows)
private def box27686_22_gram1993_right : Option (Grid 12) := box27686_22_gram1993_rightRows.map Grid.ofRows
private theorem box27686_22_gram1993_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1993_run0 0 0 1 7 (-46851343322401) true = box27686_22_gram1993_right := by decide +kernel

private def box27686_22_gram1994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1993_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758675867385436352435197419541762184a08490213085739843914390436372615254715371527143515431403198a084a03270a940213084a743a7a073807387a175a1a4715471a371637132717651705175317031))).map Grid.toRows)
private def box27686_22_gram1994_run0 : Option (Grid 12) := box27686_22_gram1994_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1994_run0_eq : (box27686_22_gram1993_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758675867385436352435197419541762184a08490213085739843914390436372615254715371527143515431403198a084a03270a940213084a743a7a073807387a175a1a4715471a371637132717651705175317031)) = box27686_22_gram1994_run0 := by decide +kernel

private def box27686_22_gram1994_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1994_run0.bind (run row27686Orientation.signs 15 0x86b996b898b696758675867385436352435197419541762184a084902130))).map Grid.toRows)
private def box27686_22_gram1994_run32 : Option (Grid 12) := box27686_22_gram1994_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1994_run32_eq : (box27686_22_gram1994_run0.bind (run row27686Orientation.signs 15 0x86b996b898b696758675867385436352435197419541762184a084902130)) = box27686_22_gram1994_run32 := by decide +kernel

private theorem box27686_22_gram1994_run : box27686_22_gram1993_left.bind (run row27686Orientation.signs 47 0x86b996b898b696758675867385436352435197419541762184a08490213085739843914390436372615254715371527143515431403198a084a03270a940213084a743a7a073807387a175a1a4715471a371637132717651705175317031) = box27686_22_gram1994_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x86b996b898b696758675867385436352435197419541762184a08490213085739843914390436372615254715371527143515431403198a084a03270a940213084a743a7a073807387a175a1a4715471a371637132717651705175317031 box27686_22_gram1994_run0_eq (box27686_22_gram1994_run32_eq)

def box27686_22_gram1994 : Tree 12 := .close 47 0x86b996b898b696758675867385436352435197419541762184a08490213085739843914390436372615254715371527143515431403198a084a03270a940213084a743a7a073807387a175a1a4715471a371637132717651705175317031
private theorem box27686_22_gram1994_checked : box27686_22_gram1994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1993_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1994_run (by decide +kernel)

private def box27686_22_gram1995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1993_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375867176219840213061a59541a62184a084903270a072615252a195715471a27152717051403184a02130632032a7a07380739143904376a275a1a471a3714371a27197317031))).map Grid.toRows)
private def box27686_22_gram1995_run0 : Option (Grid 12) := box27686_22_gram1995_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1995_run0_eq : (box27686_22_gram1993_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375867176219840213061a59541a62184a084903270a072615252a195715471a27152717051403184a02130632032a7a07380739143904376a275a1a471a3714371a27197317031)) = box27686_22_gram1995_run0 := by decide +kernel

private def box27686_22_gram1995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1995_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696756375867176219840))).map Grid.toRows)
private def box27686_22_gram1995_run32 : Option (Grid 12) := box27686_22_gram1995_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1995_run32_eq : (box27686_22_gram1995_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696756375867176219840)) = box27686_22_gram1995_run32 := by decide +kernel

private theorem box27686_22_gram1995_run : box27686_22_gram1993_right.bind (run row27686Orientation.signs 41 0x63b996b8b39898b696756375867176219840213061a59541a62184a084903270a072615252a195715471a27152717051403184a02130632032a7a07380739143904376a275a1a471a3714371a27197317031) = box27686_22_gram1995_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b696756375867176219840213061a59541a62184a084903270a072615252a195715471a27152717051403184a02130632032a7a07380739143904376a275a1a471a3714371a27197317031 box27686_22_gram1995_run0_eq (box27686_22_gram1995_run32_eq)

def box27686_22_gram1995 : Tree 12 := .close 41 0x63b996b8b39898b696756375867176219840213061a59541a62184a084903270a072615252a195715471a27152717051403184a02130632032a7a07380739143904376a275a1a471a3714371a27197317031
private theorem box27686_22_gram1995_checked : box27686_22_gram1995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1993_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1995_run (by decide +kernel)

def box27686_22_gram1993 : Tree 12 := .split 6 0x327087a1705187a375a1a371 1 7 (-46851343322401) box27686_22_gram1994 box27686_22_gram1995
private theorem box27686_22_gram1993_checked : box27686_22_gram1993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1989_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1993_run box27686_22_gram1993_left_eq box27686_22_gram1993_right_eq box27686_22_gram1994_checked box27686_22_gram1995_checked

def box27686_22_gram1989 : Tree 12 := .split 1 0x7031 1 10 (105357406632722) box27686_22_gram1990 box27686_22_gram1993
private theorem box27686_22_gram1989_checked : box27686_22_gram1989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1988_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1989_run box27686_22_gram1989_left_eq box27686_22_gram1989_right_eq box27686_22_gram1990_checked box27686_22_gram1993_checked

private def box27686_22_gram1996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1988_right.bind (run row27686Orientation.signs 32 0x826182a086b996b8967561758173807387a1a2719541973154318621762182a098402130321043a761a58173807387a1a271a621a32184a08490983021303210a073807376539143904387a2a3726372615282a1a271527143514051843154315031213043a782a782735471a37153713271873175317031))).map Grid.toRows)
private def box27686_22_gram1996_run0 : Option (Grid 12) := box27686_22_gram1996_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1996_run0_eq : (box27686_22_gram1988_right.bind (run row27686Orientation.signs 32 0x826182a086b996b8967561758173807387a1a2719541973154318621762182a098402130321043a761a58173807387a1a271a621a32184a08490983021303210a073807376539143904387a2a3726372615282a1a271527143514051843154315031213043a782a782735471a37153713271873175317031)) = box27686_22_gram1996_run0 := by decide +kernel

private def box27686_22_gram1996_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1996_run0.bind (run row27686Orientation.signs 28 0x826182a086b996b8967561758173807387a1a2719541973154318621762182a098402130321043a761a58173807387a1a271a621a32184a0))).map Grid.toRows)
private def box27686_22_gram1996_run32 : Option (Grid 12) := box27686_22_gram1996_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1996_run32_eq : (box27686_22_gram1996_run0.bind (run row27686Orientation.signs 28 0x826182a086b996b8967561758173807387a1a2719541973154318621762182a098402130321043a761a58173807387a1a271a621a32184a0)) = box27686_22_gram1996_run32 := by decide +kernel

private theorem box27686_22_gram1996_run : box27686_22_gram1988_right.bind (run row27686Orientation.signs 60 0x826182a086b996b8967561758173807387a1a2719541973154318621762182a098402130321043a761a58173807387a1a271a621a32184a08490983021303210a073807376539143904387a2a3726372615282a1a271527143514051843154315031213043a782a782735471a37153713271873175317031) = box27686_22_gram1996_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x826182a086b996b8967561758173807387a1a2719541973154318621762182a098402130321043a761a58173807387a1a271a621a32184a08490983021303210a073807376539143904387a2a3726372615282a1a271527143514051843154315031213043a782a782735471a37153713271873175317031 box27686_22_gram1996_run0_eq (box27686_22_gram1996_run32_eq)

def box27686_22_gram1996 : Tree 12 := .close 60 0x826182a086b996b8967561758173807387a1a2719541973154318621762182a098402130321043a761a58173807387a1a271a621a32184a08490983021303210a073807376539143904387a2a3726372615282a1a271527143514051843154315031213043a782a782735471a37153713271873175317031
private theorem box27686_22_gram1996_checked : box27686_22_gram1996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1988_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1996_run (by decide +kernel)

def box27686_22_gram1988 : Tree 12 := .split 13 0x32102130321021303210a0512130504375a1a471547143713271 3 7 (125080467977260) box27686_22_gram1989 box27686_22_gram1996
private theorem box27686_22_gram1988_checked : box27686_22_gram1988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1987_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1988_run box27686_22_gram1988_left_eq box27686_22_gram1988_right_eq box27686_22_gram1989_checked box27686_22_gram1996_checked

private theorem box27686_22_gram1997_run : box27686_22_gram1987_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1987_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1987_right

private def box27686_22_gram1997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1987_right 0 0 3 7 (125080467977260) false).map Grid.toRows)
private def box27686_22_gram1997_left : Option (Grid 12) := box27686_22_gram1997_leftRows.map Grid.ofRows
private theorem box27686_22_gram1997_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1987_right 0 0 3 7 (125080467977260) false = box27686_22_gram1997_left := by decide +kernel

private def box27686_22_gram1997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1987_right 0 0 3 7 (125080467977260) true).map Grid.toRows)
private def box27686_22_gram1997_right : Option (Grid 12) := box27686_22_gram1997_rightRows.map Grid.ofRows
private theorem box27686_22_gram1997_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1987_right 0 0 3 7 (125080467977260) true = box27686_22_gram1997_right := by decide +kernel

private def box27686_22_gram1998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1997_left.bind (run row27686Orientation.signs 6 0x2130327032a787a3a3717031))).map Grid.toRows)
private def box27686_22_gram1998_run0 : Option (Grid 12) := box27686_22_gram1998_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1998_run0_eq : (box27686_22_gram1997_left.bind (run row27686Orientation.signs 6 0x2130327032a787a3a3717031)) = box27686_22_gram1998_run0 := by decide +kernel

private theorem box27686_22_gram1998_run : box27686_22_gram1997_left.bind (run row27686Orientation.signs 6 0x2130327032a787a3a3717031) = box27686_22_gram1998_run0 :=
  box27686_22_gram1998_run0_eq

private def box27686_22_gram1998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1998_run0 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram1998_left : Option (Grid 12) := box27686_22_gram1998_leftRows.map Grid.ofRows
private theorem box27686_22_gram1998_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1998_run0 0 0 1 10 (105357406632722) false = box27686_22_gram1998_left := by decide +kernel

private def box27686_22_gram1998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1998_run0 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram1998_right : Option (Grid 12) := box27686_22_gram1998_rightRows.map Grid.ofRows
private theorem box27686_22_gram1998_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1998_run0 0 0 1 10 (105357406632722) true = box27686_22_gram1998_right := by decide +kernel

private def box27686_22_gram1999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1998_left.bind (run row27686Orientation.signs 8 0x98304390403143a7807387a1a471a371))).map Grid.toRows)
private def box27686_22_gram1999_run0 : Option (Grid 12) := box27686_22_gram1999_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1999_run0_eq : (box27686_22_gram1998_left.bind (run row27686Orientation.signs 8 0x98304390403143a7807387a1a471a371)) = box27686_22_gram1999_run0 := by decide +kernel

private theorem box27686_22_gram1999_run : box27686_22_gram1998_left.bind (run row27686Orientation.signs 8 0x98304390403143a7807387a1a471a371) = box27686_22_gram1999_run0 :=
  box27686_22_gram1999_run0_eq

private def box27686_22_gram1999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1999_run0 0 0 1 7 (-32614428044199) false).map Grid.toRows)
private def box27686_22_gram1999_left : Option (Grid 12) := box27686_22_gram1999_leftRows.map Grid.ofRows
private theorem box27686_22_gram1999_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1999_run0 0 0 1 7 (-32614428044199) false = box27686_22_gram1999_left := by decide +kernel

private def box27686_22_gram1999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1999_run0 0 0 1 7 (-32614428044199) true).map Grid.toRows)
private def box27686_22_gram1999_right : Option (Grid 12) := box27686_22_gram1999_rightRows.map Grid.ofRows
private theorem box27686_22_gram1999_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1999_run0 0 0 1 7 (-32614428044199) true = box27686_22_gram1999_right := by decide +kernel

private def box27686_22_gram2000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1999_left.bind (run row27686Orientation.signs 32 0xb197b1a0b740b0989783b083817392a09840b398a271954184a08490a94098402130b7815471403184a0327043a732a78493a983a073807391439043a07287a175a1a471a3714371973187317031))).map Grid.toRows)
private def box27686_22_gram2000_run0 : Option (Grid 12) := box27686_22_gram2000_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2000_run0_eq : (box27686_22_gram1999_left.bind (run row27686Orientation.signs 32 0xb197b1a0b740b0989783b083817392a09840b398a271954184a08490a94098402130b7815471403184a0327043a732a78493a983a073807391439043a07287a175a1a471a3714371973187317031)) = box27686_22_gram2000_run0 := by decide +kernel

private def box27686_22_gram2000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2000_run0.bind (run row27686Orientation.signs 7 0xb197b1a0b740b0989783b0838173))).map Grid.toRows)
private def box27686_22_gram2000_run32 : Option (Grid 12) := box27686_22_gram2000_run32Rows.map Grid.ofRows
private theorem box27686_22_gram2000_run32_eq : (box27686_22_gram2000_run0.bind (run row27686Orientation.signs 7 0xb197b1a0b740b0989783b0838173)) = box27686_22_gram2000_run32 := by decide +kernel

private theorem box27686_22_gram2000_run : box27686_22_gram1999_left.bind (run row27686Orientation.signs 39 0xb197b1a0b740b0989783b083817392a09840b398a271954184a08490a94098402130b7815471403184a0327043a732a78493a983a073807391439043a07287a175a1a471a3714371973187317031) = box27686_22_gram2000_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb197b1a0b740b0989783b083817392a09840b398a271954184a08490a94098402130b7815471403184a0327043a732a78493a983a073807391439043a07287a175a1a471a3714371973187317031 box27686_22_gram2000_run0_eq (box27686_22_gram2000_run32_eq)

private def box27686_22_gram2000_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2000_run32 0 0 3 7 (119155044542190) false).map Grid.toRows)
private def box27686_22_gram2000_left : Option (Grid 12) := box27686_22_gram2000_leftRows.map Grid.ofRows
private theorem box27686_22_gram2000_left_eq : splitChild? row27686Orientation.signs box27686_22_gram2000_run32 0 0 3 7 (119155044542190) false = box27686_22_gram2000_left := by decide +kernel

private def box27686_22_gram2000_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2000_run32 0 0 3 7 (119155044542190) true).map Grid.toRows)
private def box27686_22_gram2000_right : Option (Grid 12) := box27686_22_gram2000_rightRows.map Grid.ofRows
private theorem box27686_22_gram2000_right_eq : splitChild? row27686Orientation.signs box27686_22_gram2000_run32 0 0 3 7 (119155044542190) true = box27686_22_gram2000_right := by decide +kernel

private def box27686_22_gram2001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2000_left.bind (run row27686Orientation.signs 32 0x21b66175b265b562b281762182a02130b597b19797838173807397539143b7927692615287a152a1b781a271527192a0b1a03270a940213043a732a7b197a98397839143a072a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram2001_run0 : Option (Grid 12) := box27686_22_gram2001_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2001_run0_eq : (box27686_22_gram2000_left.bind (run row27686Orientation.signs 32 0x21b66175b265b562b281762182a02130b597b19797838173807397539143b7927692615287a152a1b781a271527192a0b1a03270a940213043a732a7b197a98397839143a072a3715371437170313270)) = box27686_22_gram2001_run0 := by decide +kernel

private def box27686_22_gram2001_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2001_run0.bind (run row27686Orientation.signs 8 0x21b66175b265b562b281762182a02130))).map Grid.toRows)
private def box27686_22_gram2001_run32 : Option (Grid 12) := box27686_22_gram2001_run32Rows.map Grid.ofRows
private theorem box27686_22_gram2001_run32_eq : (box27686_22_gram2001_run0.bind (run row27686Orientation.signs 8 0x21b66175b265b562b281762182a02130)) = box27686_22_gram2001_run32 := by decide +kernel

private theorem box27686_22_gram2001_run : box27686_22_gram2000_left.bind (run row27686Orientation.signs 40 0x21b66175b265b562b281762182a02130b597b19797838173807397539143b7927692615287a152a1b781a271527192a0b1a03270a940213043a732a7b197a98397839143a072a3715371437170313270) = box27686_22_gram2001_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x21b66175b265b562b281762182a02130b597b19797838173807397539143b7927692615287a152a1b781a271527192a0b1a03270a940213043a732a7b197a98397839143a072a3715371437170313270 box27686_22_gram2001_run0_eq (box27686_22_gram2001_run32_eq)

def box27686_22_gram2001 : Tree 12 := .close 40 0x21b66175b265b562b281762182a02130b597b19797838173807397539143b7927692615287a152a1b781a271527192a0b1a03270a940213043a732a7b197a98397839143a072a3715371437170313270
private theorem box27686_22_gram2001_checked : box27686_22_gram2001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2000_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram2001_run (by decide +kernel)

private def box27686_22_gram2002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2000_right.bind (run row27686Orientation.signs 23 0x52b6b265b562b281527182a0213032a7b597b19797838173a07380739143b792a072b781a3714371973187317031))).map Grid.toRows)
private def box27686_22_gram2002_run0 : Option (Grid 12) := box27686_22_gram2002_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2002_run0_eq : (box27686_22_gram2000_right.bind (run row27686Orientation.signs 23 0x52b6b265b562b281527182a0213032a7b597b19797838173a07380739143b792a072b781a3714371973187317031)) = box27686_22_gram2002_run0 := by decide +kernel

private theorem box27686_22_gram2002_run : box27686_22_gram2000_right.bind (run row27686Orientation.signs 23 0x52b6b265b562b281527182a0213032a7b597b19797838173a07380739143b792a072b781a3714371973187317031) = box27686_22_gram2002_run0 :=
  box27686_22_gram2002_run0_eq

def box27686_22_gram2002 : Tree 12 := .close 23 0x52b6b265b562b281527182a0213032a7b597b19797838173a07380739143b792a072b781a3714371973187317031
private theorem box27686_22_gram2002_checked : box27686_22_gram2002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2000_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram2002_run (by decide +kernel)

def box27686_22_gram2000 : Tree 12 := .split 39 0xb197b1a0b740b0989783b083817392a09840b398a271954184a08490a94098402130b7815471403184a0327043a732a78493a983a073807391439043a07287a175a1a471a3714371973187317031 3 7 (119155044542190) box27686_22_gram2001 box27686_22_gram2002
private theorem box27686_22_gram2000_checked : box27686_22_gram2000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1999_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram2000_run box27686_22_gram2000_left_eq box27686_22_gram2000_right_eq box27686_22_gram2001_checked box27686_22_gram2002_checked

private def box27686_22_gram2003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1999_right.bind (run row27686Orientation.signs 32 0x2186617582a3a382a372a27182618621762182a02130321086b996b821a79675867561758673635252a19571a2715271762198a021306320321021a77692615252a1a9718571a271527197419731923192a0a9402130321032a721a7a983a073807391439043a072607287a175a1a37163714371a2717031))).map Grid.toRows)
private def box27686_22_gram2003_run0 : Option (Grid 12) := box27686_22_gram2003_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2003_run0_eq : (box27686_22_gram1999_right.bind (run row27686Orientation.signs 32 0x2186617582a3a382a372a27182618621762182a02130321086b996b821a79675867561758673635252a19571a2715271762198a021306320321021a77692615252a1a9718571a271527197419731923192a0a9402130321032a721a7a983a073807391439043a072607287a175a1a37163714371a2717031)) = box27686_22_gram2003_run0 := by decide +kernel

private def box27686_22_gram2003_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2003_run0.bind (run row27686Orientation.signs 28 0x2186617582a3a382a372a27182618621762182a02130321086b996b821a79675867561758673635252a19571a2715271762198a021306320))).map Grid.toRows)
private def box27686_22_gram2003_run32 : Option (Grid 12) := box27686_22_gram2003_run32Rows.map Grid.ofRows
private theorem box27686_22_gram2003_run32_eq : (box27686_22_gram2003_run0.bind (run row27686Orientation.signs 28 0x2186617582a3a382a372a27182618621762182a02130321086b996b821a79675867561758673635252a19571a2715271762198a021306320)) = box27686_22_gram2003_run32 := by decide +kernel

private theorem box27686_22_gram2003_run : box27686_22_gram1999_right.bind (run row27686Orientation.signs 60 0x2186617582a3a382a372a27182618621762182a02130321086b996b821a79675867561758673635252a19571a2715271762198a021306320321021a77692615252a1a9718571a271527197419731923192a0a9402130321032a721a7a983a073807391439043a072607287a175a1a37163714371a2717031) = box27686_22_gram2003_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x2186617582a3a382a372a27182618621762182a02130321086b996b821a79675867561758673635252a19571a2715271762198a021306320321021a77692615252a1a9718571a271527197419731923192a0a9402130321032a721a7a983a073807391439043a072607287a175a1a37163714371a2717031 box27686_22_gram2003_run0_eq (box27686_22_gram2003_run32_eq)

def box27686_22_gram2003 : Tree 12 := .close 60 0x2186617582a3a382a372a27182618621762182a02130321086b996b821a79675867561758673635252a19571a2715271762198a021306320321021a77692615252a1a9718571a271527197419731923192a0a9402130321032a721a7a983a073807391439043a072607287a175a1a37163714371a2717031
private theorem box27686_22_gram2003_checked : box27686_22_gram2003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1999_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram2003_run (by decide +kernel)

def box27686_22_gram1999 : Tree 12 := .split 8 0x98304390403143a7807387a1a471a371 1 7 (-32614428044199) box27686_22_gram2000 box27686_22_gram2003
private theorem box27686_22_gram1999_checked : box27686_22_gram1999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1998_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1999_run box27686_22_gram1999_left_eq box27686_22_gram1999_right_eq box27686_22_gram2000_checked box27686_22_gram2003_checked

private def box27686_22_gram2004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1998_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671867176212130321032a721a76175a2717621a3212130321021a7615252a1a27152712130321021a7975376a25371a27195419830213032a7807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_22_gram2004_run0 : Option (Grid 12) := box27686_22_gram2004_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2004_run0_eq : (box27686_22_gram1998_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671867176212130321032a721a76175a2717621a3212130321021a7615252a1a27152712130321021a7975376a25371a27195419830213032a7807387a175a154a1a471a371)) = box27686_22_gram2004_run0 := by decide +kernel

private def box27686_22_gram2004_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2004_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967186717621))).map Grid.toRows)
private def box27686_22_gram2004_run32 : Option (Grid 12) := box27686_22_gram2004_run32Rows.map Grid.ofRows
private theorem box27686_22_gram2004_run32_eq : (box27686_22_gram2004_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967186717621)) = box27686_22_gram2004_run32 := by decide +kernel

private theorem box27686_22_gram2004_run : box27686_22_gram1998_right.bind (run row27686Orientation.signs 38 0x86b996b898b69671867176212130321032a721a76175a2717621a3212130321021a7615252a1a27152712130321021a7975376a25371a27195419830213032a7807387a175a154a1a471a371) = box27686_22_gram2004_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b69671867176212130321032a721a76175a2717621a3212130321021a7615252a1a27152712130321021a7975376a25371a27195419830213032a7807387a175a154a1a471a371 box27686_22_gram2004_run0_eq (box27686_22_gram2004_run32_eq)

def box27686_22_gram2004 : Tree 12 := .close 38 0x86b996b898b69671867176212130321032a721a76175a2717621a3212130321021a7615252a1a27152712130321021a7975376a25371a27195419830213032a7807387a175a154a1a471a371
private theorem box27686_22_gram2004_checked : box27686_22_gram2004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1998_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram2004_run (by decide +kernel)

def box27686_22_gram1998 : Tree 12 := .split 6 0x2130327032a787a3a3717031 1 10 (105357406632722) box27686_22_gram1999 box27686_22_gram2004
private theorem box27686_22_gram1998_checked : box27686_22_gram1998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1997_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1998_run box27686_22_gram1998_left_eq box27686_22_gram1998_right_eq box27686_22_gram1999_checked box27686_22_gram2004_checked

private def box27686_22_gram2005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1997_right.bind (run row27686Orientation.signs 18 0x974197319231213032102130321021303210213032a7507391439043a371437187317031))).map Grid.toRows)
private def box27686_22_gram2005_run0 : Option (Grid 12) := box27686_22_gram2005_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2005_run0_eq : (box27686_22_gram1997_right.bind (run row27686Orientation.signs 18 0x974197319231213032102130321021303210213032a7507391439043a371437187317031)) = box27686_22_gram2005_run0 := by decide +kernel

private theorem box27686_22_gram2005_run : box27686_22_gram1997_right.bind (run row27686Orientation.signs 18 0x974197319231213032102130321021303210213032a7507391439043a371437187317031) = box27686_22_gram2005_run0 :=
  box27686_22_gram2005_run0_eq

private def box27686_22_gram2005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2005_run0 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram2005_left : Option (Grid 12) := box27686_22_gram2005_leftRows.map Grid.ofRows
private theorem box27686_22_gram2005_left_eq : splitChild? row27686Orientation.signs box27686_22_gram2005_run0 0 0 1 10 (105357406632722) false = box27686_22_gram2005_left := by decide +kernel

private def box27686_22_gram2005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2005_run0 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram2005_right : Option (Grid 12) := box27686_22_gram2005_rightRows.map Grid.ofRows
private theorem box27686_22_gram2005_right_eq : splitChild? row27686Orientation.signs box27686_22_gram2005_run0 0 0 1 10 (105357406632722) true = box27686_22_gram2005_right := by decide +kernel

private def box27686_22_gram2006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2005_left.bind (run row27686Orientation.signs 27 0x96b898b69675867176216175762161a5769296729571a62192a0a9809830a073807376a2615287a175a152a1a971a371a271a051a941))).map Grid.toRows)
private def box27686_22_gram2006_run0 : Option (Grid 12) := box27686_22_gram2006_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2006_run0_eq : (box27686_22_gram2005_left.bind (run row27686Orientation.signs 27 0x96b898b69675867176216175762161a5769296729571a62192a0a9809830a073807376a2615287a175a152a1a971a371a271a051a941)) = box27686_22_gram2006_run0 := by decide +kernel

private theorem box27686_22_gram2006_run : box27686_22_gram2005_left.bind (run row27686Orientation.signs 27 0x96b898b69675867176216175762161a5769296729571a62192a0a9809830a073807376a2615287a175a152a1a971a371a271a051a941) = box27686_22_gram2006_run0 :=
  box27686_22_gram2006_run0_eq

def box27686_22_gram2006 : Tree 12 := .close 27 0x96b898b69675867176216175762161a5769296729571a62192a0a9809830a073807376a2615287a175a152a1a971a371a271a051a941
private theorem box27686_22_gram2006_checked : box27686_22_gram2006.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2005_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram2006_run (by decide +kernel)

private def box27686_22_gram2007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2005_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_22_gram2007_run0 : Option (Grid 12) := box27686_22_gram2007_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2007_run0_eq : (box27686_22_gram2005_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271)) = box27686_22_gram2007_run0 := by decide +kernel

private theorem box27686_22_gram2007_run : box27686_22_gram2005_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271) = box27686_22_gram2007_run0 :=
  box27686_22_gram2007_run0_eq

def box27686_22_gram2007 : Tree 12 := .close 9 0x321021a7a2712130321032a721a7a371a271
private theorem box27686_22_gram2007_checked : box27686_22_gram2007.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2005_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram2007_run (by decide +kernel)

def box27686_22_gram2005 : Tree 12 := .split 18 0x974197319231213032102130321021303210213032a7507391439043a371437187317031 1 10 (105357406632722) box27686_22_gram2006 box27686_22_gram2007
private theorem box27686_22_gram2005_checked : box27686_22_gram2005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1997_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram2005_run box27686_22_gram2005_left_eq box27686_22_gram2005_right_eq box27686_22_gram2006_checked box27686_22_gram2007_checked

def box27686_22_gram1997 : Tree 12 := .split 0 0x0 3 7 (125080467977260) box27686_22_gram1998 box27686_22_gram2005
private theorem box27686_22_gram1997_checked : box27686_22_gram1997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1987_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1997_run box27686_22_gram1997_left_eq box27686_22_gram1997_right_eq box27686_22_gram1998_checked box27686_22_gram2005_checked

def box27686_22_gram1987 : Tree 12 := .split 2 0xa27375a1 1 7 (-39732885683300) box27686_22_gram1988 box27686_22_gram1997
theorem box27686_22_gram1987_checked : box27686_22_gram1987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1969_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1987_run box27686_22_gram1987_left_eq box27686_22_gram1987_right_eq box27686_22_gram1988_checked box27686_22_gram1997_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
