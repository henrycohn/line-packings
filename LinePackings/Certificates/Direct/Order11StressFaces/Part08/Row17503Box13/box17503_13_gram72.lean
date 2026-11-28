module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram46_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_13_gram72_run0 : Option (Grid 11) := box17503_13_gram72_run0Rows.map Grid.ofRows
private theorem box17503_13_gram72_run0_eq : (box17503_13_gram46_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_13_gram72_run0 := by decide +kernel

private theorem box17503_13_gram72_run : box17503_13_gram46_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_13_gram72_run0 :=
  box17503_13_gram72_run0_eq

private def box17503_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram72_run0 0 0 1 10 (26946558760064) false).map Grid.toRows)
private def box17503_13_gram72_left : Option (Grid 11) := box17503_13_gram72_leftRows.map Grid.ofRows
private theorem box17503_13_gram72_left_eq : splitChild? row17503Orientation.signs box17503_13_gram72_run0 0 0 1 10 (26946558760064) false = box17503_13_gram72_left := by decide +kernel

private def box17503_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram72_run0 0 0 1 10 (26946558760064) true).map Grid.toRows)
private def box17503_13_gram72_right : Option (Grid 11) := box17503_13_gram72_rightRows.map Grid.ofRows
private theorem box17503_13_gram72_right_eq : splitChild? row17503Orientation.signs box17503_13_gram72_run0 0 0 1 10 (26946558760064) true = box17503_13_gram72_right := by decide +kernel

private theorem box17503_13_gram73_run : box17503_13_gram72_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram72_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram72_left

private def box17503_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram72_left 0 0 8 10 (-175480232555113) false).map Grid.toRows)
private def box17503_13_gram73_left : Option (Grid 11) := box17503_13_gram73_leftRows.map Grid.ofRows
private theorem box17503_13_gram73_left_eq : splitChild? row17503Orientation.signs box17503_13_gram72_left 0 0 8 10 (-175480232555113) false = box17503_13_gram73_left := by decide +kernel

private def box17503_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram72_left 0 0 8 10 (-175480232555113) true).map Grid.toRows)
private def box17503_13_gram73_right : Option (Grid 11) := box17503_13_gram73_rightRows.map Grid.ofRows
private theorem box17503_13_gram73_right_eq : splitChild? row17503Orientation.signs box17503_13_gram72_left 0 0 8 10 (-175480232555113) true = box17503_13_gram73_right := by decide +kernel

private theorem box17503_13_gram74_run : box17503_13_gram73_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram73_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram73_left

private def box17503_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram73_left 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram74_left : Option (Grid 11) := box17503_13_gram74_leftRows.map Grid.ofRows
private theorem box17503_13_gram74_left_eq : splitChild? row17503Orientation.signs box17503_13_gram73_left 0 0 1 8 (176191523173517) false = box17503_13_gram74_left := by decide +kernel

private def box17503_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram73_left 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram74_right : Option (Grid 11) := box17503_13_gram74_rightRows.map Grid.ofRows
private theorem box17503_13_gram74_right_eq : splitChild? row17503Orientation.signs box17503_13_gram73_left 0 0 1 8 (176191523173517) true = box17503_13_gram74_right := by decide +kernel

private def box17503_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram74_left.bind (run row17503Orientation.signs 8 0xa041403191a4a984518384a14381a0818031))).map Grid.toRows)
private def box17503_13_gram75_run0 : Option (Grid 11) := box17503_13_gram75_run0Rows.map Grid.ofRows
private theorem box17503_13_gram75_run0_eq : (box17503_13_gram74_left.bind (run row17503Orientation.signs 8 0xa041403191a4a984518384a14381a0818031)) = box17503_13_gram75_run0 := by decide +kernel

private def box17503_13_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram75_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_13_gram75_run8 : Option (Grid 11) := box17503_13_gram75_run8Rows.map Grid.ofRows
private theorem box17503_13_gram75_run8_eq : (box17503_13_gram75_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_13_gram75_run8 := by decide +kernel

private theorem box17503_13_gram75_run : box17503_13_gram74_left.bind (run row17503Orientation.signs 9 0xa041403191a4a984518384a14381a0818031) = box17503_13_gram75_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa041403191a4a984518384a14381a0818031 box17503_13_gram75_run0_eq (box17503_13_gram75_run8_eq)

private def box17503_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram75_run8 0 0 1 10 (14568752610477) false).map Grid.toRows)
private def box17503_13_gram75_left : Option (Grid 11) := box17503_13_gram75_leftRows.map Grid.ofRows
private theorem box17503_13_gram75_left_eq : splitChild? row17503Orientation.signs box17503_13_gram75_run8 0 0 1 10 (14568752610477) false = box17503_13_gram75_left := by decide +kernel

private def box17503_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram75_run8 0 0 1 10 (14568752610477) true).map Grid.toRows)
private def box17503_13_gram75_right : Option (Grid 11) := box17503_13_gram75_rightRows.map Grid.ofRows
private theorem box17503_13_gram75_right_eq : splitChild? row17503Orientation.signs box17503_13_gram75_run8 0 0 1 10 (14568752610477) true = box17503_13_gram75_right := by decide +kernel

private def box17503_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram75_left.bind (run row17503Orientation.signs 8 0xa2717261a25121305120321061a921a950a8a697927697a491a4a98497a184a174a172a1a941a041))).map Grid.toRows)
private def box17503_13_gram76_run0 : Option (Grid 11) := box17503_13_gram76_run0Rows.map Grid.ofRows
private theorem box17503_13_gram76_run0_eq : (box17503_13_gram75_left.bind (run row17503Orientation.signs 8 0xa2717261a25121305120321061a921a950a8a697927697a491a4a98497a184a174a172a1a941a041)) = box17503_13_gram76_run0 := by decide +kernel

private def box17503_13_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram76_run0.bind (run row17503Orientation.signs 8 0xa2717261a25121305120321061a921a950a8a697927697a4))).map Grid.toRows)
private def box17503_13_gram76_run8 : Option (Grid 11) := box17503_13_gram76_run8Rows.map Grid.ofRows
private theorem box17503_13_gram76_run8_eq : (box17503_13_gram76_run0.bind (run row17503Orientation.signs 8 0xa2717261a25121305120321061a921a950a8a697927697a4)) = box17503_13_gram76_run8 := by decide +kernel

private def box17503_13_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram76_run8.bind (run row17503Orientation.signs 4 0xa2717261a2512130))).map Grid.toRows)
private def box17503_13_gram76_run16 : Option (Grid 11) := box17503_13_gram76_run16Rows.map Grid.ofRows
private theorem box17503_13_gram76_run16_eq : (box17503_13_gram76_run8.bind (run row17503Orientation.signs 4 0xa2717261a2512130)) = box17503_13_gram76_run16 := by decide +kernel

private theorem box17503_13_gram76_run : box17503_13_gram75_left.bind (run row17503Orientation.signs 20 0xa2717261a25121305120321061a921a950a8a697927697a491a4a98497a184a174a172a1a941a041) = box17503_13_gram76_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa2717261a25121305120321061a921a950a8a697927697a491a4a98497a184a174a172a1a941a041 box17503_13_gram76_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa2717261a25121305120321061a921a950a8a697927697a4 box17503_13_gram76_run8_eq (box17503_13_gram76_run16_eq))

def box17503_13_gram76 : Tree 11 := .close 20 0xa2717261a25121305120321061a921a950a8a697927697a491a4a98497a184a174a172a1a941a041
private theorem box17503_13_gram76_checked : box17503_13_gram76.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram75_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram76_run (by decide +kernel)

private def box17503_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram75_right.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a9a69791a4619497a1a98064a950a890a1a081))).map Grid.toRows)
private def box17503_13_gram77_run0 : Option (Grid 11) := box17503_13_gram77_run0Rows.map Grid.ofRows
private theorem box17503_13_gram77_run0_eq : (box17503_13_gram75_right.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a9a69791a4619497a1a98064a950a890a1a081)) = box17503_13_gram77_run0 := by decide +kernel

private def box17503_13_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram77_run0.bind (run row17503Orientation.signs 7 0x605265a160a1a671512061a9a697))).map Grid.toRows)
private def box17503_13_gram77_run8 : Option (Grid 11) := box17503_13_gram77_run8Rows.map Grid.ofRows
private theorem box17503_13_gram77_run8_eq : (box17503_13_gram77_run0.bind (run row17503Orientation.signs 7 0x605265a160a1a671512061a9a697)) = box17503_13_gram77_run8 := by decide +kernel

private theorem box17503_13_gram77_run : box17503_13_gram75_right.bind (run row17503Orientation.signs 15 0x605265a160a1a671512061a9a69791a4619497a1a98064a950a890a1a081) = box17503_13_gram77_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x605265a160a1a671512061a9a69791a4619497a1a98064a950a890a1a081 box17503_13_gram77_run0_eq (box17503_13_gram77_run8_eq)

def box17503_13_gram77 : Tree 11 := .close 15 0x605265a160a1a671512061a9a69791a4619497a1a98064a950a890a1a081
private theorem box17503_13_gram77_checked : box17503_13_gram77.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram75_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram77_run (by decide +kernel)

def box17503_13_gram75 : Tree 11 := .split 9 0xa041403191a4a984518384a14381a0818031 1 10 (14568752610477) box17503_13_gram76 box17503_13_gram77
private theorem box17503_13_gram75_checked : box17503_13_gram75.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram74_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram75_run box17503_13_gram75_left_eq box17503_13_gram75_right_eq box17503_13_gram76_checked box17503_13_gram77_checked

private def box17503_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram74_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_13_gram78_run0 : Option (Grid 11) := box17503_13_gram78_run0Rows.map Grid.ofRows
private theorem box17503_13_gram78_run0_eq : (box17503_13_gram74_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_13_gram78_run0 := by decide +kernel

private theorem box17503_13_gram78_run : box17503_13_gram74_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_13_gram78_run0 :=
  box17503_13_gram78_run0_eq

def box17503_13_gram78 : Tree 11 := .close 2 0xa0848431
private theorem box17503_13_gram78_checked : box17503_13_gram78.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram74_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram78_run (by decide +kernel)

def box17503_13_gram74 : Tree 11 := .split 0 0x0 1 8 (176191523173517) box17503_13_gram75 box17503_13_gram78
private theorem box17503_13_gram74_checked : box17503_13_gram74.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram73_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram74_run box17503_13_gram74_left_eq box17503_13_gram74_right_eq box17503_13_gram75_checked box17503_13_gram78_checked

private theorem box17503_13_gram79_run : box17503_13_gram73_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram73_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram73_right

private def box17503_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram73_right 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram79_left : Option (Grid 11) := box17503_13_gram79_leftRows.map Grid.ofRows
private theorem box17503_13_gram79_left_eq : splitChild? row17503Orientation.signs box17503_13_gram73_right 0 0 1 8 (176191523173517) false = box17503_13_gram79_left := by decide +kernel

private def box17503_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram73_right 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram79_right : Option (Grid 11) := box17503_13_gram79_rightRows.map Grid.ofRows
private theorem box17503_13_gram79_right_eq : splitChild? row17503Orientation.signs box17503_13_gram73_right 0 0 1 8 (176191523173517) true = box17503_13_gram79_right := by decide +kernel

private def box17503_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram79_left.bind (run row17503Orientation.signs 8 0x5183a0419041403153a897a1a341a984918484a143818031))).map Grid.toRows)
private def box17503_13_gram80_run0 : Option (Grid 11) := box17503_13_gram80_run0Rows.map Grid.ofRows
private theorem box17503_13_gram80_run0_eq : (box17503_13_gram79_left.bind (run row17503Orientation.signs 8 0x5183a0419041403153a897a1a341a984918484a143818031)) = box17503_13_gram80_run0 := by decide +kernel

private def box17503_13_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram80_run0.bind (run row17503Orientation.signs 4 0x5183a04190414031))).map Grid.toRows)
private def box17503_13_gram80_run8 : Option (Grid 11) := box17503_13_gram80_run8Rows.map Grid.ofRows
private theorem box17503_13_gram80_run8_eq : (box17503_13_gram80_run0.bind (run row17503Orientation.signs 4 0x5183a04190414031)) = box17503_13_gram80_run8 := by decide +kernel

private theorem box17503_13_gram80_run : box17503_13_gram79_left.bind (run row17503Orientation.signs 12 0x5183a0419041403153a897a1a341a984918484a143818031) = box17503_13_gram80_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x5183a0419041403153a897a1a341a984918484a143818031 box17503_13_gram80_run0_eq (box17503_13_gram80_run8_eq)

private def box17503_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram80_run8 0 0 8 10 (-163102426405526) false).map Grid.toRows)
private def box17503_13_gram80_left : Option (Grid 11) := box17503_13_gram80_leftRows.map Grid.ofRows
private theorem box17503_13_gram80_left_eq : splitChild? row17503Orientation.signs box17503_13_gram80_run8 0 0 8 10 (-163102426405526) false = box17503_13_gram80_left := by decide +kernel

private def box17503_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram80_run8 0 0 8 10 (-163102426405526) true).map Grid.toRows)
private def box17503_13_gram80_right : Option (Grid 11) := box17503_13_gram80_rightRows.map Grid.ofRows
private theorem box17503_13_gram80_right_eq : splitChild? row17503Orientation.signs box17503_13_gram80_run8 0 0 8 10 (-163102426405526) true = box17503_13_gram80_right := by decide +kernel

private def box17503_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram80_left.bind (run row17503Orientation.signs 8 0x752121305120321021a9518772969276a28587a192a172a1a25182312130321021a9927687a575a172a1a25151a897a1512050a8a98484a1a081))).map Grid.toRows)
private def box17503_13_gram81_run0 : Option (Grid 11) := box17503_13_gram81_run0Rows.map Grid.ofRows
private theorem box17503_13_gram81_run0_eq : (box17503_13_gram80_left.bind (run row17503Orientation.signs 8 0x752121305120321021a9518772969276a28587a192a172a1a25182312130321021a9927687a575a172a1a25151a897a1512050a8a98484a1a081)) = box17503_13_gram81_run0 := by decide +kernel

private def box17503_13_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram81_run0.bind (run row17503Orientation.signs 8 0x752121305120321021a9518772969276a28587a192a172a1a25182312130321021a9927687a575a172a1))).map Grid.toRows)
private def box17503_13_gram81_run8 : Option (Grid 11) := box17503_13_gram81_run8Rows.map Grid.ofRows
private theorem box17503_13_gram81_run8_eq : (box17503_13_gram81_run0.bind (run row17503Orientation.signs 8 0x752121305120321021a9518772969276a28587a192a172a1a25182312130321021a9927687a575a172a1)) = box17503_13_gram81_run8 := by decide +kernel

private def box17503_13_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram81_run8.bind (run row17503Orientation.signs 8 0x752121305120321021a9518772969276a28587a192a172a1a251))).map Grid.toRows)
private def box17503_13_gram81_run16 : Option (Grid 11) := box17503_13_gram81_run16Rows.map Grid.ofRows
private theorem box17503_13_gram81_run16_eq : (box17503_13_gram81_run8.bind (run row17503Orientation.signs 8 0x752121305120321021a9518772969276a28587a192a172a1a251)) = box17503_13_gram81_run16 := by decide +kernel

private def box17503_13_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram81_run16.bind (run row17503Orientation.signs 5 0x752121305120321021a9))).map Grid.toRows)
private def box17503_13_gram81_run24 : Option (Grid 11) := box17503_13_gram81_run24Rows.map Grid.ofRows
private theorem box17503_13_gram81_run24_eq : (box17503_13_gram81_run16.bind (run row17503Orientation.signs 5 0x752121305120321021a9)) = box17503_13_gram81_run24 := by decide +kernel

private theorem box17503_13_gram81_run : box17503_13_gram80_left.bind (run row17503Orientation.signs 29 0x752121305120321021a9518772969276a28587a192a172a1a25182312130321021a9927687a575a172a1a25151a897a1512050a8a98484a1a081) = box17503_13_gram81_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x752121305120321021a9518772969276a28587a192a172a1a25182312130321021a9927687a575a172a1a25151a897a1512050a8a98484a1a081 box17503_13_gram81_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x752121305120321021a9518772969276a28587a192a172a1a25182312130321021a9927687a575a172a1 box17503_13_gram81_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x752121305120321021a9518772969276a28587a192a172a1a251 box17503_13_gram81_run16_eq (box17503_13_gram81_run24_eq)))

def box17503_13_gram81 : Tree 11 := .close 29 0x752121305120321021a9518772969276a28587a192a172a1a25182312130321021a9927687a575a172a1a25151a897a1512050a8a98484a1a081
private theorem box17503_13_gram81_checked : box17503_13_gram81.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram80_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram81_run (by decide +kernel)

private def box17503_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram80_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a980512021a950a851879276a073905275a172a1a25151875087927687a5708387a175a172a1a25195a851a887a3a381))).map Grid.toRows)
private def box17503_13_gram82_run0 : Option (Grid 11) := box17503_13_gram82_run0Rows.map Grid.ofRows
private theorem box17503_13_gram82_run0_eq : (box17503_13_gram80_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a980512021a950a851879276a073905275a172a1a25151875087927687a5708387a175a172a1a25195a851a887a3a381)) = box17503_13_gram82_run0 := by decide +kernel

private def box17503_13_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram82_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a980512021a950a851879276a073905275a172a1a25151875087927687a57083))).map Grid.toRows)
private def box17503_13_gram82_run8 : Option (Grid 11) := box17503_13_gram82_run8Rows.map Grid.ofRows
private theorem box17503_13_gram82_run8_eq : (box17503_13_gram82_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a980512021a950a851879276a073905275a172a1a25151875087927687a57083)) = box17503_13_gram82_run8 := by decide +kernel

private def box17503_13_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram82_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a980512021a950a851879276a0739052))).map Grid.toRows)
private def box17503_13_gram82_run16 : Option (Grid 11) := box17503_13_gram82_run16Rows.map Grid.ofRows
private theorem box17503_13_gram82_run16_eq : (box17503_13_gram82_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a980512021a950a851879276a0739052)) = box17503_13_gram82_run16 := by decide +kernel

private def box17503_13_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram82_run16.bind (run row17503Orientation.signs 7 0x976297a192a172a1a251a92121a0))).map Grid.toRows)
private def box17503_13_gram82_run24 : Option (Grid 11) := box17503_13_gram82_run24Rows.map Grid.ofRows
private theorem box17503_13_gram82_run24_eq : (box17503_13_gram82_run16.bind (run row17503Orientation.signs 7 0x976297a192a172a1a251a92121a0)) = box17503_13_gram82_run24 := by decide +kernel

private theorem box17503_13_gram82_run : box17503_13_gram80_right.bind (run row17503Orientation.signs 31 0x976297a192a172a1a251a92121a0a980512021a950a851879276a073905275a172a1a25151875087927687a5708387a175a172a1a25195a851a887a3a381) = box17503_13_gram82_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x976297a192a172a1a251a92121a0a980512021a950a851879276a073905275a172a1a25151875087927687a5708387a175a172a1a25195a851a887a3a381 box17503_13_gram82_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x976297a192a172a1a251a92121a0a980512021a950a851879276a073905275a172a1a25151875087927687a57083 box17503_13_gram82_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x976297a192a172a1a251a92121a0a980512021a950a851879276a0739052 box17503_13_gram82_run16_eq (box17503_13_gram82_run24_eq)))

def box17503_13_gram82 : Tree 11 := .close 31 0x976297a192a172a1a251a92121a0a980512021a950a851879276a073905275a172a1a25151875087927687a5708387a175a172a1a25195a851a887a3a381
private theorem box17503_13_gram82_checked : box17503_13_gram82.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram80_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram82_run (by decide +kernel)

def box17503_13_gram80 : Tree 11 := .split 12 0x5183a0419041403153a897a1a341a984918484a143818031 8 10 (-163102426405526) box17503_13_gram81 box17503_13_gram82
private theorem box17503_13_gram80_checked : box17503_13_gram80.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram79_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram80_run box17503_13_gram80_left_eq box17503_13_gram80_right_eq box17503_13_gram81_checked box17503_13_gram82_checked

private def box17503_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram79_right.bind (run row17503Orientation.signs 8 0xa041403143819041a984918484a1a08184318031))).map Grid.toRows)
private def box17503_13_gram83_run0 : Option (Grid 11) := box17503_13_gram83_run0Rows.map Grid.ofRows
private theorem box17503_13_gram83_run0_eq : (box17503_13_gram79_right.bind (run row17503Orientation.signs 8 0xa041403143819041a984918484a1a08184318031)) = box17503_13_gram83_run0 := by decide +kernel

private def box17503_13_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram83_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_13_gram83_run8 : Option (Grid 11) := box17503_13_gram83_run8Rows.map Grid.ofRows
private theorem box17503_13_gram83_run8_eq : (box17503_13_gram83_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_13_gram83_run8 := by decide +kernel

private theorem box17503_13_gram83_run : box17503_13_gram79_right.bind (run row17503Orientation.signs 10 0xa041403143819041a984918484a1a08184318031) = box17503_13_gram83_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa041403143819041a984918484a1a08184318031 box17503_13_gram83_run0_eq (box17503_13_gram83_run8_eq)

private def box17503_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram83_run8 0 0 8 10 (-163102426405526) false).map Grid.toRows)
private def box17503_13_gram83_left : Option (Grid 11) := box17503_13_gram83_leftRows.map Grid.ofRows
private theorem box17503_13_gram83_left_eq : splitChild? row17503Orientation.signs box17503_13_gram83_run8 0 0 8 10 (-163102426405526) false = box17503_13_gram83_left := by decide +kernel

private def box17503_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram83_run8 0 0 8 10 (-163102426405526) true).map Grid.toRows)
private def box17503_13_gram83_right : Option (Grid 11) := box17503_13_gram83_rightRows.map Grid.ofRows
private theorem box17503_13_gram83_right_eq : splitChild? row17503Orientation.signs box17503_13_gram83_run8 0 0 8 10 (-163102426405526) true = box17503_13_gram83_right := by decide +kernel

private def box17503_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram83_left.bind (run row17503Orientation.signs 1 0xa084))).map Grid.toRows)
private def box17503_13_gram84_run0 : Option (Grid 11) := box17503_13_gram84_run0Rows.map Grid.ofRows
private theorem box17503_13_gram84_run0_eq : (box17503_13_gram83_left.bind (run row17503Orientation.signs 1 0xa084)) = box17503_13_gram84_run0 := by decide +kernel

private theorem box17503_13_gram84_run : box17503_13_gram83_left.bind (run row17503Orientation.signs 1 0xa084) = box17503_13_gram84_run0 :=
  box17503_13_gram84_run0_eq

def box17503_13_gram84 : Tree 11 := .close 1 0xa084
private theorem box17503_13_gram84_checked : box17503_13_gram84.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram83_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram84_run (by decide +kernel)

private def box17503_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram83_right.bind (run row17503Orientation.signs 3 0x51a8512050a8))).map Grid.toRows)
private def box17503_13_gram85_run0 : Option (Grid 11) := box17503_13_gram85_run0Rows.map Grid.ofRows
private theorem box17503_13_gram85_run0_eq : (box17503_13_gram83_right.bind (run row17503Orientation.signs 3 0x51a8512050a8)) = box17503_13_gram85_run0 := by decide +kernel

private theorem box17503_13_gram85_run : box17503_13_gram83_right.bind (run row17503Orientation.signs 3 0x51a8512050a8) = box17503_13_gram85_run0 :=
  box17503_13_gram85_run0_eq

private def box17503_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram85_run0 0 0 1 10 (14568752610477) false).map Grid.toRows)
private def box17503_13_gram85_left : Option (Grid 11) := box17503_13_gram85_leftRows.map Grid.ofRows
private theorem box17503_13_gram85_left_eq : splitChild? row17503Orientation.signs box17503_13_gram85_run0 0 0 1 10 (14568752610477) false = box17503_13_gram85_left := by decide +kernel

private def box17503_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram85_run0 0 0 1 10 (14568752610477) true).map Grid.toRows)
private def box17503_13_gram85_right : Option (Grid 11) := box17503_13_gram85_rightRows.map Grid.ofRows
private theorem box17503_13_gram85_right_eq : splitChild? row17503Orientation.signs box17503_13_gram85_run0 0 0 1 10 (14568752610477) true = box17503_13_gram85_right := by decide +kernel

private def box17503_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram85_left.bind (run row17503Orientation.signs 8 0xa251a2902150512021a951a850a89276a984a084908450a297a184a172a190a140a1a251a941a041))).map Grid.toRows)
private def box17503_13_gram86_run0 : Option (Grid 11) := box17503_13_gram86_run0Rows.map Grid.ofRows
private theorem box17503_13_gram86_run0_eq : (box17503_13_gram85_left.bind (run row17503Orientation.signs 8 0xa251a2902150512021a951a850a89276a984a084908450a297a184a172a190a140a1a251a941a041)) = box17503_13_gram86_run0 := by decide +kernel

private def box17503_13_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram86_run0.bind (run row17503Orientation.signs 8 0xa251a2902150512021a951a850a89276a984a084908450a2))).map Grid.toRows)
private def box17503_13_gram86_run8 : Option (Grid 11) := box17503_13_gram86_run8Rows.map Grid.ofRows
private theorem box17503_13_gram86_run8_eq : (box17503_13_gram86_run0.bind (run row17503Orientation.signs 8 0xa251a2902150512021a951a850a89276a984a084908450a2)) = box17503_13_gram86_run8 := by decide +kernel

private def box17503_13_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram86_run8.bind (run row17503Orientation.signs 4 0xa251a29021505120))).map Grid.toRows)
private def box17503_13_gram86_run16 : Option (Grid 11) := box17503_13_gram86_run16Rows.map Grid.ofRows
private theorem box17503_13_gram86_run16_eq : (box17503_13_gram86_run8.bind (run row17503Orientation.signs 4 0xa251a29021505120)) = box17503_13_gram86_run16 := by decide +kernel

private theorem box17503_13_gram86_run : box17503_13_gram85_left.bind (run row17503Orientation.signs 20 0xa251a2902150512021a951a850a89276a984a084908450a297a184a172a190a140a1a251a941a041) = box17503_13_gram86_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa251a2902150512021a951a850a89276a984a084908450a297a184a172a190a140a1a251a941a041 box17503_13_gram86_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa251a2902150512021a951a850a89276a984a084908450a2 box17503_13_gram86_run8_eq (box17503_13_gram86_run16_eq))

def box17503_13_gram86 : Tree 11 := .close 20 0xa251a2902150512021a951a850a89276a984a084908450a297a184a172a190a140a1a251a941a041
private theorem box17503_13_gram86_checked : box17503_13_gram86.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram85_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram86_run (by decide +kernel)

private def box17503_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram85_right.bind (run row17503Orientation.signs 8 0x8051512021a9927697a172a1a25121a051a850a8a081))).map Grid.toRows)
private def box17503_13_gram87_run0 : Option (Grid 11) := box17503_13_gram87_run0Rows.map Grid.ofRows
private theorem box17503_13_gram87_run0_eq : (box17503_13_gram85_right.bind (run row17503Orientation.signs 8 0x8051512021a9927697a172a1a25121a051a850a8a081)) = box17503_13_gram87_run0 := by decide +kernel

private def box17503_13_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram87_run0.bind (run row17503Orientation.signs 3 0x8051512021a9))).map Grid.toRows)
private def box17503_13_gram87_run8 : Option (Grid 11) := box17503_13_gram87_run8Rows.map Grid.ofRows
private theorem box17503_13_gram87_run8_eq : (box17503_13_gram87_run0.bind (run row17503Orientation.signs 3 0x8051512021a9)) = box17503_13_gram87_run8 := by decide +kernel

private theorem box17503_13_gram87_run : box17503_13_gram85_right.bind (run row17503Orientation.signs 11 0x8051512021a9927697a172a1a25121a051a850a8a081) = box17503_13_gram87_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x8051512021a9927697a172a1a25121a051a850a8a081 box17503_13_gram87_run0_eq (box17503_13_gram87_run8_eq)

def box17503_13_gram87 : Tree 11 := .close 11 0x8051512021a9927697a172a1a25121a051a850a8a081
private theorem box17503_13_gram87_checked : box17503_13_gram87.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram85_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram87_run (by decide +kernel)

def box17503_13_gram85 : Tree 11 := .split 3 0x51a8512050a8 1 10 (14568752610477) box17503_13_gram86 box17503_13_gram87
private theorem box17503_13_gram85_checked : box17503_13_gram85.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram83_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram85_run box17503_13_gram85_left_eq box17503_13_gram85_right_eq box17503_13_gram86_checked box17503_13_gram87_checked

def box17503_13_gram83 : Tree 11 := .split 10 0xa041403143819041a984918484a1a08184318031 8 10 (-163102426405526) box17503_13_gram84 box17503_13_gram85
private theorem box17503_13_gram83_checked : box17503_13_gram83.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram79_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram83_run box17503_13_gram83_left_eq box17503_13_gram83_right_eq box17503_13_gram84_checked box17503_13_gram85_checked

def box17503_13_gram79 : Tree 11 := .split 0 0x0 1 8 (176191523173517) box17503_13_gram80 box17503_13_gram83
private theorem box17503_13_gram79_checked : box17503_13_gram79.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram73_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram79_run box17503_13_gram79_left_eq box17503_13_gram79_right_eq box17503_13_gram80_checked box17503_13_gram83_checked

def box17503_13_gram73 : Tree 11 := .split 0 0x0 8 10 (-175480232555113) box17503_13_gram74 box17503_13_gram79
private theorem box17503_13_gram73_checked : box17503_13_gram73.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram72_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram73_run box17503_13_gram73_left_eq box17503_13_gram73_right_eq box17503_13_gram74_checked box17503_13_gram79_checked

private def box17503_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram72_right.bind (run row17503Orientation.signs 3 0x904140314381))).map Grid.toRows)
private def box17503_13_gram88_run0 : Option (Grid 11) := box17503_13_gram88_run0Rows.map Grid.ofRows
private theorem box17503_13_gram88_run0_eq : (box17503_13_gram72_right.bind (run row17503Orientation.signs 3 0x904140314381)) = box17503_13_gram88_run0 := by decide +kernel

private theorem box17503_13_gram88_run : box17503_13_gram72_right.bind (run row17503Orientation.signs 3 0x904140314381) = box17503_13_gram88_run0 :=
  box17503_13_gram88_run0_eq

private def box17503_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram88_run0 0 0 8 10 (-175480232555113) false).map Grid.toRows)
private def box17503_13_gram88_left : Option (Grid 11) := box17503_13_gram88_leftRows.map Grid.ofRows
private theorem box17503_13_gram88_left_eq : splitChild? row17503Orientation.signs box17503_13_gram88_run0 0 0 8 10 (-175480232555113) false = box17503_13_gram88_left := by decide +kernel

private def box17503_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram88_run0 0 0 8 10 (-175480232555113) true).map Grid.toRows)
private def box17503_13_gram88_right : Option (Grid 11) := box17503_13_gram88_rightRows.map Grid.ofRows
private theorem box17503_13_gram88_right_eq : splitChild? row17503Orientation.signs box17503_13_gram88_run0 0 0 8 10 (-175480232555113) true = box17503_13_gram88_right := by decide +kernel

private def box17503_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram88_left.bind (run row17503Orientation.signs 6 0x90a1a04191a8a98484a1a081))).map Grid.toRows)
private def box17503_13_gram89_run0 : Option (Grid 11) := box17503_13_gram89_run0Rows.map Grid.ofRows
private theorem box17503_13_gram89_run0_eq : (box17503_13_gram88_left.bind (run row17503Orientation.signs 6 0x90a1a04191a8a98484a1a081)) = box17503_13_gram89_run0 := by decide +kernel

private theorem box17503_13_gram89_run : box17503_13_gram88_left.bind (run row17503Orientation.signs 6 0x90a1a04191a8a98484a1a081) = box17503_13_gram89_run0 :=
  box17503_13_gram89_run0_eq

private def box17503_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram89_run0 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram89_left : Option (Grid 11) := box17503_13_gram89_leftRows.map Grid.ofRows
private theorem box17503_13_gram89_left_eq : splitChild? row17503Orientation.signs box17503_13_gram89_run0 0 0 1 8 (176191523173517) false = box17503_13_gram89_left := by decide +kernel

private def box17503_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram89_run0 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram89_right : Option (Grid 11) := box17503_13_gram89_rightRows.map Grid.ofRows
private theorem box17503_13_gram89_right_eq : splitChild? row17503Orientation.signs box17503_13_gram89_run0 0 0 1 8 (176191523173517) true = box17503_13_gram89_right := by decide +kernel

private def box17503_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram89_left.bind (run row17503Orientation.signs 8 0x8271876172612180862082a5a26161a061a960a9a67161a9a671a98061a9a69797a6619497a190a121a0a98064a9a69790a1a0414031a98097a190a14381a0414031a98084a14381a08190818031))).map Grid.toRows)
private def box17503_13_gram90_run0 : Option (Grid 11) := box17503_13_gram90_run0Rows.map Grid.ofRows
private theorem box17503_13_gram90_run0_eq : (box17503_13_gram89_left.bind (run row17503Orientation.signs 8 0x8271876172612180862082a5a26161a061a960a9a67161a9a671a98061a9a69797a6619497a190a121a0a98064a9a69790a1a0414031a98097a190a14381a0414031a98084a14381a08190818031)) = box17503_13_gram90_run0 := by decide +kernel

private def box17503_13_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram90_run0.bind (run row17503Orientation.signs 8 0x8271876172612180862082a5a26161a061a960a9a67161a9a671a98061a9a69797a6619497a190a121a0a98064a9a69790a1a0414031a98097a190a14381))).map Grid.toRows)
private def box17503_13_gram90_run8 : Option (Grid 11) := box17503_13_gram90_run8Rows.map Grid.ofRows
private theorem box17503_13_gram90_run8_eq : (box17503_13_gram90_run0.bind (run row17503Orientation.signs 8 0x8271876172612180862082a5a26161a061a960a9a67161a9a671a98061a9a69797a6619497a190a121a0a98064a9a69790a1a0414031a98097a190a14381)) = box17503_13_gram90_run8 := by decide +kernel

private def box17503_13_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram90_run8.bind (run row17503Orientation.signs 8 0x8271876172612180862082a5a26161a061a960a9a67161a9a671a98061a9a69797a6619497a190a121a0a98064a9))).map Grid.toRows)
private def box17503_13_gram90_run16 : Option (Grid 11) := box17503_13_gram90_run16Rows.map Grid.ofRows
private theorem box17503_13_gram90_run16_eq : (box17503_13_gram90_run8.bind (run row17503Orientation.signs 8 0x8271876172612180862082a5a26161a061a960a9a67161a9a671a98061a9a69797a6619497a190a121a0a98064a9)) = box17503_13_gram90_run16 := by decide +kernel

private def box17503_13_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram90_run16.bind (run row17503Orientation.signs 8 0x8271876172612180862082a5a26161a061a960a9a67161a9a671a98061a9))).map Grid.toRows)
private def box17503_13_gram90_run24 : Option (Grid 11) := box17503_13_gram90_run24Rows.map Grid.ofRows
private theorem box17503_13_gram90_run24_eq : (box17503_13_gram90_run16.bind (run row17503Orientation.signs 8 0x8271876172612180862082a5a26161a061a960a9a67161a9a671a98061a9)) = box17503_13_gram90_run24 := by decide +kernel

private def box17503_13_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram90_run24.bind (run row17503Orientation.signs 7 0x8271876172612180862082a5a261))).map Grid.toRows)
private def box17503_13_gram90_run32 : Option (Grid 11) := box17503_13_gram90_run32Rows.map Grid.ofRows
private theorem box17503_13_gram90_run32_eq : (box17503_13_gram90_run24.bind (run row17503Orientation.signs 7 0x8271876172612180862082a5a261)) = box17503_13_gram90_run32 := by decide +kernel

private theorem box17503_13_gram90_run : box17503_13_gram89_left.bind (run row17503Orientation.signs 39 0x8271876172612180862082a5a26161a061a960a9a67161a9a671a98061a9a69797a6619497a190a121a0a98064a9a69790a1a0414031a98097a190a14381a0414031a98084a14381a08190818031) = box17503_13_gram90_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x8271876172612180862082a5a26161a061a960a9a67161a9a671a98061a9a69797a6619497a190a121a0a98064a9a69790a1a0414031a98097a190a14381a0414031a98084a14381a08190818031 box17503_13_gram90_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x8271876172612180862082a5a26161a061a960a9a67161a9a671a98061a9a69797a6619497a190a121a0a98064a9a69790a1a0414031a98097a190a14381 box17503_13_gram90_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x8271876172612180862082a5a26161a061a960a9a67161a9a671a98061a9a69797a6619497a190a121a0a98064a9 box17503_13_gram90_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x8271876172612180862082a5a26161a061a960a9a67161a9a671a98061a9 box17503_13_gram90_run24_eq (box17503_13_gram90_run32_eq))))

def box17503_13_gram90 : Tree 11 := .close 39 0x8271876172612180862082a5a26161a061a960a9a67161a9a671a98061a9a69797a6619497a190a121a0a98064a9a69790a1a0414031a98097a190a14381a0414031a98084a14381a08190818031
private theorem box17503_13_gram90_checked : box17503_13_gram90.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram89_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram90_run (by decide +kernel)

private def box17503_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram89_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_13_gram91_run0 : Option (Grid 11) := box17503_13_gram91_run0Rows.map Grid.ofRows
private theorem box17503_13_gram91_run0_eq : (box17503_13_gram89_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_13_gram91_run0 := by decide +kernel

private theorem box17503_13_gram91_run : box17503_13_gram89_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_13_gram91_run0 :=
  box17503_13_gram91_run0_eq

def box17503_13_gram91 : Tree 11 := .close 2 0xa0848431
private theorem box17503_13_gram91_checked : box17503_13_gram91.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram89_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram91_run (by decide +kernel)

def box17503_13_gram89 : Tree 11 := .split 6 0x90a1a04191a8a98484a1a081 1 8 (176191523173517) box17503_13_gram90 box17503_13_gram91
private theorem box17503_13_gram89_checked : box17503_13_gram89.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram88_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram89_run box17503_13_gram89_left_eq box17503_13_gram89_right_eq box17503_13_gram90_checked box17503_13_gram91_checked

private def box17503_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram88_right.bind (run row17503Orientation.signs 4 0xa28582a5a28582a5))).map Grid.toRows)
private def box17503_13_gram92_run0 : Option (Grid 11) := box17503_13_gram92_run0Rows.map Grid.ofRows
private theorem box17503_13_gram92_run0_eq : (box17503_13_gram88_right.bind (run row17503Orientation.signs 4 0xa28582a5a28582a5)) = box17503_13_gram92_run0 := by decide +kernel

private theorem box17503_13_gram92_run : box17503_13_gram88_right.bind (run row17503Orientation.signs 4 0xa28582a5a28582a5) = box17503_13_gram92_run0 :=
  box17503_13_gram92_run0_eq

private def box17503_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram92_run0 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram92_left : Option (Grid 11) := box17503_13_gram92_leftRows.map Grid.ofRows
private theorem box17503_13_gram92_left_eq : splitChild? row17503Orientation.signs box17503_13_gram92_run0 0 0 1 8 (176191523173517) false = box17503_13_gram92_left := by decide +kernel

private def box17503_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram92_run0 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram92_right : Option (Grid 11) := box17503_13_gram92_rightRows.map Grid.ofRows
private theorem box17503_13_gram92_right_eq : splitChild? row17503Orientation.signs box17503_13_gram92_run0 0 0 1 8 (176191523173517) true = box17503_13_gram92_right := by decide +kernel

private def box17503_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram92_left.bind (run row17503Orientation.signs 5 0x904140314381a0818031))).map Grid.toRows)
private def box17503_13_gram93_run0 : Option (Grid 11) := box17503_13_gram93_run0Rows.map Grid.ofRows
private theorem box17503_13_gram93_run0_eq : (box17503_13_gram92_left.bind (run row17503Orientation.signs 5 0x904140314381a0818031)) = box17503_13_gram93_run0 := by decide +kernel

private theorem box17503_13_gram93_run : box17503_13_gram92_left.bind (run row17503Orientation.signs 5 0x904140314381a0818031) = box17503_13_gram93_run0 :=
  box17503_13_gram93_run0_eq

private def box17503_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram93_run0 0 0 1 10 (39324364909651) false).map Grid.toRows)
private def box17503_13_gram93_left : Option (Grid 11) := box17503_13_gram93_leftRows.map Grid.ofRows
private theorem box17503_13_gram93_left_eq : splitChild? row17503Orientation.signs box17503_13_gram93_run0 0 0 1 10 (39324364909651) false = box17503_13_gram93_left := by decide +kernel

private def box17503_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram93_run0 0 0 1 10 (39324364909651) true).map Grid.toRows)
private def box17503_13_gram93_right : Option (Grid 11) := box17503_13_gram93_rightRows.map Grid.ofRows
private theorem box17503_13_gram93_right_eq : splitChild? row17503Orientation.signs box17503_13_gram93_run0 0 0 1 10 (39324364909651) true = box17503_13_gram93_right := by decide +kernel

private def box17503_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram93_left.bind (run row17503Orientation.signs 8 0x97a1a98090a1a98090a1a04140314381a984918484a1a341))).map Grid.toRows)
private def box17503_13_gram94_run0 : Option (Grid 11) := box17503_13_gram94_run0Rows.map Grid.ofRows
private theorem box17503_13_gram94_run0_eq : (box17503_13_gram93_left.bind (run row17503Orientation.signs 8 0x97a1a98090a1a98090a1a04140314381a984918484a1a341)) = box17503_13_gram94_run0 := by decide +kernel

private def box17503_13_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram94_run0.bind (run row17503Orientation.signs 4 0x97a1a98090a1a980))).map Grid.toRows)
private def box17503_13_gram94_run8 : Option (Grid 11) := box17503_13_gram94_run8Rows.map Grid.ofRows
private theorem box17503_13_gram94_run8_eq : (box17503_13_gram94_run0.bind (run row17503Orientation.signs 4 0x97a1a98090a1a980)) = box17503_13_gram94_run8 := by decide +kernel

private theorem box17503_13_gram94_run : box17503_13_gram93_left.bind (run row17503Orientation.signs 12 0x97a1a98090a1a98090a1a04140314381a984918484a1a341) = box17503_13_gram94_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x97a1a98090a1a98090a1a04140314381a984918484a1a341 box17503_13_gram94_run0_eq (box17503_13_gram94_run8_eq)

private def box17503_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram94_run8 0 0 8 10 (-163102426405526) false).map Grid.toRows)
private def box17503_13_gram94_left : Option (Grid 11) := box17503_13_gram94_leftRows.map Grid.ofRows
private theorem box17503_13_gram94_left_eq : splitChild? row17503Orientation.signs box17503_13_gram94_run8 0 0 8 10 (-163102426405526) false = box17503_13_gram94_left := by decide +kernel

private def box17503_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram94_run8 0 0 8 10 (-163102426405526) true).map Grid.toRows)
private def box17503_13_gram94_right : Option (Grid 11) := box17503_13_gram94_rightRows.map Grid.ofRows
private theorem box17503_13_gram94_right_eq : splitChild? row17503Orientation.signs box17503_13_gram94_run8 0 0 8 10 (-163102426405526) true = box17503_13_gram94_right := by decide +kernel

private def box17503_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram94_left.bind (run row17503Orientation.signs 8 0x9276976292a172a1a25121305120321021a9927697a172a1a251a98051a8512050a89184908484a190a140a1a081a980))).map Grid.toRows)
private def box17503_13_gram95_run0 : Option (Grid 11) := box17503_13_gram95_run0Rows.map Grid.ofRows
private theorem box17503_13_gram95_run0_eq : (box17503_13_gram94_left.bind (run row17503Orientation.signs 8 0x9276976292a172a1a25121305120321021a9927697a172a1a251a98051a8512050a89184908484a190a140a1a081a980)) = box17503_13_gram95_run0 := by decide +kernel

private def box17503_13_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram95_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a1a25121305120321021a9927697a172a1a251a98051a85120))).map Grid.toRows)
private def box17503_13_gram95_run8 : Option (Grid 11) := box17503_13_gram95_run8Rows.map Grid.ofRows
private theorem box17503_13_gram95_run8_eq : (box17503_13_gram95_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a1a25121305120321021a9927697a172a1a251a98051a85120)) = box17503_13_gram95_run8 := by decide +kernel

private def box17503_13_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram95_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a1a251213051203210))).map Grid.toRows)
private def box17503_13_gram95_run16 : Option (Grid 11) := box17503_13_gram95_run16Rows.map Grid.ofRows
private theorem box17503_13_gram95_run16_eq : (box17503_13_gram95_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a1a251213051203210)) = box17503_13_gram95_run16 := by decide +kernel

private theorem box17503_13_gram95_run : box17503_13_gram94_left.bind (run row17503Orientation.signs 24 0x9276976292a172a1a25121305120321021a9927697a172a1a251a98051a8512050a89184908484a190a140a1a081a980) = box17503_13_gram95_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9276976292a172a1a25121305120321021a9927697a172a1a251a98051a8512050a89184908484a190a140a1a081a980 box17503_13_gram95_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9276976292a172a1a25121305120321021a9927697a172a1a251a98051a85120 box17503_13_gram95_run8_eq (box17503_13_gram95_run16_eq))

def box17503_13_gram95 : Tree 11 := .close 24 0x9276976292a172a1a25121305120321021a9927697a172a1a251a98051a8512050a89184908484a190a140a1a081a980
private theorem box17503_13_gram95_checked : box17503_13_gram95.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram94_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram95_run (by decide +kernel)

private def box17503_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram94_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a95187927687a5a28572a1a251823121a0321021a95187927675a172a1a25151a887a1512050a887a3a381))).map Grid.toRows)
private def box17503_13_gram96_run0 : Option (Grid 11) := box17503_13_gram96_run0Rows.map Grid.ofRows
private theorem box17503_13_gram96_run0_eq : (box17503_13_gram94_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a95187927687a5a28572a1a251823121a0321021a95187927675a172a1a25151a887a1512050a887a3a381)) = box17503_13_gram96_run0 := by decide +kernel

private def box17503_13_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram96_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a95187927687a5a28572a1a251823121a0321021a95187927675a1))).map Grid.toRows)
private def box17503_13_gram96_run8 : Option (Grid 11) := box17503_13_gram96_run8Rows.map Grid.ofRows
private theorem box17503_13_gram96_run8_eq : (box17503_13_gram96_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a95187927687a5a28572a1a251823121a0321021a95187927675a1)) = box17503_13_gram96_run8 := by decide +kernel

private def box17503_13_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram96_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a95187927687a5a28572a1))).map Grid.toRows)
private def box17503_13_gram96_run16 : Option (Grid 11) := box17503_13_gram96_run16Rows.map Grid.ofRows
private theorem box17503_13_gram96_run16_eq : (box17503_13_gram96_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a95187927687a5a28572a1)) = box17503_13_gram96_run16 := by decide +kernel

private def box17503_13_gram96_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram96_run16.bind (run row17503Orientation.signs 2 0xa52121a0))).map Grid.toRows)
private def box17503_13_gram96_run24 : Option (Grid 11) := box17503_13_gram96_run24Rows.map Grid.ofRows
private theorem box17503_13_gram96_run24_eq : (box17503_13_gram96_run16.bind (run row17503Orientation.signs 2 0xa52121a0)) = box17503_13_gram96_run24 := by decide +kernel

private theorem box17503_13_gram96_run : box17503_13_gram94_right.bind (run row17503Orientation.signs 26 0xa52121a05120a21021a95187927687a5a28572a1a251823121a0321021a95187927675a172a1a25151a887a1512050a887a3a381) = box17503_13_gram96_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa52121a05120a21021a95187927687a5a28572a1a251823121a0321021a95187927675a172a1a25151a887a1512050a887a3a381 box17503_13_gram96_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa52121a05120a21021a95187927687a5a28572a1a251823121a0321021a95187927675a1 box17503_13_gram96_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa52121a05120a21021a95187927687a5a28572a1 box17503_13_gram96_run16_eq (box17503_13_gram96_run24_eq)))

def box17503_13_gram96 : Tree 11 := .close 26 0xa52121a05120a21021a95187927687a5a28572a1a251823121a0321021a95187927675a172a1a25151a887a1512050a887a3a381
private theorem box17503_13_gram96_checked : box17503_13_gram96.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram94_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram96_run (by decide +kernel)

def box17503_13_gram94 : Tree 11 := .split 12 0x97a1a98090a1a98090a1a04140314381a984918484a1a341 8 10 (-163102426405526) box17503_13_gram95 box17503_13_gram96
private theorem box17503_13_gram94_checked : box17503_13_gram94.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram93_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram94_run box17503_13_gram94_left_eq box17503_13_gram94_right_eq box17503_13_gram95_checked box17503_13_gram96_checked

private def box17503_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram93_right.bind (run row17503Orientation.signs 8 0x90a1a98090a1a04140314381918484a1a981a081))).map Grid.toRows)
private def box17503_13_gram97_run0 : Option (Grid 11) := box17503_13_gram97_run0Rows.map Grid.ofRows
private theorem box17503_13_gram97_run0_eq : (box17503_13_gram93_right.bind (run row17503Orientation.signs 8 0x90a1a98090a1a04140314381918484a1a981a081)) = box17503_13_gram97_run0 := by decide +kernel

private def box17503_13_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram97_run0.bind (run row17503Orientation.signs 2 0x90a1a980))).map Grid.toRows)
private def box17503_13_gram97_run8 : Option (Grid 11) := box17503_13_gram97_run8Rows.map Grid.ofRows
private theorem box17503_13_gram97_run8_eq : (box17503_13_gram97_run0.bind (run row17503Orientation.signs 2 0x90a1a980)) = box17503_13_gram97_run8 := by decide +kernel

private theorem box17503_13_gram97_run : box17503_13_gram93_right.bind (run row17503Orientation.signs 10 0x90a1a98090a1a04140314381918484a1a981a081) = box17503_13_gram97_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x90a1a98090a1a04140314381918484a1a981a081 box17503_13_gram97_run0_eq (box17503_13_gram97_run8_eq)

private def box17503_13_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram97_run8 0 0 8 10 (-163102426405526) false).map Grid.toRows)
private def box17503_13_gram97_left : Option (Grid 11) := box17503_13_gram97_leftRows.map Grid.ofRows
private theorem box17503_13_gram97_left_eq : splitChild? row17503Orientation.signs box17503_13_gram97_run8 0 0 8 10 (-163102426405526) false = box17503_13_gram97_left := by decide +kernel

private def box17503_13_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram97_run8 0 0 8 10 (-163102426405526) true).map Grid.toRows)
private def box17503_13_gram97_right : Option (Grid 11) := box17503_13_gram97_rightRows.map Grid.ofRows
private theorem box17503_13_gram97_right_eq : splitChild? row17503Orientation.signs box17503_13_gram97_run8 0 0 8 10 (-163102426405526) true = box17503_13_gram97_right := by decide +kernel

private def box17503_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram97_left.bind (run row17503Orientation.signs 7 0xa04140314381512050a884a1a081))).map Grid.toRows)
private def box17503_13_gram98_run0 : Option (Grid 11) := box17503_13_gram98_run0Rows.map Grid.ofRows
private theorem box17503_13_gram98_run0_eq : (box17503_13_gram97_left.bind (run row17503Orientation.signs 7 0xa04140314381512050a884a1a081)) = box17503_13_gram98_run0 := by decide +kernel

private theorem box17503_13_gram98_run : box17503_13_gram97_left.bind (run row17503Orientation.signs 7 0xa04140314381512050a884a1a081) = box17503_13_gram98_run0 :=
  box17503_13_gram98_run0_eq

private def box17503_13_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram98_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram98_left : Option (Grid 11) := box17503_13_gram98_leftRows.map Grid.ofRows
private theorem box17503_13_gram98_left_eq : splitChild? row17503Orientation.signs box17503_13_gram98_run0 0 0 1 8 (164169362333132) false = box17503_13_gram98_left := by decide +kernel

private def box17503_13_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram98_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram98_right : Option (Grid 11) := box17503_13_gram98_rightRows.map Grid.ofRows
private theorem box17503_13_gram98_right_eq : splitChild? row17503Orientation.signs box17503_13_gram98_run0 0 0 1 8 (164169362333132) true = box17503_13_gram98_right := by decide +kernel

private def box17503_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram98_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a0818031))).map Grid.toRows)
private def box17503_13_gram99_run0 : Option (Grid 11) := box17503_13_gram99_run0Rows.map Grid.ofRows
private theorem box17503_13_gram99_run0_eq : (box17503_13_gram98_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a0818031)) = box17503_13_gram99_run0 := by decide +kernel

private def box17503_13_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram99_run0.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_13_gram99_run8 : Option (Grid 11) := box17503_13_gram99_run8Rows.map Grid.ofRows
private theorem box17503_13_gram99_run8_eq : (box17503_13_gram99_run0.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_13_gram99_run8 := by decide +kernel

private theorem box17503_13_gram99_run : box17503_13_gram98_left.bind (run row17503Orientation.signs 10 0x927697a192a172a1a25121a0a98051a8a0818031) = box17503_13_gram99_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927697a192a172a1a25121a0a98051a8a0818031 box17503_13_gram99_run0_eq (box17503_13_gram99_run8_eq)

def box17503_13_gram99 : Tree 11 := .close 10 0x927697a192a172a1a25121a0a98051a8a0818031
private theorem box17503_13_gram99_checked : box17503_13_gram99.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram98_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram99_run (by decide +kernel)

private def box17503_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram98_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a89184908440a1a08184318031))).map Grid.toRows)
private def box17503_13_gram100_run0 : Option (Grid 11) := box17503_13_gram100_run0Rows.map Grid.ofRows
private theorem box17503_13_gram100_run0_eq : (box17503_13_gram98_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a89184908440a1a08184318031)) = box17503_13_gram100_run0 := by decide +kernel

private def box17503_13_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram100_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a9805120))).map Grid.toRows)
private def box17503_13_gram100_run8 : Option (Grid 11) := box17503_13_gram100_run8Rows.map Grid.ofRows
private theorem box17503_13_gram100_run8_eq : (box17503_13_gram100_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a9805120)) = box17503_13_gram100_run8 := by decide +kernel

private theorem box17503_13_gram100_run : box17503_13_gram98_right.bind (run row17503Orientation.signs 16 0x927697a192a172a1a25121a0a980512051a850a89184908440a1a08184318031) = box17503_13_gram100_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927697a192a172a1a25121a0a980512051a850a89184908440a1a08184318031 box17503_13_gram100_run0_eq (box17503_13_gram100_run8_eq)

def box17503_13_gram100 : Tree 11 := .close 16 0x927697a192a172a1a25121a0a980512051a850a89184908440a1a08184318031
private theorem box17503_13_gram100_checked : box17503_13_gram100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram98_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram100_run (by decide +kernel)

def box17503_13_gram98 : Tree 11 := .split 7 0xa04140314381512050a884a1a081 1 8 (164169362333132) box17503_13_gram99 box17503_13_gram100
private theorem box17503_13_gram98_checked : box17503_13_gram98.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram97_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram98_run box17503_13_gram98_left_eq box17503_13_gram98_right_eq box17503_13_gram99_checked box17503_13_gram100_checked

private def box17503_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram97_right.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_13_gram101_run0 : Option (Grid 11) := box17503_13_gram101_run0Rows.map Grid.ofRows
private theorem box17503_13_gram101_run0_eq : (box17503_13_gram97_right.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_13_gram101_run0 := by decide +kernel

private theorem box17503_13_gram101_run : box17503_13_gram97_right.bind (run row17503Orientation.signs 2 0x512050a8) = box17503_13_gram101_run0 :=
  box17503_13_gram101_run0_eq

private def box17503_13_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram101_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram101_left : Option (Grid 11) := box17503_13_gram101_leftRows.map Grid.ofRows
private theorem box17503_13_gram101_left_eq : splitChild? row17503Orientation.signs box17503_13_gram101_run0 0 0 1 8 (164169362333132) false = box17503_13_gram101_left := by decide +kernel

private def box17503_13_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram101_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram101_right : Option (Grid 11) := box17503_13_gram101_rightRows.map Grid.ofRows
private theorem box17503_13_gram101_right_eq : splitChild? row17503Orientation.signs box17503_13_gram101_run0 0 0 1 8 (164169362333132) true = box17503_13_gram101_right := by decide +kernel

private def box17503_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram101_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a8a08190818031))).map Grid.toRows)
private def box17503_13_gram102_run0 : Option (Grid 11) := box17503_13_gram102_run0Rows.map Grid.ofRows
private theorem box17503_13_gram102_run0_eq : (box17503_13_gram101_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a8a08190818031)) = box17503_13_gram102_run0 := by decide +kernel

private def box17503_13_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram102_run0.bind (run row17503Orientation.signs 3 0x21a7729697a1))).map Grid.toRows)
private def box17503_13_gram102_run8 : Option (Grid 11) := box17503_13_gram102_run8Rows.map Grid.ofRows
private theorem box17503_13_gram102_run8_eq : (box17503_13_gram102_run0.bind (run row17503Orientation.signs 3 0x21a7729697a1)) = box17503_13_gram102_run8 := by decide +kernel

private theorem box17503_13_gram102_run : box17503_13_gram101_left.bind (run row17503Orientation.signs 11 0x21a7729697a192a1a25121a0a98051a8a08190818031) = box17503_13_gram102_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x21a7729697a192a1a25121a0a98051a8a08190818031 box17503_13_gram102_run0_eq (box17503_13_gram102_run8_eq)

def box17503_13_gram102 : Tree 11 := .close 11 0x21a7729697a192a1a25121a0a98051a8a08190818031
private theorem box17503_13_gram102_checked : box17503_13_gram102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram101_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram102_run (by decide +kernel)

private def box17503_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram101_right.bind (run row17503Orientation.signs 8 0x729697a192a172a1a25121a0a98051a8a08190818031))).map Grid.toRows)
private def box17503_13_gram103_run0 : Option (Grid 11) := box17503_13_gram103_run0Rows.map Grid.ofRows
private theorem box17503_13_gram103_run0_eq : (box17503_13_gram101_right.bind (run row17503Orientation.signs 8 0x729697a192a172a1a25121a0a98051a8a08190818031)) = box17503_13_gram103_run0 := by decide +kernel

private def box17503_13_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram103_run0.bind (run row17503Orientation.signs 3 0x729697a192a1))).map Grid.toRows)
private def box17503_13_gram103_run8 : Option (Grid 11) := box17503_13_gram103_run8Rows.map Grid.ofRows
private theorem box17503_13_gram103_run8_eq : (box17503_13_gram103_run0.bind (run row17503Orientation.signs 3 0x729697a192a1)) = box17503_13_gram103_run8 := by decide +kernel

private theorem box17503_13_gram103_run : box17503_13_gram101_right.bind (run row17503Orientation.signs 11 0x729697a192a172a1a25121a0a98051a8a08190818031) = box17503_13_gram103_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x729697a192a172a1a25121a0a98051a8a08190818031 box17503_13_gram103_run0_eq (box17503_13_gram103_run8_eq)

def box17503_13_gram103 : Tree 11 := .close 11 0x729697a192a172a1a25121a0a98051a8a08190818031
private theorem box17503_13_gram103_checked : box17503_13_gram103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram101_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram103_run (by decide +kernel)

def box17503_13_gram101 : Tree 11 := .split 2 0x512050a8 1 8 (164169362333132) box17503_13_gram102 box17503_13_gram103
private theorem box17503_13_gram101_checked : box17503_13_gram101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram97_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram101_run box17503_13_gram101_left_eq box17503_13_gram101_right_eq box17503_13_gram102_checked box17503_13_gram103_checked

def box17503_13_gram97 : Tree 11 := .split 10 0x90a1a98090a1a04140314381918484a1a981a081 8 10 (-163102426405526) box17503_13_gram98 box17503_13_gram101
private theorem box17503_13_gram97_checked : box17503_13_gram97.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram93_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram97_run box17503_13_gram97_left_eq box17503_13_gram97_right_eq box17503_13_gram98_checked box17503_13_gram101_checked

def box17503_13_gram93 : Tree 11 := .split 5 0x904140314381a0818031 1 10 (39324364909651) box17503_13_gram94 box17503_13_gram97
private theorem box17503_13_gram93_checked : box17503_13_gram93.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram92_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram93_run box17503_13_gram93_left_eq box17503_13_gram93_right_eq box17503_13_gram94_checked box17503_13_gram97_checked

private def box17503_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram92_right.bind (run row17503Orientation.signs 8 0xa04140314381918484a1a981a08184318031))).map Grid.toRows)
private def box17503_13_gram104_run0 : Option (Grid 11) := box17503_13_gram104_run0Rows.map Grid.ofRows
private theorem box17503_13_gram104_run0_eq : (box17503_13_gram92_right.bind (run row17503Orientation.signs 8 0xa04140314381918484a1a981a08184318031)) = box17503_13_gram104_run0 := by decide +kernel

private def box17503_13_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram104_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_13_gram104_run8 : Option (Grid 11) := box17503_13_gram104_run8Rows.map Grid.ofRows
private theorem box17503_13_gram104_run8_eq : (box17503_13_gram104_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_13_gram104_run8 := by decide +kernel

private theorem box17503_13_gram104_run : box17503_13_gram92_right.bind (run row17503Orientation.signs 9 0xa04140314381918484a1a981a08184318031) = box17503_13_gram104_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa04140314381918484a1a981a08184318031 box17503_13_gram104_run0_eq (box17503_13_gram104_run8_eq)

private def box17503_13_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram104_run8 0 0 1 10 (39324364909651) false).map Grid.toRows)
private def box17503_13_gram104_left : Option (Grid 11) := box17503_13_gram104_leftRows.map Grid.ofRows
private theorem box17503_13_gram104_left_eq : splitChild? row17503Orientation.signs box17503_13_gram104_run8 0 0 1 10 (39324364909651) false = box17503_13_gram104_left := by decide +kernel

private def box17503_13_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram104_run8 0 0 1 10 (39324364909651) true).map Grid.toRows)
private def box17503_13_gram104_right : Option (Grid 11) := box17503_13_gram104_rightRows.map Grid.ofRows
private theorem box17503_13_gram104_right_eq : splitChild? row17503Orientation.signs box17503_13_gram104_run8 0 0 1 10 (39324364909651) true = box17503_13_gram104_right := by decide +kernel

private def box17503_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram104_left.bind (run row17503Orientation.signs 8 0xa28082404298927682a5a285a05272a1a27142a021a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a27121a0a98050a8729682a5908497a192a190a1a271a0414031a980729697a192a172a190a1438121a0a9849184908484a190a140a1a041))).map Grid.toRows)
private def box17503_13_gram105_run0 : Option (Grid 11) := box17503_13_gram105_run0Rows.map Grid.ofRows
private theorem box17503_13_gram105_run0_eq : (box17503_13_gram104_left.bind (run row17503Orientation.signs 8 0xa28082404298927682a5a285a05272a1a27142a021a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a27121a0a98050a8729682a5908497a192a190a1a271a0414031a980729697a192a172a190a1438121a0a9849184908484a190a140a1a041)) = box17503_13_gram105_run0 := by decide +kernel

private def box17503_13_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram105_run0.bind (run row17503Orientation.signs 8 0xa28082404298927682a5a285a05272a1a27142a021a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a27121a0a98050a8729682a5908497a192a190a1a271a0414031a980729697a192a172a190a14381))).map Grid.toRows)
private def box17503_13_gram105_run8 : Option (Grid 11) := box17503_13_gram105_run8Rows.map Grid.ofRows
private theorem box17503_13_gram105_run8_eq : (box17503_13_gram105_run0.bind (run row17503Orientation.signs 8 0xa28082404298927682a5a285a05272a1a27142a021a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a27121a0a98050a8729682a5908497a192a190a1a271a0414031a980729697a192a172a190a14381)) = box17503_13_gram105_run8 := by decide +kernel

private def box17503_13_gram105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram105_run8.bind (run row17503Orientation.signs 8 0xa28082404298927682a5a285a05272a1a27142a021a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a27121a0a98050a8729682a5908497a192a190a1a271a041))).map Grid.toRows)
private def box17503_13_gram105_run16 : Option (Grid 11) := box17503_13_gram105_run16Rows.map Grid.ofRows
private theorem box17503_13_gram105_run16_eq : (box17503_13_gram105_run8.bind (run row17503Orientation.signs 8 0xa28082404298927682a5a285a05272a1a27142a021a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a27121a0a98050a8729682a5908497a192a190a1a271a041)) = box17503_13_gram105_run16 := by decide +kernel

private def box17503_13_gram105_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram105_run16.bind (run row17503Orientation.signs 8 0xa28082404298927682a5a285a05272a1a27142a021a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a27121a0a98050a8))).map Grid.toRows)
private def box17503_13_gram105_run24 : Option (Grid 11) := box17503_13_gram105_run24Rows.map Grid.ofRows
private theorem box17503_13_gram105_run24_eq : (box17503_13_gram105_run16.bind (run row17503Orientation.signs 8 0xa28082404298927682a5a285a05272a1a27142a021a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a27121a0a98050a8)) = box17503_13_gram105_run24 := by decide +kernel

private def box17503_13_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram105_run24.bind (run row17503Orientation.signs 8 0xa28082404298927682a5a285a05272a1a27142a021a0824042987296927682a5a28592a172a1a27142a021a07296))).map Grid.toRows)
private def box17503_13_gram105_run32 : Option (Grid 11) := box17503_13_gram105_run32Rows.map Grid.ofRows
private theorem box17503_13_gram105_run32_eq : (box17503_13_gram105_run24.bind (run row17503Orientation.signs 8 0xa28082404298927682a5a285a05272a1a27142a021a0824042987296927682a5a28592a172a1a27142a021a07296)) = box17503_13_gram105_run32 := by decide +kernel

private def box17503_13_gram105_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram105_run32.bind (run row17503Orientation.signs 8 0xa28082404298927682a5a285a05272a1a27142a021a08240429872969276))).map Grid.toRows)
private def box17503_13_gram105_run40 : Option (Grid 11) := box17503_13_gram105_run40Rows.map Grid.ofRows
private theorem box17503_13_gram105_run40_eq : (box17503_13_gram105_run32.bind (run row17503Orientation.signs 8 0xa28082404298927682a5a285a05272a1a27142a021a08240429872969276)) = box17503_13_gram105_run40 := by decide +kernel

private def box17503_13_gram105_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram105_run40.bind (run row17503Orientation.signs 7 0xa28082404298927682a5a285a052))).map Grid.toRows)
private def box17503_13_gram105_run48 : Option (Grid 11) := box17503_13_gram105_run48Rows.map Grid.ofRows
private theorem box17503_13_gram105_run48_eq : (box17503_13_gram105_run40.bind (run row17503Orientation.signs 7 0xa28082404298927682a5a285a052)) = box17503_13_gram105_run48 := by decide +kernel

private theorem box17503_13_gram105_run : box17503_13_gram104_left.bind (run row17503Orientation.signs 55 0xa28082404298927682a5a285a05272a1a27142a021a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a27121a0a98050a8729682a5908497a192a190a1a271a0414031a980729697a192a172a190a1438121a0a9849184908484a190a140a1a041) = box17503_13_gram105_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0xa28082404298927682a5a285a05272a1a27142a021a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a27121a0a98050a8729682a5908497a192a190a1a271a0414031a980729697a192a172a190a1438121a0a9849184908484a190a140a1a041 box17503_13_gram105_run0_eq (run_from_eq row17503Orientation.signs 8 39 0xa28082404298927682a5a285a05272a1a27142a021a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a27121a0a98050a8729682a5908497a192a190a1a271a0414031a980729697a192a172a190a14381 box17503_13_gram105_run8_eq (run_from_eq row17503Orientation.signs 8 31 0xa28082404298927682a5a285a05272a1a27142a021a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a27121a0a98050a8729682a5908497a192a190a1a271a041 box17503_13_gram105_run16_eq (run_from_eq row17503Orientation.signs 8 23 0xa28082404298927682a5a285a05272a1a27142a021a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a27121a0a98050a8 box17503_13_gram105_run24_eq (run_from_eq row17503Orientation.signs 8 15 0xa28082404298927682a5a285a05272a1a27142a021a0824042987296927682a5a28592a172a1a27142a021a07296 box17503_13_gram105_run32_eq (run_from_eq row17503Orientation.signs 8 7 0xa28082404298927682a5a285a05272a1a27142a021a08240429872969276 box17503_13_gram105_run40_eq (box17503_13_gram105_run48_eq))))))

def box17503_13_gram105 : Tree 11 := .close 55 0xa28082404298927682a5a285a05272a1a27142a021a0824042987296927682a5a28592a172a1a27142a021a0729682a5a28597a192a1a27121a0a98050a8729682a5908497a192a190a1a271a0414031a980729697a192a172a190a1438121a0a9849184908484a190a140a1a041
private theorem box17503_13_gram105_checked : box17503_13_gram105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram104_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram105_run (by decide +kernel)

private def box17503_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram104_right.bind (run row17503Orientation.signs 8 0x82a0a28082a5a052a271729697a192a121a0a98091a850a8908484a190a140a1a081))).map Grid.toRows)
private def box17503_13_gram106_run0 : Option (Grid 11) := box17503_13_gram106_run0Rows.map Grid.ofRows
private theorem box17503_13_gram106_run0_eq : (box17503_13_gram104_right.bind (run row17503Orientation.signs 8 0x82a0a28082a5a052a271729697a192a121a0a98091a850a8908484a190a140a1a081)) = box17503_13_gram106_run0 := by decide +kernel

private def box17503_13_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram106_run0.bind (run row17503Orientation.signs 8 0x82a0a28082a5a052a271729697a192a121a0))).map Grid.toRows)
private def box17503_13_gram106_run8 : Option (Grid 11) := box17503_13_gram106_run8Rows.map Grid.ofRows
private theorem box17503_13_gram106_run8_eq : (box17503_13_gram106_run0.bind (run row17503Orientation.signs 8 0x82a0a28082a5a052a271729697a192a121a0)) = box17503_13_gram106_run8 := by decide +kernel

private def box17503_13_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram106_run8.bind (run row17503Orientation.signs 1 0x82a0))).map Grid.toRows)
private def box17503_13_gram106_run16 : Option (Grid 11) := box17503_13_gram106_run16Rows.map Grid.ofRows
private theorem box17503_13_gram106_run16_eq : (box17503_13_gram106_run8.bind (run row17503Orientation.signs 1 0x82a0)) = box17503_13_gram106_run16 := by decide +kernel

private theorem box17503_13_gram106_run : box17503_13_gram104_right.bind (run row17503Orientation.signs 17 0x82a0a28082a5a052a271729697a192a121a0a98091a850a8908484a190a140a1a081) = box17503_13_gram106_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x82a0a28082a5a052a271729697a192a121a0a98091a850a8908484a190a140a1a081 box17503_13_gram106_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x82a0a28082a5a052a271729697a192a121a0 box17503_13_gram106_run8_eq (box17503_13_gram106_run16_eq))

def box17503_13_gram106 : Tree 11 := .close 17 0x82a0a28082a5a052a271729697a192a121a0a98091a850a8908484a190a140a1a081
private theorem box17503_13_gram106_checked : box17503_13_gram106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram104_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram106_run (by decide +kernel)

def box17503_13_gram104 : Tree 11 := .split 9 0xa04140314381918484a1a981a08184318031 1 10 (39324364909651) box17503_13_gram105 box17503_13_gram106
private theorem box17503_13_gram104_checked : box17503_13_gram104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram92_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram104_run box17503_13_gram104_left_eq box17503_13_gram104_right_eq box17503_13_gram105_checked box17503_13_gram106_checked

def box17503_13_gram92 : Tree 11 := .split 4 0xa28582a5a28582a5 1 8 (176191523173517) box17503_13_gram93 box17503_13_gram104
private theorem box17503_13_gram92_checked : box17503_13_gram92.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram88_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram92_run box17503_13_gram92_left_eq box17503_13_gram92_right_eq box17503_13_gram93_checked box17503_13_gram104_checked

def box17503_13_gram88 : Tree 11 := .split 3 0x904140314381 8 10 (-175480232555113) box17503_13_gram89 box17503_13_gram92
private theorem box17503_13_gram88_checked : box17503_13_gram88.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram72_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram88_run box17503_13_gram88_left_eq box17503_13_gram88_right_eq box17503_13_gram89_checked box17503_13_gram92_checked

def box17503_13_gram72 : Tree 11 := .split 1 0x8431 1 10 (26946558760064) box17503_13_gram73 box17503_13_gram88
theorem box17503_13_gram72_checked : box17503_13_gram72.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram72_run box17503_13_gram72_left_eq box17503_13_gram72_right_eq box17503_13_gram73_checked box17503_13_gram88_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
