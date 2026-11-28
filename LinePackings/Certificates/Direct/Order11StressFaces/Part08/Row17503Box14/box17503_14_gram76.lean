module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram50_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_14_gram76_run0 : Option (Grid 11) := box17503_14_gram76_run0Rows.map Grid.ofRows
private theorem box17503_14_gram76_run0_eq : (box17503_14_gram50_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_14_gram76_run0 := by decide +kernel

private theorem box17503_14_gram76_run : box17503_14_gram50_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_14_gram76_run0 :=
  box17503_14_gram76_run0_eq

private def box17503_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram76_run0 0 0 1 10 (28069434922940) false).map Grid.toRows)
private def box17503_14_gram76_left : Option (Grid 11) := box17503_14_gram76_leftRows.map Grid.ofRows
private theorem box17503_14_gram76_left_eq : splitChild? row17503Orientation.signs box17503_14_gram76_run0 0 0 1 10 (28069434922940) false = box17503_14_gram76_left := by decide +kernel

private def box17503_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram76_run0 0 0 1 10 (28069434922940) true).map Grid.toRows)
private def box17503_14_gram76_right : Option (Grid 11) := box17503_14_gram76_rightRows.map Grid.ofRows
private theorem box17503_14_gram76_right_eq : splitChild? row17503Orientation.signs box17503_14_gram76_run0 0 0 1 10 (28069434922940) true = box17503_14_gram76_right := by decide +kernel

private theorem box17503_14_gram77_run : box17503_14_gram76_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram76_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram76_left

private def box17503_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram76_left 0 0 8 10 (-176009099206376) false).map Grid.toRows)
private def box17503_14_gram77_left : Option (Grid 11) := box17503_14_gram77_leftRows.map Grid.ofRows
private theorem box17503_14_gram77_left_eq : splitChild? row17503Orientation.signs box17503_14_gram76_left 0 0 8 10 (-176009099206376) false = box17503_14_gram77_left := by decide +kernel

private def box17503_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram76_left 0 0 8 10 (-176009099206376) true).map Grid.toRows)
private def box17503_14_gram77_right : Option (Grid 11) := box17503_14_gram77_rightRows.map Grid.ofRows
private theorem box17503_14_gram77_right_eq : splitChild? row17503Orientation.signs box17503_14_gram76_left 0 0 8 10 (-176009099206376) true = box17503_14_gram77_right := by decide +kernel

private def box17503_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram77_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_14_gram78_run0 : Option (Grid 11) := box17503_14_gram78_run0Rows.map Grid.ofRows
private theorem box17503_14_gram78_run0_eq : (box17503_14_gram77_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_14_gram78_run0 := by decide +kernel

private theorem box17503_14_gram78_run : box17503_14_gram77_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_14_gram78_run0 :=
  box17503_14_gram78_run0_eq

private def box17503_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram78_run0 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram78_left : Option (Grid 11) := box17503_14_gram78_leftRows.map Grid.ofRows
private theorem box17503_14_gram78_left_eq : splitChild? row17503Orientation.signs box17503_14_gram78_run0 0 0 1 8 (176708850399454) false = box17503_14_gram78_left := by decide +kernel

private def box17503_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram78_run0 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram78_right : Option (Grid 11) := box17503_14_gram78_rightRows.map Grid.ofRows
private theorem box17503_14_gram78_right_eq : splitChild? row17503Orientation.signs box17503_14_gram78_run0 0 0 1 8 (176708850399454) true = box17503_14_gram78_right := by decide +kernel

private def box17503_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram78_left.bind (run row17503Orientation.signs 8 0x53a861945183a341a041403164a991a4a98484a14381a0818031))).map Grid.toRows)
private def box17503_14_gram79_run0 : Option (Grid 11) := box17503_14_gram79_run0Rows.map Grid.ofRows
private theorem box17503_14_gram79_run0_eq : (box17503_14_gram78_left.bind (run row17503Orientation.signs 8 0x53a861945183a341a041403164a991a4a98484a14381a0818031)) = box17503_14_gram79_run0 := by decide +kernel

private def box17503_14_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram79_run0.bind (run row17503Orientation.signs 5 0x53a861945183a341a041))).map Grid.toRows)
private def box17503_14_gram79_run8 : Option (Grid 11) := box17503_14_gram79_run8Rows.map Grid.ofRows
private theorem box17503_14_gram79_run8_eq : (box17503_14_gram79_run0.bind (run row17503Orientation.signs 5 0x53a861945183a341a041)) = box17503_14_gram79_run8 := by decide +kernel

private theorem box17503_14_gram79_run : box17503_14_gram78_left.bind (run row17503Orientation.signs 13 0x53a861945183a341a041403164a991a4a98484a14381a0818031) = box17503_14_gram79_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x53a861945183a341a041403164a991a4a98484a14381a0818031 box17503_14_gram79_run0_eq (box17503_14_gram79_run8_eq)

private def box17503_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram79_run8 0 0 1 10 (15741129565987) false).map Grid.toRows)
private def box17503_14_gram79_left : Option (Grid 11) := box17503_14_gram79_leftRows.map Grid.ofRows
private theorem box17503_14_gram79_left_eq : splitChild? row17503Orientation.signs box17503_14_gram79_run8 0 0 1 10 (15741129565987) false = box17503_14_gram79_left := by decide +kernel

private def box17503_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram79_run8 0 0 1 10 (15741129565987) true).map Grid.toRows)
private def box17503_14_gram79_right : Option (Grid 11) := box17503_14_gram79_rightRows.map Grid.ofRows
private theorem box17503_14_gram79_right_eq : splitChild? row17503Orientation.signs box17503_14_gram79_run8 0 0 1 10 (15741129565987) true = box17503_14_gram79_right := by decide +kernel

private def box17503_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram79_left.bind (run row17503Orientation.signs 8 0xa2717261a25121305120321061a921a950a8a697927697a491a4a984a084518397a184a174a172a140a1a941a041))).map Grid.toRows)
private def box17503_14_gram80_run0 : Option (Grid 11) := box17503_14_gram80_run0Rows.map Grid.ofRows
private theorem box17503_14_gram80_run0_eq : (box17503_14_gram79_left.bind (run row17503Orientation.signs 8 0xa2717261a25121305120321061a921a950a8a697927697a491a4a984a084518397a184a174a172a140a1a941a041)) = box17503_14_gram80_run0 := by decide +kernel

private def box17503_14_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram80_run0.bind (run row17503Orientation.signs 8 0xa2717261a25121305120321061a921a950a8a697927697a491a4a984a084))).map Grid.toRows)
private def box17503_14_gram80_run8 : Option (Grid 11) := box17503_14_gram80_run8Rows.map Grid.ofRows
private theorem box17503_14_gram80_run8_eq : (box17503_14_gram80_run0.bind (run row17503Orientation.signs 8 0xa2717261a25121305120321061a921a950a8a697927697a491a4a984a084)) = box17503_14_gram80_run8 := by decide +kernel

private def box17503_14_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram80_run8.bind (run row17503Orientation.signs 7 0xa2717261a25121305120321061a9))).map Grid.toRows)
private def box17503_14_gram80_run16 : Option (Grid 11) := box17503_14_gram80_run16Rows.map Grid.ofRows
private theorem box17503_14_gram80_run16_eq : (box17503_14_gram80_run8.bind (run row17503Orientation.signs 7 0xa2717261a25121305120321061a9)) = box17503_14_gram80_run16 := by decide +kernel

private theorem box17503_14_gram80_run : box17503_14_gram79_left.bind (run row17503Orientation.signs 23 0xa2717261a25121305120321061a921a950a8a697927697a491a4a984a084518397a184a174a172a140a1a941a041) = box17503_14_gram80_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa2717261a25121305120321061a921a950a8a697927697a491a4a984a084518397a184a174a172a140a1a941a041 box17503_14_gram80_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa2717261a25121305120321061a921a950a8a697927697a491a4a984a084 box17503_14_gram80_run8_eq (box17503_14_gram80_run16_eq))

def box17503_14_gram80 : Tree 11 := .close 23 0xa2717261a25121305120321061a921a950a8a697927697a491a4a984a084518397a184a174a172a140a1a941a041
private theorem box17503_14_gram80_checked : box17503_14_gram80.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram79_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram80_run (by decide +kernel)

private def box17503_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram79_right.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a950a8a697a98497a184a1a081))).map Grid.toRows)
private def box17503_14_gram81_run0 : Option (Grid 11) := box17503_14_gram81_run0Rows.map Grid.ofRows
private theorem box17503_14_gram81_run0_eq : (box17503_14_gram79_right.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a950a8a697a98497a184a1a081)) = box17503_14_gram81_run0 := by decide +kernel

private def box17503_14_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram81_run0.bind (run row17503Orientation.signs 4 0x605265a160a1a671))).map Grid.toRows)
private def box17503_14_gram81_run8 : Option (Grid 11) := box17503_14_gram81_run8Rows.map Grid.ofRows
private theorem box17503_14_gram81_run8_eq : (box17503_14_gram81_run0.bind (run row17503Orientation.signs 4 0x605265a160a1a671)) = box17503_14_gram81_run8 := by decide +kernel

private theorem box17503_14_gram81_run : box17503_14_gram79_right.bind (run row17503Orientation.signs 12 0x605265a160a1a671512061a950a8a697a98497a184a1a081) = box17503_14_gram81_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x605265a160a1a671512061a950a8a697a98497a184a1a081 box17503_14_gram81_run0_eq (box17503_14_gram81_run8_eq)

def box17503_14_gram81 : Tree 11 := .close 12 0x605265a160a1a671512061a950a8a697a98497a184a1a081
private theorem box17503_14_gram81_checked : box17503_14_gram81.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram79_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram81_run (by decide +kernel)

def box17503_14_gram79 : Tree 11 := .split 13 0x53a861945183a341a041403164a991a4a98484a14381a0818031 1 10 (15741129565987) box17503_14_gram80 box17503_14_gram81
private theorem box17503_14_gram79_checked : box17503_14_gram79.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram78_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram79_run box17503_14_gram79_left_eq box17503_14_gram79_right_eq box17503_14_gram80_checked box17503_14_gram81_checked

private def box17503_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram78_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_14_gram82_run0 : Option (Grid 11) := box17503_14_gram82_run0Rows.map Grid.ofRows
private theorem box17503_14_gram82_run0_eq : (box17503_14_gram78_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_14_gram82_run0 := by decide +kernel

private theorem box17503_14_gram82_run : box17503_14_gram78_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_14_gram82_run0 :=
  box17503_14_gram82_run0_eq

def box17503_14_gram82 : Tree 11 := .close 2 0xa0848431
private theorem box17503_14_gram82_checked : box17503_14_gram82.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram78_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram82_run (by decide +kernel)

def box17503_14_gram78 : Tree 11 := .split 1 0x84a1 1 8 (176708850399454) box17503_14_gram79 box17503_14_gram82
private theorem box17503_14_gram78_checked : box17503_14_gram78.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram77_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram78_run box17503_14_gram78_left_eq box17503_14_gram78_right_eq box17503_14_gram79_checked box17503_14_gram82_checked

private theorem box17503_14_gram83_run : box17503_14_gram77_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram77_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram77_right

private def box17503_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram77_right 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram83_left : Option (Grid 11) := box17503_14_gram83_leftRows.map Grid.ofRows
private theorem box17503_14_gram83_left_eq : splitChild? row17503Orientation.signs box17503_14_gram77_right 0 0 1 8 (176708850399454) false = box17503_14_gram83_left := by decide +kernel

private def box17503_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram77_right 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram83_right : Option (Grid 11) := box17503_14_gram83_rightRows.map Grid.ofRows
private theorem box17503_14_gram83_right_eq : splitChild? row17503Orientation.signs box17503_14_gram77_right 0 0 1 8 (176708850399454) true = box17503_14_gram83_right := by decide +kernel

private def box17503_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram83_left.bind (run row17503Orientation.signs 6 0x5183904153a8a34143818031))).map Grid.toRows)
private def box17503_14_gram84_run0 : Option (Grid 11) := box17503_14_gram84_run0Rows.map Grid.ofRows
private theorem box17503_14_gram84_run0_eq : (box17503_14_gram83_left.bind (run row17503Orientation.signs 6 0x5183904153a8a34143818031)) = box17503_14_gram84_run0 := by decide +kernel

private theorem box17503_14_gram84_run : box17503_14_gram83_left.bind (run row17503Orientation.signs 6 0x5183904153a8a34143818031) = box17503_14_gram84_run0 :=
  box17503_14_gram84_run0_eq

private def box17503_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram84_run0 0 0 1 10 (15741129565987) false).map Grid.toRows)
private def box17503_14_gram84_left : Option (Grid 11) := box17503_14_gram84_leftRows.map Grid.ofRows
private theorem box17503_14_gram84_left_eq : splitChild? row17503Orientation.signs box17503_14_gram84_run0 0 0 1 10 (15741129565987) false = box17503_14_gram84_left := by decide +kernel

private def box17503_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram84_run0 0 0 1 10 (15741129565987) true).map Grid.toRows)
private def box17503_14_gram84_right : Option (Grid 11) := box17503_14_gram84_rightRows.map Grid.ofRows
private theorem box17503_14_gram84_right_eq : splitChild? row17503Orientation.signs box17503_14_gram84_run0 0 0 1 10 (15741129565987) true = box17503_14_gram84_right := by decide +kernel

private def box17503_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram84_left.bind (run row17503Orientation.signs 8 0x905295a192a190a1a251a021502121305120321021a950a89276a07372a1a251a04140315187708397a187a1a9419031a9849384918487a375a184a1a381))).map Grid.toRows)
private def box17503_14_gram85_run0 : Option (Grid 11) := box17503_14_gram85_run0Rows.map Grid.ofRows
private theorem box17503_14_gram85_run0_eq : (box17503_14_gram84_left.bind (run row17503Orientation.signs 8 0x905295a192a190a1a251a021502121305120321021a950a89276a07372a1a251a04140315187708397a187a1a9419031a9849384918487a375a184a1a381)) = box17503_14_gram85_run0 := by decide +kernel

private def box17503_14_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram85_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a1a251a021502121305120321021a950a89276a07372a1a251a04140315187708397a187a1a941))).map Grid.toRows)
private def box17503_14_gram85_run8 : Option (Grid 11) := box17503_14_gram85_run8Rows.map Grid.ofRows
private theorem box17503_14_gram85_run8_eq : (box17503_14_gram85_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a1a251a021502121305120321021a950a89276a07372a1a251a04140315187708397a187a1a941)) = box17503_14_gram85_run8 := by decide +kernel

private def box17503_14_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram85_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a1a251a021502121305120321021a950a89276a07372a1))).map Grid.toRows)
private def box17503_14_gram85_run16 : Option (Grid 11) := box17503_14_gram85_run16Rows.map Grid.ofRows
private theorem box17503_14_gram85_run16_eq : (box17503_14_gram85_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a1a251a021502121305120321021a950a89276a07372a1)) = box17503_14_gram85_run16 := by decide +kernel

private def box17503_14_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram85_run16.bind (run row17503Orientation.signs 7 0x905295a192a190a1a251a0215021))).map Grid.toRows)
private def box17503_14_gram85_run24 : Option (Grid 11) := box17503_14_gram85_run24Rows.map Grid.ofRows
private theorem box17503_14_gram85_run24_eq : (box17503_14_gram85_run16.bind (run row17503Orientation.signs 7 0x905295a192a190a1a251a0215021)) = box17503_14_gram85_run24 := by decide +kernel

private theorem box17503_14_gram85_run : box17503_14_gram84_left.bind (run row17503Orientation.signs 31 0x905295a192a190a1a251a021502121305120321021a950a89276a07372a1a251a04140315187708397a187a1a9419031a9849384918487a375a184a1a381) = box17503_14_gram85_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x905295a192a190a1a251a021502121305120321021a950a89276a07372a1a251a04140315187708397a187a1a9419031a9849384918487a375a184a1a381 box17503_14_gram85_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x905295a192a190a1a251a021502121305120321021a950a89276a07372a1a251a04140315187708397a187a1a941 box17503_14_gram85_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x905295a192a190a1a251a021502121305120321021a950a89276a07372a1 box17503_14_gram85_run16_eq (box17503_14_gram85_run24_eq)))

def box17503_14_gram85 : Tree 11 := .close 31 0x905295a192a190a1a251a021502121305120321021a950a89276a07372a1a251a04140315187708397a187a1a9419031a9849384918487a375a184a1a381
private theorem box17503_14_gram85_checked : box17503_14_gram85.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram84_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram85_run (by decide +kernel)

private def box17503_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram84_right.bind (run row17503Orientation.signs 8 0x512050a8a041403197a14381a984918484a1a081))).map Grid.toRows)
private def box17503_14_gram86_run0 : Option (Grid 11) := box17503_14_gram86_run0Rows.map Grid.ofRows
private theorem box17503_14_gram86_run0_eq : (box17503_14_gram84_right.bind (run row17503Orientation.signs 8 0x512050a8a041403197a14381a984918484a1a081)) = box17503_14_gram86_run0 := by decide +kernel

private def box17503_14_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram86_run0.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_14_gram86_run8 : Option (Grid 11) := box17503_14_gram86_run8Rows.map Grid.ofRows
private theorem box17503_14_gram86_run8_eq : (box17503_14_gram86_run0.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_14_gram86_run8 := by decide +kernel

private theorem box17503_14_gram86_run : box17503_14_gram84_right.bind (run row17503Orientation.signs 10 0x512050a8a041403197a14381a984918484a1a081) = box17503_14_gram86_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x512050a8a041403197a14381a984918484a1a081 box17503_14_gram86_run0_eq (box17503_14_gram86_run8_eq)

private def box17503_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram86_run8 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram86_left : Option (Grid 11) := box17503_14_gram86_leftRows.map Grid.ofRows
private theorem box17503_14_gram86_left_eq : splitChild? row17503Orientation.signs box17503_14_gram86_run8 0 0 8 10 (-163680793849423) false = box17503_14_gram86_left := by decide +kernel

private def box17503_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram86_run8 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram86_right : Option (Grid 11) := box17503_14_gram86_rightRows.map Grid.ofRows
private theorem box17503_14_gram86_right_eq : splitChild? row17503Orientation.signs box17503_14_gram86_run8 0 0 8 10 (-163680793849423) true = box17503_14_gram86_right := by decide +kernel

private def box17503_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram86_left.bind (run row17503Orientation.signs 8 0x8051512021a9927672a1a251a98051a897a190a1512050a8a984918484a1a081))).map Grid.toRows)
private def box17503_14_gram87_run0 : Option (Grid 11) := box17503_14_gram87_run0Rows.map Grid.ofRows
private theorem box17503_14_gram87_run0_eq : (box17503_14_gram86_left.bind (run row17503Orientation.signs 8 0x8051512021a9927672a1a251a98051a897a190a1512050a8a984918484a1a081)) = box17503_14_gram87_run0 := by decide +kernel

private def box17503_14_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram87_run0.bind (run row17503Orientation.signs 8 0x8051512021a9927672a1a251a98051a8))).map Grid.toRows)
private def box17503_14_gram87_run8 : Option (Grid 11) := box17503_14_gram87_run8Rows.map Grid.ofRows
private theorem box17503_14_gram87_run8_eq : (box17503_14_gram87_run0.bind (run row17503Orientation.signs 8 0x8051512021a9927672a1a251a98051a8)) = box17503_14_gram87_run8 := by decide +kernel

private theorem box17503_14_gram87_run : box17503_14_gram86_left.bind (run row17503Orientation.signs 16 0x8051512021a9927672a1a251a98051a897a190a1512050a8a984918484a1a081) = box17503_14_gram87_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8051512021a9927672a1a251a98051a897a190a1512050a8a984918484a1a081 box17503_14_gram87_run0_eq (box17503_14_gram87_run8_eq)

def box17503_14_gram87 : Tree 11 := .close 16 0x8051512021a9927672a1a251a98051a897a190a1512050a8a984918484a1a081
private theorem box17503_14_gram87_checked : box17503_14_gram87.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram86_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram87_run (by decide +kernel)

private def box17503_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram86_right.bind (run row17503Orientation.signs 8 0x729692a172a1a25121305120321021a950a85187927687a175a172a1a25151a887a3a381))).map Grid.toRows)
private def box17503_14_gram88_run0 : Option (Grid 11) := box17503_14_gram88_run0Rows.map Grid.ofRows
private theorem box17503_14_gram88_run0_eq : (box17503_14_gram86_right.bind (run row17503Orientation.signs 8 0x729692a172a1a25121305120321021a950a85187927687a175a172a1a25151a887a3a381)) = box17503_14_gram88_run0 := by decide +kernel

private def box17503_14_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram88_run0.bind (run row17503Orientation.signs 8 0x729692a172a1a25121305120321021a950a85187))).map Grid.toRows)
private def box17503_14_gram88_run8 : Option (Grid 11) := box17503_14_gram88_run8Rows.map Grid.ofRows
private theorem box17503_14_gram88_run8_eq : (box17503_14_gram88_run0.bind (run row17503Orientation.signs 8 0x729692a172a1a25121305120321021a950a85187)) = box17503_14_gram88_run8 := by decide +kernel

private def box17503_14_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram88_run8.bind (run row17503Orientation.signs 2 0x729692a1))).map Grid.toRows)
private def box17503_14_gram88_run16 : Option (Grid 11) := box17503_14_gram88_run16Rows.map Grid.ofRows
private theorem box17503_14_gram88_run16_eq : (box17503_14_gram88_run8.bind (run row17503Orientation.signs 2 0x729692a1)) = box17503_14_gram88_run16 := by decide +kernel

private theorem box17503_14_gram88_run : box17503_14_gram86_right.bind (run row17503Orientation.signs 18 0x729692a172a1a25121305120321021a950a85187927687a175a172a1a25151a887a3a381) = box17503_14_gram88_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x729692a172a1a25121305120321021a950a85187927687a175a172a1a25151a887a3a381 box17503_14_gram88_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x729692a172a1a25121305120321021a950a85187 box17503_14_gram88_run8_eq (box17503_14_gram88_run16_eq))

def box17503_14_gram88 : Tree 11 := .close 18 0x729692a172a1a25121305120321021a950a85187927687a175a172a1a25151a887a3a381
private theorem box17503_14_gram88_checked : box17503_14_gram88.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram86_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram88_run (by decide +kernel)

def box17503_14_gram86 : Tree 11 := .split 10 0x512050a8a041403197a14381a984918484a1a081 8 10 (-163680793849423) box17503_14_gram87 box17503_14_gram88
private theorem box17503_14_gram86_checked : box17503_14_gram86.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram84_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram86_run box17503_14_gram86_left_eq box17503_14_gram86_right_eq box17503_14_gram87_checked box17503_14_gram88_checked

def box17503_14_gram84 : Tree 11 := .split 6 0x5183904153a8a34143818031 1 10 (15741129565987) box17503_14_gram85 box17503_14_gram86
private theorem box17503_14_gram84_checked : box17503_14_gram84.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram83_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram84_run box17503_14_gram84_left_eq box17503_14_gram84_right_eq box17503_14_gram85_checked box17503_14_gram86_checked

private def box17503_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram83_right.bind (run row17503Orientation.signs 7 0x403191a4a98484a14381a0818431))).map Grid.toRows)
private def box17503_14_gram89_run0 : Option (Grid 11) := box17503_14_gram89_run0Rows.map Grid.ofRows
private theorem box17503_14_gram89_run0_eq : (box17503_14_gram83_right.bind (run row17503Orientation.signs 7 0x403191a4a98484a14381a0818431)) = box17503_14_gram89_run0 := by decide +kernel

private theorem box17503_14_gram89_run : box17503_14_gram83_right.bind (run row17503Orientation.signs 7 0x403191a4a98484a14381a0818431) = box17503_14_gram89_run0 :=
  box17503_14_gram89_run0_eq

private def box17503_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram89_run0 0 0 1 10 (15741129565987) false).map Grid.toRows)
private def box17503_14_gram89_left : Option (Grid 11) := box17503_14_gram89_leftRows.map Grid.ofRows
private theorem box17503_14_gram89_left_eq : splitChild? row17503Orientation.signs box17503_14_gram89_run0 0 0 1 10 (15741129565987) false = box17503_14_gram89_left := by decide +kernel

private def box17503_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram89_run0 0 0 1 10 (15741129565987) true).map Grid.toRows)
private def box17503_14_gram89_right : Option (Grid 11) := box17503_14_gram89_rightRows.map Grid.ofRows
private theorem box17503_14_gram89_right_eq : splitChild? row17503Orientation.signs box17503_14_gram89_run0 0 0 1 10 (15741129565987) true = box17503_14_gram89_right := by decide +kernel

private def box17503_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram89_left.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a951a850a861a7a69791a4a98497a184a1a941a041))).map Grid.toRows)
private def box17503_14_gram90_run0 : Option (Grid 11) := box17503_14_gram90_run0Rows.map Grid.ofRows
private theorem box17503_14_gram90_run0_eq : (box17503_14_gram89_left.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a951a850a861a7a69791a4a98497a184a1a941a041)) = box17503_14_gram90_run0 := by decide +kernel

private def box17503_14_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram90_run0.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a951a850a8))).map Grid.toRows)
private def box17503_14_gram90_run8 : Option (Grid 11) := box17503_14_gram90_run8Rows.map Grid.ofRows
private theorem box17503_14_gram90_run8_eq : (box17503_14_gram90_run0.bind (run row17503Orientation.signs 8 0x605265a160a1a671512061a951a850a8)) = box17503_14_gram90_run8 := by decide +kernel

private theorem box17503_14_gram90_run : box17503_14_gram89_left.bind (run row17503Orientation.signs 16 0x605265a160a1a671512061a951a850a861a7a69791a4a98497a184a1a941a041) = box17503_14_gram90_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x605265a160a1a671512061a951a850a861a7a69791a4a98497a184a1a941a041 box17503_14_gram90_run0_eq (box17503_14_gram90_run8_eq)

def box17503_14_gram90 : Tree 11 := .close 16 0x605265a160a1a671512061a951a850a861a7a69791a4a98497a184a1a941a041
private theorem box17503_14_gram90_checked : box17503_14_gram90.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram89_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram90_run (by decide +kernel)

private def box17503_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram89_right.bind (run row17503Orientation.signs 7 0xa041403197a14381a98484a1a081))).map Grid.toRows)
private def box17503_14_gram91_run0 : Option (Grid 11) := box17503_14_gram91_run0Rows.map Grid.ofRows
private theorem box17503_14_gram91_run0_eq : (box17503_14_gram89_right.bind (run row17503Orientation.signs 7 0xa041403197a14381a98484a1a081)) = box17503_14_gram91_run0 := by decide +kernel

private theorem box17503_14_gram91_run : box17503_14_gram89_right.bind (run row17503Orientation.signs 7 0xa041403197a14381a98484a1a081) = box17503_14_gram91_run0 :=
  box17503_14_gram91_run0_eq

private def box17503_14_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram91_run0 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram91_left : Option (Grid 11) := box17503_14_gram91_leftRows.map Grid.ofRows
private theorem box17503_14_gram91_left_eq : splitChild? row17503Orientation.signs box17503_14_gram91_run0 0 0 8 10 (-163680793849423) false = box17503_14_gram91_left := by decide +kernel

private def box17503_14_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram91_run0 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram91_right : Option (Grid 11) := box17503_14_gram91_rightRows.map Grid.ofRows
private theorem box17503_14_gram91_right_eq : splitChild? row17503Orientation.signs box17503_14_gram91_run0 0 0 8 10 (-163680793849423) true = box17503_14_gram91_right := by decide +kernel

private def box17503_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram91_left.bind (run row17503Orientation.signs 1 0xa084))).map Grid.toRows)
private def box17503_14_gram92_run0 : Option (Grid 11) := box17503_14_gram92_run0Rows.map Grid.ofRows
private theorem box17503_14_gram92_run0_eq : (box17503_14_gram91_left.bind (run row17503Orientation.signs 1 0xa084)) = box17503_14_gram92_run0 := by decide +kernel

private theorem box17503_14_gram92_run : box17503_14_gram91_left.bind (run row17503Orientation.signs 1 0xa084) = box17503_14_gram92_run0 :=
  box17503_14_gram92_run0_eq

def box17503_14_gram92 : Tree 11 := .close 1 0xa084
private theorem box17503_14_gram92_checked : box17503_14_gram92.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram91_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram92_run (by decide +kernel)

private def box17503_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram91_right.bind (run row17503Orientation.signs 8 0x8051512021a9927672a1a25121a051a8a285512050a8))).map Grid.toRows)
private def box17503_14_gram93_run0 : Option (Grid 11) := box17503_14_gram93_run0Rows.map Grid.ofRows
private theorem box17503_14_gram93_run0_eq : (box17503_14_gram91_right.bind (run row17503Orientation.signs 8 0x8051512021a9927672a1a25121a051a8a285512050a8)) = box17503_14_gram93_run0 := by decide +kernel

private def box17503_14_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram93_run0.bind (run row17503Orientation.signs 3 0x8051512021a9))).map Grid.toRows)
private def box17503_14_gram93_run8 : Option (Grid 11) := box17503_14_gram93_run8Rows.map Grid.ofRows
private theorem box17503_14_gram93_run8_eq : (box17503_14_gram93_run0.bind (run row17503Orientation.signs 3 0x8051512021a9)) = box17503_14_gram93_run8 := by decide +kernel

private theorem box17503_14_gram93_run : box17503_14_gram91_right.bind (run row17503Orientation.signs 11 0x8051512021a9927672a1a25121a051a8a285512050a8) = box17503_14_gram93_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x8051512021a9927672a1a25121a051a8a285512050a8 box17503_14_gram93_run0_eq (box17503_14_gram93_run8_eq)

def box17503_14_gram93 : Tree 11 := .close 11 0x8051512021a9927672a1a25121a051a8a285512050a8
private theorem box17503_14_gram93_checked : box17503_14_gram93.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram91_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram93_run (by decide +kernel)

def box17503_14_gram91 : Tree 11 := .split 7 0xa041403197a14381a98484a1a081 8 10 (-163680793849423) box17503_14_gram92 box17503_14_gram93
private theorem box17503_14_gram91_checked : box17503_14_gram91.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram89_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram91_run box17503_14_gram91_left_eq box17503_14_gram91_right_eq box17503_14_gram92_checked box17503_14_gram93_checked

def box17503_14_gram89 : Tree 11 := .split 7 0x403191a4a98484a14381a0818431 1 10 (15741129565987) box17503_14_gram90 box17503_14_gram91
private theorem box17503_14_gram89_checked : box17503_14_gram89.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram83_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram89_run box17503_14_gram89_left_eq box17503_14_gram89_right_eq box17503_14_gram90_checked box17503_14_gram91_checked

def box17503_14_gram83 : Tree 11 := .split 0 0x0 1 8 (176708850399454) box17503_14_gram84 box17503_14_gram89
private theorem box17503_14_gram83_checked : box17503_14_gram83.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram77_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram83_run box17503_14_gram83_left_eq box17503_14_gram83_right_eq box17503_14_gram84_checked box17503_14_gram89_checked

def box17503_14_gram77 : Tree 11 := .split 0 0x0 8 10 (-176009099206376) box17503_14_gram78 box17503_14_gram83
private theorem box17503_14_gram77_checked : box17503_14_gram77.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram76_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram77_run box17503_14_gram77_left_eq box17503_14_gram77_right_eq box17503_14_gram78_checked box17503_14_gram83_checked

private def box17503_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram76_right.bind (run row17503Orientation.signs 3 0x904140314381))).map Grid.toRows)
private def box17503_14_gram94_run0 : Option (Grid 11) := box17503_14_gram94_run0Rows.map Grid.ofRows
private theorem box17503_14_gram94_run0_eq : (box17503_14_gram76_right.bind (run row17503Orientation.signs 3 0x904140314381)) = box17503_14_gram94_run0 := by decide +kernel

private theorem box17503_14_gram94_run : box17503_14_gram76_right.bind (run row17503Orientation.signs 3 0x904140314381) = box17503_14_gram94_run0 :=
  box17503_14_gram94_run0_eq

private def box17503_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram94_run0 0 0 8 10 (-176009099206376) false).map Grid.toRows)
private def box17503_14_gram94_left : Option (Grid 11) := box17503_14_gram94_leftRows.map Grid.ofRows
private theorem box17503_14_gram94_left_eq : splitChild? row17503Orientation.signs box17503_14_gram94_run0 0 0 8 10 (-176009099206376) false = box17503_14_gram94_left := by decide +kernel

private def box17503_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram94_run0 0 0 8 10 (-176009099206376) true).map Grid.toRows)
private def box17503_14_gram94_right : Option (Grid 11) := box17503_14_gram94_rightRows.map Grid.ofRows
private theorem box17503_14_gram94_right_eq : splitChild? row17503Orientation.signs box17503_14_gram94_run0 0 0 8 10 (-176009099206376) true = box17503_14_gram94_right := by decide +kernel

private def box17503_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram94_left.bind (run row17503Orientation.signs 8 0x90a1a0414031438191a8a98487a184a1a081))).map Grid.toRows)
private def box17503_14_gram95_run0 : Option (Grid 11) := box17503_14_gram95_run0Rows.map Grid.ofRows
private theorem box17503_14_gram95_run0_eq : (box17503_14_gram94_left.bind (run row17503Orientation.signs 8 0x90a1a0414031438191a8a98487a184a1a081)) = box17503_14_gram95_run0 := by decide +kernel

private def box17503_14_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram95_run0.bind (run row17503Orientation.signs 1 0x90a1))).map Grid.toRows)
private def box17503_14_gram95_run8 : Option (Grid 11) := box17503_14_gram95_run8Rows.map Grid.ofRows
private theorem box17503_14_gram95_run8_eq : (box17503_14_gram95_run0.bind (run row17503Orientation.signs 1 0x90a1)) = box17503_14_gram95_run8 := by decide +kernel

private theorem box17503_14_gram95_run : box17503_14_gram94_left.bind (run row17503Orientation.signs 9 0x90a1a0414031438191a8a98487a184a1a081) = box17503_14_gram95_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x90a1a0414031438191a8a98487a184a1a081 box17503_14_gram95_run0_eq (box17503_14_gram95_run8_eq)

private def box17503_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram95_run8 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram95_left : Option (Grid 11) := box17503_14_gram95_leftRows.map Grid.ofRows
private theorem box17503_14_gram95_left_eq : splitChild? row17503Orientation.signs box17503_14_gram95_run8 0 0 1 8 (176708850399454) false = box17503_14_gram95_left := by decide +kernel

private def box17503_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram95_run8 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram95_right : Option (Grid 11) := box17503_14_gram95_rightRows.map Grid.ofRows
private theorem box17503_14_gram95_right_eq : splitChild? row17503Orientation.signs box17503_14_gram95_run8 0 0 1 8 (176708850399454) true = box17503_14_gram95_right := by decide +kernel

private def box17503_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram95_left.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a28586a192a18761a26161a0a980862061a982a5a671a26161a960a990a1a671a98061a990a1a67121a0a98061a9a697619497a190a1a0414031a98064a990a14381a0414031a98084a14381a08190818031))).map Grid.toRows)
private def box17503_14_gram96_run0 : Option (Grid 11) := box17503_14_gram96_run0Rows.map Grid.ofRows
private theorem box17503_14_gram96_run0_eq : (box17503_14_gram95_left.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a28586a192a18761a26161a0a980862061a982a5a671a26161a960a990a1a671a98061a990a1a67121a0a98061a9a697619497a190a1a0414031a98064a990a14381a0414031a98084a14381a08190818031)) = box17503_14_gram96_run0 := by decide +kernel

private def box17503_14_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram96_run0.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a28586a192a18761a26161a0a980862061a982a5a671a26161a960a990a1a671a98061a990a1a67121a0a98061a9a697619497a190a1a0414031a98064a990a14381))).map Grid.toRows)
private def box17503_14_gram96_run8 : Option (Grid 11) := box17503_14_gram96_run8Rows.map Grid.ofRows
private theorem box17503_14_gram96_run8_eq : (box17503_14_gram96_run0.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a28586a192a18761a26161a0a980862061a982a5a671a26161a960a990a1a671a98061a990a1a67121a0a98061a9a697619497a190a1a0414031a98064a990a14381)) = box17503_14_gram96_run8 := by decide +kernel

private def box17503_14_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram96_run8.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a28586a192a18761a26161a0a980862061a982a5a671a26161a960a990a1a671a98061a990a1a67121a0a98061a9a6976194))).map Grid.toRows)
private def box17503_14_gram96_run16 : Option (Grid 11) := box17503_14_gram96_run16Rows.map Grid.ofRows
private theorem box17503_14_gram96_run16_eq : (box17503_14_gram96_run8.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a28586a192a18761a26161a0a980862061a982a5a671a26161a960a990a1a671a98061a990a1a67121a0a98061a9a6976194)) = box17503_14_gram96_run16 := by decide +kernel

private def box17503_14_gram96_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram96_run16.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a28586a192a18761a26161a0a980862061a982a5a671a26161a960a990a1a671a980))).map Grid.toRows)
private def box17503_14_gram96_run24 : Option (Grid 11) := box17503_14_gram96_run24Rows.map Grid.ofRows
private theorem box17503_14_gram96_run24_eq : (box17503_14_gram96_run16.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a28586a192a18761a26161a0a980862061a982a5a671a26161a960a990a1a671a980)) = box17503_14_gram96_run24 := by decide +kernel

private def box17503_14_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram96_run24.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a28586a192a18761a26161a0a980862061a9))).map Grid.toRows)
private def box17503_14_gram96_run32 : Option (Grid 11) := box17503_14_gram96_run32Rows.map Grid.ofRows
private theorem box17503_14_gram96_run32_eq : (box17503_14_gram96_run24.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a28586a192a18761a26161a0a980862061a9)) = box17503_14_gram96_run32 := by decide +kernel

private def box17503_14_gram96_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram96_run32.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a285))).map Grid.toRows)
private def box17503_14_gram96_run40 : Option (Grid 11) := box17503_14_gram96_run40Rows.map Grid.ofRows
private theorem box17503_14_gram96_run40_eq : (box17503_14_gram96_run32.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a285)) = box17503_14_gram96_run40 := by decide +kernel

private theorem box17503_14_gram96_run : box17503_14_gram95_left.bind (run row17503Orientation.signs 48 0x321032a82198a3878296928682a5a28586a192a18761a26161a0a980862061a982a5a671a26161a960a990a1a671a98061a990a1a67121a0a98061a9a697619497a190a1a0414031a98064a990a14381a0414031a98084a14381a08190818031) = box17503_14_gram96_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x321032a82198a3878296928682a5a28586a192a18761a26161a0a980862061a982a5a671a26161a960a990a1a671a98061a990a1a67121a0a98061a9a697619497a190a1a0414031a98064a990a14381a0414031a98084a14381a08190818031 box17503_14_gram96_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x321032a82198a3878296928682a5a28586a192a18761a26161a0a980862061a982a5a671a26161a960a990a1a671a98061a990a1a67121a0a98061a9a697619497a190a1a0414031a98064a990a14381 box17503_14_gram96_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x321032a82198a3878296928682a5a28586a192a18761a26161a0a980862061a982a5a671a26161a960a990a1a671a98061a990a1a67121a0a98061a9a6976194 box17503_14_gram96_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a82198a3878296928682a5a28586a192a18761a26161a0a980862061a982a5a671a26161a960a990a1a671a980 box17503_14_gram96_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a82198a3878296928682a5a28586a192a18761a26161a0a980862061a9 box17503_14_gram96_run32_eq (box17503_14_gram96_run40_eq)))))

def box17503_14_gram96 : Tree 11 := .close 48 0x321032a82198a3878296928682a5a28586a192a18761a26161a0a980862061a982a5a671a26161a960a990a1a671a98061a990a1a67121a0a98061a9a697619497a190a1a0414031a98064a990a14381a0414031a98084a14381a08190818031
private theorem box17503_14_gram96_checked : box17503_14_gram96.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram95_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram96_run (by decide +kernel)

private def box17503_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram95_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_14_gram97_run0 : Option (Grid 11) := box17503_14_gram97_run0Rows.map Grid.ofRows
private theorem box17503_14_gram97_run0_eq : (box17503_14_gram95_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_14_gram97_run0 := by decide +kernel

private theorem box17503_14_gram97_run : box17503_14_gram95_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_14_gram97_run0 :=
  box17503_14_gram97_run0_eq

def box17503_14_gram97 : Tree 11 := .close 2 0xa0848431
private theorem box17503_14_gram97_checked : box17503_14_gram97.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram97_run (by decide +kernel)

def box17503_14_gram95 : Tree 11 := .split 9 0x90a1a0414031438191a8a98487a184a1a081 1 8 (176708850399454) box17503_14_gram96 box17503_14_gram97
private theorem box17503_14_gram95_checked : box17503_14_gram95.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram94_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram95_run box17503_14_gram95_left_eq box17503_14_gram95_right_eq box17503_14_gram96_checked box17503_14_gram97_checked

private def box17503_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram94_right.bind (run row17503Orientation.signs 2 0xa28582a5))).map Grid.toRows)
private def box17503_14_gram98_run0 : Option (Grid 11) := box17503_14_gram98_run0Rows.map Grid.ofRows
private theorem box17503_14_gram98_run0_eq : (box17503_14_gram94_right.bind (run row17503Orientation.signs 2 0xa28582a5)) = box17503_14_gram98_run0 := by decide +kernel

private theorem box17503_14_gram98_run : box17503_14_gram94_right.bind (run row17503Orientation.signs 2 0xa28582a5) = box17503_14_gram98_run0 :=
  box17503_14_gram98_run0_eq

private def box17503_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram98_run0 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram98_left : Option (Grid 11) := box17503_14_gram98_leftRows.map Grid.ofRows
private theorem box17503_14_gram98_left_eq : splitChild? row17503Orientation.signs box17503_14_gram98_run0 0 0 1 8 (176708850399454) false = box17503_14_gram98_left := by decide +kernel

private def box17503_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram98_run0 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram98_right : Option (Grid 11) := box17503_14_gram98_rightRows.map Grid.ofRows
private theorem box17503_14_gram98_right_eq : splitChild? row17503Orientation.signs box17503_14_gram98_run0 0 0 1 8 (176708850399454) true = box17503_14_gram98_right := by decide +kernel

private def box17503_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram98_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_14_gram99_run0 : Option (Grid 11) := box17503_14_gram99_run0Rows.map Grid.ofRows
private theorem box17503_14_gram99_run0_eq : (box17503_14_gram98_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_14_gram99_run0 := by decide +kernel

private theorem box17503_14_gram99_run : box17503_14_gram98_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_14_gram99_run0 :=
  box17503_14_gram99_run0_eq

private def box17503_14_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram99_run0 0 0 1 10 (40397740279893) false).map Grid.toRows)
private def box17503_14_gram99_left : Option (Grid 11) := box17503_14_gram99_leftRows.map Grid.ofRows
private theorem box17503_14_gram99_left_eq : splitChild? row17503Orientation.signs box17503_14_gram99_run0 0 0 1 10 (40397740279893) false = box17503_14_gram99_left := by decide +kernel

private def box17503_14_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram99_run0 0 0 1 10 (40397740279893) true).map Grid.toRows)
private def box17503_14_gram99_right : Option (Grid 11) := box17503_14_gram99_rightRows.map Grid.ofRows
private theorem box17503_14_gram99_right_eq : splitChild? row17503Orientation.signs box17503_14_gram99_run0 0 0 1 10 (40397740279893) true = box17503_14_gram99_right := by decide +kernel

private def box17503_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram99_left.bind (run row17503Orientation.signs 8 0xa98097a190a1a98090a1a980a0414031438190419031918484a140a1))).map Grid.toRows)
private def box17503_14_gram100_run0 : Option (Grid 11) := box17503_14_gram100_run0Rows.map Grid.ofRows
private theorem box17503_14_gram100_run0_eq : (box17503_14_gram99_left.bind (run row17503Orientation.signs 8 0xa98097a190a1a98090a1a980a0414031438190419031918484a140a1)) = box17503_14_gram100_run0 := by decide +kernel

private def box17503_14_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram100_run0.bind (run row17503Orientation.signs 6 0xa98097a190a1a98090a1a980))).map Grid.toRows)
private def box17503_14_gram100_run8 : Option (Grid 11) := box17503_14_gram100_run8Rows.map Grid.ofRows
private theorem box17503_14_gram100_run8_eq : (box17503_14_gram100_run0.bind (run row17503Orientation.signs 6 0xa98097a190a1a98090a1a980)) = box17503_14_gram100_run8 := by decide +kernel

private theorem box17503_14_gram100_run : box17503_14_gram99_left.bind (run row17503Orientation.signs 14 0xa98097a190a1a98090a1a980a0414031438190419031918484a140a1) = box17503_14_gram100_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa98097a190a1a98090a1a980a0414031438190419031918484a140a1 box17503_14_gram100_run0_eq (box17503_14_gram100_run8_eq)

private def box17503_14_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram100_run8 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram100_left : Option (Grid 11) := box17503_14_gram100_leftRows.map Grid.ofRows
private theorem box17503_14_gram100_left_eq : splitChild? row17503Orientation.signs box17503_14_gram100_run8 0 0 8 10 (-163680793849423) false = box17503_14_gram100_left := by decide +kernel

private def box17503_14_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram100_run8 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram100_right : Option (Grid 11) := box17503_14_gram100_rightRows.map Grid.ofRows
private theorem box17503_14_gram100_right_eq : splitChild? row17503Orientation.signs box17503_14_gram100_run8 0 0 8 10 (-163680793849423) true = box17503_14_gram100_right := by decide +kernel

private def box17503_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram100_left.bind (run row17503Orientation.signs 8 0x752121305120321021a97296927692a172a1a25121a0a98097a175a190a1a251a98051a890a1a980512050a8a081))).map Grid.toRows)
private def box17503_14_gram101_run0 : Option (Grid 11) := box17503_14_gram101_run0Rows.map Grid.ofRows
private theorem box17503_14_gram101_run0_eq : (box17503_14_gram100_left.bind (run row17503Orientation.signs 8 0x752121305120321021a97296927692a172a1a25121a0a98097a175a190a1a251a98051a890a1a980512050a8a081)) = box17503_14_gram101_run0 := by decide +kernel

private def box17503_14_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram101_run0.bind (run row17503Orientation.signs 8 0x752121305120321021a97296927692a172a1a25121a0a98097a175a190a1))).map Grid.toRows)
private def box17503_14_gram101_run8 : Option (Grid 11) := box17503_14_gram101_run8Rows.map Grid.ofRows
private theorem box17503_14_gram101_run8_eq : (box17503_14_gram101_run0.bind (run row17503Orientation.signs 8 0x752121305120321021a97296927692a172a1a25121a0a98097a175a190a1)) = box17503_14_gram101_run8 := by decide +kernel

private def box17503_14_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram101_run8.bind (run row17503Orientation.signs 7 0x752121305120321021a972969276))).map Grid.toRows)
private def box17503_14_gram101_run16 : Option (Grid 11) := box17503_14_gram101_run16Rows.map Grid.ofRows
private theorem box17503_14_gram101_run16_eq : (box17503_14_gram101_run8.bind (run row17503Orientation.signs 7 0x752121305120321021a972969276)) = box17503_14_gram101_run16 := by decide +kernel

private theorem box17503_14_gram101_run : box17503_14_gram100_left.bind (run row17503Orientation.signs 23 0x752121305120321021a97296927692a172a1a25121a0a98097a175a190a1a251a98051a890a1a980512050a8a081) = box17503_14_gram101_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x752121305120321021a97296927692a172a1a25121a0a98097a175a190a1a251a98051a890a1a980512050a8a081 box17503_14_gram101_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x752121305120321021a97296927692a172a1a25121a0a98097a175a190a1 box17503_14_gram101_run8_eq (box17503_14_gram101_run16_eq))

def box17503_14_gram101 : Tree 11 := .close 23 0x752121305120321021a97296927692a172a1a25121a0a98097a175a190a1a251a98051a890a1a980512050a8a081
private theorem box17503_14_gram101_checked : box17503_14_gram101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram100_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram101_run (by decide +kernel)

private def box17503_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram100_right.bind (run row17503Orientation.signs 8 0x905295a192a190a1a251a921a0215021a98021305120321021a99276905292a172a1a25121a0927672a1a25151a8512095a850a8))).map Grid.toRows)
private def box17503_14_gram102_run0 : Option (Grid 11) := box17503_14_gram102_run0Rows.map Grid.ofRows
private theorem box17503_14_gram102_run0_eq : (box17503_14_gram100_right.bind (run row17503Orientation.signs 8 0x905295a192a190a1a251a921a0215021a98021305120321021a99276905292a172a1a25121a0927672a1a25151a8512095a850a8)) = box17503_14_gram102_run0 := by decide +kernel

private def box17503_14_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram102_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a1a251a921a0215021a98021305120321021a99276905292a172a1a251))).map Grid.toRows)
private def box17503_14_gram102_run8 : Option (Grid 11) := box17503_14_gram102_run8Rows.map Grid.ofRows
private theorem box17503_14_gram102_run8_eq : (box17503_14_gram102_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a1a251a921a0215021a98021305120321021a99276905292a172a1a251)) = box17503_14_gram102_run8 := by decide +kernel

private def box17503_14_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram102_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a1a251a921a0215021a9802130))).map Grid.toRows)
private def box17503_14_gram102_run16 : Option (Grid 11) := box17503_14_gram102_run16Rows.map Grid.ofRows
private theorem box17503_14_gram102_run16_eq : (box17503_14_gram102_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a1a251a921a0215021a9802130)) = box17503_14_gram102_run16 := by decide +kernel

private def box17503_14_gram102_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram102_run16.bind (run row17503Orientation.signs 2 0x905295a1))).map Grid.toRows)
private def box17503_14_gram102_run24 : Option (Grid 11) := box17503_14_gram102_run24Rows.map Grid.ofRows
private theorem box17503_14_gram102_run24_eq : (box17503_14_gram102_run16.bind (run row17503Orientation.signs 2 0x905295a1)) = box17503_14_gram102_run24 := by decide +kernel

private theorem box17503_14_gram102_run : box17503_14_gram100_right.bind (run row17503Orientation.signs 26 0x905295a192a190a1a251a921a0215021a98021305120321021a99276905292a172a1a25121a0927672a1a25151a8512095a850a8) = box17503_14_gram102_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x905295a192a190a1a251a921a0215021a98021305120321021a99276905292a172a1a25121a0927672a1a25151a8512095a850a8 box17503_14_gram102_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x905295a192a190a1a251a921a0215021a98021305120321021a99276905292a172a1a251 box17503_14_gram102_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x905295a192a190a1a251a921a0215021a9802130 box17503_14_gram102_run16_eq (box17503_14_gram102_run24_eq)))

def box17503_14_gram102 : Tree 11 := .close 26 0x905295a192a190a1a251a921a0215021a98021305120321021a99276905292a172a1a25121a0927672a1a25151a8512095a850a8
private theorem box17503_14_gram102_checked : box17503_14_gram102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram100_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram102_run (by decide +kernel)

def box17503_14_gram100 : Tree 11 := .split 14 0xa98097a190a1a98090a1a980a0414031438190419031918484a140a1 8 10 (-163680793849423) box17503_14_gram101 box17503_14_gram102
private theorem box17503_14_gram100_checked : box17503_14_gram100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram99_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram100_run box17503_14_gram100_left_eq box17503_14_gram100_right_eq box17503_14_gram101_checked box17503_14_gram102_checked

private def box17503_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram99_right.bind (run row17503Orientation.signs 7 0xa04140314381918484a1a981a081))).map Grid.toRows)
private def box17503_14_gram103_run0 : Option (Grid 11) := box17503_14_gram103_run0Rows.map Grid.ofRows
private theorem box17503_14_gram103_run0_eq : (box17503_14_gram99_right.bind (run row17503Orientation.signs 7 0xa04140314381918484a1a981a081)) = box17503_14_gram103_run0 := by decide +kernel

private theorem box17503_14_gram103_run : box17503_14_gram99_right.bind (run row17503Orientation.signs 7 0xa04140314381918484a1a981a081) = box17503_14_gram103_run0 :=
  box17503_14_gram103_run0_eq

private def box17503_14_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram103_run0 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram103_left : Option (Grid 11) := box17503_14_gram103_leftRows.map Grid.ofRows
private theorem box17503_14_gram103_left_eq : splitChild? row17503Orientation.signs box17503_14_gram103_run0 0 0 8 10 (-163680793849423) false = box17503_14_gram103_left := by decide +kernel

private def box17503_14_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram103_run0 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram103_right : Option (Grid 11) := box17503_14_gram103_rightRows.map Grid.ofRows
private theorem box17503_14_gram103_right_eq : splitChild? row17503Orientation.signs box17503_14_gram103_run0 0 0 8 10 (-163680793849423) true = box17503_14_gram103_right := by decide +kernel

private def box17503_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram103_left.bind (run row17503Orientation.signs 3 0x512050a8a081))).map Grid.toRows)
private def box17503_14_gram104_run0 : Option (Grid 11) := box17503_14_gram104_run0Rows.map Grid.ofRows
private theorem box17503_14_gram104_run0_eq : (box17503_14_gram103_left.bind (run row17503Orientation.signs 3 0x512050a8a081)) = box17503_14_gram104_run0 := by decide +kernel

private theorem box17503_14_gram104_run : box17503_14_gram103_left.bind (run row17503Orientation.signs 3 0x512050a8a081) = box17503_14_gram104_run0 :=
  box17503_14_gram104_run0_eq

private def box17503_14_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram104_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram104_left : Option (Grid 11) := box17503_14_gram104_leftRows.map Grid.ofRows
private theorem box17503_14_gram104_left_eq : splitChild? row17503Orientation.signs box17503_14_gram104_run0 0 0 1 8 (164730420639040) false = box17503_14_gram104_left := by decide +kernel

private def box17503_14_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram104_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram104_right : Option (Grid 11) := box17503_14_gram104_rightRows.map Grid.ofRows
private theorem box17503_14_gram104_right_eq : splitChild? row17503Orientation.signs box17503_14_gram104_run0 0 0 1 8 (164730420639040) true = box17503_14_gram104_right := by decide +kernel

private def box17503_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram104_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8918484a190a1a0818031))).map Grid.toRows)
private def box17503_14_gram105_run0 : Option (Grid 11) := box17503_14_gram105_run0Rows.map Grid.ofRows
private theorem box17503_14_gram105_run0_eq : (box17503_14_gram104_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8918484a190a1a0818031)) = box17503_14_gram105_run0 := by decide +kernel

private def box17503_14_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram105_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a251))).map Grid.toRows)
private def box17503_14_gram105_run8 : Option (Grid 11) := box17503_14_gram105_run8Rows.map Grid.ofRows
private theorem box17503_14_gram105_run8_eq : (box17503_14_gram105_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a251)) = box17503_14_gram105_run8 := by decide +kernel

private theorem box17503_14_gram105_run : box17503_14_gram104_left.bind (run row17503Orientation.signs 13 0x927697a192a172a1a25121a0a98051a8918484a190a1a0818031) = box17503_14_gram105_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a172a1a25121a0a98051a8918484a190a1a0818031 box17503_14_gram105_run0_eq (box17503_14_gram105_run8_eq)

def box17503_14_gram105 : Tree 11 := .close 13 0x927697a192a172a1a25121a0a98051a8918484a190a1a0818031
private theorem box17503_14_gram105_checked : box17503_14_gram105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram104_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram105_run (by decide +kernel)

private def box17503_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram104_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a980512051a850a89184908484a190a1a08184318031))).map Grid.toRows)
private def box17503_14_gram106_run0 : Option (Grid 11) := box17503_14_gram106_run0Rows.map Grid.ofRows
private theorem box17503_14_gram106_run0_eq : (box17503_14_gram104_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a980512051a850a89184908484a190a1a08184318031)) = box17503_14_gram106_run0 := by decide +kernel

private def box17503_14_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram106_run0.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a980512051a8))).map Grid.toRows)
private def box17503_14_gram106_run8 : Option (Grid 11) := box17503_14_gram106_run8Rows.map Grid.ofRows
private theorem box17503_14_gram106_run8_eq : (box17503_14_gram106_run0.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a980512051a8)) = box17503_14_gram106_run8 := by decide +kernel

private def box17503_14_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram106_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_14_gram106_run16 : Option (Grid 11) := box17503_14_gram106_run16Rows.map Grid.ofRows
private theorem box17503_14_gram106_run16_eq : (box17503_14_gram106_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_14_gram106_run16 := by decide +kernel

private theorem box17503_14_gram106_run : box17503_14_gram104_right.bind (run row17503Orientation.signs 17 0x21a7729697a192a1a25121a0a980512051a850a89184908484a190a1a08184318031) = box17503_14_gram106_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a7729697a192a1a25121a0a980512051a850a89184908484a190a1a08184318031 box17503_14_gram106_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a7729697a192a1a25121a0a980512051a8 box17503_14_gram106_run8_eq (box17503_14_gram106_run16_eq))

def box17503_14_gram106 : Tree 11 := .close 17 0x21a7729697a192a1a25121a0a980512051a850a89184908484a190a1a08184318031
private theorem box17503_14_gram106_checked : box17503_14_gram106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram104_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram106_run (by decide +kernel)

def box17503_14_gram104 : Tree 11 := .split 3 0x512050a8a081 1 8 (164730420639040) box17503_14_gram105 box17503_14_gram106
private theorem box17503_14_gram104_checked : box17503_14_gram104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram103_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram104_run box17503_14_gram104_left_eq box17503_14_gram104_right_eq box17503_14_gram105_checked box17503_14_gram106_checked

private def box17503_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram103_right.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_14_gram107_run0 : Option (Grid 11) := box17503_14_gram107_run0Rows.map Grid.ofRows
private theorem box17503_14_gram107_run0_eq : (box17503_14_gram103_right.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_14_gram107_run0 := by decide +kernel

private theorem box17503_14_gram107_run : box17503_14_gram103_right.bind (run row17503Orientation.signs 2 0x512050a8) = box17503_14_gram107_run0 :=
  box17503_14_gram107_run0_eq

private def box17503_14_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram107_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram107_left : Option (Grid 11) := box17503_14_gram107_leftRows.map Grid.ofRows
private theorem box17503_14_gram107_left_eq : splitChild? row17503Orientation.signs box17503_14_gram107_run0 0 0 1 8 (164730420639040) false = box17503_14_gram107_left := by decide +kernel

private def box17503_14_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram107_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram107_right : Option (Grid 11) := box17503_14_gram107_rightRows.map Grid.ofRows
private theorem box17503_14_gram107_right_eq : splitChild? row17503Orientation.signs box17503_14_gram107_run0 0 0 1 8 (164730420639040) true = box17503_14_gram107_right := by decide +kernel

private def box17503_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram107_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a597a192a182a172a1a25121a0a98051a8918484a190a1a0818031))).map Grid.toRows)
private def box17503_14_gram108_run0 : Option (Grid 11) := box17503_14_gram108_run0Rows.map Grid.ofRows
private theorem box17503_14_gram108_run0_eq : (box17503_14_gram107_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a597a192a182a172a1a25121a0a98051a8918484a190a1a0818031)) = box17503_14_gram108_run0 := by decide +kernel

private def box17503_14_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram108_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a597a192a182a172a1a251))).map Grid.toRows)
private def box17503_14_gram108_run8 : Option (Grid 11) := box17503_14_gram108_run8Rows.map Grid.ofRows
private theorem box17503_14_gram108_run8_eq : (box17503_14_gram108_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a597a192a182a172a1a251)) = box17503_14_gram108_run8 := by decide +kernel

private def box17503_14_gram108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram108_run8.bind (run row17503Orientation.signs 2 0x219821a7))).map Grid.toRows)
private def box17503_14_gram108_run16 : Option (Grid 11) := box17503_14_gram108_run16Rows.map Grid.ofRows
private theorem box17503_14_gram108_run16_eq : (box17503_14_gram108_run8.bind (run row17503Orientation.signs 2 0x219821a7)) = box17503_14_gram108_run16 := by decide +kernel

private theorem box17503_14_gram108_run : box17503_14_gram107_left.bind (run row17503Orientation.signs 18 0x219821a77296927682a597a192a182a172a1a25121a0a98051a8918484a190a1a0818031) = box17503_14_gram108_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x219821a77296927682a597a192a182a172a1a25121a0a98051a8918484a190a1a0818031 box17503_14_gram108_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x219821a77296927682a597a192a182a172a1a251 box17503_14_gram108_run8_eq (box17503_14_gram108_run16_eq))

def box17503_14_gram108 : Tree 11 := .close 18 0x219821a77296927682a597a192a182a172a1a25121a0a98051a8918484a190a1a0818031
private theorem box17503_14_gram108_checked : box17503_14_gram108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram107_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram108_run (by decide +kernel)

private def box17503_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram107_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a89184908484a190a140a1a08184318031))).map Grid.toRows)
private def box17503_14_gram109_run0 : Option (Grid 11) := box17503_14_gram109_run0Rows.map Grid.ofRows
private theorem box17503_14_gram109_run0_eq : (box17503_14_gram107_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a89184908484a190a140a1a08184318031)) = box17503_14_gram109_run0 := by decide +kernel

private def box17503_14_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram109_run0.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a8))).map Grid.toRows)
private def box17503_14_gram109_run8 : Option (Grid 11) := box17503_14_gram109_run8Rows.map Grid.ofRows
private theorem box17503_14_gram109_run8_eq : (box17503_14_gram109_run0.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a98051a8)) = box17503_14_gram109_run8 := by decide +kernel

private theorem box17503_14_gram109_run : box17503_14_gram107_right.bind (run row17503Orientation.signs 16 0x21a7729697a192a1a25121a0a98051a89184908484a190a140a1a08184318031) = box17503_14_gram109_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a7729697a192a1a25121a0a98051a89184908484a190a140a1a08184318031 box17503_14_gram109_run0_eq (box17503_14_gram109_run8_eq)

def box17503_14_gram109 : Tree 11 := .close 16 0x21a7729697a192a1a25121a0a98051a89184908484a190a140a1a08184318031
private theorem box17503_14_gram109_checked : box17503_14_gram109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram107_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram109_run (by decide +kernel)

def box17503_14_gram107 : Tree 11 := .split 2 0x512050a8 1 8 (164730420639040) box17503_14_gram108 box17503_14_gram109
private theorem box17503_14_gram107_checked : box17503_14_gram107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram103_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram107_run box17503_14_gram107_left_eq box17503_14_gram107_right_eq box17503_14_gram108_checked box17503_14_gram109_checked

def box17503_14_gram103 : Tree 11 := .split 7 0xa04140314381918484a1a981a081 8 10 (-163680793849423) box17503_14_gram104 box17503_14_gram107
private theorem box17503_14_gram103_checked : box17503_14_gram103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram99_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram103_run box17503_14_gram103_left_eq box17503_14_gram103_right_eq box17503_14_gram104_checked box17503_14_gram107_checked

def box17503_14_gram99 : Tree 11 := .split 2 0xa0818031 1 10 (40397740279893) box17503_14_gram100 box17503_14_gram103
private theorem box17503_14_gram99_checked : box17503_14_gram99.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram98_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram99_run box17503_14_gram99_left_eq box17503_14_gram99_right_eq box17503_14_gram100_checked box17503_14_gram103_checked

private def box17503_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram98_right.bind (run row17503Orientation.signs 8 0xa0414031a9804381a04191a884a1a08184318031))).map Grid.toRows)
private def box17503_14_gram110_run0 : Option (Grid 11) := box17503_14_gram110_run0Rows.map Grid.ofRows
private theorem box17503_14_gram110_run0_eq : (box17503_14_gram98_right.bind (run row17503Orientation.signs 8 0xa0414031a9804381a04191a884a1a08184318031)) = box17503_14_gram110_run0 := by decide +kernel

private def box17503_14_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram110_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_14_gram110_run8 : Option (Grid 11) := box17503_14_gram110_run8Rows.map Grid.ofRows
private theorem box17503_14_gram110_run8_eq : (box17503_14_gram110_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_14_gram110_run8 := by decide +kernel

private theorem box17503_14_gram110_run : box17503_14_gram98_right.bind (run row17503Orientation.signs 10 0xa0414031a9804381a04191a884a1a08184318031) = box17503_14_gram110_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa0414031a9804381a04191a884a1a08184318031 box17503_14_gram110_run0_eq (box17503_14_gram110_run8_eq)

private def box17503_14_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram110_run8 0 0 1 10 (40397740279893) false).map Grid.toRows)
private def box17503_14_gram110_left : Option (Grid 11) := box17503_14_gram110_leftRows.map Grid.ofRows
private theorem box17503_14_gram110_left_eq : splitChild? row17503Orientation.signs box17503_14_gram110_run8 0 0 1 10 (40397740279893) false = box17503_14_gram110_left := by decide +kernel

private def box17503_14_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram110_run8 0 0 1 10 (40397740279893) true).map Grid.toRows)
private def box17503_14_gram110_right : Option (Grid 11) := box17503_14_gram110_rightRows.map Grid.ofRows
private theorem box17503_14_gram110_right_eq : splitChild? row17503Orientation.signs box17503_14_gram110_run8 0 0 1 10 (40397740279893) true = box17503_14_gram110_right := by decide +kernel

private def box17503_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram110_left.bind (run row17503Orientation.signs 8 0x82a0a28082a5a052a271729692a121a0a28582a5a271a0414031729697a192a1438121a050a8a984918484a1a041))).map Grid.toRows)
private def box17503_14_gram111_run0 : Option (Grid 11) := box17503_14_gram111_run0Rows.map Grid.ofRows
private theorem box17503_14_gram111_run0_eq : (box17503_14_gram110_left.bind (run row17503Orientation.signs 8 0x82a0a28082a5a052a271729692a121a0a28582a5a271a0414031729697a192a1438121a050a8a984918484a1a041)) = box17503_14_gram111_run0 := by decide +kernel

private def box17503_14_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram111_run0.bind (run row17503Orientation.signs 8 0x82a0a28082a5a052a271729692a121a0a28582a5a271a0414031729697a1))).map Grid.toRows)
private def box17503_14_gram111_run8 : Option (Grid 11) := box17503_14_gram111_run8Rows.map Grid.ofRows
private theorem box17503_14_gram111_run8_eq : (box17503_14_gram111_run0.bind (run row17503Orientation.signs 8 0x82a0a28082a5a052a271729692a121a0a28582a5a271a0414031729697a1)) = box17503_14_gram111_run8 := by decide +kernel

private def box17503_14_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram111_run8.bind (run row17503Orientation.signs 7 0x82a0a28082a5a052a271729692a1))).map Grid.toRows)
private def box17503_14_gram111_run16 : Option (Grid 11) := box17503_14_gram111_run16Rows.map Grid.ofRows
private theorem box17503_14_gram111_run16_eq : (box17503_14_gram111_run8.bind (run row17503Orientation.signs 7 0x82a0a28082a5a052a271729692a1)) = box17503_14_gram111_run16 := by decide +kernel

private theorem box17503_14_gram111_run : box17503_14_gram110_left.bind (run row17503Orientation.signs 23 0x82a0a28082a5a052a271729692a121a0a28582a5a271a0414031729697a192a1438121a050a8a984918484a1a041) = box17503_14_gram111_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x82a0a28082a5a052a271729692a121a0a28582a5a271a0414031729697a192a1438121a050a8a984918484a1a041 box17503_14_gram111_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x82a0a28082a5a052a271729692a121a0a28582a5a271a0414031729697a1 box17503_14_gram111_run8_eq (box17503_14_gram111_run16_eq))

def box17503_14_gram111 : Tree 11 := .close 23 0x82a0a28082a5a052a271729692a121a0a28582a5a271a0414031729697a192a1438121a050a8a984918484a1a041
private theorem box17503_14_gram111_checked : box17503_14_gram111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram110_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram111_run (by decide +kernel)

private def box17503_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram110_right.bind (run row17503Orientation.signs 8 0xa421a280428082a5a052a271a0414031729697a192a1438142a021a0a98091a850a8908484a190a140a1a081))).map Grid.toRows)
private def box17503_14_gram112_run0 : Option (Grid 11) := box17503_14_gram112_run0Rows.map Grid.ofRows
private theorem box17503_14_gram112_run0_eq : (box17503_14_gram110_right.bind (run row17503Orientation.signs 8 0xa421a280428082a5a052a271a0414031729697a192a1438142a021a0a98091a850a8908484a190a140a1a081)) = box17503_14_gram112_run0 := by decide +kernel

private def box17503_14_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram112_run0.bind (run row17503Orientation.signs 8 0xa421a280428082a5a052a271a0414031729697a192a1438142a021a0))).map Grid.toRows)
private def box17503_14_gram112_run8 : Option (Grid 11) := box17503_14_gram112_run8Rows.map Grid.ofRows
private theorem box17503_14_gram112_run8_eq : (box17503_14_gram112_run0.bind (run row17503Orientation.signs 8 0xa421a280428082a5a052a271a0414031729697a192a1438142a021a0)) = box17503_14_gram112_run8 := by decide +kernel

private def box17503_14_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram112_run8.bind (run row17503Orientation.signs 6 0xa421a280428082a5a052a271))).map Grid.toRows)
private def box17503_14_gram112_run16 : Option (Grid 11) := box17503_14_gram112_run16Rows.map Grid.ofRows
private theorem box17503_14_gram112_run16_eq : (box17503_14_gram112_run8.bind (run row17503Orientation.signs 6 0xa421a280428082a5a052a271)) = box17503_14_gram112_run16 := by decide +kernel

private theorem box17503_14_gram112_run : box17503_14_gram110_right.bind (run row17503Orientation.signs 22 0xa421a280428082a5a052a271a0414031729697a192a1438142a021a0a98091a850a8908484a190a140a1a081) = box17503_14_gram112_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa421a280428082a5a052a271a0414031729697a192a1438142a021a0a98091a850a8908484a190a140a1a081 box17503_14_gram112_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa421a280428082a5a052a271a0414031729697a192a1438142a021a0 box17503_14_gram112_run8_eq (box17503_14_gram112_run16_eq))

def box17503_14_gram112 : Tree 11 := .close 22 0xa421a280428082a5a052a271a0414031729697a192a1438142a021a0a98091a850a8908484a190a140a1a081
private theorem box17503_14_gram112_checked : box17503_14_gram112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram110_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram112_run (by decide +kernel)

def box17503_14_gram110 : Tree 11 := .split 10 0xa0414031a9804381a04191a884a1a08184318031 1 10 (40397740279893) box17503_14_gram111 box17503_14_gram112
private theorem box17503_14_gram110_checked : box17503_14_gram110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram98_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram110_run box17503_14_gram110_left_eq box17503_14_gram110_right_eq box17503_14_gram111_checked box17503_14_gram112_checked

def box17503_14_gram98 : Tree 11 := .split 2 0xa28582a5 1 8 (176708850399454) box17503_14_gram99 box17503_14_gram110
private theorem box17503_14_gram98_checked : box17503_14_gram98.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram94_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram98_run box17503_14_gram98_left_eq box17503_14_gram98_right_eq box17503_14_gram99_checked box17503_14_gram110_checked

def box17503_14_gram94 : Tree 11 := .split 3 0x904140314381 8 10 (-176009099206376) box17503_14_gram95 box17503_14_gram98
private theorem box17503_14_gram94_checked : box17503_14_gram94.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram76_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram94_run box17503_14_gram94_left_eq box17503_14_gram94_right_eq box17503_14_gram95_checked box17503_14_gram98_checked

def box17503_14_gram76 : Tree 11 := .split 1 0x8431 1 10 (28069434922940) box17503_14_gram77 box17503_14_gram94
theorem box17503_14_gram76_checked : box17503_14_gram76.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram76_run box17503_14_gram76_left_eq box17503_14_gram76_right_eq box17503_14_gram77_checked box17503_14_gram94_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
