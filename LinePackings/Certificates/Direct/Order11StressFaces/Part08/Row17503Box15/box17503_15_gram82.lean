module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram54_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_15_gram82_run0 : Option (Grid 11) := box17503_15_gram82_run0Rows.map Grid.ofRows
private theorem box17503_15_gram82_run0_eq : (box17503_15_gram54_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_15_gram82_run0 := by decide +kernel

private theorem box17503_15_gram82_run : box17503_15_gram54_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_15_gram82_run0 :=
  box17503_15_gram82_run0_eq

private def box17503_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram82_run0 0 0 1 10 (29194608781758) false).map Grid.toRows)
private def box17503_15_gram82_left : Option (Grid 11) := box17503_15_gram82_leftRows.map Grid.ofRows
private theorem box17503_15_gram82_left_eq : splitChild? row17503Orientation.signs box17503_15_gram82_run0 0 0 1 10 (29194608781758) false = box17503_15_gram82_left := by decide +kernel

private def box17503_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram82_run0 0 0 1 10 (29194608781758) true).map Grid.toRows)
private def box17503_15_gram82_right : Option (Grid 11) := box17503_15_gram82_rightRows.map Grid.ofRows
private theorem box17503_15_gram82_right_eq : splitChild? row17503Orientation.signs box17503_15_gram82_run0 0 0 1 10 (29194608781758) true = box17503_15_gram82_right := by decide +kernel

private theorem box17503_15_gram83_run : box17503_15_gram82_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram82_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram82_left

private def box17503_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram82_left 0 0 8 10 (-176538294099918) false).map Grid.toRows)
private def box17503_15_gram83_left : Option (Grid 11) := box17503_15_gram83_leftRows.map Grid.ofRows
private theorem box17503_15_gram83_left_eq : splitChild? row17503Orientation.signs box17503_15_gram82_left 0 0 8 10 (-176538294099918) false = box17503_15_gram83_left := by decide +kernel

private def box17503_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram82_left 0 0 8 10 (-176538294099918) true).map Grid.toRows)
private def box17503_15_gram83_right : Option (Grid 11) := box17503_15_gram83_rightRows.map Grid.ofRows
private theorem box17503_15_gram83_right_eq : splitChild? row17503Orientation.signs box17503_15_gram82_left 0 0 8 10 (-176538294099918) true = box17503_15_gram83_right := by decide +kernel

private def box17503_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram83_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_15_gram84_run0 : Option (Grid 11) := box17503_15_gram84_run0Rows.map Grid.ofRows
private theorem box17503_15_gram84_run0_eq : (box17503_15_gram83_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_15_gram84_run0 := by decide +kernel

private theorem box17503_15_gram84_run : box17503_15_gram83_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_15_gram84_run0 :=
  box17503_15_gram84_run0_eq

private def box17503_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram84_run0 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram84_left : Option (Grid 11) := box17503_15_gram84_leftRows.map Grid.ofRows
private theorem box17503_15_gram84_left_eq : splitChild? row17503Orientation.signs box17503_15_gram84_run0 0 0 1 8 (177226635255925) false = box17503_15_gram84_left := by decide +kernel

private def box17503_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram84_run0 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram84_right : Option (Grid 11) := box17503_15_gram84_rightRows.map Grid.ofRows
private theorem box17503_15_gram84_right_eq : splitChild? row17503Orientation.signs box17503_15_gram84_run0 0 0 1 8 (177226635255925) true = box17503_15_gram84_right := by decide +kernel

private def box17503_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram84_left.bind (run row17503Orientation.signs 8 0xa61061a9a0855062605265a160a1a671512061a950a8a6976194518397a1a041403164a991a4a98484a14381a0818031))).map Grid.toRows)
private def box17503_15_gram85_run0 : Option (Grid 11) := box17503_15_gram85_run0Rows.map Grid.ofRows
private theorem box17503_15_gram85_run0_eq : (box17503_15_gram84_left.bind (run row17503Orientation.signs 8 0xa61061a9a0855062605265a160a1a671512061a950a8a6976194518397a1a041403164a991a4a98484a14381a0818031)) = box17503_15_gram85_run0 := by decide +kernel

private def box17503_15_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram85_run0.bind (run row17503Orientation.signs 8 0xa61061a9a0855062605265a160a1a671512061a950a8a6976194518397a1a041))).map Grid.toRows)
private def box17503_15_gram85_run8 : Option (Grid 11) := box17503_15_gram85_run8Rows.map Grid.ofRows
private theorem box17503_15_gram85_run8_eq : (box17503_15_gram85_run0.bind (run row17503Orientation.signs 8 0xa61061a9a0855062605265a160a1a671512061a950a8a6976194518397a1a041)) = box17503_15_gram85_run8 := by decide +kernel

private def box17503_15_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram85_run8.bind (run row17503Orientation.signs 8 0xa61061a9a0855062605265a160a1a671))).map Grid.toRows)
private def box17503_15_gram85_run16 : Option (Grid 11) := box17503_15_gram85_run16Rows.map Grid.ofRows
private theorem box17503_15_gram85_run16_eq : (box17503_15_gram85_run8.bind (run row17503Orientation.signs 8 0xa61061a9a0855062605265a160a1a671)) = box17503_15_gram85_run16 := by decide +kernel

private theorem box17503_15_gram85_run : box17503_15_gram84_left.bind (run row17503Orientation.signs 24 0xa61061a9a0855062605265a160a1a671512061a950a8a6976194518397a1a041403164a991a4a98484a14381a0818031) = box17503_15_gram85_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa61061a9a0855062605265a160a1a671512061a950a8a6976194518397a1a041403164a991a4a98484a14381a0818031 box17503_15_gram85_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa61061a9a0855062605265a160a1a671512061a950a8a6976194518397a1a041 box17503_15_gram85_run8_eq (box17503_15_gram85_run16_eq))

def box17503_15_gram85 : Tree 11 := .close 24 0xa61061a9a0855062605265a160a1a671512061a950a8a6976194518397a1a041403164a991a4a98484a14381a0818031
private theorem box17503_15_gram85_checked : box17503_15_gram85.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram84_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram85_run (by decide +kernel)

private def box17503_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram84_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_15_gram86_run0 : Option (Grid 11) := box17503_15_gram86_run0Rows.map Grid.ofRows
private theorem box17503_15_gram86_run0_eq : (box17503_15_gram84_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_15_gram86_run0 := by decide +kernel

private theorem box17503_15_gram86_run : box17503_15_gram84_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_15_gram86_run0 :=
  box17503_15_gram86_run0_eq

def box17503_15_gram86 : Tree 11 := .close 2 0xa0848431
private theorem box17503_15_gram86_checked : box17503_15_gram86.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram84_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram86_run (by decide +kernel)

def box17503_15_gram84 : Tree 11 := .split 1 0x84a1 1 8 (177226635255925) box17503_15_gram85 box17503_15_gram86
private theorem box17503_15_gram84_checked : box17503_15_gram84.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram83_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram84_run box17503_15_gram84_left_eq box17503_15_gram84_right_eq box17503_15_gram85_checked box17503_15_gram86_checked

private theorem box17503_15_gram87_run : box17503_15_gram83_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram83_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram83_right

private def box17503_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram83_right 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram87_left : Option (Grid 11) := box17503_15_gram87_leftRows.map Grid.ofRows
private theorem box17503_15_gram87_left_eq : splitChild? row17503Orientation.signs box17503_15_gram83_right 0 0 1 8 (177226635255925) false = box17503_15_gram87_left := by decide +kernel

private def box17503_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram83_right 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram87_right : Option (Grid 11) := box17503_15_gram87_rightRows.map Grid.ofRows
private theorem box17503_15_gram87_right_eq : splitChild? row17503Orientation.signs box17503_15_gram83_right 0 0 1 8 (177226635255925) true = box17503_15_gram87_right := by decide +kernel

private def box17503_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram87_left.bind (run row17503Orientation.signs 8 0x5183a0419041403153a8a34143818031))).map Grid.toRows)
private def box17503_15_gram88_run0 : Option (Grid 11) := box17503_15_gram88_run0Rows.map Grid.ofRows
private theorem box17503_15_gram88_run0_eq : (box17503_15_gram87_left.bind (run row17503Orientation.signs 8 0x5183a0419041403153a8a34143818031)) = box17503_15_gram88_run0 := by decide +kernel

private theorem box17503_15_gram88_run : box17503_15_gram87_left.bind (run row17503Orientation.signs 8 0x5183a0419041403153a8a34143818031) = box17503_15_gram88_run0 :=
  box17503_15_gram88_run0_eq

private def box17503_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram88_run0 0 0 1 10 (16915968338578) false).map Grid.toRows)
private def box17503_15_gram88_left : Option (Grid 11) := box17503_15_gram88_leftRows.map Grid.ofRows
private theorem box17503_15_gram88_left_eq : splitChild? row17503Orientation.signs box17503_15_gram88_run0 0 0 1 10 (16915968338578) false = box17503_15_gram88_left := by decide +kernel

private def box17503_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram88_run0 0 0 1 10 (16915968338578) true).map Grid.toRows)
private def box17503_15_gram88_right : Option (Grid 11) := box17503_15_gram88_rightRows.map Grid.ofRows
private theorem box17503_15_gram88_right_eq : splitChild? row17503Orientation.signs box17503_15_gram88_run0 0 0 1 10 (16915968338578) true = box17503_15_gram88_right := by decide +kernel

private def box17503_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram88_left.bind (run row17503Orientation.signs 8 0x21a7729692a1a2512130321021a95187927675a172a1a25151a8518797a187a1a941a984918487a375a184a1a381))).map Grid.toRows)
private def box17503_15_gram89_run0 : Option (Grid 11) := box17503_15_gram89_run0Rows.map Grid.ofRows
private theorem box17503_15_gram89_run0_eq : (box17503_15_gram88_left.bind (run row17503Orientation.signs 8 0x21a7729692a1a2512130321021a95187927675a172a1a25151a8518797a187a1a941a984918487a375a184a1a381)) = box17503_15_gram89_run0 := by decide +kernel

private def box17503_15_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram89_run0.bind (run row17503Orientation.signs 8 0x21a7729692a1a2512130321021a95187927675a172a1a25151a8518797a1))).map Grid.toRows)
private def box17503_15_gram89_run8 : Option (Grid 11) := box17503_15_gram89_run8Rows.map Grid.ofRows
private theorem box17503_15_gram89_run8_eq : (box17503_15_gram89_run0.bind (run row17503Orientation.signs 8 0x21a7729692a1a2512130321021a95187927675a172a1a25151a8518797a1)) = box17503_15_gram89_run8 := by decide +kernel

private def box17503_15_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram89_run8.bind (run row17503Orientation.signs 7 0x21a7729692a1a2512130321021a9))).map Grid.toRows)
private def box17503_15_gram89_run16 : Option (Grid 11) := box17503_15_gram89_run16Rows.map Grid.ofRows
private theorem box17503_15_gram89_run16_eq : (box17503_15_gram89_run8.bind (run row17503Orientation.signs 7 0x21a7729692a1a2512130321021a9)) = box17503_15_gram89_run16 := by decide +kernel

private theorem box17503_15_gram89_run : box17503_15_gram88_left.bind (run row17503Orientation.signs 23 0x21a7729692a1a2512130321021a95187927675a172a1a25151a8518797a187a1a941a984918487a375a184a1a381) = box17503_15_gram89_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a7729692a1a2512130321021a95187927675a172a1a25151a8518797a187a1a941a984918487a375a184a1a381 box17503_15_gram89_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7729692a1a2512130321021a95187927675a172a1a25151a8518797a1 box17503_15_gram89_run8_eq (box17503_15_gram89_run16_eq))

def box17503_15_gram89 : Tree 11 := .close 23 0x21a7729692a1a2512130321021a95187927675a172a1a25151a8518797a187a1a941a984918487a375a184a1a381
private theorem box17503_15_gram89_checked : box17503_15_gram89.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram88_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram89_run (by decide +kernel)

private def box17503_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram88_right.bind (run row17503Orientation.signs 8 0x512050a8a041403197a190a14381a984918484a1a081))).map Grid.toRows)
private def box17503_15_gram90_run0 : Option (Grid 11) := box17503_15_gram90_run0Rows.map Grid.ofRows
private theorem box17503_15_gram90_run0_eq : (box17503_15_gram88_right.bind (run row17503Orientation.signs 8 0x512050a8a041403197a190a14381a984918484a1a081)) = box17503_15_gram90_run0 := by decide +kernel

private def box17503_15_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram90_run0.bind (run row17503Orientation.signs 3 0x512050a8a041))).map Grid.toRows)
private def box17503_15_gram90_run8 : Option (Grid 11) := box17503_15_gram90_run8Rows.map Grid.ofRows
private theorem box17503_15_gram90_run8_eq : (box17503_15_gram90_run0.bind (run row17503Orientation.signs 3 0x512050a8a041)) = box17503_15_gram90_run8 := by decide +kernel

private theorem box17503_15_gram90_run : box17503_15_gram88_right.bind (run row17503Orientation.signs 11 0x512050a8a041403197a190a14381a984918484a1a081) = box17503_15_gram90_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x512050a8a041403197a190a14381a984918484a1a081 box17503_15_gram90_run0_eq (box17503_15_gram90_run8_eq)

private def box17503_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram90_run8 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram90_left : Option (Grid 11) := box17503_15_gram90_leftRows.map Grid.ofRows
private theorem box17503_15_gram90_left_eq : splitChild? row17503Orientation.signs box17503_15_gram90_run8 0 0 8 10 (-164259653656738) false = box17503_15_gram90_left := by decide +kernel

private def box17503_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram90_run8 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram90_right : Option (Grid 11) := box17503_15_gram90_rightRows.map Grid.ofRows
private theorem box17503_15_gram90_right_eq : splitChild? row17503Orientation.signs box17503_15_gram90_run8 0 0 8 10 (-164259653656738) true = box17503_15_gram90_right := by decide +kernel

private def box17503_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram90_left.bind (run row17503Orientation.signs 8 0xa092a052a25121305120a210321021a9927697a172a1a251a98051a890a1a980512050a8918484a1a081))).map Grid.toRows)
private def box17503_15_gram91_run0 : Option (Grid 11) := box17503_15_gram91_run0Rows.map Grid.ofRows
private theorem box17503_15_gram91_run0_eq : (box17503_15_gram90_left.bind (run row17503Orientation.signs 8 0xa092a052a25121305120a210321021a9927697a172a1a251a98051a890a1a980512050a8918484a1a081)) = box17503_15_gram91_run0 := by decide +kernel

private def box17503_15_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram91_run0.bind (run row17503Orientation.signs 8 0xa092a052a25121305120a210321021a9927697a172a1a251a980))).map Grid.toRows)
private def box17503_15_gram91_run8 : Option (Grid 11) := box17503_15_gram91_run8Rows.map Grid.ofRows
private theorem box17503_15_gram91_run8_eq : (box17503_15_gram91_run0.bind (run row17503Orientation.signs 8 0xa092a052a25121305120a210321021a9927697a172a1a251a980)) = box17503_15_gram91_run8 := by decide +kernel

private def box17503_15_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram91_run8.bind (run row17503Orientation.signs 5 0xa092a052a25121305120))).map Grid.toRows)
private def box17503_15_gram91_run16 : Option (Grid 11) := box17503_15_gram91_run16Rows.map Grid.ofRows
private theorem box17503_15_gram91_run16_eq : (box17503_15_gram91_run8.bind (run row17503Orientation.signs 5 0xa092a052a25121305120)) = box17503_15_gram91_run16 := by decide +kernel

private theorem box17503_15_gram91_run : box17503_15_gram90_left.bind (run row17503Orientation.signs 21 0xa092a052a25121305120a210321021a9927697a172a1a251a98051a890a1a980512050a8918484a1a081) = box17503_15_gram91_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa092a052a25121305120a210321021a9927697a172a1a251a98051a890a1a980512050a8918484a1a081 box17503_15_gram91_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa092a052a25121305120a210321021a9927697a172a1a251a980 box17503_15_gram91_run8_eq (box17503_15_gram91_run16_eq))

def box17503_15_gram91 : Tree 11 := .close 21 0xa092a052a25121305120a210321021a9927697a172a1a251a98051a890a1a980512050a8918484a1a081
private theorem box17503_15_gram91_checked : box17503_15_gram91.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram90_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram91_run (by decide +kernel)

private def box17503_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram90_right.bind (run row17503Orientation.signs 8 0x512021a950a89276a285a0929762905292a172a1a25182312130321021a95187927687a175a172a1a25151a887a3a381))).map Grid.toRows)
private def box17503_15_gram92_run0 : Option (Grid 11) := box17503_15_gram92_run0Rows.map Grid.ofRows
private theorem box17503_15_gram92_run0_eq : (box17503_15_gram90_right.bind (run row17503Orientation.signs 8 0x512021a950a89276a285a0929762905292a172a1a25182312130321021a95187927687a175a172a1a25151a887a3a381)) = box17503_15_gram92_run0 := by decide +kernel

private def box17503_15_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram92_run0.bind (run row17503Orientation.signs 8 0x512021a950a89276a285a0929762905292a172a1a25182312130321021a95187))).map Grid.toRows)
private def box17503_15_gram92_run8 : Option (Grid 11) := box17503_15_gram92_run8Rows.map Grid.ofRows
private theorem box17503_15_gram92_run8_eq : (box17503_15_gram92_run0.bind (run row17503Orientation.signs 8 0x512021a950a89276a285a0929762905292a172a1a25182312130321021a95187)) = box17503_15_gram92_run8 := by decide +kernel

private def box17503_15_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram92_run8.bind (run row17503Orientation.signs 8 0x512021a950a89276a285a09297629052))).map Grid.toRows)
private def box17503_15_gram92_run16 : Option (Grid 11) := box17503_15_gram92_run16Rows.map Grid.ofRows
private theorem box17503_15_gram92_run16_eq : (box17503_15_gram92_run8.bind (run row17503Orientation.signs 8 0x512021a950a89276a285a09297629052)) = box17503_15_gram92_run16 := by decide +kernel

private theorem box17503_15_gram92_run : box17503_15_gram90_right.bind (run row17503Orientation.signs 24 0x512021a950a89276a285a0929762905292a172a1a25182312130321021a95187927687a175a172a1a25151a887a3a381) = box17503_15_gram92_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x512021a950a89276a285a0929762905292a172a1a25182312130321021a95187927687a175a172a1a25151a887a3a381 box17503_15_gram92_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x512021a950a89276a285a0929762905292a172a1a25182312130321021a95187 box17503_15_gram92_run8_eq (box17503_15_gram92_run16_eq))

def box17503_15_gram92 : Tree 11 := .close 24 0x512021a950a89276a285a0929762905292a172a1a25182312130321021a95187927687a175a172a1a25151a887a3a381
private theorem box17503_15_gram92_checked : box17503_15_gram92.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram90_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram92_run (by decide +kernel)

def box17503_15_gram90 : Tree 11 := .split 11 0x512050a8a041403197a190a14381a984918484a1a081 8 10 (-164259653656738) box17503_15_gram91 box17503_15_gram92
private theorem box17503_15_gram90_checked : box17503_15_gram90.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram88_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram90_run box17503_15_gram90_left_eq box17503_15_gram90_right_eq box17503_15_gram91_checked box17503_15_gram92_checked

def box17503_15_gram88 : Tree 11 := .split 8 0x5183a0419041403153a8a34143818031 1 10 (16915968338578) box17503_15_gram89 box17503_15_gram90
private theorem box17503_15_gram88_checked : box17503_15_gram88.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram87_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram88_run box17503_15_gram88_left_eq box17503_15_gram88_right_eq box17503_15_gram89_checked box17503_15_gram90_checked

private def box17503_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram87_right.bind (run row17503Orientation.signs 2 0x43818431))).map Grid.toRows)
private def box17503_15_gram93_run0 : Option (Grid 11) := box17503_15_gram93_run0Rows.map Grid.ofRows
private theorem box17503_15_gram93_run0_eq : (box17503_15_gram87_right.bind (run row17503Orientation.signs 2 0x43818431)) = box17503_15_gram93_run0 := by decide +kernel

private theorem box17503_15_gram93_run : box17503_15_gram87_right.bind (run row17503Orientation.signs 2 0x43818431) = box17503_15_gram93_run0 :=
  box17503_15_gram93_run0_eq

private def box17503_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram93_run0 0 0 1 10 (16915968338578) false).map Grid.toRows)
private def box17503_15_gram93_left : Option (Grid 11) := box17503_15_gram93_leftRows.map Grid.ofRows
private theorem box17503_15_gram93_left_eq : splitChild? row17503Orientation.signs box17503_15_gram93_run0 0 0 1 10 (16915968338578) false = box17503_15_gram93_left := by decide +kernel

private def box17503_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram93_run0 0 0 1 10 (16915968338578) true).map Grid.toRows)
private def box17503_15_gram93_right : Option (Grid 11) := box17503_15_gram93_rightRows.map Grid.ofRows
private theorem box17503_15_gram93_right_eq : splitChild? row17503Orientation.signs box17503_15_gram93_run0 0 0 1 10 (16915968338578) true = box17503_15_gram93_right := by decide +kernel

private def box17503_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram93_left.bind (run row17503Orientation.signs 5 0x84a1843181a4814384a1))).map Grid.toRows)
private def box17503_15_gram94_run0 : Option (Grid 11) := box17503_15_gram94_run0Rows.map Grid.ofRows
private theorem box17503_15_gram94_run0_eq : (box17503_15_gram93_left.bind (run row17503Orientation.signs 5 0x84a1843181a4814384a1)) = box17503_15_gram94_run0 := by decide +kernel

private theorem box17503_15_gram94_run : box17503_15_gram93_left.bind (run row17503Orientation.signs 5 0x84a1843181a4814384a1) = box17503_15_gram94_run0 :=
  box17503_15_gram94_run0_eq

def box17503_15_gram94 : Tree 11 := .close 5 0x84a1843181a4814384a1
private theorem box17503_15_gram94_checked : box17503_15_gram94.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram93_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram94_run (by decide +kernel)

private def box17503_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram93_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_15_gram95_run0 : Option (Grid 11) := box17503_15_gram95_run0Rows.map Grid.ofRows
private theorem box17503_15_gram95_run0_eq : (box17503_15_gram93_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_15_gram95_run0 := by decide +kernel

private theorem box17503_15_gram95_run : box17503_15_gram93_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_15_gram95_run0 :=
  box17503_15_gram95_run0_eq

private def box17503_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram95_run0 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram95_left : Option (Grid 11) := box17503_15_gram95_leftRows.map Grid.ofRows
private theorem box17503_15_gram95_left_eq : splitChild? row17503Orientation.signs box17503_15_gram95_run0 0 0 8 10 (-164259653656738) false = box17503_15_gram95_left := by decide +kernel

private def box17503_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram95_run0 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram95_right : Option (Grid 11) := box17503_15_gram95_rightRows.map Grid.ofRows
private theorem box17503_15_gram95_right_eq : splitChild? row17503Orientation.signs box17503_15_gram95_run0 0 0 8 10 (-164259653656738) true = box17503_15_gram95_right := by decide +kernel

private def box17503_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram95_left.bind (run row17503Orientation.signs 1 0xa084))).map Grid.toRows)
private def box17503_15_gram96_run0 : Option (Grid 11) := box17503_15_gram96_run0Rows.map Grid.ofRows
private theorem box17503_15_gram96_run0_eq : (box17503_15_gram95_left.bind (run row17503Orientation.signs 1 0xa084)) = box17503_15_gram96_run0 := by decide +kernel

private theorem box17503_15_gram96_run : box17503_15_gram95_left.bind (run row17503Orientation.signs 1 0xa084) = box17503_15_gram96_run0 :=
  box17503_15_gram96_run0_eq

def box17503_15_gram96 : Tree 11 := .close 1 0xa084
private theorem box17503_15_gram96_checked : box17503_15_gram96.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram95_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram96_run (by decide +kernel)

private def box17503_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram95_right.bind (run row17503Orientation.signs 8 0x8051512021a950a8927697a172a1a25121a051a8a28591a4a9848143a04180314031512050a882a54381a081a0414031))).map Grid.toRows)
private def box17503_15_gram97_run0 : Option (Grid 11) := box17503_15_gram97_run0Rows.map Grid.ofRows
private theorem box17503_15_gram97_run0_eq : (box17503_15_gram95_right.bind (run row17503Orientation.signs 8 0x8051512021a950a8927697a172a1a25121a051a8a28591a4a9848143a04180314031512050a882a54381a081a0414031)) = box17503_15_gram97_run0 := by decide +kernel

private def box17503_15_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram97_run0.bind (run row17503Orientation.signs 8 0x8051512021a950a8927697a172a1a25121a051a8a28591a4a9848143a0418031))).map Grid.toRows)
private def box17503_15_gram97_run8 : Option (Grid 11) := box17503_15_gram97_run8Rows.map Grid.ofRows
private theorem box17503_15_gram97_run8_eq : (box17503_15_gram97_run0.bind (run row17503Orientation.signs 8 0x8051512021a950a8927697a172a1a25121a051a8a28591a4a9848143a0418031)) = box17503_15_gram97_run8 := by decide +kernel

private def box17503_15_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram97_run8.bind (run row17503Orientation.signs 8 0x8051512021a950a8927697a172a1a251))).map Grid.toRows)
private def box17503_15_gram97_run16 : Option (Grid 11) := box17503_15_gram97_run16Rows.map Grid.ofRows
private theorem box17503_15_gram97_run16_eq : (box17503_15_gram97_run8.bind (run row17503Orientation.signs 8 0x8051512021a950a8927697a172a1a251)) = box17503_15_gram97_run16 := by decide +kernel

private theorem box17503_15_gram97_run : box17503_15_gram95_right.bind (run row17503Orientation.signs 24 0x8051512021a950a8927697a172a1a25121a051a8a28591a4a9848143a04180314031512050a882a54381a081a0414031) = box17503_15_gram97_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8051512021a950a8927697a172a1a25121a051a8a28591a4a9848143a04180314031512050a882a54381a081a0414031 box17503_15_gram97_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8051512021a950a8927697a172a1a25121a051a8a28591a4a9848143a0418031 box17503_15_gram97_run8_eq (box17503_15_gram97_run16_eq))

def box17503_15_gram97 : Tree 11 := .close 24 0x8051512021a950a8927697a172a1a25121a051a8a28591a4a9848143a04180314031512050a882a54381a081a0414031
private theorem box17503_15_gram97_checked : box17503_15_gram97.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram95_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram97_run (by decide +kernel)

def box17503_15_gram95 : Tree 11 := .split 1 0x84a1 8 10 (-164259653656738) box17503_15_gram96 box17503_15_gram97
private theorem box17503_15_gram95_checked : box17503_15_gram95.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram93_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram95_run box17503_15_gram95_left_eq box17503_15_gram95_right_eq box17503_15_gram96_checked box17503_15_gram97_checked

def box17503_15_gram93 : Tree 11 := .split 2 0x43818431 1 10 (16915968338578) box17503_15_gram94 box17503_15_gram95
private theorem box17503_15_gram93_checked : box17503_15_gram93.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram87_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram93_run box17503_15_gram93_left_eq box17503_15_gram93_right_eq box17503_15_gram94_checked box17503_15_gram95_checked

def box17503_15_gram87 : Tree 11 := .split 0 0x0 1 8 (177226635255925) box17503_15_gram88 box17503_15_gram93
private theorem box17503_15_gram87_checked : box17503_15_gram87.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram83_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram87_run box17503_15_gram87_left_eq box17503_15_gram87_right_eq box17503_15_gram88_checked box17503_15_gram93_checked

def box17503_15_gram83 : Tree 11 := .split 0 0x0 8 10 (-176538294099918) box17503_15_gram84 box17503_15_gram87
private theorem box17503_15_gram83_checked : box17503_15_gram83.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram82_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram83_run box17503_15_gram83_left_eq box17503_15_gram83_right_eq box17503_15_gram84_checked box17503_15_gram87_checked

private def box17503_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram82_right.bind (run row17503Orientation.signs 1 0x9041))).map Grid.toRows)
private def box17503_15_gram98_run0 : Option (Grid 11) := box17503_15_gram98_run0Rows.map Grid.ofRows
private theorem box17503_15_gram98_run0_eq : (box17503_15_gram82_right.bind (run row17503Orientation.signs 1 0x9041)) = box17503_15_gram98_run0 := by decide +kernel

private theorem box17503_15_gram98_run : box17503_15_gram82_right.bind (run row17503Orientation.signs 1 0x9041) = box17503_15_gram98_run0 :=
  box17503_15_gram98_run0_eq

private def box17503_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram98_run0 0 0 8 10 (-176538294099918) false).map Grid.toRows)
private def box17503_15_gram98_left : Option (Grid 11) := box17503_15_gram98_leftRows.map Grid.ofRows
private theorem box17503_15_gram98_left_eq : splitChild? row17503Orientation.signs box17503_15_gram98_run0 0 0 8 10 (-176538294099918) false = box17503_15_gram98_left := by decide +kernel

private def box17503_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram98_run0 0 0 8 10 (-176538294099918) true).map Grid.toRows)
private def box17503_15_gram98_right : Option (Grid 11) := box17503_15_gram98_rightRows.map Grid.ofRows
private theorem box17503_15_gram98_right_eq : splitChild? row17503Orientation.signs box17503_15_gram98_run0 0 0 8 10 (-176538294099918) true = box17503_15_gram98_right := by decide +kernel

private def box17503_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram98_left.bind (run row17503Orientation.signs 8 0x90a1a0414031438191a8a98484a1a081))).map Grid.toRows)
private def box17503_15_gram99_run0 : Option (Grid 11) := box17503_15_gram99_run0Rows.map Grid.ofRows
private theorem box17503_15_gram99_run0_eq : (box17503_15_gram98_left.bind (run row17503Orientation.signs 8 0x90a1a0414031438191a8a98484a1a081)) = box17503_15_gram99_run0 := by decide +kernel

private theorem box17503_15_gram99_run : box17503_15_gram98_left.bind (run row17503Orientation.signs 8 0x90a1a0414031438191a8a98484a1a081) = box17503_15_gram99_run0 :=
  box17503_15_gram99_run0_eq

private def box17503_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram99_run0 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram99_left : Option (Grid 11) := box17503_15_gram99_leftRows.map Grid.ofRows
private theorem box17503_15_gram99_left_eq : splitChild? row17503Orientation.signs box17503_15_gram99_run0 0 0 1 8 (177226635255925) false = box17503_15_gram99_left := by decide +kernel

private def box17503_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram99_run0 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram99_right : Option (Grid 11) := box17503_15_gram99_rightRows.map Grid.ofRows
private theorem box17503_15_gram99_right_eq : splitChild? row17503Orientation.signs box17503_15_gram99_run0 0 0 1 8 (177226635255925) true = box17503_15_gram99_right := by decide +kernel

private def box17503_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram99_left.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a28586a192a18761a261a980862061a982a5a671a26161a990a160a1a67161a9a67121a0a98061a9a697619497a190a1a0414031a98064a990a14381a0414031a98084a14381a08190818031))).map Grid.toRows)
private def box17503_15_gram100_run0 : Option (Grid 11) := box17503_15_gram100_run0Rows.map Grid.ofRows
private theorem box17503_15_gram100_run0_eq : (box17503_15_gram99_left.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a28586a192a18761a261a980862061a982a5a671a26161a990a160a1a67161a9a67121a0a98061a9a697619497a190a1a0414031a98064a990a14381a0414031a98084a14381a08190818031)) = box17503_15_gram100_run0 := by decide +kernel

private def box17503_15_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram100_run0.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a28586a192a18761a261a980862061a982a5a671a26161a990a160a1a67161a9a67121a0a98061a9a697619497a190a1a0414031a98064a990a14381))).map Grid.toRows)
private def box17503_15_gram100_run8 : Option (Grid 11) := box17503_15_gram100_run8Rows.map Grid.ofRows
private theorem box17503_15_gram100_run8_eq : (box17503_15_gram100_run0.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a28586a192a18761a261a980862061a982a5a671a26161a990a160a1a67161a9a67121a0a98061a9a697619497a190a1a0414031a98064a990a14381)) = box17503_15_gram100_run8 := by decide +kernel

private def box17503_15_gram100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram100_run8.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a28586a192a18761a261a980862061a982a5a671a26161a990a160a1a67161a9a67121a0a98061a9a6976194))).map Grid.toRows)
private def box17503_15_gram100_run16 : Option (Grid 11) := box17503_15_gram100_run16Rows.map Grid.ofRows
private theorem box17503_15_gram100_run16_eq : (box17503_15_gram100_run8.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a28586a192a18761a261a980862061a982a5a671a26161a990a160a1a67161a9a67121a0a98061a9a6976194)) = box17503_15_gram100_run16 := by decide +kernel

private def box17503_15_gram100_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram100_run16.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a28586a192a18761a261a980862061a982a5a671a26161a990a160a1))).map Grid.toRows)
private def box17503_15_gram100_run24 : Option (Grid 11) := box17503_15_gram100_run24Rows.map Grid.ofRows
private theorem box17503_15_gram100_run24_eq : (box17503_15_gram100_run16.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a28586a192a18761a261a980862061a982a5a671a26161a990a160a1)) = box17503_15_gram100_run24 := by decide +kernel

private def box17503_15_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram100_run24.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a28586a192a18761a261a980))).map Grid.toRows)
private def box17503_15_gram100_run32 : Option (Grid 11) := box17503_15_gram100_run32Rows.map Grid.ofRows
private theorem box17503_15_gram100_run32_eq : (box17503_15_gram100_run24.bind (run row17503Orientation.signs 8 0x321032a82198a3878296928682a5a28586a192a18761a261a980)) = box17503_15_gram100_run32 := by decide +kernel

private def box17503_15_gram100_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram100_run32.bind (run row17503Orientation.signs 5 0x321032a82198a3878296))).map Grid.toRows)
private def box17503_15_gram100_run40 : Option (Grid 11) := box17503_15_gram100_run40Rows.map Grid.ofRows
private theorem box17503_15_gram100_run40_eq : (box17503_15_gram100_run32.bind (run row17503Orientation.signs 5 0x321032a82198a3878296)) = box17503_15_gram100_run40 := by decide +kernel

private theorem box17503_15_gram100_run : box17503_15_gram99_left.bind (run row17503Orientation.signs 45 0x321032a82198a3878296928682a5a28586a192a18761a261a980862061a982a5a671a26161a990a160a1a67161a9a67121a0a98061a9a697619497a190a1a0414031a98064a990a14381a0414031a98084a14381a08190818031) = box17503_15_gram100_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x321032a82198a3878296928682a5a28586a192a18761a261a980862061a982a5a671a26161a990a160a1a67161a9a67121a0a98061a9a697619497a190a1a0414031a98064a990a14381a0414031a98084a14381a08190818031 box17503_15_gram100_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x321032a82198a3878296928682a5a28586a192a18761a261a980862061a982a5a671a26161a990a160a1a67161a9a67121a0a98061a9a697619497a190a1a0414031a98064a990a14381 box17503_15_gram100_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x321032a82198a3878296928682a5a28586a192a18761a261a980862061a982a5a671a26161a990a160a1a67161a9a67121a0a98061a9a6976194 box17503_15_gram100_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a82198a3878296928682a5a28586a192a18761a261a980862061a982a5a671a26161a990a160a1 box17503_15_gram100_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a82198a3878296928682a5a28586a192a18761a261a980 box17503_15_gram100_run32_eq (box17503_15_gram100_run40_eq)))))

def box17503_15_gram100 : Tree 11 := .close 45 0x321032a82198a3878296928682a5a28586a192a18761a261a980862061a982a5a671a26161a990a160a1a67161a9a67121a0a98061a9a697619497a190a1a0414031a98064a990a14381a0414031a98084a14381a08190818031
private theorem box17503_15_gram100_checked : box17503_15_gram100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram99_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram100_run (by decide +kernel)

private def box17503_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram99_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_15_gram101_run0 : Option (Grid 11) := box17503_15_gram101_run0Rows.map Grid.ofRows
private theorem box17503_15_gram101_run0_eq : (box17503_15_gram99_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_15_gram101_run0 := by decide +kernel

private theorem box17503_15_gram101_run : box17503_15_gram99_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_15_gram101_run0 :=
  box17503_15_gram101_run0_eq

def box17503_15_gram101 : Tree 11 := .close 2 0xa0848431
private theorem box17503_15_gram101_checked : box17503_15_gram101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram99_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram101_run (by decide +kernel)

def box17503_15_gram99 : Tree 11 := .split 8 0x90a1a0414031438191a8a98484a1a081 1 8 (177226635255925) box17503_15_gram100 box17503_15_gram101
private theorem box17503_15_gram99_checked : box17503_15_gram99.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram98_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram99_run box17503_15_gram99_left_eq box17503_15_gram99_right_eq box17503_15_gram100_checked box17503_15_gram101_checked

private def box17503_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram98_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram102_run0 : Option (Grid 11) := box17503_15_gram102_run0Rows.map Grid.ofRows
private theorem box17503_15_gram102_run0_eq : (box17503_15_gram98_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram102_run0 := by decide +kernel

private theorem box17503_15_gram102_run : box17503_15_gram98_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_15_gram102_run0 :=
  box17503_15_gram102_run0_eq

private def box17503_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram102_run0 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram102_left : Option (Grid 11) := box17503_15_gram102_leftRows.map Grid.ofRows
private theorem box17503_15_gram102_left_eq : splitChild? row17503Orientation.signs box17503_15_gram102_run0 0 0 1 8 (177226635255925) false = box17503_15_gram102_left := by decide +kernel

private def box17503_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram102_run0 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram102_right : Option (Grid 11) := box17503_15_gram102_rightRows.map Grid.ofRows
private theorem box17503_15_gram102_right_eq : splitChild? row17503Orientation.signs box17503_15_gram102_run0 0 0 1 8 (177226635255925) true = box17503_15_gram102_right := by decide +kernel

private def box17503_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram102_left.bind (run row17503Orientation.signs 6 0x90839381918484a1a0818031))).map Grid.toRows)
private def box17503_15_gram103_run0 : Option (Grid 11) := box17503_15_gram103_run0Rows.map Grid.ofRows
private theorem box17503_15_gram103_run0_eq : (box17503_15_gram102_left.bind (run row17503Orientation.signs 6 0x90839381918484a1a0818031)) = box17503_15_gram103_run0 := by decide +kernel

private theorem box17503_15_gram103_run : box17503_15_gram102_left.bind (run row17503Orientation.signs 6 0x90839381918484a1a0818031) = box17503_15_gram103_run0 :=
  box17503_15_gram103_run0_eq

private def box17503_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram103_run0 0 0 1 10 (41473249224938) false).map Grid.toRows)
private def box17503_15_gram103_left : Option (Grid 11) := box17503_15_gram103_leftRows.map Grid.ofRows
private theorem box17503_15_gram103_left_eq : splitChild? row17503Orientation.signs box17503_15_gram103_run0 0 0 1 10 (41473249224938) false = box17503_15_gram103_left := by decide +kernel

private def box17503_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram103_run0 0 0 1 10 (41473249224938) true).map Grid.toRows)
private def box17503_15_gram103_right : Option (Grid 11) := box17503_15_gram103_rightRows.map Grid.ofRows
private theorem box17503_15_gram103_right_eq : splitChild? row17503Orientation.signs box17503_15_gram103_run0 0 0 1 10 (41473249224938) true = box17503_15_gram103_right := by decide +kernel

private def box17503_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram103_left.bind (run row17503Orientation.signs 8 0xa98097a190a1a98090a1a04140314381a984918484a1))).map Grid.toRows)
private def box17503_15_gram104_run0 : Option (Grid 11) := box17503_15_gram104_run0Rows.map Grid.ofRows
private theorem box17503_15_gram104_run0_eq : (box17503_15_gram103_left.bind (run row17503Orientation.signs 8 0xa98097a190a1a98090a1a04140314381a984918484a1)) = box17503_15_gram104_run0 := by decide +kernel

private def box17503_15_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram104_run0.bind (run row17503Orientation.signs 3 0xa98097a190a1))).map Grid.toRows)
private def box17503_15_gram104_run8 : Option (Grid 11) := box17503_15_gram104_run8Rows.map Grid.ofRows
private theorem box17503_15_gram104_run8_eq : (box17503_15_gram104_run0.bind (run row17503Orientation.signs 3 0xa98097a190a1)) = box17503_15_gram104_run8 := by decide +kernel

private theorem box17503_15_gram104_run : box17503_15_gram103_left.bind (run row17503Orientation.signs 11 0xa98097a190a1a98090a1a04140314381a984918484a1) = box17503_15_gram104_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa98097a190a1a98090a1a04140314381a984918484a1 box17503_15_gram104_run0_eq (box17503_15_gram104_run8_eq)

private def box17503_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram104_run8 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram104_left : Option (Grid 11) := box17503_15_gram104_leftRows.map Grid.ofRows
private theorem box17503_15_gram104_left_eq : splitChild? row17503Orientation.signs box17503_15_gram104_run8 0 0 8 10 (-164259653656738) false = box17503_15_gram104_left := by decide +kernel

private def box17503_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram104_run8 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram104_right : Option (Grid 11) := box17503_15_gram104_rightRows.map Grid.ofRows
private theorem box17503_15_gram104_right_eq : splitChild? row17503Orientation.signs box17503_15_gram104_run8 0 0 8 10 (-164259653656738) true = box17503_15_gram104_right := by decide +kernel

private def box17503_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram104_left.bind (run row17503Orientation.signs 8 0x715275a172a1a25121305120321021a97296927697a192a1a251725121a075a1a251a0414031a98051a890a14381a980512050a8918484a1a081))).map Grid.toRows)
private def box17503_15_gram105_run0 : Option (Grid 11) := box17503_15_gram105_run0Rows.map Grid.ofRows
private theorem box17503_15_gram105_run0_eq : (box17503_15_gram104_left.bind (run row17503Orientation.signs 8 0x715275a172a1a25121305120321021a97296927697a192a1a251725121a075a1a251a0414031a98051a890a14381a980512050a8918484a1a081)) = box17503_15_gram105_run0 := by decide +kernel

private def box17503_15_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram105_run0.bind (run row17503Orientation.signs 8 0x715275a172a1a25121305120321021a97296927697a192a1a251725121a075a1a251a0414031a98051a8))).map Grid.toRows)
private def box17503_15_gram105_run8 : Option (Grid 11) := box17503_15_gram105_run8Rows.map Grid.ofRows
private theorem box17503_15_gram105_run8_eq : (box17503_15_gram105_run0.bind (run row17503Orientation.signs 8 0x715275a172a1a25121305120321021a97296927697a192a1a251725121a075a1a251a0414031a98051a8)) = box17503_15_gram105_run8 := by decide +kernel

private def box17503_15_gram105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram105_run8.bind (run row17503Orientation.signs 8 0x715275a172a1a25121305120321021a97296927697a192a1a251))).map Grid.toRows)
private def box17503_15_gram105_run16 : Option (Grid 11) := box17503_15_gram105_run16Rows.map Grid.ofRows
private theorem box17503_15_gram105_run16_eq : (box17503_15_gram105_run8.bind (run row17503Orientation.signs 8 0x715275a172a1a25121305120321021a97296927697a192a1a251)) = box17503_15_gram105_run16 := by decide +kernel

private def box17503_15_gram105_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram105_run16.bind (run row17503Orientation.signs 5 0x715275a172a1a2512130))).map Grid.toRows)
private def box17503_15_gram105_run24 : Option (Grid 11) := box17503_15_gram105_run24Rows.map Grid.ofRows
private theorem box17503_15_gram105_run24_eq : (box17503_15_gram105_run16.bind (run row17503Orientation.signs 5 0x715275a172a1a2512130)) = box17503_15_gram105_run24 := by decide +kernel

private theorem box17503_15_gram105_run : box17503_15_gram104_left.bind (run row17503Orientation.signs 29 0x715275a172a1a25121305120321021a97296927697a192a1a251725121a075a1a251a0414031a98051a890a14381a980512050a8918484a1a081) = box17503_15_gram105_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x715275a172a1a25121305120321021a97296927697a192a1a251725121a075a1a251a0414031a98051a890a14381a980512050a8918484a1a081 box17503_15_gram105_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x715275a172a1a25121305120321021a97296927697a192a1a251725121a075a1a251a0414031a98051a8 box17503_15_gram105_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x715275a172a1a25121305120321021a97296927697a192a1a251 box17503_15_gram105_run16_eq (box17503_15_gram105_run24_eq)))

def box17503_15_gram105 : Tree 11 := .close 29 0x715275a172a1a25121305120321021a97296927697a192a1a251725121a075a1a251a0414031a98051a890a14381a980512050a8918484a1a081
private theorem box17503_15_gram105_checked : box17503_15_gram105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram104_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram105_run (by decide +kernel)

private def box17503_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram104_right.bind (run row17503Orientation.signs 8 0xa29772969276a285976297a192a172a1a2518231a98021305120321021a972969276905292a172a1a25121a0927672a1a25151a8512095a850a8))).map Grid.toRows)
private def box17503_15_gram106_run0 : Option (Grid 11) := box17503_15_gram106_run0Rows.map Grid.ofRows
private theorem box17503_15_gram106_run0_eq : (box17503_15_gram104_right.bind (run row17503Orientation.signs 8 0xa29772969276a285976297a192a172a1a2518231a98021305120321021a972969276905292a172a1a25121a0927672a1a25151a8512095a850a8)) = box17503_15_gram106_run0 := by decide +kernel

private def box17503_15_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram106_run0.bind (run row17503Orientation.signs 8 0xa29772969276a285976297a192a172a1a2518231a98021305120321021a972969276905292a172a1a251))).map Grid.toRows)
private def box17503_15_gram106_run8 : Option (Grid 11) := box17503_15_gram106_run8Rows.map Grid.ofRows
private theorem box17503_15_gram106_run8_eq : (box17503_15_gram106_run0.bind (run row17503Orientation.signs 8 0xa29772969276a285976297a192a172a1a2518231a98021305120321021a972969276905292a172a1a251)) = box17503_15_gram106_run8 := by decide +kernel

private def box17503_15_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram106_run8.bind (run row17503Orientation.signs 8 0xa29772969276a285976297a192a172a1a2518231a98021305120))).map Grid.toRows)
private def box17503_15_gram106_run16 : Option (Grid 11) := box17503_15_gram106_run16Rows.map Grid.ofRows
private theorem box17503_15_gram106_run16_eq : (box17503_15_gram106_run8.bind (run row17503Orientation.signs 8 0xa29772969276a285976297a192a172a1a2518231a98021305120)) = box17503_15_gram106_run16 := by decide +kernel

private def box17503_15_gram106_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram106_run16.bind (run row17503Orientation.signs 5 0xa29772969276a2859762))).map Grid.toRows)
private def box17503_15_gram106_run24 : Option (Grid 11) := box17503_15_gram106_run24Rows.map Grid.ofRows
private theorem box17503_15_gram106_run24_eq : (box17503_15_gram106_run16.bind (run row17503Orientation.signs 5 0xa29772969276a2859762)) = box17503_15_gram106_run24 := by decide +kernel

private theorem box17503_15_gram106_run : box17503_15_gram104_right.bind (run row17503Orientation.signs 29 0xa29772969276a285976297a192a172a1a2518231a98021305120321021a972969276905292a172a1a25121a0927672a1a25151a8512095a850a8) = box17503_15_gram106_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa29772969276a285976297a192a172a1a2518231a98021305120321021a972969276905292a172a1a25121a0927672a1a25151a8512095a850a8 box17503_15_gram106_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa29772969276a285976297a192a172a1a2518231a98021305120321021a972969276905292a172a1a251 box17503_15_gram106_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa29772969276a285976297a192a172a1a2518231a98021305120 box17503_15_gram106_run16_eq (box17503_15_gram106_run24_eq)))

def box17503_15_gram106 : Tree 11 := .close 29 0xa29772969276a285976297a192a172a1a2518231a98021305120321021a972969276905292a172a1a25121a0927672a1a25151a8512095a850a8
private theorem box17503_15_gram106_checked : box17503_15_gram106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram104_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram106_run (by decide +kernel)

def box17503_15_gram104 : Tree 11 := .split 11 0xa98097a190a1a98090a1a04140314381a984918484a1 8 10 (-164259653656738) box17503_15_gram105 box17503_15_gram106
private theorem box17503_15_gram104_checked : box17503_15_gram104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram103_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram104_run box17503_15_gram104_left_eq box17503_15_gram104_right_eq box17503_15_gram105_checked box17503_15_gram106_checked

private def box17503_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram103_right.bind (run row17503Orientation.signs 5 0xa980a0414031438175a8))).map Grid.toRows)
private def box17503_15_gram107_run0 : Option (Grid 11) := box17503_15_gram107_run0Rows.map Grid.ofRows
private theorem box17503_15_gram107_run0_eq : (box17503_15_gram103_right.bind (run row17503Orientation.signs 5 0xa980a0414031438175a8)) = box17503_15_gram107_run0 := by decide +kernel

private theorem box17503_15_gram107_run : box17503_15_gram103_right.bind (run row17503Orientation.signs 5 0xa980a0414031438175a8) = box17503_15_gram107_run0 :=
  box17503_15_gram107_run0_eq

private def box17503_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram107_run0 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram107_left : Option (Grid 11) := box17503_15_gram107_leftRows.map Grid.ofRows
private theorem box17503_15_gram107_left_eq : splitChild? row17503Orientation.signs box17503_15_gram107_run0 0 0 8 10 (-164259653656738) false = box17503_15_gram107_left := by decide +kernel

private def box17503_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram107_run0 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram107_right : Option (Grid 11) := box17503_15_gram107_rightRows.map Grid.ofRows
private theorem box17503_15_gram107_right_eq : splitChild? row17503Orientation.signs box17503_15_gram107_run0 0 0 8 10 (-164259653656738) true = box17503_15_gram107_right := by decide +kernel

private def box17503_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram107_left.bind (run row17503Orientation.signs 8 0x729697a192a121a0a980512090a1a0414031a98090a1438150a8918484a1a081))).map Grid.toRows)
private def box17503_15_gram108_run0 : Option (Grid 11) := box17503_15_gram108_run0Rows.map Grid.ofRows
private theorem box17503_15_gram108_run0_eq : (box17503_15_gram107_left.bind (run row17503Orientation.signs 8 0x729697a192a121a0a980512090a1a0414031a98090a1438150a8918484a1a081)) = box17503_15_gram108_run0 := by decide +kernel

private def box17503_15_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram108_run0.bind (run row17503Orientation.signs 8 0x729697a192a121a0a980512090a1a041))).map Grid.toRows)
private def box17503_15_gram108_run8 : Option (Grid 11) := box17503_15_gram108_run8Rows.map Grid.ofRows
private theorem box17503_15_gram108_run8_eq : (box17503_15_gram108_run0.bind (run row17503Orientation.signs 8 0x729697a192a121a0a980512090a1a041)) = box17503_15_gram108_run8 := by decide +kernel

private theorem box17503_15_gram108_run : box17503_15_gram107_left.bind (run row17503Orientation.signs 16 0x729697a192a121a0a980512090a1a0414031a98090a1438150a8918484a1a081) = box17503_15_gram108_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x729697a192a121a0a980512090a1a0414031a98090a1438150a8918484a1a081 box17503_15_gram108_run0_eq (box17503_15_gram108_run8_eq)

private def box17503_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram108_run8 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram108_left : Option (Grid 11) := box17503_15_gram108_leftRows.map Grid.ofRows
private theorem box17503_15_gram108_left_eq : splitChild? row17503Orientation.signs box17503_15_gram108_run8 0 0 1 8 (165292165390749) false = box17503_15_gram108_left := by decide +kernel

private def box17503_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram108_run8 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram108_right : Option (Grid 11) := box17503_15_gram108_rightRows.map Grid.ofRows
private theorem box17503_15_gram108_right_eq : splitChild? row17503Orientation.signs box17503_15_gram108_run8 0 0 1 8 (165292165390749) true = box17503_15_gram108_right := by decide +kernel

private def box17503_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram108_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8918484a1a08190818031))).map Grid.toRows)
private def box17503_15_gram109_run0 : Option (Grid 11) := box17503_15_gram109_run0Rows.map Grid.ofRows
private theorem box17503_15_gram109_run0_eq : (box17503_15_gram108_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8918484a1a08190818031)) = box17503_15_gram109_run0 := by decide +kernel

private def box17503_15_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram109_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a251))).map Grid.toRows)
private def box17503_15_gram109_run8 : Option (Grid 11) := box17503_15_gram109_run8Rows.map Grid.ofRows
private theorem box17503_15_gram109_run8_eq : (box17503_15_gram109_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a251)) = box17503_15_gram109_run8 := by decide +kernel

private theorem box17503_15_gram109_run : box17503_15_gram108_left.bind (run row17503Orientation.signs 13 0x927697a192a172a1a25121a0a98051a8918484a1a08190818031) = box17503_15_gram109_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a172a1a25121a0a98051a8918484a1a08190818031 box17503_15_gram109_run0_eq (box17503_15_gram109_run8_eq)

def box17503_15_gram109 : Tree 11 := .close 13 0x927697a192a172a1a25121a0a98051a8918484a1a08190818031
private theorem box17503_15_gram109_checked : box17503_15_gram109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram108_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram109_run (by decide +kernel)

private def box17503_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram108_right.bind (run row17503Orientation.signs 8 0x21a77296927697a192a172a1a25121a0a980512051a850a890a1a0818031))).map Grid.toRows)
private def box17503_15_gram110_run0 : Option (Grid 11) := box17503_15_gram110_run0Rows.map Grid.ofRows
private theorem box17503_15_gram110_run0_eq : (box17503_15_gram108_right.bind (run row17503Orientation.signs 8 0x21a77296927697a192a172a1a25121a0a980512051a850a890a1a0818031)) = box17503_15_gram110_run0 := by decide +kernel

private def box17503_15_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram110_run0.bind (run row17503Orientation.signs 7 0x21a77296927697a192a172a1a251))).map Grid.toRows)
private def box17503_15_gram110_run8 : Option (Grid 11) := box17503_15_gram110_run8Rows.map Grid.ofRows
private theorem box17503_15_gram110_run8_eq : (box17503_15_gram110_run0.bind (run row17503Orientation.signs 7 0x21a77296927697a192a172a1a251)) = box17503_15_gram110_run8 := by decide +kernel

private theorem box17503_15_gram110_run : box17503_15_gram108_right.bind (run row17503Orientation.signs 15 0x21a77296927697a192a172a1a25121a0a980512051a850a890a1a0818031) = box17503_15_gram110_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a77296927697a192a172a1a25121a0a980512051a850a890a1a0818031 box17503_15_gram110_run0_eq (box17503_15_gram110_run8_eq)

def box17503_15_gram110 : Tree 11 := .close 15 0x21a77296927697a192a172a1a25121a0a980512051a850a890a1a0818031
private theorem box17503_15_gram110_checked : box17503_15_gram110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram108_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram110_run (by decide +kernel)

def box17503_15_gram108 : Tree 11 := .split 16 0x729697a192a121a0a980512090a1a0414031a98090a1438150a8918484a1a081 1 8 (165292165390749) box17503_15_gram109 box17503_15_gram110
private theorem box17503_15_gram108_checked : box17503_15_gram108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram107_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram108_run box17503_15_gram108_left_eq box17503_15_gram108_right_eq box17503_15_gram109_checked box17503_15_gram110_checked

private def box17503_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram107_right.bind (run row17503Orientation.signs 4 0x75a1512051a850a8))).map Grid.toRows)
private def box17503_15_gram111_run0 : Option (Grid 11) := box17503_15_gram111_run0Rows.map Grid.ofRows
private theorem box17503_15_gram111_run0_eq : (box17503_15_gram107_right.bind (run row17503Orientation.signs 4 0x75a1512051a850a8)) = box17503_15_gram111_run0 := by decide +kernel

private theorem box17503_15_gram111_run : box17503_15_gram107_right.bind (run row17503Orientation.signs 4 0x75a1512051a850a8) = box17503_15_gram111_run0 :=
  box17503_15_gram111_run0_eq

private def box17503_15_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram111_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram111_left : Option (Grid 11) := box17503_15_gram111_leftRows.map Grid.ofRows
private theorem box17503_15_gram111_left_eq : splitChild? row17503Orientation.signs box17503_15_gram111_run0 0 0 1 8 (165292165390749) false = box17503_15_gram111_left := by decide +kernel

private def box17503_15_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram111_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram111_right : Option (Grid 11) := box17503_15_gram111_rightRows.map Grid.ofRows
private theorem box17503_15_gram111_right_eq : splitChild? row17503Orientation.signs box17503_15_gram111_run0 0 0 1 8 (165292165390749) true = box17503_15_gram111_right := by decide +kernel

private def box17503_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram111_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8518787a3a381a0818031))).map Grid.toRows)
private def box17503_15_gram112_run0 : Option (Grid 11) := box17503_15_gram112_run0Rows.map Grid.ofRows
private theorem box17503_15_gram112_run0_eq : (box17503_15_gram111_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8518787a3a381a0818031)) = box17503_15_gram112_run0 := by decide +kernel

private def box17503_15_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram112_run0.bind (run row17503Orientation.signs 6 0xa21021a9927697a172a1a251))).map Grid.toRows)
private def box17503_15_gram112_run8 : Option (Grid 11) := box17503_15_gram112_run8Rows.map Grid.ofRows
private theorem box17503_15_gram112_run8_eq : (box17503_15_gram112_run0.bind (run row17503Orientation.signs 6 0xa21021a9927697a172a1a251)) = box17503_15_gram112_run8 := by decide +kernel

private theorem box17503_15_gram112_run : box17503_15_gram111_left.bind (run row17503Orientation.signs 14 0xa21021a9927697a172a1a25121a0a98051a8518787a3a381a0818031) = box17503_15_gram112_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa21021a9927697a172a1a25121a0a98051a8518787a3a381a0818031 box17503_15_gram112_run0_eq (box17503_15_gram112_run8_eq)

def box17503_15_gram112 : Tree 11 := .close 14 0xa21021a9927697a172a1a25121a0a98051a8518787a3a381a0818031
private theorem box17503_15_gram112_checked : box17503_15_gram112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram111_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram112_run (by decide +kernel)

private def box17503_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram111_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8729697a192a190a1a251a041403121a0a980512051a850a89184908484a190a140a14381a08184318031))).map Grid.toRows)
private def box17503_15_gram113_run0 : Option (Grid 11) := box17503_15_gram113_run0Rows.map Grid.ofRows
private theorem box17503_15_gram113_run0_eq : (box17503_15_gram111_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8729697a192a190a1a251a041403121a0a980512051a850a89184908484a190a140a14381a08184318031)) = box17503_15_gram113_run0 := by decide +kernel

private def box17503_15_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram113_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8729697a192a190a1a251a041403121a0a980512051a850a89184))).map Grid.toRows)
private def box17503_15_gram113_run8 : Option (Grid 11) := box17503_15_gram113_run8Rows.map Grid.ofRows
private theorem box17503_15_gram113_run8_eq : (box17503_15_gram113_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8729697a192a190a1a251a041403121a0a980512051a850a89184)) = box17503_15_gram113_run8 := by decide +kernel

private def box17503_15_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram113_run8.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8729697a192a190a1a251))).map Grid.toRows)
private def box17503_15_gram113_run16 : Option (Grid 11) := box17503_15_gram113_run16Rows.map Grid.ofRows
private theorem box17503_15_gram113_run16_eq : (box17503_15_gram113_run8.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8729697a192a190a1a251)) = box17503_15_gram113_run16 := by decide +kernel

private def box17503_15_gram113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram113_run16.bind (run row17503Orientation.signs 5 0x927697a192a172a1a251))).map Grid.toRows)
private def box17503_15_gram113_run24 : Option (Grid 11) := box17503_15_gram113_run24Rows.map Grid.ofRows
private theorem box17503_15_gram113_run24_eq : (box17503_15_gram113_run16.bind (run row17503Orientation.signs 5 0x927697a192a172a1a251)) = box17503_15_gram113_run24 := by decide +kernel

private theorem box17503_15_gram113_run : box17503_15_gram111_right.bind (run row17503Orientation.signs 29 0x927697a192a172a1a25121a0a98051a8729697a192a190a1a251a041403121a0a980512051a850a89184908484a190a140a14381a08184318031) = box17503_15_gram113_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x927697a192a172a1a25121a0a98051a8729697a192a190a1a251a041403121a0a980512051a850a89184908484a190a140a14381a08184318031 box17503_15_gram113_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x927697a192a172a1a25121a0a98051a8729697a192a190a1a251a041403121a0a980512051a850a89184 box17503_15_gram113_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x927697a192a172a1a25121a0a98051a8729697a192a190a1a251 box17503_15_gram113_run16_eq (box17503_15_gram113_run24_eq)))

def box17503_15_gram113 : Tree 11 := .close 29 0x927697a192a172a1a25121a0a98051a8729697a192a190a1a251a041403121a0a980512051a850a89184908484a190a140a14381a08184318031
private theorem box17503_15_gram113_checked : box17503_15_gram113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram111_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram113_run (by decide +kernel)

def box17503_15_gram111 : Tree 11 := .split 4 0x75a1512051a850a8 1 8 (165292165390749) box17503_15_gram112 box17503_15_gram113
private theorem box17503_15_gram111_checked : box17503_15_gram111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram107_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram111_run box17503_15_gram111_left_eq box17503_15_gram111_right_eq box17503_15_gram112_checked box17503_15_gram113_checked

def box17503_15_gram107 : Tree 11 := .split 5 0xa980a0414031438175a8 8 10 (-164259653656738) box17503_15_gram108 box17503_15_gram111
private theorem box17503_15_gram107_checked : box17503_15_gram107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram103_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram107_run box17503_15_gram107_left_eq box17503_15_gram107_right_eq box17503_15_gram108_checked box17503_15_gram111_checked

def box17503_15_gram103 : Tree 11 := .split 6 0x90839381918484a1a0818031 1 10 (41473249224938) box17503_15_gram104 box17503_15_gram107
private theorem box17503_15_gram103_checked : box17503_15_gram103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram102_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram103_run box17503_15_gram103_left_eq box17503_15_gram103_right_eq box17503_15_gram104_checked box17503_15_gram107_checked

private def box17503_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram102_right.bind (run row17503Orientation.signs 7 0xa0414031438184a1a08184318031))).map Grid.toRows)
private def box17503_15_gram114_run0 : Option (Grid 11) := box17503_15_gram114_run0Rows.map Grid.ofRows
private theorem box17503_15_gram114_run0_eq : (box17503_15_gram102_right.bind (run row17503Orientation.signs 7 0xa0414031438184a1a08184318031)) = box17503_15_gram114_run0 := by decide +kernel

private theorem box17503_15_gram114_run : box17503_15_gram102_right.bind (run row17503Orientation.signs 7 0xa0414031438184a1a08184318031) = box17503_15_gram114_run0 :=
  box17503_15_gram114_run0_eq

private def box17503_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram114_run0 0 0 1 10 (41473249224938) false).map Grid.toRows)
private def box17503_15_gram114_left : Option (Grid 11) := box17503_15_gram114_leftRows.map Grid.ofRows
private theorem box17503_15_gram114_left_eq : splitChild? row17503Orientation.signs box17503_15_gram114_run0 0 0 1 10 (41473249224938) false = box17503_15_gram114_left := by decide +kernel

private def box17503_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram114_run0 0 0 1 10 (41473249224938) true).map Grid.toRows)
private def box17503_15_gram114_right : Option (Grid 11) := box17503_15_gram114_rightRows.map Grid.ofRows
private theorem box17503_15_gram114_right_eq : splitChild? row17503Orientation.signs box17503_15_gram114_run0 0 0 1 10 (41473249224938) true = box17503_15_gram114_right := by decide +kernel

private def box17503_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram114_left.bind (run row17503Orientation.signs 8 0xa820a2102198927682a5a082a05272a1a27121802130729682a5a285328492a1a27142a021a03210729682a5a28592a142a1a27121a050a8729682a592a1a271a0414031729697a192a1438121a0a984918484a1a041))).map Grid.toRows)
private def box17503_15_gram115_run0 : Option (Grid 11) := box17503_15_gram115_run0Rows.map Grid.ofRows
private theorem box17503_15_gram115_run0_eq : (box17503_15_gram114_left.bind (run row17503Orientation.signs 8 0xa820a2102198927682a5a082a05272a1a27121802130729682a5a285328492a1a27142a021a03210729682a5a28592a142a1a27121a050a8729682a592a1a271a0414031729697a192a1438121a0a984918484a1a041)) = box17503_15_gram115_run0 := by decide +kernel

private def box17503_15_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram115_run0.bind (run row17503Orientation.signs 8 0xa820a2102198927682a5a082a05272a1a27121802130729682a5a285328492a1a27142a021a03210729682a5a28592a142a1a27121a050a8729682a592a1a271a04140317296))).map Grid.toRows)
private def box17503_15_gram115_run8 : Option (Grid 11) := box17503_15_gram115_run8Rows.map Grid.ofRows
private theorem box17503_15_gram115_run8_eq : (box17503_15_gram115_run0.bind (run row17503Orientation.signs 8 0xa820a2102198927682a5a082a05272a1a27121802130729682a5a285328492a1a27142a021a03210729682a5a28592a142a1a27121a050a8729682a592a1a271a04140317296)) = box17503_15_gram115_run8 := by decide +kernel

private def box17503_15_gram115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram115_run8.bind (run row17503Orientation.signs 8 0xa820a2102198927682a5a082a05272a1a27121802130729682a5a285328492a1a27142a021a03210729682a5a28592a142a1a27121a0))).map Grid.toRows)
private def box17503_15_gram115_run16 : Option (Grid 11) := box17503_15_gram115_run16Rows.map Grid.ofRows
private theorem box17503_15_gram115_run16_eq : (box17503_15_gram115_run8.bind (run row17503Orientation.signs 8 0xa820a2102198927682a5a082a05272a1a27121802130729682a5a285328492a1a27142a021a03210729682a5a28592a142a1a27121a0)) = box17503_15_gram115_run16 := by decide +kernel

private def box17503_15_gram115_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram115_run16.bind (run row17503Orientation.signs 8 0xa820a2102198927682a5a082a05272a1a27121802130729682a5a285328492a1a27142a021a0))).map Grid.toRows)
private def box17503_15_gram115_run24 : Option (Grid 11) := box17503_15_gram115_run24Rows.map Grid.ofRows
private theorem box17503_15_gram115_run24_eq : (box17503_15_gram115_run16.bind (run row17503Orientation.signs 8 0xa820a2102198927682a5a082a05272a1a27121802130729682a5a285328492a1a27142a021a0)) = box17503_15_gram115_run24 := by decide +kernel

private def box17503_15_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram115_run24.bind (run row17503Orientation.signs 8 0xa820a2102198927682a5a082a05272a1a27121802130))).map Grid.toRows)
private def box17503_15_gram115_run32 : Option (Grid 11) := box17503_15_gram115_run32Rows.map Grid.ofRows
private theorem box17503_15_gram115_run32_eq : (box17503_15_gram115_run24.bind (run row17503Orientation.signs 8 0xa820a2102198927682a5a082a05272a1a27121802130)) = box17503_15_gram115_run32 := by decide +kernel

private def box17503_15_gram115_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram115_run32.bind (run row17503Orientation.signs 3 0xa820a2102198))).map Grid.toRows)
private def box17503_15_gram115_run40 : Option (Grid 11) := box17503_15_gram115_run40Rows.map Grid.ofRows
private theorem box17503_15_gram115_run40_eq : (box17503_15_gram115_run32.bind (run row17503Orientation.signs 3 0xa820a2102198)) = box17503_15_gram115_run40 := by decide +kernel

private theorem box17503_15_gram115_run : box17503_15_gram114_left.bind (run row17503Orientation.signs 43 0xa820a2102198927682a5a082a05272a1a27121802130729682a5a285328492a1a27142a021a03210729682a5a28592a142a1a27121a050a8729682a592a1a271a0414031729697a192a1438121a0a984918484a1a041) = box17503_15_gram115_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa820a2102198927682a5a082a05272a1a27121802130729682a5a285328492a1a27142a021a03210729682a5a28592a142a1a27121a050a8729682a592a1a271a0414031729697a192a1438121a0a984918484a1a041 box17503_15_gram115_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa820a2102198927682a5a082a05272a1a27121802130729682a5a285328492a1a27142a021a03210729682a5a28592a142a1a27121a050a8729682a592a1a271a04140317296 box17503_15_gram115_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa820a2102198927682a5a082a05272a1a27121802130729682a5a285328492a1a27142a021a03210729682a5a28592a142a1a27121a0 box17503_15_gram115_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa820a2102198927682a5a082a05272a1a27121802130729682a5a285328492a1a27142a021a0 box17503_15_gram115_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa820a2102198927682a5a082a05272a1a27121802130 box17503_15_gram115_run32_eq (box17503_15_gram115_run40_eq)))))

def box17503_15_gram115 : Tree 11 := .close 43 0xa820a2102198927682a5a082a05272a1a27121802130729682a5a285328492a1a27142a021a03210729682a5a28592a142a1a27121a050a8729682a592a1a271a0414031729697a192a1438121a0a984918484a1a041
private theorem box17503_15_gram115_checked : box17503_15_gram115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram114_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram115_run (by decide +kernel)

private def box17503_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram114_right.bind (run row17503Orientation.signs 8 0xa84284323281a271a2414280218042a8729682a592a1a2713210729697a192a172a142a021a0a984918484a140a1a081))).map Grid.toRows)
private def box17503_15_gram116_run0 : Option (Grid 11) := box17503_15_gram116_run0Rows.map Grid.ofRows
private theorem box17503_15_gram116_run0_eq : (box17503_15_gram114_right.bind (run row17503Orientation.signs 8 0xa84284323281a271a2414280218042a8729682a592a1a2713210729697a192a172a142a021a0a984918484a140a1a081)) = box17503_15_gram116_run0 := by decide +kernel

private def box17503_15_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram116_run0.bind (run row17503Orientation.signs 8 0xa84284323281a271a2414280218042a8729682a592a1a2713210729697a192a1))).map Grid.toRows)
private def box17503_15_gram116_run8 : Option (Grid 11) := box17503_15_gram116_run8Rows.map Grid.ofRows
private theorem box17503_15_gram116_run8_eq : (box17503_15_gram116_run0.bind (run row17503Orientation.signs 8 0xa84284323281a271a2414280218042a8729682a592a1a2713210729697a192a1)) = box17503_15_gram116_run8 := by decide +kernel

private def box17503_15_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram116_run8.bind (run row17503Orientation.signs 8 0xa84284323281a271a2414280218042a8))).map Grid.toRows)
private def box17503_15_gram116_run16 : Option (Grid 11) := box17503_15_gram116_run16Rows.map Grid.ofRows
private theorem box17503_15_gram116_run16_eq : (box17503_15_gram116_run8.bind (run row17503Orientation.signs 8 0xa84284323281a271a2414280218042a8)) = box17503_15_gram116_run16 := by decide +kernel

private theorem box17503_15_gram116_run : box17503_15_gram114_right.bind (run row17503Orientation.signs 24 0xa84284323281a271a2414280218042a8729682a592a1a2713210729697a192a172a142a021a0a984918484a140a1a081) = box17503_15_gram116_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa84284323281a271a2414280218042a8729682a592a1a2713210729697a192a172a142a021a0a984918484a140a1a081 box17503_15_gram116_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa84284323281a271a2414280218042a8729682a592a1a2713210729697a192a1 box17503_15_gram116_run8_eq (box17503_15_gram116_run16_eq))

def box17503_15_gram116 : Tree 11 := .close 24 0xa84284323281a271a2414280218042a8729682a592a1a2713210729697a192a172a142a021a0a984918484a140a1a081
private theorem box17503_15_gram116_checked : box17503_15_gram116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram114_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram116_run (by decide +kernel)

def box17503_15_gram114 : Tree 11 := .split 7 0xa0414031438184a1a08184318031 1 10 (41473249224938) box17503_15_gram115 box17503_15_gram116
private theorem box17503_15_gram114_checked : box17503_15_gram114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram102_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram114_run box17503_15_gram114_left_eq box17503_15_gram114_right_eq box17503_15_gram115_checked box17503_15_gram116_checked

def box17503_15_gram102 : Tree 11 := .split 1 0xa285 1 8 (177226635255925) box17503_15_gram103 box17503_15_gram114
private theorem box17503_15_gram102_checked : box17503_15_gram102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram98_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram102_run box17503_15_gram102_left_eq box17503_15_gram102_right_eq box17503_15_gram103_checked box17503_15_gram114_checked

def box17503_15_gram98 : Tree 11 := .split 1 0x9041 8 10 (-176538294099918) box17503_15_gram99 box17503_15_gram102
private theorem box17503_15_gram98_checked : box17503_15_gram98.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram82_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram98_run box17503_15_gram98_left_eq box17503_15_gram98_right_eq box17503_15_gram99_checked box17503_15_gram102_checked

def box17503_15_gram82 : Tree 11 := .split 1 0x8431 1 10 (29194608781758) box17503_15_gram83 box17503_15_gram98
theorem box17503_15_gram82_checked : box17503_15_gram82.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram82_run box17503_15_gram82_left_eq box17503_15_gram82_right_eq box17503_15_gram83_checked box17503_15_gram98_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
