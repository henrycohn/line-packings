module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box12.Bounds

/-! # Gram checks for row 5188 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5188_12_gram2_run : box5188_12_gram1_left.bind (run row5188Orientation.signs 0 0x0) = box5188_12_gram1_left :=
  run_from_zero row5188Orientation.signs 0 box5188_12_gram1_left

private def box5188_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram1_left 0 0 2 9 (70861200318567) false).map Grid.toRows)
private def box5188_12_gram2_left : Option (Grid 12) := box5188_12_gram2_leftRows.map Grid.ofRows
private theorem box5188_12_gram2_left_eq : splitChild? row5188Orientation.signs box5188_12_gram1_left 0 0 2 9 (70861200318567) false = box5188_12_gram2_left := by decide +kernel

private def box5188_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram1_left 0 0 2 9 (70861200318567) true).map Grid.toRows)
private def box5188_12_gram2_right : Option (Grid 12) := box5188_12_gram2_rightRows.map Grid.ofRows
private theorem box5188_12_gram2_right_eq : splitChild? row5188Orientation.signs box5188_12_gram1_left 0 0 2 9 (70861200318567) true = box5188_12_gram2_right := by decide +kernel

private def box5188_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram2_left.bind (run row5188Orientation.signs 1 0x7295))).map Grid.toRows)
private def box5188_12_gram3_run0 : Option (Grid 12) := box5188_12_gram3_run0Rows.map Grid.ofRows
private theorem box5188_12_gram3_run0_eq : (box5188_12_gram2_left.bind (run row5188Orientation.signs 1 0x7295)) = box5188_12_gram3_run0 := by decide +kernel

private theorem box5188_12_gram3_run : box5188_12_gram2_left.bind (run row5188Orientation.signs 1 0x7295) = box5188_12_gram3_run0 :=
  box5188_12_gram3_run0_eq

private def box5188_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram3_run0 0 0 3 9 (-148585314258209) false).map Grid.toRows)
private def box5188_12_gram3_left : Option (Grid 12) := box5188_12_gram3_leftRows.map Grid.ofRows
private theorem box5188_12_gram3_left_eq : splitChild? row5188Orientation.signs box5188_12_gram3_run0 0 0 3 9 (-148585314258209) false = box5188_12_gram3_left := by decide +kernel

private def box5188_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram3_run0 0 0 3 9 (-148585314258209) true).map Grid.toRows)
private def box5188_12_gram3_right : Option (Grid 12) := box5188_12_gram3_rightRows.map Grid.ofRows
private theorem box5188_12_gram3_right_eq : splitChild? row5188Orientation.signs box5188_12_gram3_run0 0 0 3 9 (-148585314258209) true = box5188_12_gram3_right := by decide +kernel

private def box5188_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram3_left.bind (run row5188Orientation.signs 8 0x91737163769364319621932143979132))).map Grid.toRows)
private def box5188_12_gram4_run0 : Option (Grid 12) := box5188_12_gram4_run0Rows.map Grid.ofRows
private theorem box5188_12_gram4_run0_eq : (box5188_12_gram3_left.bind (run row5188Orientation.signs 8 0x91737163769364319621932143979132)) = box5188_12_gram4_run0 := by decide +kernel

private theorem box5188_12_gram4_run : box5188_12_gram3_left.bind (run row5188Orientation.signs 8 0x91737163769364319621932143979132) = box5188_12_gram4_run0 :=
  box5188_12_gram4_run0_eq

private def box5188_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram4_run0 0 0 2 3 (86005980656627) false).map Grid.toRows)
private def box5188_12_gram4_left : Option (Grid 12) := box5188_12_gram4_leftRows.map Grid.ofRows
private theorem box5188_12_gram4_left_eq : splitChild? row5188Orientation.signs box5188_12_gram4_run0 0 0 2 3 (86005980656627) false = box5188_12_gram4_left := by decide +kernel

private def box5188_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram4_run0 0 0 2 3 (86005980656627) true).map Grid.toRows)
private def box5188_12_gram4_right : Option (Grid 12) := box5188_12_gram4_rightRows.map Grid.ofRows
private theorem box5188_12_gram4_right_eq : splitChild? row5188Orientation.signs box5188_12_gram4_run0 0 0 2 3 (86005980656627) true = box5188_12_gram4_right := by decide +kernel

private def box5188_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram4_left.bind (run row5188Orientation.signs 8 0x60424261403143214230213064b93297b476b79376937293429396317631403196219321432164702130421064b9b3973297b3967693729342932163714391326132603232619631763172314031962193212130))).map Grid.toRows)
private def box5188_12_gram5_run0 : Option (Grid 12) := box5188_12_gram5_run0Rows.map Grid.ofRows
private theorem box5188_12_gram5_run0_eq : (box5188_12_gram4_left.bind (run row5188Orientation.signs 8 0x60424261403143214230213064b93297b476b79376937293429396317631403196219321432164702130421064b9b3973297b3967693729342932163714391326132603232619631763172314031962193212130)) = box5188_12_gram5_run0 := by decide +kernel

private def box5188_12_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram5_run0.bind (run row5188Orientation.signs 8 0x60424261403143214230213064b93297b476b79376937293429396317631403196219321432164702130421064b9b3973297b39676937293429321637143913261326032))).map Grid.toRows)
private def box5188_12_gram5_run8 : Option (Grid 12) := box5188_12_gram5_run8Rows.map Grid.ofRows
private theorem box5188_12_gram5_run8_eq : (box5188_12_gram5_run0.bind (run row5188Orientation.signs 8 0x60424261403143214230213064b93297b476b79376937293429396317631403196219321432164702130421064b9b3973297b39676937293429321637143913261326032)) = box5188_12_gram5_run8 := by decide +kernel

private def box5188_12_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram5_run8.bind (run row5188Orientation.signs 8 0x60424261403143214230213064b93297b476b79376937293429396317631403196219321432164702130421064b9b3973297b396))).map Grid.toRows)
private def box5188_12_gram5_run16 : Option (Grid 12) := box5188_12_gram5_run16Rows.map Grid.ofRows
private theorem box5188_12_gram5_run16_eq : (box5188_12_gram5_run8.bind (run row5188Orientation.signs 8 0x60424261403143214230213064b93297b476b79376937293429396317631403196219321432164702130421064b9b3973297b396)) = box5188_12_gram5_run16 := by decide +kernel

private def box5188_12_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram5_run16.bind (run row5188Orientation.signs 8 0x60424261403143214230213064b93297b476b79376937293429396317631403196219321))).map Grid.toRows)
private def box5188_12_gram5_run24 : Option (Grid 12) := box5188_12_gram5_run24Rows.map Grid.ofRows
private theorem box5188_12_gram5_run24_eq : (box5188_12_gram5_run16.bind (run row5188Orientation.signs 8 0x60424261403143214230213064b93297b476b79376937293429396317631403196219321)) = box5188_12_gram5_run24 := by decide +kernel

private def box5188_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram5_run24.bind (run row5188Orientation.signs 8 0x60424261403143214230213064b93297b476b793))).map Grid.toRows)
private def box5188_12_gram5_run32 : Option (Grid 12) := box5188_12_gram5_run32Rows.map Grid.ofRows
private theorem box5188_12_gram5_run32_eq : (box5188_12_gram5_run24.bind (run row5188Orientation.signs 8 0x60424261403143214230213064b93297b476b793)) = box5188_12_gram5_run32 := by decide +kernel

private def box5188_12_gram5_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram5_run32.bind (run row5188Orientation.signs 2 0x60424261))).map Grid.toRows)
private def box5188_12_gram5_run40 : Option (Grid 12) := box5188_12_gram5_run40Rows.map Grid.ofRows
private theorem box5188_12_gram5_run40_eq : (box5188_12_gram5_run32.bind (run row5188Orientation.signs 2 0x60424261)) = box5188_12_gram5_run40 := by decide +kernel

private theorem box5188_12_gram5_run : box5188_12_gram4_left.bind (run row5188Orientation.signs 42 0x60424261403143214230213064b93297b476b79376937293429396317631403196219321432164702130421064b9b3973297b3967693729342932163714391326132603232619631763172314031962193212130) = box5188_12_gram5_run40 :=
  run_from_eq row5188Orientation.signs 8 34 0x60424261403143214230213064b93297b476b79376937293429396317631403196219321432164702130421064b9b3973297b3967693729342932163714391326132603232619631763172314031962193212130 box5188_12_gram5_run0_eq (run_from_eq row5188Orientation.signs 8 26 0x60424261403143214230213064b93297b476b79376937293429396317631403196219321432164702130421064b9b3973297b39676937293429321637143913261326032 box5188_12_gram5_run8_eq (run_from_eq row5188Orientation.signs 8 18 0x60424261403143214230213064b93297b476b79376937293429396317631403196219321432164702130421064b9b3973297b396 box5188_12_gram5_run16_eq (run_from_eq row5188Orientation.signs 8 10 0x60424261403143214230213064b93297b476b79376937293429396317631403196219321 box5188_12_gram5_run24_eq (run_from_eq row5188Orientation.signs 8 2 0x60424261403143214230213064b93297b476b793 box5188_12_gram5_run32_eq (box5188_12_gram5_run40_eq)))))

def box5188_12_gram5 : Tree 12 := .close 42 0x60424261403143214230213064b93297b476b79376937293429396317631403196219321432164702130421064b9b3973297b3967693729342932163714391326132603232619631763172314031962193212130
private theorem box5188_12_gram5_checked : box5188_12_gram5.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box5188_12_gram5_run (by decide +kernel)

private def box5188_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram4_right.bind (run row5188Orientation.signs 3 0x324121304293))).map Grid.toRows)
private def box5188_12_gram6_run0 : Option (Grid 12) := box5188_12_gram6_run0Rows.map Grid.ofRows
private theorem box5188_12_gram6_run0_eq : (box5188_12_gram4_right.bind (run row5188Orientation.signs 3 0x324121304293)) = box5188_12_gram6_run0 := by decide +kernel

private theorem box5188_12_gram6_run : box5188_12_gram4_right.bind (run row5188Orientation.signs 3 0x324121304293) = box5188_12_gram6_run0 :=
  box5188_12_gram6_run0_eq

def box5188_12_gram6 : Tree 12 := .close 3 0x324121304293
private theorem box5188_12_gram6_checked : box5188_12_gram6.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box5188_12_gram6_run (by decide +kernel)

def box5188_12_gram4 : Tree 12 := .split 8 0x91737163769364319621932143979132 2 3 (86005980656627) box5188_12_gram5 box5188_12_gram6
private theorem box5188_12_gram4_checked : box5188_12_gram4.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box5188_12_gram4_run box5188_12_gram4_left_eq box5188_12_gram4_right_eq box5188_12_gram5_checked box5188_12_gram6_checked

private theorem box5188_12_gram7_run : box5188_12_gram3_right.bind (run row5188Orientation.signs 0 0x0) = box5188_12_gram3_right :=
  run_from_zero row5188Orientation.signs 0 box5188_12_gram3_right

private def box5188_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram3_right 0 0 2 3 (85844007689691) false).map Grid.toRows)
private def box5188_12_gram7_left : Option (Grid 12) := box5188_12_gram7_leftRows.map Grid.ofRows
private theorem box5188_12_gram7_left_eq : splitChild? row5188Orientation.signs box5188_12_gram3_right 0 0 2 3 (85844007689691) false = box5188_12_gram7_left := by decide +kernel

private def box5188_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram3_right 0 0 2 3 (85844007689691) true).map Grid.toRows)
private def box5188_12_gram7_right : Option (Grid 12) := box5188_12_gram7_rightRows.map Grid.ofRows
private theorem box5188_12_gram7_right_eq : splitChild? row5188Orientation.signs box5188_12_gram3_right 0 0 2 3 (85844007689691) true = box5188_12_gram7_right := by decide +kernel

private def box5188_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram7_left.bind (run row5188Orientation.signs 8 0x53626521512072932163519250626032326172302130))).map Grid.toRows)
private def box5188_12_gram8_run0 : Option (Grid 12) := box5188_12_gram8_run0Rows.map Grid.ofRows
private theorem box5188_12_gram8_run0_eq : (box5188_12_gram7_left.bind (run row5188Orientation.signs 8 0x53626521512072932163519250626032326172302130)) = box5188_12_gram8_run0 := by decide +kernel

private def box5188_12_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram8_run0.bind (run row5188Orientation.signs 3 0x536265215120))).map Grid.toRows)
private def box5188_12_gram8_run8 : Option (Grid 12) := box5188_12_gram8_run8Rows.map Grid.ofRows
private theorem box5188_12_gram8_run8_eq : (box5188_12_gram8_run0.bind (run row5188Orientation.signs 3 0x536265215120)) = box5188_12_gram8_run8 := by decide +kernel

private theorem box5188_12_gram8_run : box5188_12_gram7_left.bind (run row5188Orientation.signs 11 0x53626521512072932163519250626032326172302130) = box5188_12_gram8_run8 :=
  run_from_eq row5188Orientation.signs 8 3 0x53626521512072932163519250626032326172302130 box5188_12_gram8_run0_eq (box5188_12_gram8_run8_eq)

private def box5188_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram8_run8 0 0 2 9 (48724680901512) false).map Grid.toRows)
private def box5188_12_gram8_left : Option (Grid 12) := box5188_12_gram8_leftRows.map Grid.ofRows
private theorem box5188_12_gram8_left_eq : splitChild? row5188Orientation.signs box5188_12_gram8_run8 0 0 2 9 (48724680901512) false = box5188_12_gram8_left := by decide +kernel

private def box5188_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram8_run8 0 0 2 9 (48724680901512) true).map Grid.toRows)
private def box5188_12_gram8_right : Option (Grid 12) := box5188_12_gram8_rightRows.map Grid.ofRows
private theorem box5188_12_gram8_right_eq : splitChild? row5188Orientation.signs box5188_12_gram8_run8 0 0 2 9 (48724680901512) true = box5188_12_gram8_right := by decide +kernel

private def box5188_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram8_left.bind (run row5188Orientation.signs 6 0x216361525132539775925192))).map Grid.toRows)
private def box5188_12_gram9_run0 : Option (Grid 12) := box5188_12_gram9_run0Rows.map Grid.ofRows
private theorem box5188_12_gram9_run0_eq : (box5188_12_gram8_left.bind (run row5188Orientation.signs 6 0x216361525132539775925192)) = box5188_12_gram9_run0 := by decide +kernel

private theorem box5188_12_gram9_run : box5188_12_gram8_left.bind (run row5188Orientation.signs 6 0x216361525132539775925192) = box5188_12_gram9_run0 :=
  box5188_12_gram9_run0_eq

def box5188_12_gram9 : Tree 12 := .close 6 0x216361525132539775925192
private theorem box5188_12_gram9_checked : box5188_12_gram9.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box5188_12_gram9_run (by decide +kernel)

private def box5188_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram8_right.bind (run row5188Orientation.signs 2 0x32977295))).map Grid.toRows)
private def box5188_12_gram10_run0 : Option (Grid 12) := box5188_12_gram10_run0Rows.map Grid.ofRows
private theorem box5188_12_gram10_run0_eq : (box5188_12_gram8_right.bind (run row5188Orientation.signs 2 0x32977295)) = box5188_12_gram10_run0 := by decide +kernel

private theorem box5188_12_gram10_run : box5188_12_gram8_right.bind (run row5188Orientation.signs 2 0x32977295) = box5188_12_gram10_run0 :=
  box5188_12_gram10_run0_eq

def box5188_12_gram10 : Tree 12 := .close 2 0x32977295
private theorem box5188_12_gram10_checked : box5188_12_gram10.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box5188_12_gram10_run (by decide +kernel)

def box5188_12_gram8 : Tree 12 := .split 11 0x53626521512072932163519250626032326172302130 2 9 (48724680901512) box5188_12_gram9 box5188_12_gram10
private theorem box5188_12_gram8_checked : box5188_12_gram8.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box5188_12_gram8_run box5188_12_gram8_left_eq box5188_12_gram8_right_eq box5188_12_gram9_checked box5188_12_gram10_checked

private def box5188_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram7_right.bind (run row5188Orientation.signs 8 0xb261b25161b991b651b6b165b194b45354925362b1526152914265329132513243214230213032105397b396b2655362403196217521652143214230213051203210729371437192519250629132603272614031432172302130421032107693429396212130))).map Grid.toRows)
private def box5188_12_gram11_run0 : Option (Grid 12) := box5188_12_gram11_run0Rows.map Grid.ofRows
private theorem box5188_12_gram11_run0_eq : (box5188_12_gram7_right.bind (run row5188Orientation.signs 8 0xb261b25161b991b651b6b165b194b45354925362b1526152914265329132513243214230213032105397b396b2655362403196217521652143214230213051203210729371437192519250629132603272614031432172302130421032107693429396212130)) = box5188_12_gram11_run0 := by decide +kernel

private def box5188_12_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram11_run0.bind (run row5188Orientation.signs 8 0xb261b25161b991b651b6b165b194b45354925362b1526152914265329132513243214230213032105397b396b26553624031962175216521432142302130512032107293714371925192506291326032726140314321))).map Grid.toRows)
private def box5188_12_gram11_run8 : Option (Grid 12) := box5188_12_gram11_run8Rows.map Grid.ofRows
private theorem box5188_12_gram11_run8_eq : (box5188_12_gram11_run0.bind (run row5188Orientation.signs 8 0xb261b25161b991b651b6b165b194b45354925362b1526152914265329132513243214230213032105397b396b26553624031962175216521432142302130512032107293714371925192506291326032726140314321)) = box5188_12_gram11_run8 := by decide +kernel

private def box5188_12_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram11_run8.bind (run row5188Orientation.signs 8 0xb261b25161b991b651b6b165b194b45354925362b1526152914265329132513243214230213032105397b396b265536240319621752165214321423021305120321072937143))).map Grid.toRows)
private def box5188_12_gram11_run16 : Option (Grid 12) := box5188_12_gram11_run16Rows.map Grid.ofRows
private theorem box5188_12_gram11_run16_eq : (box5188_12_gram11_run8.bind (run row5188Orientation.signs 8 0xb261b25161b991b651b6b165b194b45354925362b1526152914265329132513243214230213032105397b396b265536240319621752165214321423021305120321072937143)) = box5188_12_gram11_run16 := by decide +kernel

private def box5188_12_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram11_run16.bind (run row5188Orientation.signs 8 0xb261b25161b991b651b6b165b194b45354925362b1526152914265329132513243214230213032105397b396b2655362403196217521))).map Grid.toRows)
private def box5188_12_gram11_run24 : Option (Grid 12) := box5188_12_gram11_run24Rows.map Grid.ofRows
private theorem box5188_12_gram11_run24_eq : (box5188_12_gram11_run16.bind (run row5188Orientation.signs 8 0xb261b25161b991b651b6b165b194b45354925362b1526152914265329132513243214230213032105397b396b2655362403196217521)) = box5188_12_gram11_run24 := by decide +kernel

private def box5188_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram11_run24.bind (run row5188Orientation.signs 8 0xb261b25161b991b651b6b165b194b45354925362b15261529142653291325132432142302130))).map Grid.toRows)
private def box5188_12_gram11_run32 : Option (Grid 12) := box5188_12_gram11_run32Rows.map Grid.ofRows
private theorem box5188_12_gram11_run32_eq : (box5188_12_gram11_run24.bind (run row5188Orientation.signs 8 0xb261b25161b991b651b6b165b194b45354925362b15261529142653291325132432142302130)) = box5188_12_gram11_run32 := by decide +kernel

private def box5188_12_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram11_run32.bind (run row5188Orientation.signs 8 0xb261b25161b991b651b6b165b194b45354925362b152))).map Grid.toRows)
private def box5188_12_gram11_run40 : Option (Grid 12) := box5188_12_gram11_run40Rows.map Grid.ofRows
private theorem box5188_12_gram11_run40_eq : (box5188_12_gram11_run32.bind (run row5188Orientation.signs 8 0xb261b25161b991b651b6b165b194b45354925362b152)) = box5188_12_gram11_run40 := by decide +kernel

private def box5188_12_gram11_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram11_run40.bind (run row5188Orientation.signs 3 0xb261b25161b9))).map Grid.toRows)
private def box5188_12_gram11_run48 : Option (Grid 12) := box5188_12_gram11_run48Rows.map Grid.ofRows
private theorem box5188_12_gram11_run48_eq : (box5188_12_gram11_run40.bind (run row5188Orientation.signs 3 0xb261b25161b9)) = box5188_12_gram11_run48 := by decide +kernel

private theorem box5188_12_gram11_run : box5188_12_gram7_right.bind (run row5188Orientation.signs 51 0xb261b25161b991b651b6b165b194b45354925362b1526152914265329132513243214230213032105397b396b2655362403196217521652143214230213051203210729371437192519250629132603272614031432172302130421032107693429396212130) = box5188_12_gram11_run48 :=
  run_from_eq row5188Orientation.signs 8 43 0xb261b25161b991b651b6b165b194b45354925362b1526152914265329132513243214230213032105397b396b2655362403196217521652143214230213051203210729371437192519250629132603272614031432172302130421032107693429396212130 box5188_12_gram11_run0_eq (run_from_eq row5188Orientation.signs 8 35 0xb261b25161b991b651b6b165b194b45354925362b1526152914265329132513243214230213032105397b396b26553624031962175216521432142302130512032107293714371925192506291326032726140314321 box5188_12_gram11_run8_eq (run_from_eq row5188Orientation.signs 8 27 0xb261b25161b991b651b6b165b194b45354925362b1526152914265329132513243214230213032105397b396b265536240319621752165214321423021305120321072937143 box5188_12_gram11_run16_eq (run_from_eq row5188Orientation.signs 8 19 0xb261b25161b991b651b6b165b194b45354925362b1526152914265329132513243214230213032105397b396b2655362403196217521 box5188_12_gram11_run24_eq (run_from_eq row5188Orientation.signs 8 11 0xb261b25161b991b651b6b165b194b45354925362b15261529142653291325132432142302130 box5188_12_gram11_run32_eq (run_from_eq row5188Orientation.signs 8 3 0xb261b25161b991b651b6b165b194b45354925362b152 box5188_12_gram11_run40_eq (box5188_12_gram11_run48_eq))))))

def box5188_12_gram11 : Tree 12 := .close 51 0xb261b25161b991b651b6b165b194b45354925362b1526152914265329132513243214230213032105397b396b2655362403196217521652143214230213051203210729371437192519250629132603272614031432172302130421032107693429396212130
private theorem box5188_12_gram11_checked : box5188_12_gram11.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box5188_12_gram11_run (by decide +kernel)

def box5188_12_gram7 : Tree 12 := .split 0 0x0 2 3 (85844007689691) box5188_12_gram8 box5188_12_gram11
private theorem box5188_12_gram7_checked : box5188_12_gram7.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box5188_12_gram7_run box5188_12_gram7_left_eq box5188_12_gram7_right_eq box5188_12_gram8_checked box5188_12_gram11_checked

def box5188_12_gram3 : Tree 12 := .split 1 0x7295 3 9 (-148585314258209) box5188_12_gram4 box5188_12_gram7
private theorem box5188_12_gram3_checked : box5188_12_gram3.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box5188_12_gram3_run box5188_12_gram3_left_eq box5188_12_gram3_right_eq box5188_12_gram4_checked box5188_12_gram7_checked

private def box5188_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram2_right.bind (run row5188Orientation.signs 3 0x729542939321))).map Grid.toRows)
private def box5188_12_gram12_run0 : Option (Grid 12) := box5188_12_gram12_run0Rows.map Grid.ofRows
private theorem box5188_12_gram12_run0_eq : (box5188_12_gram2_right.bind (run row5188Orientation.signs 3 0x729542939321)) = box5188_12_gram12_run0 := by decide +kernel

private theorem box5188_12_gram12_run : box5188_12_gram2_right.bind (run row5188Orientation.signs 3 0x729542939321) = box5188_12_gram12_run0 :=
  box5188_12_gram12_run0_eq

private def box5188_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram12_run0 0 0 2 3 (85844007689691) false).map Grid.toRows)
private def box5188_12_gram12_left : Option (Grid 12) := box5188_12_gram12_leftRows.map Grid.ofRows
private theorem box5188_12_gram12_left_eq : splitChild? row5188Orientation.signs box5188_12_gram12_run0 0 0 2 3 (85844007689691) false = box5188_12_gram12_left := by decide +kernel

private def box5188_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram12_run0 0 0 2 3 (85844007689691) true).map Grid.toRows)
private def box5188_12_gram12_right : Option (Grid 12) := box5188_12_gram12_rightRows.map Grid.ofRows
private theorem box5188_12_gram12_right_eq : splitChild? row5188Orientation.signs box5188_12_gram12_run0 0 0 2 3 (85844007689691) true = box5188_12_gram12_right := by decide +kernel

private def box5188_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram12_left.bind (run row5188Orientation.signs 8 0x937293424230329772957293927372439321432142702130329742937243726132614031762193214321421076934293216391326132326140319621932143212130))).map Grid.toRows)
private def box5188_12_gram13_run0 : Option (Grid 12) := box5188_12_gram13_run0Rows.map Grid.ofRows
private theorem box5188_12_gram13_run0_eq : (box5188_12_gram12_left.bind (run row5188Orientation.signs 8 0x937293424230329772957293927372439321432142702130329742937243726132614031762193214321421076934293216391326132326140319621932143212130)) = box5188_12_gram13_run0 := by decide +kernel

private def box5188_12_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram13_run0.bind (run row5188Orientation.signs 8 0x9372934242303297729572939273724393214321427021303297429372437261326140317621932143214210769342932163))).map Grid.toRows)
private def box5188_12_gram13_run8 : Option (Grid 12) := box5188_12_gram13_run8Rows.map Grid.ofRows
private theorem box5188_12_gram13_run8_eq : (box5188_12_gram13_run0.bind (run row5188Orientation.signs 8 0x9372934242303297729572939273724393214321427021303297429372437261326140317621932143214210769342932163)) = box5188_12_gram13_run8 := by decide +kernel

private def box5188_12_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram13_run8.bind (run row5188Orientation.signs 8 0x93729342423032977295729392737243932143214270213032974293724372613261))).map Grid.toRows)
private def box5188_12_gram13_run16 : Option (Grid 12) := box5188_12_gram13_run16Rows.map Grid.ofRows
private theorem box5188_12_gram13_run16_eq : (box5188_12_gram13_run8.bind (run row5188Orientation.signs 8 0x93729342423032977295729392737243932143214270213032974293724372613261)) = box5188_12_gram13_run16 := by decide +kernel

private def box5188_12_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram13_run16.bind (run row5188Orientation.signs 8 0x937293424230329772957293927372439321))).map Grid.toRows)
private def box5188_12_gram13_run24 : Option (Grid 12) := box5188_12_gram13_run24Rows.map Grid.ofRows
private theorem box5188_12_gram13_run24_eq : (box5188_12_gram13_run16.bind (run row5188Orientation.signs 8 0x937293424230329772957293927372439321)) = box5188_12_gram13_run24 := by decide +kernel

private def box5188_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram13_run24.bind (run row5188Orientation.signs 1 0x9372))).map Grid.toRows)
private def box5188_12_gram13_run32 : Option (Grid 12) := box5188_12_gram13_run32Rows.map Grid.ofRows
private theorem box5188_12_gram13_run32_eq : (box5188_12_gram13_run24.bind (run row5188Orientation.signs 1 0x9372)) = box5188_12_gram13_run32 := by decide +kernel

private theorem box5188_12_gram13_run : box5188_12_gram12_left.bind (run row5188Orientation.signs 33 0x937293424230329772957293927372439321432142702130329742937243726132614031762193214321421076934293216391326132326140319621932143212130) = box5188_12_gram13_run32 :=
  run_from_eq row5188Orientation.signs 8 25 0x937293424230329772957293927372439321432142702130329742937243726132614031762193214321421076934293216391326132326140319621932143212130 box5188_12_gram13_run0_eq (run_from_eq row5188Orientation.signs 8 17 0x9372934242303297729572939273724393214321427021303297429372437261326140317621932143214210769342932163 box5188_12_gram13_run8_eq (run_from_eq row5188Orientation.signs 8 9 0x93729342423032977295729392737243932143214270213032974293724372613261 box5188_12_gram13_run16_eq (run_from_eq row5188Orientation.signs 8 1 0x937293424230329772957293927372439321 box5188_12_gram13_run24_eq (box5188_12_gram13_run32_eq))))

def box5188_12_gram13 : Tree 12 := .close 33 0x937293424230329772957293927372439321432142702130329742937243726132614031762193214321421076934293216391326132326140319621932143212130
private theorem box5188_12_gram13_checked : box5188_12_gram13.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box5188_12_gram13_run (by decide +kernel)

private def box5188_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram12_right.bind (run row5188Orientation.signs 8 0x9273724393423241432142302130432042103210429340319321432140212130))).map Grid.toRows)
private def box5188_12_gram14_run0 : Option (Grid 12) := box5188_12_gram14_run0Rows.map Grid.ofRows
private theorem box5188_12_gram14_run0_eq : (box5188_12_gram12_right.bind (run row5188Orientation.signs 8 0x9273724393423241432142302130432042103210429340319321432140212130)) = box5188_12_gram14_run0 := by decide +kernel

private def box5188_12_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram14_run0.bind (run row5188Orientation.signs 8 0x92737243934232414321423021304320))).map Grid.toRows)
private def box5188_12_gram14_run8 : Option (Grid 12) := box5188_12_gram14_run8Rows.map Grid.ofRows
private theorem box5188_12_gram14_run8_eq : (box5188_12_gram14_run0.bind (run row5188Orientation.signs 8 0x92737243934232414321423021304320)) = box5188_12_gram14_run8 := by decide +kernel

private theorem box5188_12_gram14_run : box5188_12_gram12_right.bind (run row5188Orientation.signs 16 0x9273724393423241432142302130432042103210429340319321432140212130) = box5188_12_gram14_run8 :=
  run_from_eq row5188Orientation.signs 8 8 0x9273724393423241432142302130432042103210429340319321432140212130 box5188_12_gram14_run0_eq (box5188_12_gram14_run8_eq)

def box5188_12_gram14 : Tree 12 := .close 16 0x9273724393423241432142302130432042103210429340319321432140212130
private theorem box5188_12_gram14_checked : box5188_12_gram14.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box5188_12_gram14_run (by decide +kernel)

def box5188_12_gram12 : Tree 12 := .split 3 0x729542939321 2 3 (85844007689691) box5188_12_gram13 box5188_12_gram14
private theorem box5188_12_gram12_checked : box5188_12_gram12.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box5188_12_gram12_run box5188_12_gram12_left_eq box5188_12_gram12_right_eq box5188_12_gram13_checked box5188_12_gram14_checked

def box5188_12_gram2 : Tree 12 := .split 0 0x0 2 9 (70861200318567) box5188_12_gram3 box5188_12_gram12
theorem box5188_12_gram2_checked : box5188_12_gram2.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box5188_12_gram2_run box5188_12_gram2_left_eq box5188_12_gram2_right_eq box5188_12_gram3_checked box5188_12_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
