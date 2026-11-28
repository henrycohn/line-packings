module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_15_gram970_run : box36647_15_gram932_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram932_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram932_right

private def box36647_15_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram932_right 0 0 5 6 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram970_left : Option (Grid 11) := box36647_15_gram970_leftRows.map Grid.ofRows
private theorem box36647_15_gram970_left_eq : splitChild? row36647Orientation.signs box36647_15_gram932_right 0 0 5 6 (127423732327198) false = box36647_15_gram970_left := by decide +kernel

private def box36647_15_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram932_right 0 0 5 6 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram970_right : Option (Grid 11) := box36647_15_gram970_rightRows.map Grid.ofRows
private theorem box36647_15_gram970_right_eq : splitChild? row36647Orientation.signs box36647_15_gram932_right 0 0 5 6 (127423732327198) true = box36647_15_gram970_right := by decide +kernel

private def box36647_15_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram970_left.bind (run row36647Orientation.signs 2 0x42a6a265))).map Grid.toRows)
private def box36647_15_gram971_run0 : Option (Grid 11) := box36647_15_gram971_run0Rows.map Grid.ofRows
private theorem box36647_15_gram971_run0_eq : (box36647_15_gram970_left.bind (run row36647Orientation.signs 2 0x42a6a265)) = box36647_15_gram971_run0 := by decide +kernel

private theorem box36647_15_gram971_run : box36647_15_gram970_left.bind (run row36647Orientation.signs 2 0x42a6a265) = box36647_15_gram971_run0 :=
  box36647_15_gram971_run0_eq

private def box36647_15_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram971_run0 0 0 4 5 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram971_left : Option (Grid 11) := box36647_15_gram971_leftRows.map Grid.ofRows
private theorem box36647_15_gram971_left_eq : splitChild? row36647Orientation.signs box36647_15_gram971_run0 0 0 4 5 (90587810997658) false = box36647_15_gram971_left := by decide +kernel

private def box36647_15_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram971_run0 0 0 4 5 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram971_right : Option (Grid 11) := box36647_15_gram971_rightRows.map Grid.ofRows
private theorem box36647_15_gram971_right_eq : splitChild? row36647Orientation.signs box36647_15_gram971_run0 0 0 4 5 (90587810997658) true = box36647_15_gram971_right := by decide +kernel

private def box36647_15_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram971_left.bind (run row36647Orientation.signs 8 0x5164615464526152654242a6a465a26564526542425121a661949154615242659564))).map Grid.toRows)
private def box36647_15_gram972_run0 : Option (Grid 11) := box36647_15_gram972_run0Rows.map Grid.ofRows
private theorem box36647_15_gram972_run0_eq : (box36647_15_gram971_left.bind (run row36647Orientation.signs 8 0x5164615464526152654242a6a465a26564526542425121a661949154615242659564)) = box36647_15_gram972_run0 := by decide +kernel

private def box36647_15_gram972_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram972_run0.bind (run row36647Orientation.signs 8 0x5164615464526152654242a6a465a2656452))).map Grid.toRows)
private def box36647_15_gram972_run8 : Option (Grid 11) := box36647_15_gram972_run8Rows.map Grid.ofRows
private theorem box36647_15_gram972_run8_eq : (box36647_15_gram972_run0.bind (run row36647Orientation.signs 8 0x5164615464526152654242a6a465a2656452)) = box36647_15_gram972_run8 := by decide +kernel

private def box36647_15_gram972_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram972_run8.bind (run row36647Orientation.signs 1 0x5164))).map Grid.toRows)
private def box36647_15_gram972_run16 : Option (Grid 11) := box36647_15_gram972_run16Rows.map Grid.ofRows
private theorem box36647_15_gram972_run16_eq : (box36647_15_gram972_run8.bind (run row36647Orientation.signs 1 0x5164)) = box36647_15_gram972_run16 := by decide +kernel

private theorem box36647_15_gram972_run : box36647_15_gram971_left.bind (run row36647Orientation.signs 17 0x5164615464526152654242a6a465a26564526542425121a661949154615242659564) = box36647_15_gram972_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x5164615464526152654242a6a465a26564526542425121a661949154615242659564 box36647_15_gram972_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x5164615464526152654242a6a465a2656452 box36647_15_gram972_run8_eq (box36647_15_gram972_run16_eq))

def box36647_15_gram972 : Tree 11 := .close 17 0x5164615464526152654242a6a465a26564526542425121a661949154615242659564
private theorem box36647_15_gram972_checked : box36647_15_gram972.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram971_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram972_run (by decide +kernel)

private def box36647_15_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram971_right.bind (run row36647Orientation.signs 3 0x9154a4659564))).map Grid.toRows)
private def box36647_15_gram973_run0 : Option (Grid 11) := box36647_15_gram973_run0Rows.map Grid.ofRows
private theorem box36647_15_gram973_run0_eq : (box36647_15_gram971_right.bind (run row36647Orientation.signs 3 0x9154a4659564)) = box36647_15_gram973_run0 := by decide +kernel

private theorem box36647_15_gram973_run : box36647_15_gram971_right.bind (run row36647Orientation.signs 3 0x9154a4659564) = box36647_15_gram973_run0 :=
  box36647_15_gram973_run0_eq

private def box36647_15_gram973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram973_run0 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram973_left : Option (Grid 11) := box36647_15_gram973_leftRows.map Grid.ofRows
private theorem box36647_15_gram973_left_eq : splitChild? row36647Orientation.signs box36647_15_gram973_run0 0 0 4 6 (-164259653656738) false = box36647_15_gram973_left := by decide +kernel

private def box36647_15_gram973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram973_run0 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram973_right : Option (Grid 11) := box36647_15_gram973_rightRows.map Grid.ofRows
private theorem box36647_15_gram973_right_eq : splitChild? row36647Orientation.signs box36647_15_gram973_run0 0 0 4 6 (-164259653656738) true = box36647_15_gram973_right := by decide +kernel

private def box36647_15_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram973_left.bind (run row36647Orientation.signs 8 0x2154429692a1a961618491648254437261527451425181a97165a9642154a4526152425121a942a6a465a9649154a4969276a4659864956486547654))).map Grid.toRows)
private def box36647_15_gram974_run0 : Option (Grid 11) := box36647_15_gram974_run0Rows.map Grid.ofRows
private theorem box36647_15_gram974_run0_eq : (box36647_15_gram973_left.bind (run row36647Orientation.signs 8 0x2154429692a1a961618491648254437261527451425181a97165a9642154a4526152425121a942a6a465a9649154a4969276a4659864956486547654)) = box36647_15_gram974_run0 := by decide +kernel

private def box36647_15_gram974_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram974_run0.bind (run row36647Orientation.signs 8 0x2154429692a1a961618491648254437261527451425181a97165a9642154a4526152425121a942a6a465a964))).map Grid.toRows)
private def box36647_15_gram974_run8 : Option (Grid 11) := box36647_15_gram974_run8Rows.map Grid.ofRows
private theorem box36647_15_gram974_run8_eq : (box36647_15_gram974_run0.bind (run row36647Orientation.signs 8 0x2154429692a1a961618491648254437261527451425181a97165a9642154a4526152425121a942a6a465a964)) = box36647_15_gram974_run8 := by decide +kernel

private def box36647_15_gram974_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram974_run8.bind (run row36647Orientation.signs 8 0x2154429692a1a961618491648254437261527451425181a97165a964))).map Grid.toRows)
private def box36647_15_gram974_run16 : Option (Grid 11) := box36647_15_gram974_run16Rows.map Grid.ofRows
private theorem box36647_15_gram974_run16_eq : (box36647_15_gram974_run8.bind (run row36647Orientation.signs 8 0x2154429692a1a961618491648254437261527451425181a97165a964)) = box36647_15_gram974_run16 := by decide +kernel

private def box36647_15_gram974_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram974_run16.bind (run row36647Orientation.signs 6 0x2154429692a1a96161849164))).map Grid.toRows)
private def box36647_15_gram974_run24 : Option (Grid 11) := box36647_15_gram974_run24Rows.map Grid.ofRows
private theorem box36647_15_gram974_run24_eq : (box36647_15_gram974_run16.bind (run row36647Orientation.signs 6 0x2154429692a1a96161849164)) = box36647_15_gram974_run24 := by decide +kernel

private theorem box36647_15_gram974_run : box36647_15_gram973_left.bind (run row36647Orientation.signs 30 0x2154429692a1a961618491648254437261527451425181a97165a9642154a4526152425121a942a6a465a9649154a4969276a4659864956486547654) = box36647_15_gram974_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x2154429692a1a961618491648254437261527451425181a97165a9642154a4526152425121a942a6a465a9649154a4969276a4659864956486547654 box36647_15_gram974_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x2154429692a1a961618491648254437261527451425181a97165a9642154a4526152425121a942a6a465a964 box36647_15_gram974_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x2154429692a1a961618491648254437261527451425181a97165a964 box36647_15_gram974_run16_eq (box36647_15_gram974_run24_eq)))

private def box36647_15_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram974_run24 0 0 5 6 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram974_left : Option (Grid 11) := box36647_15_gram974_leftRows.map Grid.ofRows
private theorem box36647_15_gram974_left_eq : splitChild? row36647Orientation.signs box36647_15_gram974_run24 0 0 5 6 (115145091884018) false = box36647_15_gram974_left := by decide +kernel

private def box36647_15_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram974_run24 0 0 5 6 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram974_right : Option (Grid 11) := box36647_15_gram974_rightRows.map Grid.ofRows
private theorem box36647_15_gram974_right_eq : splitChild? row36647Orientation.signs box36647_15_gram974_run24 0 0 5 6 (115145091884018) true = box36647_15_gram974_right := by decide +kernel

private def box36647_15_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram974_left.bind (run row36647Orientation.signs 4 0x654242a6a465a265))).map Grid.toRows)
private def box36647_15_gram975_run0 : Option (Grid 11) := box36647_15_gram975_run0Rows.map Grid.ofRows
private theorem box36647_15_gram975_run0_eq : (box36647_15_gram974_left.bind (run row36647Orientation.signs 4 0x654242a6a465a265)) = box36647_15_gram975_run0 := by decide +kernel

private theorem box36647_15_gram975_run : box36647_15_gram974_left.bind (run row36647Orientation.signs 4 0x654242a6a465a265) = box36647_15_gram975_run0 :=
  box36647_15_gram975_run0_eq

def box36647_15_gram975 : Tree 11 := .close 4 0x654242a6a465a265
private theorem box36647_15_gram975_checked : box36647_15_gram975.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram974_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram975_run (by decide +kernel)

private def box36647_15_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram974_right.bind (run row36647Orientation.signs 8 0x5421213042962196927676a5a79595a432a431a4a7949264438243729562a34292a1a961a461745182a982a642a69276a465a265a16571659164765492546154a46261529561))).map Grid.toRows)
private def box36647_15_gram976_run0 : Option (Grid 11) := box36647_15_gram976_run0Rows.map Grid.ofRows
private theorem box36647_15_gram976_run0_eq : (box36647_15_gram974_right.bind (run row36647Orientation.signs 8 0x5421213042962196927676a5a79595a432a431a4a7949264438243729562a34292a1a961a461745182a982a642a69276a465a265a16571659164765492546154a46261529561)) = box36647_15_gram976_run0 := by decide +kernel

private def box36647_15_gram976_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram976_run0.bind (run row36647Orientation.signs 8 0x5421213042962196927676a5a79595a432a431a4a7949264438243729562a34292a1a961a461745182a982a642a69276a465a265a165))).map Grid.toRows)
private def box36647_15_gram976_run8 : Option (Grid 11) := box36647_15_gram976_run8Rows.map Grid.ofRows
private theorem box36647_15_gram976_run8_eq : (box36647_15_gram976_run0.bind (run row36647Orientation.signs 8 0x5421213042962196927676a5a79595a432a431a4a7949264438243729562a34292a1a961a461745182a982a642a69276a465a265a165)) = box36647_15_gram976_run8 := by decide +kernel

private def box36647_15_gram976_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram976_run8.bind (run row36647Orientation.signs 8 0x5421213042962196927676a5a79595a432a431a4a7949264438243729562a34292a1a961a461))).map Grid.toRows)
private def box36647_15_gram976_run16 : Option (Grid 11) := box36647_15_gram976_run16Rows.map Grid.ofRows
private theorem box36647_15_gram976_run16_eq : (box36647_15_gram976_run8.bind (run row36647Orientation.signs 8 0x5421213042962196927676a5a79595a432a431a4a7949264438243729562a34292a1a961a461)) = box36647_15_gram976_run16 := by decide +kernel

private def box36647_15_gram976_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram976_run16.bind (run row36647Orientation.signs 8 0x5421213042962196927676a5a79595a432a431a4a794))).map Grid.toRows)
private def box36647_15_gram976_run24 : Option (Grid 11) := box36647_15_gram976_run24Rows.map Grid.ofRows
private theorem box36647_15_gram976_run24_eq : (box36647_15_gram976_run16.bind (run row36647Orientation.signs 8 0x5421213042962196927676a5a79595a432a431a4a794)) = box36647_15_gram976_run24 := by decide +kernel

private def box36647_15_gram976_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram976_run24.bind (run row36647Orientation.signs 3 0x542121304296))).map Grid.toRows)
private def box36647_15_gram976_run32 : Option (Grid 11) := box36647_15_gram976_run32Rows.map Grid.ofRows
private theorem box36647_15_gram976_run32_eq : (box36647_15_gram976_run24.bind (run row36647Orientation.signs 3 0x542121304296)) = box36647_15_gram976_run32 := by decide +kernel

private theorem box36647_15_gram976_run : box36647_15_gram974_right.bind (run row36647Orientation.signs 35 0x5421213042962196927676a5a79595a432a431a4a7949264438243729562a34292a1a961a461745182a982a642a69276a465a265a16571659164765492546154a46261529561) = box36647_15_gram976_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x5421213042962196927676a5a79595a432a431a4a7949264438243729562a34292a1a961a461745182a982a642a69276a465a265a16571659164765492546154a46261529561 box36647_15_gram976_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x5421213042962196927676a5a79595a432a431a4a7949264438243729562a34292a1a961a461745182a982a642a69276a465a265a165 box36647_15_gram976_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x5421213042962196927676a5a79595a432a431a4a7949264438243729562a34292a1a961a461 box36647_15_gram976_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x5421213042962196927676a5a79595a432a431a4a794 box36647_15_gram976_run24_eq (box36647_15_gram976_run32_eq))))

def box36647_15_gram976 : Tree 11 := .close 35 0x5421213042962196927676a5a79595a432a431a4a7949264438243729562a34292a1a961a461745182a982a642a69276a465a265a16571659164765492546154a46261529561
private theorem box36647_15_gram976_checked : box36647_15_gram976.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram974_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram976_run (by decide +kernel)

def box36647_15_gram974 : Tree 11 := .split 30 0x2154429692a1a961618491648254437261527451425181a97165a9642154a4526152425121a942a6a465a9649154a4969276a4659864956486547654 5 6 (115145091884018) box36647_15_gram975 box36647_15_gram976
private theorem box36647_15_gram974_checked : box36647_15_gram974.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram973_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram974_run box36647_15_gram974_left_eq box36647_15_gram974_right_eq box36647_15_gram975_checked box36647_15_gram976_checked

private def box36647_15_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram973_right.bind (run row36647Orientation.signs 8 0x542142a6a46521546542425121a942a6a465a964))).map Grid.toRows)
private def box36647_15_gram977_run0 : Option (Grid 11) := box36647_15_gram977_run0Rows.map Grid.ofRows
private theorem box36647_15_gram977_run0_eq : (box36647_15_gram973_right.bind (run row36647Orientation.signs 8 0x542142a6a46521546542425121a942a6a465a964)) = box36647_15_gram977_run0 := by decide +kernel

private def box36647_15_gram977_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram977_run0.bind (run row36647Orientation.signs 2 0x542142a6))).map Grid.toRows)
private def box36647_15_gram977_run8 : Option (Grid 11) := box36647_15_gram977_run8Rows.map Grid.ofRows
private theorem box36647_15_gram977_run8_eq : (box36647_15_gram977_run0.bind (run row36647Orientation.signs 2 0x542142a6)) = box36647_15_gram977_run8 := by decide +kernel

private theorem box36647_15_gram977_run : box36647_15_gram973_right.bind (run row36647Orientation.signs 10 0x542142a6a46521546542425121a942a6a465a964) = box36647_15_gram977_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x542142a6a46521546542425121a942a6a465a964 box36647_15_gram977_run0_eq (box36647_15_gram977_run8_eq)

def box36647_15_gram977 : Tree 11 := .close 10 0x542142a6a46521546542425121a942a6a465a964
private theorem box36647_15_gram977_checked : box36647_15_gram977.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram973_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram977_run (by decide +kernel)

def box36647_15_gram973 : Tree 11 := .split 3 0x9154a4659564 4 6 (-164259653656738) box36647_15_gram974 box36647_15_gram977
private theorem box36647_15_gram973_checked : box36647_15_gram973.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram971_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram973_run box36647_15_gram973_left_eq box36647_15_gram973_right_eq box36647_15_gram974_checked box36647_15_gram977_checked

def box36647_15_gram971 : Tree 11 := .split 2 0x42a6a265 4 5 (90587810997658) box36647_15_gram972 box36647_15_gram973
private theorem box36647_15_gram971_checked : box36647_15_gram971.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram970_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram971_run box36647_15_gram971_left_eq box36647_15_gram971_right_eq box36647_15_gram972_checked box36647_15_gram973_checked

private def box36647_15_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram970_right.bind (run row36647Orientation.signs 7 0x6152927621a5a265986495647652))).map Grid.toRows)
private def box36647_15_gram978_run0 : Option (Grid 11) := box36647_15_gram978_run0Rows.map Grid.ofRows
private theorem box36647_15_gram978_run0_eq : (box36647_15_gram970_right.bind (run row36647Orientation.signs 7 0x6152927621a5a265986495647652)) = box36647_15_gram978_run0 := by decide +kernel

private theorem box36647_15_gram978_run : box36647_15_gram970_right.bind (run row36647Orientation.signs 7 0x6152927621a5a265986495647652) = box36647_15_gram978_run0 :=
  box36647_15_gram978_run0_eq

private def box36647_15_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram978_run0 0 0 4 5 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram978_left : Option (Grid 11) := box36647_15_gram978_leftRows.map Grid.ofRows
private theorem box36647_15_gram978_left_eq : splitChild? row36647Orientation.signs box36647_15_gram978_run0 0 0 4 5 (90587810997658) false = box36647_15_gram978_left := by decide +kernel

private def box36647_15_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram978_run0 0 0 4 5 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram978_right : Option (Grid 11) := box36647_15_gram978_rightRows.map Grid.ofRows
private theorem box36647_15_gram978_right_eq : splitChild? row36647Orientation.signs box36647_15_gram978_run0 0 0 4 5 (90587810997658) true = box36647_15_gram978_right := by decide +kernel

private def box36647_15_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram978_left.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a8429691542154a492984295428542a34292a1a961956182a9429691546152984292a1a961956191542154437295615061745182a94296a452615292a1a9617165619482549154215461529542425121a9429692a1a9616194a964915482a6a46595648654))).map Grid.toRows)
private def box36647_15_gram979_run0 : Option (Grid 11) := box36647_15_gram979_run0Rows.map Grid.ofRows
private theorem box36647_15_gram979_run0_eq : (box36647_15_gram978_left.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a8429691542154a492984295428542a34292a1a961956182a9429691546152984292a1a961956191542154437295615061745182a94296a452615292a1a9617165619482549154215461529542425121a9429692a1a9616194a964915482a6a46595648654)) = box36647_15_gram979_run0 := by decide +kernel

private def box36647_15_gram979_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram979_run0.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a8429691542154a492984295428542a34292a1a961956182a9429691546152984292a1a961956191542154437295615061745182a94296a452615292a1a9617165619482549154215461529542425121a9429692a1))).map Grid.toRows)
private def box36647_15_gram979_run8 : Option (Grid 11) := box36647_15_gram979_run8Rows.map Grid.ofRows
private theorem box36647_15_gram979_run8_eq : (box36647_15_gram979_run0.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a8429691542154a492984295428542a34292a1a961956182a9429691546152984292a1a961956191542154437295615061745182a94296a452615292a1a9617165619482549154215461529542425121a9429692a1)) = box36647_15_gram979_run8 := by decide +kernel

private def box36647_15_gram979_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram979_run8.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a8429691542154a492984295428542a34292a1a961956182a9429691546152984292a1a961956191542154437295615061745182a94296a452615292a1a961716561948254))).map Grid.toRows)
private def box36647_15_gram979_run16 : Option (Grid 11) := box36647_15_gram979_run16Rows.map Grid.ofRows
private theorem box36647_15_gram979_run16_eq : (box36647_15_gram979_run8.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a8429691542154a492984295428542a34292a1a961956182a9429691546152984292a1a961956191542154437295615061745182a94296a452615292a1a961716561948254)) = box36647_15_gram979_run16 := by decide +kernel

private def box36647_15_gram979_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram979_run16.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a8429691542154a492984295428542a34292a1a961956182a9429691546152984292a1a961956191542154437295615061745182a9))).map Grid.toRows)
private def box36647_15_gram979_run24 : Option (Grid 11) := box36647_15_gram979_run24Rows.map Grid.ofRows
private theorem box36647_15_gram979_run24_eq : (box36647_15_gram979_run16.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a8429691542154a492984295428542a34292a1a961956182a9429691546152984292a1a961956191542154437295615061745182a9)) = box36647_15_gram979_run24 := by decide +kernel

private def box36647_15_gram979_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram979_run24.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a8429691542154a492984295428542a34292a1a961956182a9429691546152984292a1a961))).map Grid.toRows)
private def box36647_15_gram979_run32 : Option (Grid 11) := box36647_15_gram979_run32Rows.map Grid.ofRows
private theorem box36647_15_gram979_run32_eq : (box36647_15_gram979_run24.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a8429691542154a492984295428542a34292a1a961956182a9429691546152984292a1a961)) = box36647_15_gram979_run32 := by decide +kernel

private def box36647_15_gram979_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram979_run32.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a8429691542154a492984295428542a34292a1a961))).map Grid.toRows)
private def box36647_15_gram979_run40 : Option (Grid 11) := box36647_15_gram979_run40Rows.map Grid.ofRows
private theorem box36647_15_gram979_run40_eq : (box36647_15_gram979_run32.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a8429691542154a492984295428542a34292a1a961)) = box36647_15_gram979_run40 := by decide +kernel

private def box36647_15_gram979_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram979_run40.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a842969154))).map Grid.toRows)
private def box36647_15_gram979_run48 : Option (Grid 11) := box36647_15_gram979_run48Rows.map Grid.ofRows
private theorem box36647_15_gram979_run48_eq : (box36647_15_gram979_run40.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a842969154)) = box36647_15_gram979_run48 := by decide +kernel

private def box36647_15_gram979_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram979_run48.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a342))).map Grid.toRows)
private def box36647_15_gram979_run56 : Option (Grid 11) := box36647_15_gram979_run56Rows.map Grid.ofRows
private theorem box36647_15_gram979_run56_eq : (box36647_15_gram979_run48.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a342)) = box36647_15_gram979_run56 := by decide +kernel

private def box36647_15_gram979_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram979_run56.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a9))).map Grid.toRows)
private def box36647_15_gram979_run64 : Option (Grid 11) := box36647_15_gram979_run64Rows.map Grid.ofRows
private theorem box36647_15_gram979_run64_eq : (box36647_15_gram979_run56.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a9)) = box36647_15_gram979_run64 := by decide +kernel

private def box36647_15_gram979_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram979_run64.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152))).map Grid.toRows)
private def box36647_15_gram979_run72 : Option (Grid 11) := box36647_15_gram979_run72Rows.map Grid.ofRows
private theorem box36647_15_gram979_run72_eq : (box36647_15_gram979_run64.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152)) = box36647_15_gram979_run72 := by decide +kernel

private def box36647_15_gram979_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram979_run72.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a9))).map Grid.toRows)
private def box36647_15_gram979_run80 : Option (Grid 11) := box36647_15_gram979_run80Rows.map Grid.ofRows
private theorem box36647_15_gram979_run80_eq : (box36647_15_gram979_run72.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a9)) = box36647_15_gram979_run80 := by decide +kernel

private def box36647_15_gram979_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram979_run80.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154))).map Grid.toRows)
private def box36647_15_gram979_run88 : Option (Grid 11) := box36647_15_gram979_run88Rows.map Grid.ofRows
private theorem box36647_15_gram979_run88_eq : (box36647_15_gram979_run80.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154)) = box36647_15_gram979_run88 := by decide +kernel

private def box36647_15_gram979_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram979_run88.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a961))).map Grid.toRows)
private def box36647_15_gram979_run96 : Option (Grid 11) := box36647_15_gram979_run96Rows.map Grid.ofRows
private theorem box36647_15_gram979_run96_eq : (box36647_15_gram979_run88.bind (run row36647Orientation.signs 8 0x82a993a843a8429692549154215498429542a3425042a961)) = box36647_15_gram979_run96 := by decide +kernel

private def box36647_15_gram979_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram979_run96.bind (run row36647Orientation.signs 4 0x82a993a843a84296))).map Grid.toRows)
private def box36647_15_gram979_run104 : Option (Grid 11) := box36647_15_gram979_run104Rows.map Grid.ofRows
private theorem box36647_15_gram979_run104_eq : (box36647_15_gram979_run96.bind (run row36647Orientation.signs 4 0x82a993a843a84296)) = box36647_15_gram979_run104 := by decide +kernel

private theorem box36647_15_gram979_run : box36647_15_gram978_left.bind (run row36647Orientation.signs 108 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a8429691542154a492984295428542a34292a1a961956182a9429691546152984292a1a961956191542154437295615061745182a94296a452615292a1a9617165619482549154215461529542425121a9429692a1a9616194a964915482a6a46595648654) = box36647_15_gram979_run104 :=
  run_from_eq row36647Orientation.signs 8 100 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a8429691542154a492984295428542a34292a1a961956182a9429691546152984292a1a961956191542154437295615061745182a94296a452615292a1a9617165619482549154215461529542425121a9429692a1a9616194a964915482a6a46595648654 box36647_15_gram979_run0_eq (run_from_eq row36647Orientation.signs 8 92 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a8429691542154a492984295428542a34292a1a961956182a9429691546152984292a1a961956191542154437295615061745182a94296a452615292a1a9617165619482549154215461529542425121a9429692a1 box36647_15_gram979_run8_eq (run_from_eq row36647Orientation.signs 8 84 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a8429691542154a492984295428542a34292a1a961956182a9429691546152984292a1a961956191542154437295615061745182a94296a452615292a1a961716561948254 box36647_15_gram979_run16_eq (run_from_eq row36647Orientation.signs 8 76 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a8429691542154a492984295428542a34292a1a961956182a9429691546152984292a1a961956191542154437295615061745182a9 box36647_15_gram979_run24_eq (run_from_eq row36647Orientation.signs 8 68 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a8429691542154a492984295428542a34292a1a961956182a9429691546152984292a1a961 box36647_15_gram979_run32_eq (run_from_eq row36647Orientation.signs 8 60 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a8429691542154a492984295428542a34292a1a961 box36647_15_gram979_run40_eq (run_from_eq row36647Orientation.signs 8 52 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a842969154 box36647_15_gram979_run48_eq (run_from_eq row36647Orientation.signs 8 44 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a342 box36647_15_gram979_run56_eq (run_from_eq row36647Orientation.signs 8 36 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a9 box36647_15_gram979_run64_eq (run_from_eq row36647Orientation.signs 8 28 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152 box36647_15_gram979_run72_eq (run_from_eq row36647Orientation.signs 8 20 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a9 box36647_15_gram979_run80_eq (run_from_eq row36647Orientation.signs 8 12 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154 box36647_15_gram979_run88_eq (run_from_eq row36647Orientation.signs 8 4 0x82a993a843a8429692549154215498429542a3425042a961 box36647_15_gram979_run96_eq (box36647_15_gram979_run104_eq)))))))))))))

private def box36647_15_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram979_run104 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram979_left : Option (Grid 11) := box36647_15_gram979_leftRows.map Grid.ofRows
private theorem box36647_15_gram979_left_eq : splitChild? row36647Orientation.signs box36647_15_gram979_run104 0 0 4 6 (-164259653656738) false = box36647_15_gram979_left := by decide +kernel

private def box36647_15_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram979_run104 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram979_right : Option (Grid 11) := box36647_15_gram979_rightRows.map Grid.ofRows
private theorem box36647_15_gram979_right_eq : splitChild? row36647Orientation.signs box36647_15_gram979_run104 0 0 4 6 (-164259653656738) true = box36647_15_gram979_right := by decide +kernel

private def box36647_15_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram979_left.bind (run row36647Orientation.signs 8 0x805385438043504343824372804240515341502182303120321085a982a943a853973197729642969276a4957495719592643254915421548054769243829372956298429542a3425042a961405150213160324085a982a993a843a863975397729642969564926491542154a492a4526152605298429542a342504263a1a9619561405150213120))).map Grid.toRows)
private def box36647_15_gram980_run0 : Option (Grid 11) := box36647_15_gram980_run0Rows.map Grid.ofRows
private theorem box36647_15_gram980_run0_eq : (box36647_15_gram979_left.bind (run row36647Orientation.signs 8 0x805385438043504343824372804240515341502182303120321085a982a943a853973197729642969276a4957495719592643254915421548054769243829372956298429542a3425042a961405150213160324085a982a993a843a863975397729642969564926491542154a492a4526152605298429542a342504263a1a9619561405150213120)) = box36647_15_gram980_run0 := by decide +kernel

private def box36647_15_gram980_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram980_run0.bind (run row36647Orientation.signs 8 0x805385438043504343824372804240515341502182303120321085a982a943a853973197729642969276a4957495719592643254915421548054769243829372956298429542a3425042a961405150213160324085a982a993a843a863975397729642969564926491542154a492a4526152605298429542))).map Grid.toRows)
private def box36647_15_gram980_run8 : Option (Grid 11) := box36647_15_gram980_run8Rows.map Grid.ofRows
private theorem box36647_15_gram980_run8_eq : (box36647_15_gram980_run0.bind (run row36647Orientation.signs 8 0x805385438043504343824372804240515341502182303120321085a982a943a853973197729642969276a4957495719592643254915421548054769243829372956298429542a3425042a961405150213160324085a982a993a843a863975397729642969564926491542154a492a4526152605298429542)) = box36647_15_gram980_run8 := by decide +kernel

private def box36647_15_gram980_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram980_run8.bind (run row36647Orientation.signs 8 0x805385438043504343824372804240515341502182303120321085a982a943a853973197729642969276a4957495719592643254915421548054769243829372956298429542a3425042a961405150213160324085a982a993a843a8639753977296429695649264))).map Grid.toRows)
private def box36647_15_gram980_run16 : Option (Grid 11) := box36647_15_gram980_run16Rows.map Grid.ofRows
private theorem box36647_15_gram980_run16_eq : (box36647_15_gram980_run8.bind (run row36647Orientation.signs 8 0x805385438043504343824372804240515341502182303120321085a982a943a853973197729642969276a4957495719592643254915421548054769243829372956298429542a3425042a961405150213160324085a982a993a843a8639753977296429695649264)) = box36647_15_gram980_run16 := by decide +kernel

private def box36647_15_gram980_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram980_run16.bind (run row36647Orientation.signs 8 0x805385438043504343824372804240515341502182303120321085a982a943a853973197729642969276a4957495719592643254915421548054769243829372956298429542a3425042a961405150213160324085a982a9))).map Grid.toRows)
private def box36647_15_gram980_run24 : Option (Grid 11) := box36647_15_gram980_run24Rows.map Grid.ofRows
private theorem box36647_15_gram980_run24_eq : (box36647_15_gram980_run16.bind (run row36647Orientation.signs 8 0x805385438043504343824372804240515341502182303120321085a982a943a853973197729642969276a4957495719592643254915421548054769243829372956298429542a3425042a961405150213160324085a982a9)) = box36647_15_gram980_run24 := by decide +kernel

private def box36647_15_gram980_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram980_run24.bind (run row36647Orientation.signs 8 0x805385438043504343824372804240515341502182303120321085a982a943a853973197729642969276a4957495719592643254915421548054769243829372956298429542a342))).map Grid.toRows)
private def box36647_15_gram980_run32 : Option (Grid 11) := box36647_15_gram980_run32Rows.map Grid.ofRows
private theorem box36647_15_gram980_run32_eq : (box36647_15_gram980_run24.bind (run row36647Orientation.signs 8 0x805385438043504343824372804240515341502182303120321085a982a943a853973197729642969276a4957495719592643254915421548054769243829372956298429542a342)) = box36647_15_gram980_run32 := by decide +kernel

private def box36647_15_gram980_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram980_run32.bind (run row36647Orientation.signs 8 0x805385438043504343824372804240515341502182303120321085a982a943a853973197729642969276a495749571959264325491542154))).map Grid.toRows)
private def box36647_15_gram980_run40 : Option (Grid 11) := box36647_15_gram980_run40Rows.map Grid.ofRows
private theorem box36647_15_gram980_run40_eq : (box36647_15_gram980_run32.bind (run row36647Orientation.signs 8 0x805385438043504343824372804240515341502182303120321085a982a943a853973197729642969276a495749571959264325491542154)) = box36647_15_gram980_run40 := by decide +kernel

private def box36647_15_gram980_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram980_run40.bind (run row36647Orientation.signs 8 0x805385438043504343824372804240515341502182303120321085a982a943a85397319772964296))).map Grid.toRows)
private def box36647_15_gram980_run48 : Option (Grid 11) := box36647_15_gram980_run48Rows.map Grid.ofRows
private theorem box36647_15_gram980_run48_eq : (box36647_15_gram980_run40.bind (run row36647Orientation.signs 8 0x805385438043504343824372804240515341502182303120321085a982a943a85397319772964296)) = box36647_15_gram980_run48 := by decide +kernel

private def box36647_15_gram980_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram980_run48.bind (run row36647Orientation.signs 8 0x805385438043504343824372804240515341502182303120))).map Grid.toRows)
private def box36647_15_gram980_run56 : Option (Grid 11) := box36647_15_gram980_run56Rows.map Grid.ofRows
private theorem box36647_15_gram980_run56_eq : (box36647_15_gram980_run48.bind (run row36647Orientation.signs 8 0x805385438043504343824372804240515341502182303120)) = box36647_15_gram980_run56 := by decide +kernel

private def box36647_15_gram980_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram980_run56.bind (run row36647Orientation.signs 4 0x8053854380435043))).map Grid.toRows)
private def box36647_15_gram980_run64 : Option (Grid 11) := box36647_15_gram980_run64Rows.map Grid.ofRows
private theorem box36647_15_gram980_run64_eq : (box36647_15_gram980_run56.bind (run row36647Orientation.signs 4 0x8053854380435043)) = box36647_15_gram980_run64 := by decide +kernel

private theorem box36647_15_gram980_run : box36647_15_gram979_left.bind (run row36647Orientation.signs 68 0x805385438043504343824372804240515341502182303120321085a982a943a853973197729642969276a4957495719592643254915421548054769243829372956298429542a3425042a961405150213160324085a982a993a843a863975397729642969564926491542154a492a4526152605298429542a342504263a1a9619561405150213120) = box36647_15_gram980_run64 :=
  run_from_eq row36647Orientation.signs 8 60 0x805385438043504343824372804240515341502182303120321085a982a943a853973197729642969276a4957495719592643254915421548054769243829372956298429542a3425042a961405150213160324085a982a993a843a863975397729642969564926491542154a492a4526152605298429542a342504263a1a9619561405150213120 box36647_15_gram980_run0_eq (run_from_eq row36647Orientation.signs 8 52 0x805385438043504343824372804240515341502182303120321085a982a943a853973197729642969276a4957495719592643254915421548054769243829372956298429542a3425042a961405150213160324085a982a993a843a863975397729642969564926491542154a492a4526152605298429542 box36647_15_gram980_run8_eq (run_from_eq row36647Orientation.signs 8 44 0x805385438043504343824372804240515341502182303120321085a982a943a853973197729642969276a4957495719592643254915421548054769243829372956298429542a3425042a961405150213160324085a982a993a843a8639753977296429695649264 box36647_15_gram980_run16_eq (run_from_eq row36647Orientation.signs 8 36 0x805385438043504343824372804240515341502182303120321085a982a943a853973197729642969276a4957495719592643254915421548054769243829372956298429542a3425042a961405150213160324085a982a9 box36647_15_gram980_run24_eq (run_from_eq row36647Orientation.signs 8 28 0x805385438043504343824372804240515341502182303120321085a982a943a853973197729642969276a4957495719592643254915421548054769243829372956298429542a342 box36647_15_gram980_run32_eq (run_from_eq row36647Orientation.signs 8 20 0x805385438043504343824372804240515341502182303120321085a982a943a853973197729642969276a495749571959264325491542154 box36647_15_gram980_run40_eq (run_from_eq row36647Orientation.signs 8 12 0x805385438043504343824372804240515341502182303120321085a982a943a85397319772964296 box36647_15_gram980_run48_eq (run_from_eq row36647Orientation.signs 8 4 0x805385438043504343824372804240515341502182303120 box36647_15_gram980_run56_eq (box36647_15_gram980_run64_eq))))))))

def box36647_15_gram980 : Tree 11 := .close 68 0x805385438043504343824372804240515341502182303120321085a982a943a853973197729642969276a4957495719592643254915421548054769243829372956298429542a3425042a961405150213160324085a982a993a843a863975397729642969564926491542154a492a4526152605298429542a342504263a1a9619561405150213120
private theorem box36647_15_gram980_checked : box36647_15_gram980.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram979_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram980_run (by decide +kernel)

private def box36647_15_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram979_right.bind (run row36647Orientation.signs 2 0x42969264))).map Grid.toRows)
private def box36647_15_gram981_run0 : Option (Grid 11) := box36647_15_gram981_run0Rows.map Grid.ofRows
private theorem box36647_15_gram981_run0_eq : (box36647_15_gram979_right.bind (run row36647Orientation.signs 2 0x42969264)) = box36647_15_gram981_run0 := by decide +kernel

private theorem box36647_15_gram981_run : box36647_15_gram979_right.bind (run row36647Orientation.signs 2 0x42969264) = box36647_15_gram981_run0 :=
  box36647_15_gram981_run0_eq

def box36647_15_gram981 : Tree 11 := .close 2 0x42969264
private theorem box36647_15_gram981_checked : box36647_15_gram981.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram979_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram981_run (by decide +kernel)

def box36647_15_gram979 : Tree 11 := .split 108 0x82a993a843a8429692549154215498429542a3425042a96195618041327082a943a8429692549154815461529842a96195614051502185a982a9429691542154a4927062a4526152605298429542a34292a1a961956182a943a8429691542154a45261529842a34292a1a961956182a981a943a8429691542154a492984295428542a34292a1a961956182a9429691546152984292a1a961956191542154437295615061745182a94296a452615292a1a9617165619482549154215461529542425121a9429692a1a9616194a964915482a6a46595648654 4 6 (-164259653656738) box36647_15_gram980 box36647_15_gram981
private theorem box36647_15_gram979_checked : box36647_15_gram979.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram978_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram979_run box36647_15_gram979_left_eq box36647_15_gram979_right_eq box36647_15_gram980_checked box36647_15_gram981_checked

private def box36647_15_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram978_right.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a492438243729562a4526152a942984295425042745140515021327082a94296716592a4a96482542154a4927062a4526152a052605298425042425142968254215492a1a961425121a942966194a9649154615292a121a982a6a465a964956486549154a451))).map Grid.toRows)
private def box36647_15_gram982_run0 : Option (Grid 11) := box36647_15_gram982_run0Rows.map Grid.ofRows
private theorem box36647_15_gram982_run0_eq : (box36647_15_gram978_right.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a492438243729562a4526152a942984295425042745140515021327082a94296716592a4a96482542154a4927062a4526152a052605298425042425142968254215492a1a961425121a942966194a9649154615292a121a982a6a465a964956486549154a451)) = box36647_15_gram982_run0 := by decide +kernel

private def box36647_15_gram982_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram982_run0.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a492438243729562a4526152a942984295425042745140515021327082a94296716592a4a96482542154a4927062a4526152a052605298425042425142968254215492a1a961425121a942966194a9649154615292a1))).map Grid.toRows)
private def box36647_15_gram982_run8 : Option (Grid 11) := box36647_15_gram982_run8Rows.map Grid.ofRows
private theorem box36647_15_gram982_run8_eq : (box36647_15_gram982_run0.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a492438243729562a4526152a942984295425042745140515021327082a94296716592a4a96482542154a4927062a4526152a052605298425042425142968254215492a1a961425121a942966194a9649154615292a1)) = box36647_15_gram982_run8 := by decide +kernel

private def box36647_15_gram982_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram982_run8.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a492438243729562a4526152a942984295425042745140515021327082a94296716592a4a96482542154a4927062a4526152a052605298425042425142968254215492a1a961))).map Grid.toRows)
private def box36647_15_gram982_run16 : Option (Grid 11) := box36647_15_gram982_run16Rows.map Grid.ofRows
private theorem box36647_15_gram982_run16_eq : (box36647_15_gram982_run8.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a492438243729562a4526152a942984295425042745140515021327082a94296716592a4a96482542154a4927062a4526152a052605298425042425142968254215492a1a961)) = box36647_15_gram982_run16 := by decide +kernel

private def box36647_15_gram982_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram982_run16.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a492438243729562a4526152a942984295425042745140515021327082a94296716592a4a96482542154a4927062a4526152a0526052))).map Grid.toRows)
private def box36647_15_gram982_run24 : Option (Grid 11) := box36647_15_gram982_run24Rows.map Grid.ofRows
private theorem box36647_15_gram982_run24_eq : (box36647_15_gram982_run16.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a492438243729562a4526152a942984295425042745140515021327082a94296716592a4a96482542154a4927062a4526152a0526052)) = box36647_15_gram982_run24 := by decide +kernel

private def box36647_15_gram982_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram982_run24.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a492438243729562a4526152a942984295425042745140515021327082a94296716592a4a964))).map Grid.toRows)
private def box36647_15_gram982_run32 : Option (Grid 11) := box36647_15_gram982_run32Rows.map Grid.ofRows
private theorem box36647_15_gram982_run32_eq : (box36647_15_gram982_run24.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a492438243729562a4526152a942984295425042745140515021327082a94296716592a4a964)) = box36647_15_gram982_run32 := by decide +kernel

private def box36647_15_gram982_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram982_run32.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a492438243729562a4526152a9429842954250427451))).map Grid.toRows)
private def box36647_15_gram982_run40 : Option (Grid 11) := box36647_15_gram982_run40Rows.map Grid.ofRows
private theorem box36647_15_gram982_run40_eq : (box36647_15_gram982_run32.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a492438243729562a4526152a9429842954250427451)) = box36647_15_gram982_run40 := by decide +kernel

private def box36647_15_gram982_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram982_run40.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a49243824372))).map Grid.toRows)
private def box36647_15_gram982_run48 : Option (Grid 11) := box36647_15_gram982_run48Rows.map Grid.ofRows
private theorem box36647_15_gram982_run48_eq : (box36647_15_gram982_run40.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a49243824372)) = box36647_15_gram982_run48 := by decide +kernel

private def box36647_15_gram982_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram982_run48.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296))).map Grid.toRows)
private def box36647_15_gram982_run56 : Option (Grid 11) := box36647_15_gram982_run56Rows.map Grid.ofRows
private theorem box36647_15_gram982_run56_eq : (box36647_15_gram982_run48.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296)) = box36647_15_gram982_run56 := by decide +kernel

private def box36647_15_gram982_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram982_run56.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342))).map Grid.toRows)
private def box36647_15_gram982_run64 : Option (Grid 11) := box36647_15_gram982_run64Rows.map Grid.ofRows
private theorem box36647_15_gram982_run64_eq : (box36647_15_gram982_run56.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342)) = box36647_15_gram982_run64 := by decide +kernel

private def box36647_15_gram982_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram982_run64.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a4))).map Grid.toRows)
private def box36647_15_gram982_run72 : Option (Grid 11) := box36647_15_gram982_run72Rows.map Grid.ofRows
private theorem box36647_15_gram982_run72_eq : (box36647_15_gram982_run64.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a4)) = box36647_15_gram982_run72 := by decide +kernel

private def box36647_15_gram982_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram982_run72.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a961405153418031))).map Grid.toRows)
private def box36647_15_gram982_run80 : Option (Grid 11) := box36647_15_gram982_run80Rows.map Grid.ofRows
private theorem box36647_15_gram982_run80_eq : (box36647_15_gram982_run72.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a961405153418031)) = box36647_15_gram982_run80 := by decide +kernel

private def box36647_15_gram982_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram982_run80.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a452))).map Grid.toRows)
private def box36647_15_gram982_run88 : Option (Grid 11) := box36647_15_gram982_run88Rows.map Grid.ofRows
private theorem box36647_15_gram982_run88_eq : (box36647_15_gram982_run80.bind (run row36647Orientation.signs 8 0x21a02130a2103197a1957195937532a491542154a083a4929562a452)) = box36647_15_gram982_run88 := by decide +kernel

private def box36647_15_gram982_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram982_run88.bind (run row36647Orientation.signs 6 0x21a02130a2103197a1957195))).map Grid.toRows)
private def box36647_15_gram982_run96 : Option (Grid 11) := box36647_15_gram982_run96Rows.map Grid.ofRows
private theorem box36647_15_gram982_run96_eq : (box36647_15_gram982_run88.bind (run row36647Orientation.signs 6 0x21a02130a2103197a1957195)) = box36647_15_gram982_run96 := by decide +kernel

private theorem box36647_15_gram982_run : box36647_15_gram978_right.bind (run row36647Orientation.signs 102 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a492438243729562a4526152a942984295425042745140515021327082a94296716592a4a96482542154a4927062a4526152a052605298425042425142968254215492a1a961425121a942966194a9649154615292a121a982a6a465a964956486549154a451) = box36647_15_gram982_run96 :=
  run_from_eq row36647Orientation.signs 8 94 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a492438243729562a4526152a942984295425042745140515021327082a94296716592a4a96482542154a4927062a4526152a052605298425042425142968254215492a1a961425121a942966194a9649154615292a121a982a6a465a964956486549154a451 box36647_15_gram982_run0_eq (run_from_eq row36647Orientation.signs 8 86 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a492438243729562a4526152a942984295425042745140515021327082a94296716592a4a96482542154a4927062a4526152a052605298425042425142968254215492a1a961425121a942966194a9649154615292a1 box36647_15_gram982_run8_eq (run_from_eq row36647Orientation.signs 8 78 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a492438243729562a4526152a942984295425042745140515021327082a94296716592a4a96482542154a4927062a4526152a052605298425042425142968254215492a1a961 box36647_15_gram982_run16_eq (run_from_eq row36647Orientation.signs 8 70 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a492438243729562a4526152a942984295425042745140515021327082a94296716592a4a96482542154a4927062a4526152a0526052 box36647_15_gram982_run24_eq (run_from_eq row36647Orientation.signs 8 62 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a492438243729562a4526152a942984295425042745140515021327082a94296716592a4a964 box36647_15_gram982_run32_eq (run_from_eq row36647Orientation.signs 8 54 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a492438243729562a4526152a9429842954250427451 box36647_15_gram982_run40_eq (run_from_eq row36647Orientation.signs 8 46 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a49243824372 box36647_15_gram982_run48_eq (run_from_eq row36647Orientation.signs 8 38 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296 box36647_15_gram982_run56_eq (run_from_eq row36647Orientation.signs 8 30 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342 box36647_15_gram982_run64_eq (run_from_eq row36647Orientation.signs 8 22 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a4 box36647_15_gram982_run72_eq (run_from_eq row36647Orientation.signs 8 14 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a961405153418031 box36647_15_gram982_run80_eq (run_from_eq row36647Orientation.signs 8 6 0x21a02130a2103197a1957195937532a491542154a083a4929562a452 box36647_15_gram982_run88_eq (box36647_15_gram982_run96_eq))))))))))))

def box36647_15_gram982 : Tree 11 := .close 102 0x21a02130a2103197a1957195937532a491542154a083a4929562a4529542a342a0428042a96140515341803150213240312081a993a843a8429632a492642154a4924382a45261529842a342504292a1a96140515021324082a94296927692a4769491542154a492438243729562a4526152a942984295425042745140515021327082a94296716592a4a96482542154a4927062a4526152a052605298425042425142968254215492a1a961425121a942966194a9649154615292a121a982a6a465a964956486549154a451
private theorem box36647_15_gram982_checked : box36647_15_gram982.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram978_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram982_run (by decide +kernel)

def box36647_15_gram978 : Tree 11 := .split 7 0x6152927621a5a265986495647652 4 5 (90587810997658) box36647_15_gram979 box36647_15_gram982
private theorem box36647_15_gram978_checked : box36647_15_gram978.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram970_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram978_run box36647_15_gram978_left_eq box36647_15_gram978_right_eq box36647_15_gram979_checked box36647_15_gram982_checked

def box36647_15_gram970 : Tree 11 := .split 0 0x0 5 6 (127423732327198) box36647_15_gram971 box36647_15_gram978
theorem box36647_15_gram970_checked : box36647_15_gram970.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram932_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram970_run box36647_15_gram970_left_eq box36647_15_gram970_right_eq box36647_15_gram971_checked box36647_15_gram978_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
