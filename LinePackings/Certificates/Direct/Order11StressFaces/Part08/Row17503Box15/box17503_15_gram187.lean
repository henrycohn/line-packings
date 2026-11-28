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
private theorem box17503_15_gram187_run : box17503_15_gram186_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram186_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram186_left

private def box17503_15_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram186_left 0 0 8 10 (-176538294099918) false).map Grid.toRows)
private def box17503_15_gram187_left : Option (Grid 11) := box17503_15_gram187_leftRows.map Grid.ofRows
private theorem box17503_15_gram187_left_eq : splitChild? row17503Orientation.signs box17503_15_gram186_left 0 0 8 10 (-176538294099918) false = box17503_15_gram187_left := by decide +kernel

private def box17503_15_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram186_left 0 0 8 10 (-176538294099918) true).map Grid.toRows)
private def box17503_15_gram187_right : Option (Grid 11) := box17503_15_gram187_rightRows.map Grid.ofRows
private theorem box17503_15_gram187_right_eq : splitChild? row17503Orientation.signs box17503_15_gram186_left 0 0 8 10 (-176538294099918) true = box17503_15_gram187_right := by decide +kernel

private def box17503_15_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram187_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_15_gram188_run0 : Option (Grid 11) := box17503_15_gram188_run0Rows.map Grid.ofRows
private theorem box17503_15_gram188_run0_eq : (box17503_15_gram187_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_15_gram188_run0 := by decide +kernel

private theorem box17503_15_gram188_run : box17503_15_gram187_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_15_gram188_run0 :=
  box17503_15_gram188_run0_eq

private def box17503_15_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram188_run0 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram188_left : Option (Grid 11) := box17503_15_gram188_leftRows.map Grid.ofRows
private theorem box17503_15_gram188_left_eq : splitChild? row17503Orientation.signs box17503_15_gram188_run0 0 0 1 8 (129488755795221) false = box17503_15_gram188_left := by decide +kernel

private def box17503_15_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram188_run0 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram188_right : Option (Grid 11) := box17503_15_gram188_rightRows.map Grid.ofRows
private theorem box17503_15_gram188_right_eq : splitChild? row17503Orientation.signs box17503_15_gram188_run0 0 0 1 8 (129488755795221) true = box17503_15_gram188_right := by decide +kernel

private def box17503_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram188_left.bind (run row17503Orientation.signs 7 0xa0419041a9849184a08140818031))).map Grid.toRows)
private def box17503_15_gram189_run0 : Option (Grid 11) := box17503_15_gram189_run0Rows.map Grid.ofRows
private theorem box17503_15_gram189_run0_eq : (box17503_15_gram188_left.bind (run row17503Orientation.signs 7 0xa0419041a9849184a08140818031)) = box17503_15_gram189_run0 := by decide +kernel

private theorem box17503_15_gram189_run : box17503_15_gram188_left.bind (run row17503Orientation.signs 7 0xa0419041a9849184a08140818031) = box17503_15_gram189_run0 :=
  box17503_15_gram189_run0_eq

private def box17503_15_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram189_run0 0 0 1 10 (66030530111298) false).map Grid.toRows)
private def box17503_15_gram189_left : Option (Grid 11) := box17503_15_gram189_leftRows.map Grid.ofRows
private theorem box17503_15_gram189_left_eq : splitChild? row17503Orientation.signs box17503_15_gram189_run0 0 0 1 10 (66030530111298) false = box17503_15_gram189_left := by decide +kernel

private def box17503_15_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram189_run0 0 0 1 10 (66030530111298) true).map Grid.toRows)
private def box17503_15_gram189_right : Option (Grid 11) := box17503_15_gram189_rightRows.map Grid.ofRows
private theorem box17503_15_gram189_right_eq : splitChild? row17503Orientation.signs box17503_15_gram189_run0 0 0 1 10 (66030530111298) true = box17503_15_gram189_right := by decide +kernel

private def box17503_15_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram189_left.bind (run row17503Orientation.signs 8 0x6194518364a953a8a980908497a184a190a1a041a310))).map Grid.toRows)
private def box17503_15_gram190_run0 : Option (Grid 11) := box17503_15_gram190_run0Rows.map Grid.ofRows
private theorem box17503_15_gram190_run0_eq : (box17503_15_gram189_left.bind (run row17503Orientation.signs 8 0x6194518364a953a8a980908497a184a190a1a041a310)) = box17503_15_gram190_run0 := by decide +kernel

private def box17503_15_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram190_run0.bind (run row17503Orientation.signs 3 0x6194518364a9))).map Grid.toRows)
private def box17503_15_gram190_run8 : Option (Grid 11) := box17503_15_gram190_run8Rows.map Grid.ofRows
private theorem box17503_15_gram190_run8_eq : (box17503_15_gram190_run0.bind (run row17503Orientation.signs 3 0x6194518364a9)) = box17503_15_gram190_run8 := by decide +kernel

private theorem box17503_15_gram190_run : box17503_15_gram189_left.bind (run row17503Orientation.signs 11 0x6194518364a953a8a980908497a184a190a1a041a310) = box17503_15_gram190_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x6194518364a953a8a980908497a184a190a1a041a310 box17503_15_gram190_run0_eq (box17503_15_gram190_run8_eq)

private def box17503_15_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram190_run8 0 0 8 10 (-188816934543098) false).map Grid.toRows)
private def box17503_15_gram190_left : Option (Grid 11) := box17503_15_gram190_leftRows.map Grid.ofRows
private theorem box17503_15_gram190_left_eq : splitChild? row17503Orientation.signs box17503_15_gram190_run8 0 0 8 10 (-188816934543098) false = box17503_15_gram190_left := by decide +kernel

private def box17503_15_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram190_run8 0 0 8 10 (-188816934543098) true).map Grid.toRows)
private def box17503_15_gram190_right : Option (Grid 11) := box17503_15_gram190_rightRows.map Grid.ofRows
private theorem box17503_15_gram190_right_eq : splitChild? row17503Orientation.signs box17503_15_gram190_run8 0 0 8 10 (-188816934543098) true = box17503_15_gram190_right := by decide +kernel

private def box17503_15_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram190_left.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a951a8a671a980512061a991a850a8a69797a497a190a1a081a980))).map Grid.toRows)
private def box17503_15_gram191_run0 : Option (Grid 11) := box17503_15_gram191_run0Rows.map Grid.ofRows
private theorem box17503_15_gram191_run0_eq : (box17503_15_gram190_left.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a951a8a671a980512061a991a850a8a69797a497a190a1a081a980)) = box17503_15_gram191_run0 := by decide +kernel

private def box17503_15_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram191_run0.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a951a8a671a980512061a9))).map Grid.toRows)
private def box17503_15_gram191_run8 : Option (Grid 11) := box17503_15_gram191_run8Rows.map Grid.ofRows
private theorem box17503_15_gram191_run8_eq : (box17503_15_gram191_run0.bind (run row17503Orientation.signs 8 0x605265a160a1a67161a951a8a671a980512061a9)) = box17503_15_gram191_run8 := by decide +kernel

private def box17503_15_gram191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram191_run8.bind (run row17503Orientation.signs 2 0x605265a1))).map Grid.toRows)
private def box17503_15_gram191_run16 : Option (Grid 11) := box17503_15_gram191_run16Rows.map Grid.ofRows
private theorem box17503_15_gram191_run16_eq : (box17503_15_gram191_run8.bind (run row17503Orientation.signs 2 0x605265a1)) = box17503_15_gram191_run16 := by decide +kernel

private theorem box17503_15_gram191_run : box17503_15_gram190_left.bind (run row17503Orientation.signs 18 0x605265a160a1a67161a951a8a671a980512061a991a850a8a69797a497a190a1a081a980) = box17503_15_gram191_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x605265a160a1a67161a951a8a671a980512061a991a850a8a69797a497a190a1a081a980 box17503_15_gram191_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x605265a160a1a67161a951a8a671a980512061a9 box17503_15_gram191_run8_eq (box17503_15_gram191_run16_eq))

def box17503_15_gram191 : Tree 11 := .close 18 0x605265a160a1a67161a951a8a671a980512061a991a850a8a69797a497a190a1a081a980
private theorem box17503_15_gram191_checked : box17503_15_gram191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram190_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram191_run (by decide +kernel)

private def box17503_15_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram190_right.bind (run row17503Orientation.signs 3 0x82a5a25151a8))).map Grid.toRows)
private def box17503_15_gram192_run0 : Option (Grid 11) := box17503_15_gram192_run0Rows.map Grid.ofRows
private theorem box17503_15_gram192_run0_eq : (box17503_15_gram190_right.bind (run row17503Orientation.signs 3 0x82a5a25151a8)) = box17503_15_gram192_run0 := by decide +kernel

private theorem box17503_15_gram192_run : box17503_15_gram190_right.bind (run row17503Orientation.signs 3 0x82a5a25151a8) = box17503_15_gram192_run0 :=
  box17503_15_gram192_run0_eq

private def box17503_15_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram192_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram192_left : Option (Grid 11) := box17503_15_gram192_leftRows.map Grid.ofRows
private theorem box17503_15_gram192_left_eq : splitChild? row17503Orientation.signs box17503_15_gram192_run0 0 0 1 8 (117554285930045) false = box17503_15_gram192_left := by decide +kernel

private def box17503_15_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram192_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram192_right : Option (Grid 11) := box17503_15_gram192_rightRows.map Grid.ofRows
private theorem box17503_15_gram192_right_eq : splitChild? row17503Orientation.signs box17503_15_gram192_run0 0 0 1 8 (117554285930045) true = box17503_15_gram192_right := by decide +kernel

private def box17503_15_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram192_left.bind (run row17503Orientation.signs 8 0x927692a172a1a281a251a980218051a89184908484a1a0818031))).map Grid.toRows)
private def box17503_15_gram193_run0 : Option (Grid 11) := box17503_15_gram193_run0Rows.map Grid.ofRows
private theorem box17503_15_gram193_run0_eq : (box17503_15_gram192_left.bind (run row17503Orientation.signs 8 0x927692a172a1a281a251a980218051a89184908484a1a0818031)) = box17503_15_gram193_run0 := by decide +kernel

private def box17503_15_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram193_run0.bind (run row17503Orientation.signs 5 0x927692a172a1a281a251))).map Grid.toRows)
private def box17503_15_gram193_run8 : Option (Grid 11) := box17503_15_gram193_run8Rows.map Grid.ofRows
private theorem box17503_15_gram193_run8_eq : (box17503_15_gram193_run0.bind (run row17503Orientation.signs 5 0x927692a172a1a281a251)) = box17503_15_gram193_run8 := by decide +kernel

private theorem box17503_15_gram193_run : box17503_15_gram192_left.bind (run row17503Orientation.signs 13 0x927692a172a1a281a251a980218051a89184908484a1a0818031) = box17503_15_gram193_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927692a172a1a281a251a980218051a89184908484a1a0818031 box17503_15_gram193_run0_eq (box17503_15_gram193_run8_eq)

def box17503_15_gram193 : Tree 11 := .close 13 0x927692a172a1a281a251a980218051a89184908484a1a0818031
private theorem box17503_15_gram193_checked : box17503_15_gram193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram192_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram193_run (by decide +kernel)

private def box17503_15_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram192_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2512180215051a850a8a0818031))).map Grid.toRows)
private def box17503_15_gram194_run0 : Option (Grid 11) := box17503_15_gram194_run0Rows.map Grid.ofRows
private theorem box17503_15_gram194_run0_eq : (box17503_15_gram192_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2512180215051a850a8a0818031)) = box17503_15_gram194_run0 := by decide +kernel

private def box17503_15_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram194_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_15_gram194_run8 : Option (Grid 11) := box17503_15_gram194_run8Rows.map Grid.ofRows
private theorem box17503_15_gram194_run8_eq : (box17503_15_gram194_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_15_gram194_run8 := by decide +kernel

private theorem box17503_15_gram194_run : box17503_15_gram192_right.bind (run row17503Orientation.signs 11 0x927697a192a172a1a2512180215051a850a8a0818031) = box17503_15_gram194_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a172a1a2512180215051a850a8a0818031 box17503_15_gram194_run0_eq (box17503_15_gram194_run8_eq)

def box17503_15_gram194 : Tree 11 := .close 11 0x927697a192a172a1a2512180215051a850a8a0818031
private theorem box17503_15_gram194_checked : box17503_15_gram194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram192_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram194_run (by decide +kernel)

def box17503_15_gram192 : Tree 11 := .split 3 0x82a5a25151a8 1 8 (117554285930045) box17503_15_gram193 box17503_15_gram194
private theorem box17503_15_gram192_checked : box17503_15_gram192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram190_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram192_run box17503_15_gram192_left_eq box17503_15_gram192_right_eq box17503_15_gram193_checked box17503_15_gram194_checked

def box17503_15_gram190 : Tree 11 := .split 11 0x6194518364a953a8a980908497a184a190a1a041a310 8 10 (-188816934543098) box17503_15_gram191 box17503_15_gram192
private theorem box17503_15_gram190_checked : box17503_15_gram190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram189_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram190_run box17503_15_gram190_left_eq box17503_15_gram190_right_eq box17503_15_gram191_checked box17503_15_gram192_checked

private def box17503_15_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram189_right.bind (run row17503Orientation.signs 8 0x6194518364a953a8a980a31075a8908487a184a190a1a081))).map Grid.toRows)
private def box17503_15_gram195_run0 : Option (Grid 11) := box17503_15_gram195_run0Rows.map Grid.ofRows
private theorem box17503_15_gram195_run0_eq : (box17503_15_gram189_right.bind (run row17503Orientation.signs 8 0x6194518364a953a8a980a31075a8908487a184a190a1a081)) = box17503_15_gram195_run0 := by decide +kernel

private def box17503_15_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram195_run0.bind (run row17503Orientation.signs 4 0x6194518364a953a8))).map Grid.toRows)
private def box17503_15_gram195_run8 : Option (Grid 11) := box17503_15_gram195_run8Rows.map Grid.ofRows
private theorem box17503_15_gram195_run8_eq : (box17503_15_gram195_run0.bind (run row17503Orientation.signs 4 0x6194518364a953a8)) = box17503_15_gram195_run8 := by decide +kernel

private theorem box17503_15_gram195_run : box17503_15_gram189_right.bind (run row17503Orientation.signs 12 0x6194518364a953a8a980a31075a8908487a184a190a1a081) = box17503_15_gram195_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x6194518364a953a8a980a31075a8908487a184a190a1a081 box17503_15_gram195_run0_eq (box17503_15_gram195_run8_eq)

private def box17503_15_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram195_run8 0 0 8 10 (-188816934543098) false).map Grid.toRows)
private def box17503_15_gram195_left : Option (Grid 11) := box17503_15_gram195_leftRows.map Grid.ofRows
private theorem box17503_15_gram195_left_eq : splitChild? row17503Orientation.signs box17503_15_gram195_run8 0 0 8 10 (-188816934543098) false = box17503_15_gram195_left := by decide +kernel

private def box17503_15_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram195_run8 0 0 8 10 (-188816934543098) true).map Grid.toRows)
private def box17503_15_gram195_right : Option (Grid 11) := box17503_15_gram195_rightRows.map Grid.ofRows
private theorem box17503_15_gram195_right_eq : splitChild? row17503Orientation.signs box17503_15_gram195_run8 0 0 8 10 (-188816934543098) true = box17503_15_gram195_right := by decide +kernel

private def box17503_15_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram195_left.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a8a3989381a671a98061a991a851a850a8a69797a6a694718397a187a190a1a381a081a980))).map Grid.toRows)
private def box17503_15_gram196_run0 : Option (Grid 11) := box17503_15_gram196_run0Rows.map Grid.ofRows
private theorem box17503_15_gram196_run0_eq : (box17503_15_gram195_left.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a8a3989381a671a98061a991a851a850a8a69797a6a694718397a187a190a1a381a081a980)) = box17503_15_gram196_run0 := by decide +kernel

private def box17503_15_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram196_run0.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a8a3989381a671a98061a991a851a850a8a69797a6))).map Grid.toRows)
private def box17503_15_gram196_run8 : Option (Grid 11) := box17503_15_gram196_run8Rows.map Grid.ofRows
private theorem box17503_15_gram196_run8_eq : (box17503_15_gram196_run0.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a8a3989381a671a98061a991a851a850a8a69797a6)) = box17503_15_gram196_run8 := by decide +kernel

private def box17503_15_gram196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram196_run8.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a8a3989381))).map Grid.toRows)
private def box17503_15_gram196_run16 : Option (Grid 11) := box17503_15_gram196_run16Rows.map Grid.ofRows
private theorem box17503_15_gram196_run16_eq : (box17503_15_gram196_run8.bind (run row17503Orientation.signs 8 0xa085506265a160a1a67161a95183a67161a953a8a3989381)) = box17503_15_gram196_run16 := by decide +kernel

private def box17503_15_gram196_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram196_run16.bind (run row17503Orientation.signs 4 0xa085506265a160a1))).map Grid.toRows)
private def box17503_15_gram196_run24 : Option (Grid 11) := box17503_15_gram196_run24Rows.map Grid.ofRows
private theorem box17503_15_gram196_run24_eq : (box17503_15_gram196_run16.bind (run row17503Orientation.signs 4 0xa085506265a160a1)) = box17503_15_gram196_run24 := by decide +kernel

private theorem box17503_15_gram196_run : box17503_15_gram195_left.bind (run row17503Orientation.signs 28 0xa085506265a160a1a67161a95183a67161a953a8a3989381a671a98061a991a851a850a8a69797a6a694718397a187a190a1a381a081a980) = box17503_15_gram196_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa085506265a160a1a67161a95183a67161a953a8a3989381a671a98061a991a851a850a8a69797a6a694718397a187a190a1a381a081a980 box17503_15_gram196_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa085506265a160a1a67161a95183a67161a953a8a3989381a671a98061a991a851a850a8a69797a6 box17503_15_gram196_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa085506265a160a1a67161a95183a67161a953a8a3989381 box17503_15_gram196_run16_eq (box17503_15_gram196_run24_eq)))

def box17503_15_gram196 : Tree 11 := .close 28 0xa085506265a160a1a67161a95183a67161a953a8a3989381a671a98061a991a851a850a8a69797a6a694718397a187a190a1a381a081a980
private theorem box17503_15_gram196_checked : box17503_15_gram196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram195_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram196_run (by decide +kernel)

private def box17503_15_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram195_right.bind (run row17503Orientation.signs 8 0x64a9a28597a175a1a98051a8518787a190a1a081))).map Grid.toRows)
private def box17503_15_gram197_run0 : Option (Grid 11) := box17503_15_gram197_run0Rows.map Grid.ofRows
private theorem box17503_15_gram197_run0_eq : (box17503_15_gram195_right.bind (run row17503Orientation.signs 8 0x64a9a28597a175a1a98051a8518787a190a1a081)) = box17503_15_gram197_run0 := by decide +kernel

private def box17503_15_gram197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram197_run0.bind (run row17503Orientation.signs 2 0x64a9a285))).map Grid.toRows)
private def box17503_15_gram197_run8 : Option (Grid 11) := box17503_15_gram197_run8Rows.map Grid.ofRows
private theorem box17503_15_gram197_run8_eq : (box17503_15_gram197_run0.bind (run row17503Orientation.signs 2 0x64a9a285)) = box17503_15_gram197_run8 := by decide +kernel

private theorem box17503_15_gram197_run : box17503_15_gram195_right.bind (run row17503Orientation.signs 10 0x64a9a28597a175a1a98051a8518787a190a1a081) = box17503_15_gram197_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x64a9a28597a175a1a98051a8518787a190a1a081 box17503_15_gram197_run0_eq (box17503_15_gram197_run8_eq)

private def box17503_15_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram197_run8 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram197_left : Option (Grid 11) := box17503_15_gram197_leftRows.map Grid.ofRows
private theorem box17503_15_gram197_left_eq : splitChild? row17503Orientation.signs box17503_15_gram197_run8 0 0 1 8 (117554285930045) false = box17503_15_gram197_left := by decide +kernel

private def box17503_15_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram197_run8 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram197_right : Option (Grid 11) := box17503_15_gram197_rightRows.map Grid.ofRows
private theorem box17503_15_gram197_right_eq : splitChild? row17503Orientation.signs box17503_15_gram197_run8 0 0 1 8 (117554285930045) true = box17503_15_gram197_right := by decide +kernel

private def box17503_15_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram197_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a25121808031))).map Grid.toRows)
private def box17503_15_gram198_run0 : Option (Grid 11) := box17503_15_gram198_run0Rows.map Grid.ofRows
private theorem box17503_15_gram198_run0_eq : (box17503_15_gram197_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a25121808031)) = box17503_15_gram198_run0 := by decide +kernel

private theorem box17503_15_gram198_run : box17503_15_gram197_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a25121808031) = box17503_15_gram198_run0 :=
  box17503_15_gram198_run0_eq

def box17503_15_gram198 : Tree 11 := .close 8 0x21a77296a28592a182a1a25121808031
private theorem box17503_15_gram198_checked : box17503_15_gram198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram197_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram198_run (by decide +kernel)

private def box17503_15_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram197_right.bind (run row17503Orientation.signs 8 0xa152a291a2712180824021a972964296927682a592a14081a251725142a021a0a98051a8918484a1a081908140818031))).map Grid.toRows)
private def box17503_15_gram199_run0 : Option (Grid 11) := box17503_15_gram199_run0Rows.map Grid.ofRows
private theorem box17503_15_gram199_run0_eq : (box17503_15_gram197_right.bind (run row17503Orientation.signs 8 0xa152a291a2712180824021a972964296927682a592a14081a251725142a021a0a98051a8918484a1a081908140818031)) = box17503_15_gram199_run0 := by decide +kernel

private def box17503_15_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram199_run0.bind (run row17503Orientation.signs 8 0xa152a291a2712180824021a972964296927682a592a14081a251725142a021a0))).map Grid.toRows)
private def box17503_15_gram199_run8 : Option (Grid 11) := box17503_15_gram199_run8Rows.map Grid.ofRows
private theorem box17503_15_gram199_run8_eq : (box17503_15_gram199_run0.bind (run row17503Orientation.signs 8 0xa152a291a2712180824021a972964296927682a592a14081a251725142a021a0)) = box17503_15_gram199_run8 := by decide +kernel

private def box17503_15_gram199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram199_run8.bind (run row17503Orientation.signs 8 0xa152a291a2712180824021a972964296))).map Grid.toRows)
private def box17503_15_gram199_run16 : Option (Grid 11) := box17503_15_gram199_run16Rows.map Grid.ofRows
private theorem box17503_15_gram199_run16_eq : (box17503_15_gram199_run8.bind (run row17503Orientation.signs 8 0xa152a291a2712180824021a972964296)) = box17503_15_gram199_run16 := by decide +kernel

private theorem box17503_15_gram199_run : box17503_15_gram197_right.bind (run row17503Orientation.signs 24 0xa152a291a2712180824021a972964296927682a592a14081a251725142a021a0a98051a8918484a1a081908140818031) = box17503_15_gram199_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa152a291a2712180824021a972964296927682a592a14081a251725142a021a0a98051a8918484a1a081908140818031 box17503_15_gram199_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa152a291a2712180824021a972964296927682a592a14081a251725142a021a0 box17503_15_gram199_run8_eq (box17503_15_gram199_run16_eq))

def box17503_15_gram199 : Tree 11 := .close 24 0xa152a291a2712180824021a972964296927682a592a14081a251725142a021a0a98051a8918484a1a081908140818031
private theorem box17503_15_gram199_checked : box17503_15_gram199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram197_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram199_run (by decide +kernel)

def box17503_15_gram197 : Tree 11 := .split 10 0x64a9a28597a175a1a98051a8518787a190a1a081 1 8 (117554285930045) box17503_15_gram198 box17503_15_gram199
private theorem box17503_15_gram197_checked : box17503_15_gram197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram195_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram197_run box17503_15_gram197_left_eq box17503_15_gram197_right_eq box17503_15_gram198_checked box17503_15_gram199_checked

def box17503_15_gram195 : Tree 11 := .split 12 0x6194518364a953a8a980a31075a8908487a184a190a1a081 8 10 (-188816934543098) box17503_15_gram196 box17503_15_gram197
private theorem box17503_15_gram195_checked : box17503_15_gram195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram189_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram195_run box17503_15_gram195_left_eq box17503_15_gram195_right_eq box17503_15_gram196_checked box17503_15_gram197_checked

def box17503_15_gram189 : Tree 11 := .split 7 0xa0419041a9849184a08140818031 1 10 (66030530111298) box17503_15_gram190 box17503_15_gram195
private theorem box17503_15_gram189_checked : box17503_15_gram189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram188_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram189_run box17503_15_gram189_left_eq box17503_15_gram189_right_eq box17503_15_gram190_checked box17503_15_gram195_checked

private def box17503_15_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram188_right.bind (run row17503Orientation.signs 8 0x619464a9a98090a1a0414031a98090a14381a0419031403191a8a9849384718387a184a14381a0818031))).map Grid.toRows)
private def box17503_15_gram200_run0 : Option (Grid 11) := box17503_15_gram200_run0Rows.map Grid.ofRows
private theorem box17503_15_gram200_run0_eq : (box17503_15_gram188_right.bind (run row17503Orientation.signs 8 0x619464a9a98090a1a0414031a98090a14381a0419031403191a8a9849384718387a184a14381a0818031)) = box17503_15_gram200_run0 := by decide +kernel

private def box17503_15_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram200_run0.bind (run row17503Orientation.signs 8 0x619464a9a98090a1a0414031a98090a14381a0419031403191a8))).map Grid.toRows)
private def box17503_15_gram200_run8 : Option (Grid 11) := box17503_15_gram200_run8Rows.map Grid.ofRows
private theorem box17503_15_gram200_run8_eq : (box17503_15_gram200_run0.bind (run row17503Orientation.signs 8 0x619464a9a98090a1a0414031a98090a14381a0419031403191a8)) = box17503_15_gram200_run8 := by decide +kernel

private def box17503_15_gram200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram200_run8.bind (run row17503Orientation.signs 5 0x619464a9a98090a1a041))).map Grid.toRows)
private def box17503_15_gram200_run16 : Option (Grid 11) := box17503_15_gram200_run16Rows.map Grid.ofRows
private theorem box17503_15_gram200_run16_eq : (box17503_15_gram200_run8.bind (run row17503Orientation.signs 5 0x619464a9a98090a1a041)) = box17503_15_gram200_run16 := by decide +kernel

private theorem box17503_15_gram200_run : box17503_15_gram188_right.bind (run row17503Orientation.signs 21 0x619464a9a98090a1a0414031a98090a14381a0419031403191a8a9849384718387a184a14381a0818031) = box17503_15_gram200_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x619464a9a98090a1a0414031a98090a14381a0419031403191a8a9849384718387a184a14381a0818031 box17503_15_gram200_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x619464a9a98090a1a0414031a98090a14381a0419031403191a8 box17503_15_gram200_run8_eq (box17503_15_gram200_run16_eq))

private def box17503_15_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram200_run16 0 0 1 10 (66030530111298) false).map Grid.toRows)
private def box17503_15_gram200_left : Option (Grid 11) := box17503_15_gram200_leftRows.map Grid.ofRows
private theorem box17503_15_gram200_left_eq : splitChild? row17503Orientation.signs box17503_15_gram200_run16 0 0 1 10 (66030530111298) false = box17503_15_gram200_left := by decide +kernel

private def box17503_15_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram200_run16 0 0 1 10 (66030530111298) true).map Grid.toRows)
private def box17503_15_gram200_right : Option (Grid 11) := box17503_15_gram200_rightRows.map Grid.ofRows
private theorem box17503_15_gram200_right_eq : splitChild? row17503Orientation.signs box17503_15_gram200_run16 0 0 1 10 (66030530111298) true = box17503_15_gram200_right := by decide +kernel

private def box17503_15_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram200_left.bind (run row17503Orientation.signs 8 0x605265a161a051a051a45062605265a1a671548061a9506265a160a1a67161a95183a671a98061a953a850a8a671a341a041403161a9a6974381a98097a184a190a1a371a041))).map Grid.toRows)
private def box17503_15_gram201_run0 : Option (Grid 11) := box17503_15_gram201_run0Rows.map Grid.ofRows
private theorem box17503_15_gram201_run0_eq : (box17503_15_gram200_left.bind (run row17503Orientation.signs 8 0x605265a161a051a051a45062605265a1a671548061a9506265a160a1a67161a95183a671a98061a953a850a8a671a341a041403161a9a6974381a98097a184a190a1a371a041)) = box17503_15_gram201_run0 := by decide +kernel

private def box17503_15_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram201_run0.bind (run row17503Orientation.signs 8 0x605265a161a051a051a45062605265a1a671548061a9506265a160a1a67161a95183a671a98061a953a850a8a671a341a041403161a9))).map Grid.toRows)
private def box17503_15_gram201_run8 : Option (Grid 11) := box17503_15_gram201_run8Rows.map Grid.ofRows
private theorem box17503_15_gram201_run8_eq : (box17503_15_gram201_run0.bind (run row17503Orientation.signs 8 0x605265a161a051a051a45062605265a1a671548061a9506265a160a1a67161a95183a671a98061a953a850a8a671a341a041403161a9)) = box17503_15_gram201_run8 := by decide +kernel

private def box17503_15_gram201_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram201_run8.bind (run row17503Orientation.signs 8 0x605265a161a051a051a45062605265a1a671548061a9506265a160a1a67161a95183a671a980))).map Grid.toRows)
private def box17503_15_gram201_run16 : Option (Grid 11) := box17503_15_gram201_run16Rows.map Grid.ofRows
private theorem box17503_15_gram201_run16_eq : (box17503_15_gram201_run8.bind (run row17503Orientation.signs 8 0x605265a161a051a051a45062605265a1a671548061a9506265a160a1a67161a95183a671a980)) = box17503_15_gram201_run16 := by decide +kernel

private def box17503_15_gram201_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram201_run16.bind (run row17503Orientation.signs 8 0x605265a161a051a051a45062605265a1a671548061a9))).map Grid.toRows)
private def box17503_15_gram201_run24 : Option (Grid 11) := box17503_15_gram201_run24Rows.map Grid.ofRows
private theorem box17503_15_gram201_run24_eq : (box17503_15_gram201_run16.bind (run row17503Orientation.signs 8 0x605265a161a051a051a45062605265a1a671548061a9)) = box17503_15_gram201_run24 := by decide +kernel

private def box17503_15_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram201_run24.bind (run row17503Orientation.signs 3 0x605265a161a0))).map Grid.toRows)
private def box17503_15_gram201_run32 : Option (Grid 11) := box17503_15_gram201_run32Rows.map Grid.ofRows
private theorem box17503_15_gram201_run32_eq : (box17503_15_gram201_run24.bind (run row17503Orientation.signs 3 0x605265a161a0)) = box17503_15_gram201_run32 := by decide +kernel

private theorem box17503_15_gram201_run : box17503_15_gram200_left.bind (run row17503Orientation.signs 35 0x605265a161a051a051a45062605265a1a671548061a9506265a160a1a67161a95183a671a98061a953a850a8a671a341a041403161a9a6974381a98097a184a190a1a371a041) = box17503_15_gram201_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x605265a161a051a051a45062605265a1a671548061a9506265a160a1a67161a95183a671a98061a953a850a8a671a341a041403161a9a6974381a98097a184a190a1a371a041 box17503_15_gram201_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x605265a161a051a051a45062605265a1a671548061a9506265a160a1a67161a95183a671a98061a953a850a8a671a341a041403161a9 box17503_15_gram201_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x605265a161a051a051a45062605265a1a671548061a9506265a160a1a67161a95183a671a980 box17503_15_gram201_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x605265a161a051a051a45062605265a1a671548061a9 box17503_15_gram201_run24_eq (box17503_15_gram201_run32_eq))))

def box17503_15_gram201 : Tree 11 := .close 35 0x605265a161a051a051a45062605265a1a671548061a9506265a160a1a67161a95183a671a98061a953a850a8a671a341a041403161a9a6974381a98097a184a190a1a371a041
private theorem box17503_15_gram201_checked : box17503_15_gram201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram200_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram201_run (by decide +kernel)

private def box17503_15_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram200_right.bind (run row17503Orientation.signs 8 0x8761872121a0862082a5a0855062605265a160a1a671a271726161a9a67121a0a98061a950a8518390a1a671a041403161a953a8a398a697729697a192a193814381a37121a0a98091a851a8718387a184a190a1a081))).map Grid.toRows)
private def box17503_15_gram202_run0 : Option (Grid 11) := box17503_15_gram202_run0Rows.map Grid.ofRows
private theorem box17503_15_gram202_run0_eq : (box17503_15_gram200_right.bind (run row17503Orientation.signs 8 0x8761872121a0862082a5a0855062605265a160a1a671a271726161a9a67121a0a98061a950a8518390a1a671a041403161a953a8a398a697729697a192a193814381a37121a0a98091a851a8718387a184a190a1a081)) = box17503_15_gram202_run0 := by decide +kernel

private def box17503_15_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram202_run0.bind (run row17503Orientation.signs 8 0x8761872121a0862082a5a0855062605265a160a1a671a271726161a9a67121a0a98061a950a8518390a1a671a041403161a953a8a398a697729697a192a193814381a37121a0))).map Grid.toRows)
private def box17503_15_gram202_run8 : Option (Grid 11) := box17503_15_gram202_run8Rows.map Grid.ofRows
private theorem box17503_15_gram202_run8_eq : (box17503_15_gram202_run0.bind (run row17503Orientation.signs 8 0x8761872121a0862082a5a0855062605265a160a1a671a271726161a9a67121a0a98061a950a8518390a1a671a041403161a953a8a398a697729697a192a193814381a37121a0)) = box17503_15_gram202_run8 := by decide +kernel

private def box17503_15_gram202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram202_run8.bind (run row17503Orientation.signs 8 0x8761872121a0862082a5a0855062605265a160a1a671a271726161a9a67121a0a98061a950a8518390a1a671a041403161a953a8a398))).map Grid.toRows)
private def box17503_15_gram202_run16 : Option (Grid 11) := box17503_15_gram202_run16Rows.map Grid.ofRows
private theorem box17503_15_gram202_run16_eq : (box17503_15_gram202_run8.bind (run row17503Orientation.signs 8 0x8761872121a0862082a5a0855062605265a160a1a671a271726161a9a67121a0a98061a950a8518390a1a671a041403161a953a8a398)) = box17503_15_gram202_run16 := by decide +kernel

private def box17503_15_gram202_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram202_run16.bind (run row17503Orientation.signs 8 0x8761872121a0862082a5a0855062605265a160a1a671a271726161a9a67121a0a98061a950a8))).map Grid.toRows)
private def box17503_15_gram202_run24 : Option (Grid 11) := box17503_15_gram202_run24Rows.map Grid.ofRows
private theorem box17503_15_gram202_run24_eq : (box17503_15_gram202_run16.bind (run row17503Orientation.signs 8 0x8761872121a0862082a5a0855062605265a160a1a671a271726161a9a67121a0a98061a950a8)) = box17503_15_gram202_run24 := by decide +kernel

private def box17503_15_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram202_run24.bind (run row17503Orientation.signs 8 0x8761872121a0862082a5a0855062605265a160a1a671))).map Grid.toRows)
private def box17503_15_gram202_run32 : Option (Grid 11) := box17503_15_gram202_run32Rows.map Grid.ofRows
private theorem box17503_15_gram202_run32_eq : (box17503_15_gram202_run24.bind (run row17503Orientation.signs 8 0x8761872121a0862082a5a0855062605265a160a1a671)) = box17503_15_gram202_run32 := by decide +kernel

private def box17503_15_gram202_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram202_run32.bind (run row17503Orientation.signs 3 0x8761872121a0))).map Grid.toRows)
private def box17503_15_gram202_run40 : Option (Grid 11) := box17503_15_gram202_run40Rows.map Grid.ofRows
private theorem box17503_15_gram202_run40_eq : (box17503_15_gram202_run32.bind (run row17503Orientation.signs 3 0x8761872121a0)) = box17503_15_gram202_run40 := by decide +kernel

private theorem box17503_15_gram202_run : box17503_15_gram200_right.bind (run row17503Orientation.signs 43 0x8761872121a0862082a5a0855062605265a160a1a671a271726161a9a67121a0a98061a950a8518390a1a671a041403161a953a8a398a697729697a192a193814381a37121a0a98091a851a8718387a184a190a1a081) = box17503_15_gram202_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x8761872121a0862082a5a0855062605265a160a1a671a271726161a9a67121a0a98061a950a8518390a1a671a041403161a953a8a398a697729697a192a193814381a37121a0a98091a851a8718387a184a190a1a081 box17503_15_gram202_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x8761872121a0862082a5a0855062605265a160a1a671a271726161a9a67121a0a98061a950a8518390a1a671a041403161a953a8a398a697729697a192a193814381a37121a0 box17503_15_gram202_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x8761872121a0862082a5a0855062605265a160a1a671a271726161a9a67121a0a98061a950a8518390a1a671a041403161a953a8a398 box17503_15_gram202_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x8761872121a0862082a5a0855062605265a160a1a671a271726161a9a67121a0a98061a950a8 box17503_15_gram202_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x8761872121a0862082a5a0855062605265a160a1a671 box17503_15_gram202_run32_eq (box17503_15_gram202_run40_eq)))))

def box17503_15_gram202 : Tree 11 := .close 43 0x8761872121a0862082a5a0855062605265a160a1a671a271726161a9a67121a0a98061a950a8518390a1a671a041403161a953a8a398a697729697a192a193814381a37121a0a98091a851a8718387a184a190a1a081
private theorem box17503_15_gram202_checked : box17503_15_gram202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram200_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram202_run (by decide +kernel)

def box17503_15_gram200 : Tree 11 := .split 21 0x619464a9a98090a1a0414031a98090a14381a0419031403191a8a9849384718387a184a14381a0818031 1 10 (66030530111298) box17503_15_gram201 box17503_15_gram202
private theorem box17503_15_gram200_checked : box17503_15_gram200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram188_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram200_run box17503_15_gram200_left_eq box17503_15_gram200_right_eq box17503_15_gram201_checked box17503_15_gram202_checked

def box17503_15_gram188 : Tree 11 := .split 1 0x84a1 1 8 (129488755795221) box17503_15_gram189 box17503_15_gram200
private theorem box17503_15_gram188_checked : box17503_15_gram188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram187_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram188_run box17503_15_gram188_left_eq box17503_15_gram188_right_eq box17503_15_gram189_checked box17503_15_gram200_checked

private theorem box17503_15_gram203_run : box17503_15_gram187_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram187_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram187_right

private def box17503_15_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram187_right 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram203_left : Option (Grid 11) := box17503_15_gram203_leftRows.map Grid.ofRows
private theorem box17503_15_gram203_left_eq : splitChild? row17503Orientation.signs box17503_15_gram187_right 0 0 1 8 (129488755795221) false = box17503_15_gram203_left := by decide +kernel

private def box17503_15_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram187_right 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram203_right : Option (Grid 11) := box17503_15_gram203_rightRows.map Grid.ofRows
private theorem box17503_15_gram203_right_eq : splitChild? row17503Orientation.signs box17503_15_gram187_right 0 0 1 8 (129488755795221) true = box17503_15_gram203_right := by decide +kernel

private def box17503_15_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram203_left.bind (run row17503Orientation.signs 8 0x518353a8a310a081a041904140818031))).map Grid.toRows)
private def box17503_15_gram204_run0 : Option (Grid 11) := box17503_15_gram204_run0Rows.map Grid.ofRows
private theorem box17503_15_gram204_run0_eq : (box17503_15_gram203_left.bind (run row17503Orientation.signs 8 0x518353a8a310a081a041904140818031)) = box17503_15_gram204_run0 := by decide +kernel

private theorem box17503_15_gram204_run : box17503_15_gram203_left.bind (run row17503Orientation.signs 8 0x518353a8a310a081a041904140818031) = box17503_15_gram204_run0 :=
  box17503_15_gram204_run0_eq

private def box17503_15_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram204_run0 0 0 1 10 (66030530111298) false).map Grid.toRows)
private def box17503_15_gram204_left : Option (Grid 11) := box17503_15_gram204_leftRows.map Grid.ofRows
private theorem box17503_15_gram204_left_eq : splitChild? row17503Orientation.signs box17503_15_gram204_run0 0 0 1 10 (66030530111298) false = box17503_15_gram204_left := by decide +kernel

private def box17503_15_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram204_run0 0 0 1 10 (66030530111298) true).map Grid.toRows)
private def box17503_15_gram204_right : Option (Grid 11) := box17503_15_gram204_rightRows.map Grid.ofRows
private theorem box17503_15_gram204_right_eq : splitChild? row17503Orientation.signs box17503_15_gram204_run0 0 0 1 10 (66030530111298) true = box17503_15_gram204_right := by decide +kernel

private def box17503_15_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram204_left.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_15_gram205_run0 : Option (Grid 11) := box17503_15_gram205_run0Rows.map Grid.ofRows
private theorem box17503_15_gram205_run0_eq : (box17503_15_gram204_left.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_15_gram205_run0 := by decide +kernel

private theorem box17503_15_gram205_run : box17503_15_gram204_left.bind (run row17503Orientation.signs 1 0x75a8) = box17503_15_gram205_run0 :=
  box17503_15_gram205_run0_eq

private def box17503_15_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram205_run0 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram205_left : Option (Grid 11) := box17503_15_gram205_leftRows.map Grid.ofRows
private theorem box17503_15_gram205_left_eq : splitChild? row17503Orientation.signs box17503_15_gram205_run0 0 0 8 10 (-164259653656738) false = box17503_15_gram205_left := by decide +kernel

private def box17503_15_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram205_run0 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram205_right : Option (Grid 11) := box17503_15_gram205_rightRows.map Grid.ofRows
private theorem box17503_15_gram205_right_eq : splitChild? row17503Orientation.signs box17503_15_gram205_run0 0 0 8 10 (-164259653656738) true = box17503_15_gram205_right := by decide +kernel

private def box17503_15_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram205_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28597a182a0a980a285918482a1215050a850a2a05275a1a25184a051a850a8a381a081))).map Grid.toRows)
private def box17503_15_gram206_run0 : Option (Grid 11) := box17503_15_gram206_run0Rows.map Grid.ofRows
private theorem box17503_15_gram206_run0_eq : (box17503_15_gram205_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28597a182a0a980a285918482a1215050a850a2a05275a1a25184a051a850a8a381a081)) = box17503_15_gram206_run0 := by decide +kernel

private def box17503_15_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram206_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28597a182a0a980a285918482a1215050a850a2))).map Grid.toRows)
private def box17503_15_gram206_run8 : Option (Grid 11) := box17503_15_gram206_run8Rows.map Grid.ofRows
private theorem box17503_15_gram206_run8_eq : (box17503_15_gram206_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28597a182a0a980a285918482a1215050a850a2)) = box17503_15_gram206_run8 := by decide +kernel

private def box17503_15_gram206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram206_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28597a1))).map Grid.toRows)
private def box17503_15_gram206_run16 : Option (Grid 11) := box17503_15_gram206_run16Rows.map Grid.ofRows
private theorem box17503_15_gram206_run16_eq : (box17503_15_gram206_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a572a5a28597a1)) = box17503_15_gram206_run16 := by decide +kernel

private theorem box17503_15_gram206_run : box17503_15_gram205_left.bind (run row17503Orientation.signs 24 0x312021a932a8927682a572a5a28597a182a0a980a285918482a1215050a850a2a05275a1a25184a051a850a8a381a081) = box17503_15_gram206_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312021a932a8927682a572a5a28597a182a0a980a285918482a1215050a850a2a05275a1a25184a051a850a8a381a081 box17503_15_gram206_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312021a932a8927682a572a5a28597a182a0a980a285918482a1215050a850a2 box17503_15_gram206_run8_eq (box17503_15_gram206_run16_eq))

def box17503_15_gram206 : Tree 11 := .close 24 0x312021a932a8927682a572a5a28597a182a0a980a285918482a1215050a850a2a05275a1a25184a051a850a8a381a081
private theorem box17503_15_gram206_checked : box17503_15_gram206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram205_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram206_run (by decide +kernel)

private def box17503_15_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram205_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285728597a175a1873182a0a98051a8a28591849084718387a184a182a1a381a081))).map Grid.toRows)
private def box17503_15_gram207_run0 : Option (Grid 11) := box17503_15_gram207_run0Rows.map Grid.ofRows
private theorem box17503_15_gram207_run0_eq : (box17503_15_gram205_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285728597a175a1873182a0a98051a8a28591849084718387a184a182a1a381a081)) = box17503_15_gram207_run0 := by decide +kernel

private def box17503_15_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram207_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285728597a175a1873182a0a98051a8a285))).map Grid.toRows)
private def box17503_15_gram207_run8 : Option (Grid 11) := box17503_15_gram207_run8Rows.map Grid.ofRows
private theorem box17503_15_gram207_run8_eq : (box17503_15_gram207_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a285728597a175a1873182a0a98051a8a285)) = box17503_15_gram207_run8 := by decide +kernel

private def box17503_15_gram207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram207_run8.bind (run row17503Orientation.signs 6 0x312021a932a8927682a5a285))).map Grid.toRows)
private def box17503_15_gram207_run16 : Option (Grid 11) := box17503_15_gram207_run16Rows.map Grid.ofRows
private theorem box17503_15_gram207_run16_eq : (box17503_15_gram207_run8.bind (run row17503Orientation.signs 6 0x312021a932a8927682a5a285)) = box17503_15_gram207_run16 := by decide +kernel

private theorem box17503_15_gram207_run : box17503_15_gram205_right.bind (run row17503Orientation.signs 22 0x312021a932a8927682a5a285728597a175a1873182a0a98051a8a28591849084718387a184a182a1a381a081) = box17503_15_gram207_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312021a932a8927682a5a285728597a175a1873182a0a98051a8a28591849084718387a184a182a1a381a081 box17503_15_gram207_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a932a8927682a5a285728597a175a1873182a0a98051a8a285 box17503_15_gram207_run8_eq (box17503_15_gram207_run16_eq))

def box17503_15_gram207 : Tree 11 := .close 22 0x312021a932a8927682a5a285728597a175a1873182a0a98051a8a28591849084718387a184a182a1a381a081
private theorem box17503_15_gram207_checked : box17503_15_gram207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram205_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram207_run (by decide +kernel)

def box17503_15_gram205 : Tree 11 := .split 1 0x75a8 8 10 (-164259653656738) box17503_15_gram206 box17503_15_gram207
private theorem box17503_15_gram205_checked : box17503_15_gram205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram204_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram205_run box17503_15_gram205_left_eq box17503_15_gram205_right_eq box17503_15_gram206_checked box17503_15_gram207_checked

private theorem box17503_15_gram208_run : box17503_15_gram204_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram204_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram204_right

private def box17503_15_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram204_right 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram208_left : Option (Grid 11) := box17503_15_gram208_leftRows.map Grid.ofRows
private theorem box17503_15_gram208_left_eq : splitChild? row17503Orientation.signs box17503_15_gram204_right 0 0 8 10 (-164259653656738) false = box17503_15_gram208_left := by decide +kernel

private def box17503_15_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram204_right 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram208_right : Option (Grid 11) := box17503_15_gram208_rightRows.map Grid.ofRows
private theorem box17503_15_gram208_right_eq : splitChild? row17503Orientation.signs box17503_15_gram204_right 0 0 8 10 (-164259653656738) true = box17503_15_gram208_right := by decide +kernel

private def box17503_15_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram208_left.bind (run row17503Orientation.signs 8 0x97a1a98082a591849084a25184a051a8))).map Grid.toRows)
private def box17503_15_gram209_run0 : Option (Grid 11) := box17503_15_gram209_run0Rows.map Grid.ofRows
private theorem box17503_15_gram209_run0_eq : (box17503_15_gram208_left.bind (run row17503Orientation.signs 8 0x97a1a98082a591849084a25184a051a8)) = box17503_15_gram209_run0 := by decide +kernel

private theorem box17503_15_gram209_run : box17503_15_gram208_left.bind (run row17503Orientation.signs 8 0x97a1a98082a591849084a25184a051a8) = box17503_15_gram209_run0 :=
  box17503_15_gram209_run0_eq

private def box17503_15_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram209_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram209_left : Option (Grid 11) := box17503_15_gram209_leftRows.map Grid.ofRows
private theorem box17503_15_gram209_left_eq : splitChild? row17503Orientation.signs box17503_15_gram209_run0 0 0 1 8 (117554285930045) false = box17503_15_gram209_left := by decide +kernel

private def box17503_15_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram209_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram209_right : Option (Grid 11) := box17503_15_gram209_rightRows.map Grid.ofRows
private theorem box17503_15_gram209_right_eq : splitChild? row17503Orientation.signs box17503_15_gram209_run0 0 0 1 8 (117554285930045) true = box17503_15_gram209_right := by decide +kernel

private def box17503_15_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram209_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a182a1a281a2512180215051a850a8918450a287a184a1a081))).map Grid.toRows)
private def box17503_15_gram210_run0 : Option (Grid 11) := box17503_15_gram210_run0Rows.map Grid.ofRows
private theorem box17503_15_gram210_run0_eq : (box17503_15_gram209_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a182a1a281a2512180215051a850a8918450a287a184a1a081)) = box17503_15_gram210_run0 := by decide +kernel

private def box17503_15_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram210_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a182a1a281a2512180))).map Grid.toRows)
private def box17503_15_gram210_run8 : Option (Grid 11) := box17503_15_gram210_run8Rows.map Grid.ofRows
private theorem box17503_15_gram210_run8_eq : (box17503_15_gram210_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a182a1a281a2512180)) = box17503_15_gram210_run8 := by decide +kernel

private def box17503_15_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram210_run8.bind (run row17503Orientation.signs 2 0x21a72187))).map Grid.toRows)
private def box17503_15_gram210_run16 : Option (Grid 11) := box17503_15_gram210_run16Rows.map Grid.ofRows
private theorem box17503_15_gram210_run16_eq : (box17503_15_gram210_run8.bind (run row17503Orientation.signs 2 0x21a72187)) = box17503_15_gram210_run16 := by decide +kernel

private theorem box17503_15_gram210_run : box17503_15_gram209_left.bind (run row17503Orientation.signs 18 0x21a72187729682a5a28592a182a1a281a2512180215051a850a8918450a287a184a1a081) = box17503_15_gram210_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a72187729682a5a28592a182a1a281a2512180215051a850a8918450a287a184a1a081 box17503_15_gram210_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a72187729682a5a28592a182a1a281a2512180 box17503_15_gram210_run8_eq (box17503_15_gram210_run16_eq))

def box17503_15_gram210 : Tree 11 := .close 18 0x21a72187729682a5a28592a182a1a281a2512180215051a850a8918450a287a184a1a081
private theorem box17503_15_gram210_checked : box17503_15_gram210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram209_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram210_run (by decide +kernel)

private def box17503_15_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram209_right.bind (run row17503Orientation.signs 8 0x21a772969276a28592a182a172a1a251a9802180215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_15_gram211_run0 : Option (Grid 11) := box17503_15_gram211_run0Rows.map Grid.ofRows
private theorem box17503_15_gram211_run0_eq : (box17503_15_gram209_right.bind (run row17503Orientation.signs 8 0x21a772969276a28592a182a172a1a251a9802180215051a850a8918484a1a0818031)) = box17503_15_gram211_run0 := by decide +kernel

private def box17503_15_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram211_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a182a172a1a251a980))).map Grid.toRows)
private def box17503_15_gram211_run8 : Option (Grid 11) := box17503_15_gram211_run8Rows.map Grid.ofRows
private theorem box17503_15_gram211_run8_eq : (box17503_15_gram211_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a182a172a1a251a980)) = box17503_15_gram211_run8 := by decide +kernel

private def box17503_15_gram211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram211_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_15_gram211_run16 : Option (Grid 11) := box17503_15_gram211_run16Rows.map Grid.ofRows
private theorem box17503_15_gram211_run16_eq : (box17503_15_gram211_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_15_gram211_run16 := by decide +kernel

private theorem box17503_15_gram211_run : box17503_15_gram209_right.bind (run row17503Orientation.signs 17 0x21a772969276a28592a182a172a1a251a9802180215051a850a8918484a1a0818031) = box17503_15_gram211_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a772969276a28592a182a172a1a251a9802180215051a850a8918484a1a0818031 box17503_15_gram211_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a772969276a28592a182a172a1a251a980 box17503_15_gram211_run8_eq (box17503_15_gram211_run16_eq))

def box17503_15_gram211 : Tree 11 := .close 17 0x21a772969276a28592a182a172a1a251a9802180215051a850a8918484a1a0818031
private theorem box17503_15_gram211_checked : box17503_15_gram211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram209_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram211_run (by decide +kernel)

def box17503_15_gram209 : Tree 11 := .split 8 0x97a1a98082a591849084a25184a051a8 1 8 (117554285930045) box17503_15_gram210 box17503_15_gram211
private theorem box17503_15_gram209_checked : box17503_15_gram209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram208_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram209_run box17503_15_gram209_left_eq box17503_15_gram209_right_eq box17503_15_gram210_checked box17503_15_gram211_checked

private def box17503_15_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram208_right.bind (run row17503Orientation.signs 3 0xa25151a850a8))).map Grid.toRows)
private def box17503_15_gram212_run0 : Option (Grid 11) := box17503_15_gram212_run0Rows.map Grid.ofRows
private theorem box17503_15_gram212_run0_eq : (box17503_15_gram208_right.bind (run row17503Orientation.signs 3 0xa25151a850a8)) = box17503_15_gram212_run0 := by decide +kernel

private theorem box17503_15_gram212_run : box17503_15_gram208_right.bind (run row17503Orientation.signs 3 0xa25151a850a8) = box17503_15_gram212_run0 :=
  box17503_15_gram212_run0_eq

private def box17503_15_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram212_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram212_left : Option (Grid 11) := box17503_15_gram212_leftRows.map Grid.ofRows
private theorem box17503_15_gram212_left_eq : splitChild? row17503Orientation.signs box17503_15_gram212_run0 0 0 1 8 (117554285930045) false = box17503_15_gram212_left := by decide +kernel

private def box17503_15_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram212_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram212_right : Option (Grid 11) := box17503_15_gram212_rightRows.map Grid.ofRows
private theorem box17503_15_gram212_right_eq : splitChild? row17503Orientation.signs box17503_15_gram212_run0 0 0 1 8 (117554285930045) true = box17503_15_gram212_right := by decide +kernel

private def box17503_15_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram212_left.bind (run row17503Orientation.signs 8 0xa28082a5a285a08550a282a1a0818031))).map Grid.toRows)
private def box17503_15_gram213_run0 : Option (Grid 11) := box17503_15_gram213_run0Rows.map Grid.ofRows
private theorem box17503_15_gram213_run0_eq : (box17503_15_gram212_left.bind (run row17503Orientation.signs 8 0xa28082a5a285a08550a282a1a0818031)) = box17503_15_gram213_run0 := by decide +kernel

private theorem box17503_15_gram213_run : box17503_15_gram212_left.bind (run row17503Orientation.signs 8 0xa28082a5a285a08550a282a1a0818031) = box17503_15_gram213_run0 :=
  box17503_15_gram213_run0_eq

def box17503_15_gram213 : Tree 11 := .close 8 0xa28082a5a285a08550a282a1a0818031
private theorem box17503_15_gram213_checked : box17503_15_gram213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram212_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram213_run (by decide +kernel)

private def box17503_15_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram212_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a251a9802180215051a850a89184908450a284a1a081))).map Grid.toRows)
private def box17503_15_gram214_run0 : Option (Grid 11) := box17503_15_gram214_run0Rows.map Grid.ofRows
private theorem box17503_15_gram214_run0_eq : (box17503_15_gram212_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a251a9802180215051a850a89184908450a284a1a081)) = box17503_15_gram214_run0 := by decide +kernel

private def box17503_15_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram214_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a251a9802180))).map Grid.toRows)
private def box17503_15_gram214_run8 : Option (Grid 11) := box17503_15_gram214_run8Rows.map Grid.ofRows
private theorem box17503_15_gram214_run8_eq : (box17503_15_gram214_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a251a9802180)) = box17503_15_gram214_run8 := by decide +kernel

private def box17503_15_gram214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram214_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_15_gram214_run16 : Option (Grid 11) := box17503_15_gram214_run16Rows.map Grid.ofRows
private theorem box17503_15_gram214_run16_eq : (box17503_15_gram214_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_15_gram214_run16 := by decide +kernel

private theorem box17503_15_gram214_run : box17503_15_gram212_right.bind (run row17503Orientation.signs 17 0x21a77296a28597a192a182a1a251a9802180215051a850a89184908450a284a1a081) = box17503_15_gram214_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a28597a192a182a1a251a9802180215051a850a89184908450a284a1a081 box17503_15_gram214_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28597a192a182a1a251a9802180 box17503_15_gram214_run8_eq (box17503_15_gram214_run16_eq))

def box17503_15_gram214 : Tree 11 := .close 17 0x21a77296a28597a192a182a1a251a9802180215051a850a89184908450a284a1a081
private theorem box17503_15_gram214_checked : box17503_15_gram214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram212_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram214_run (by decide +kernel)

def box17503_15_gram212 : Tree 11 := .split 3 0xa25151a850a8 1 8 (117554285930045) box17503_15_gram213 box17503_15_gram214
private theorem box17503_15_gram212_checked : box17503_15_gram212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram208_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram212_run box17503_15_gram212_left_eq box17503_15_gram212_right_eq box17503_15_gram213_checked box17503_15_gram214_checked

def box17503_15_gram208 : Tree 11 := .split 0 0x0 8 10 (-164259653656738) box17503_15_gram209 box17503_15_gram212
private theorem box17503_15_gram208_checked : box17503_15_gram208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram204_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram208_run box17503_15_gram208_left_eq box17503_15_gram208_right_eq box17503_15_gram209_checked box17503_15_gram212_checked

def box17503_15_gram204 : Tree 11 := .split 8 0x518353a8a310a081a041904140818031 1 10 (66030530111298) box17503_15_gram205 box17503_15_gram208
private theorem box17503_15_gram204_checked : box17503_15_gram204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram203_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram204_run box17503_15_gram204_left_eq box17503_15_gram204_right_eq box17503_15_gram205_checked box17503_15_gram208_checked

private def box17503_15_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram203_right.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_15_gram215_run0 : Option (Grid 11) := box17503_15_gram215_run0Rows.map Grid.ofRows
private theorem box17503_15_gram215_run0_eq : (box17503_15_gram203_right.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_15_gram215_run0 := by decide +kernel

private theorem box17503_15_gram215_run : box17503_15_gram203_right.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_15_gram215_run0 :=
  box17503_15_gram215_run0_eq

private def box17503_15_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram215_run0 0 0 1 10 (66030530111298) false).map Grid.toRows)
private def box17503_15_gram215_left : Option (Grid 11) := box17503_15_gram215_leftRows.map Grid.ofRows
private theorem box17503_15_gram215_left_eq : splitChild? row17503Orientation.signs box17503_15_gram215_run0 0 0 1 10 (66030530111298) false = box17503_15_gram215_left := by decide +kernel

private def box17503_15_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram215_run0 0 0 1 10 (66030530111298) true).map Grid.toRows)
private def box17503_15_gram215_right : Option (Grid 11) := box17503_15_gram215_rightRows.map Grid.ofRows
private theorem box17503_15_gram215_right_eq : splitChild? row17503Orientation.signs box17503_15_gram215_run0 0 0 1 10 (66030530111298) true = box17503_15_gram215_right := by decide +kernel

private def box17503_15_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram215_left.bind (run row17503Orientation.signs 8 0x51839083938153a89184a381a371a341a041))).map Grid.toRows)
private def box17503_15_gram216_run0 : Option (Grid 11) := box17503_15_gram216_run0Rows.map Grid.ofRows
private theorem box17503_15_gram216_run0_eq : (box17503_15_gram215_left.bind (run row17503Orientation.signs 8 0x51839083938153a89184a381a371a341a041)) = box17503_15_gram216_run0 := by decide +kernel

private def box17503_15_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram216_run0.bind (run row17503Orientation.signs 1 0x5183))).map Grid.toRows)
private def box17503_15_gram216_run8 : Option (Grid 11) := box17503_15_gram216_run8Rows.map Grid.ofRows
private theorem box17503_15_gram216_run8_eq : (box17503_15_gram216_run0.bind (run row17503Orientation.signs 1 0x5183)) = box17503_15_gram216_run8 := by decide +kernel

private theorem box17503_15_gram216_run : box17503_15_gram215_left.bind (run row17503Orientation.signs 9 0x51839083938153a89184a381a371a341a041) = box17503_15_gram216_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51839083938153a89184a381a371a341a041 box17503_15_gram216_run0_eq (box17503_15_gram216_run8_eq)

private def box17503_15_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram216_run8 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram216_left : Option (Grid 11) := box17503_15_gram216_leftRows.map Grid.ofRows
private theorem box17503_15_gram216_left_eq : splitChild? row17503Orientation.signs box17503_15_gram216_run8 0 0 8 10 (-164259653656738) false = box17503_15_gram216_left := by decide +kernel

private def box17503_15_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram216_run8 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram216_right : Option (Grid 11) := box17503_15_gram216_rightRows.map Grid.ofRows
private theorem box17503_15_gram216_right_eq : splitChild? row17503Orientation.signs box17503_15_gram216_run8 0 0 8 10 (-164259653656738) true = box17503_15_gram216_right := by decide +kernel

private def box17503_15_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram216_left.bind (run row17503Orientation.signs 8 0x21a921a77296927672a5a285824392a1a25142a021a0321021a94296927697a192a1a251725121a0a25121a0a98064a975a190a1a251a98051a890a14381a980512050a8918484a1a081))).map Grid.toRows)
private def box17503_15_gram217_run0 : Option (Grid 11) := box17503_15_gram217_run0Rows.map Grid.ofRows
private theorem box17503_15_gram217_run0_eq : (box17503_15_gram216_left.bind (run row17503Orientation.signs 8 0x21a921a77296927672a5a285824392a1a25142a021a0321021a94296927697a192a1a251725121a0a25121a0a98064a975a190a1a251a98051a890a14381a980512050a8918484a1a081)) = box17503_15_gram217_run0 := by decide +kernel

private def box17503_15_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram217_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927672a5a285824392a1a25142a021a0321021a94296927697a192a1a251725121a0a25121a0a98064a975a190a1a251a98051a8))).map Grid.toRows)
private def box17503_15_gram217_run8 : Option (Grid 11) := box17503_15_gram217_run8Rows.map Grid.ofRows
private theorem box17503_15_gram217_run8_eq : (box17503_15_gram217_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927672a5a285824392a1a25142a021a0321021a94296927697a192a1a251725121a0a25121a0a98064a975a190a1a251a98051a8)) = box17503_15_gram217_run8 := by decide +kernel

private def box17503_15_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram217_run8.bind (run row17503Orientation.signs 8 0x21a921a77296927672a5a285824392a1a25142a021a0321021a94296927697a192a1a251725121a0a251))).map Grid.toRows)
private def box17503_15_gram217_run16 : Option (Grid 11) := box17503_15_gram217_run16Rows.map Grid.ofRows
private theorem box17503_15_gram217_run16_eq : (box17503_15_gram217_run8.bind (run row17503Orientation.signs 8 0x21a921a77296927672a5a285824392a1a25142a021a0321021a94296927697a192a1a251725121a0a251)) = box17503_15_gram217_run16 := by decide +kernel

private def box17503_15_gram217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram217_run16.bind (run row17503Orientation.signs 8 0x21a921a77296927672a5a285824392a1a25142a021a0321021a9))).map Grid.toRows)
private def box17503_15_gram217_run24 : Option (Grid 11) := box17503_15_gram217_run24Rows.map Grid.ofRows
private theorem box17503_15_gram217_run24_eq : (box17503_15_gram217_run16.bind (run row17503Orientation.signs 8 0x21a921a77296927672a5a285824392a1a25142a021a0321021a9)) = box17503_15_gram217_run24 := by decide +kernel

private def box17503_15_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram217_run24.bind (run row17503Orientation.signs 5 0x21a921a77296927672a5))).map Grid.toRows)
private def box17503_15_gram217_run32 : Option (Grid 11) := box17503_15_gram217_run32Rows.map Grid.ofRows
private theorem box17503_15_gram217_run32_eq : (box17503_15_gram217_run24.bind (run row17503Orientation.signs 5 0x21a921a77296927672a5)) = box17503_15_gram217_run32 := by decide +kernel

private theorem box17503_15_gram217_run : box17503_15_gram216_left.bind (run row17503Orientation.signs 37 0x21a921a77296927672a5a285824392a1a25142a021a0321021a94296927697a192a1a251725121a0a25121a0a98064a975a190a1a251a98051a890a14381a980512050a8918484a1a081) = box17503_15_gram217_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21a921a77296927672a5a285824392a1a25142a021a0321021a94296927697a192a1a251725121a0a25121a0a98064a975a190a1a251a98051a890a14381a980512050a8918484a1a081 box17503_15_gram217_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21a921a77296927672a5a285824392a1a25142a021a0321021a94296927697a192a1a251725121a0a25121a0a98064a975a190a1a251a98051a8 box17503_15_gram217_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21a921a77296927672a5a285824392a1a25142a021a0321021a94296927697a192a1a251725121a0a251 box17503_15_gram217_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21a921a77296927672a5a285824392a1a25142a021a0321021a9 box17503_15_gram217_run24_eq (box17503_15_gram217_run32_eq))))

def box17503_15_gram217 : Tree 11 := .close 37 0x21a921a77296927672a5a285824392a1a25142a021a0321021a94296927697a192a1a251725121a0a25121a0a98064a975a190a1a251a98051a890a14381a980512050a8918484a1a081
private theorem box17503_15_gram217_checked : box17503_15_gram217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram216_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram217_run (by decide +kernel)

private def box17503_15_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram216_right.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1823121a0a980321021a972969276a28597a192a190a1a251725182a021a0a98090a1a25121a0a98075a1a25151a8918484a1a081))).map Grid.toRows)
private def box17503_15_gram218_run0 : Option (Grid 11) := box17503_15_gram218_run0Rows.map Grid.ofRows
private theorem box17503_15_gram218_run0_eq : (box17503_15_gram216_right.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1823121a0a980321021a972969276a28597a192a190a1a251725182a021a0a98090a1a25121a0a98075a1a25151a8918484a1a081)) = box17503_15_gram218_run0 := by decide +kernel

private def box17503_15_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram218_run0.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1823121a0a980321021a972969276a28597a192a190a1a251725182a021a0a98090a1a251))).map Grid.toRows)
private def box17503_15_gram218_run8 : Option (Grid 11) := box17503_15_gram218_run8Rows.map Grid.ofRows
private theorem box17503_15_gram218_run8_eq : (box17503_15_gram218_run0.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1823121a0a980321021a972969276a28597a192a190a1a251725182a021a0a98090a1a251)) = box17503_15_gram218_run8 := by decide +kernel

private def box17503_15_gram218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram218_run8.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1823121a0a980321021a972969276a28597a192a1))).map Grid.toRows)
private def box17503_15_gram218_run16 : Option (Grid 11) := box17503_15_gram218_run16Rows.map Grid.ofRows
private theorem box17503_15_gram218_run16_eq : (box17503_15_gram218_run8.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1823121a0a980321021a972969276a28597a192a1)) = box17503_15_gram218_run16 := by decide +kernel

private def box17503_15_gram218_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram218_run16.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1823121a0))).map Grid.toRows)
private def box17503_15_gram218_run24 : Option (Grid 11) := box17503_15_gram218_run24Rows.map Grid.ofRows
private theorem box17503_15_gram218_run24_eq : (box17503_15_gram218_run16.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1823121a0)) = box17503_15_gram218_run24 := by decide +kernel

private def box17503_15_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram218_run24.bind (run row17503Orientation.signs 1 0xa297))).map Grid.toRows)
private def box17503_15_gram218_run32 : Option (Grid 11) := box17503_15_gram218_run32Rows.map Grid.ofRows
private theorem box17503_15_gram218_run32_eq : (box17503_15_gram218_run24.bind (run row17503Orientation.signs 1 0xa297)) = box17503_15_gram218_run32 := by decide +kernel

private theorem box17503_15_gram218_run : box17503_15_gram216_right.bind (run row17503Orientation.signs 33 0xa29772969276a285976292a172a1823121a0a980321021a972969276a28597a192a190a1a251725182a021a0a98090a1a25121a0a98075a1a25151a8918484a1a081) = box17503_15_gram218_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa29772969276a285976292a172a1823121a0a980321021a972969276a28597a192a190a1a251725182a021a0a98090a1a25121a0a98075a1a25151a8918484a1a081 box17503_15_gram218_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa29772969276a285976292a172a1823121a0a980321021a972969276a28597a192a190a1a251725182a021a0a98090a1a251 box17503_15_gram218_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa29772969276a285976292a172a1823121a0a980321021a972969276a28597a192a1 box17503_15_gram218_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa29772969276a285976292a172a1823121a0 box17503_15_gram218_run24_eq (box17503_15_gram218_run32_eq))))

def box17503_15_gram218 : Tree 11 := .close 33 0xa29772969276a285976292a172a1823121a0a980321021a972969276a28597a192a190a1a251725182a021a0a98090a1a25121a0a98075a1a25151a8918484a1a081
private theorem box17503_15_gram218_checked : box17503_15_gram218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram216_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram218_run (by decide +kernel)

def box17503_15_gram216 : Tree 11 := .split 9 0x51839083938153a89184a381a371a341a041 8 10 (-164259653656738) box17503_15_gram217 box17503_15_gram218
private theorem box17503_15_gram216_checked : box17503_15_gram216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram215_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram216_run box17503_15_gram216_left_eq box17503_15_gram216_right_eq box17503_15_gram217_checked box17503_15_gram218_checked

private def box17503_15_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram215_right.bind (run row17503Orientation.signs 4 0xa041908393819184))).map Grid.toRows)
private def box17503_15_gram219_run0 : Option (Grid 11) := box17503_15_gram219_run0Rows.map Grid.ofRows
private theorem box17503_15_gram219_run0_eq : (box17503_15_gram215_right.bind (run row17503Orientation.signs 4 0xa041908393819184)) = box17503_15_gram219_run0 := by decide +kernel

private theorem box17503_15_gram219_run : box17503_15_gram215_right.bind (run row17503Orientation.signs 4 0xa041908393819184) = box17503_15_gram219_run0 :=
  box17503_15_gram219_run0_eq

private def box17503_15_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram219_run0 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram219_left : Option (Grid 11) := box17503_15_gram219_leftRows.map Grid.ofRows
private theorem box17503_15_gram219_left_eq : splitChild? row17503Orientation.signs box17503_15_gram219_run0 0 0 8 10 (-164259653656738) false = box17503_15_gram219_left := by decide +kernel

private def box17503_15_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram219_run0 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram219_right : Option (Grid 11) := box17503_15_gram219_rightRows.map Grid.ofRows
private theorem box17503_15_gram219_right_eq : splitChild? row17503Orientation.signs box17503_15_gram219_run0 0 0 8 10 (-164259653656738) true = box17503_15_gram219_right := by decide +kernel

private def box17503_15_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram219_left.bind (run row17503Orientation.signs 8 0x97a1a98053a890a1a98075a891a8a081))).map Grid.toRows)
private def box17503_15_gram220_run0 : Option (Grid 11) := box17503_15_gram220_run0Rows.map Grid.ofRows
private theorem box17503_15_gram220_run0_eq : (box17503_15_gram219_left.bind (run row17503Orientation.signs 8 0x97a1a98053a890a1a98075a891a8a081)) = box17503_15_gram220_run0 := by decide +kernel

private theorem box17503_15_gram220_run : box17503_15_gram219_left.bind (run row17503Orientation.signs 8 0x97a1a98053a890a1a98075a891a8a081) = box17503_15_gram220_run0 :=
  box17503_15_gram220_run0_eq

private def box17503_15_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram220_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram220_left : Option (Grid 11) := box17503_15_gram220_leftRows.map Grid.ofRows
private theorem box17503_15_gram220_left_eq : splitChild? row17503Orientation.signs box17503_15_gram220_run0 0 0 1 8 (141423225660397) false = box17503_15_gram220_left := by decide +kernel

private def box17503_15_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram220_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram220_right : Option (Grid 11) := box17503_15_gram220_rightRows.map Grid.ofRows
private theorem box17503_15_gram220_right_eq : splitChild? row17503Orientation.signs box17503_15_gram220_run0 0 0 1 8 (141423225660397) true = box17503_15_gram220_right := by decide +kernel

private def box17503_15_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram220_left.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1a25182a021a07296927692a172a1a25121a0a98051a85187518387a1a08190818031))).map Grid.toRows)
private def box17503_15_gram221_run0 : Option (Grid 11) := box17503_15_gram221_run0Rows.map Grid.ofRows
private theorem box17503_15_gram221_run0_eq : (box17503_15_gram220_left.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1a25182a021a07296927692a172a1a25121a0a98051a85187518387a1a08190818031)) = box17503_15_gram221_run0 := by decide +kernel

private def box17503_15_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram221_run0.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1a25182a021a07296927692a172a1a25121a0))).map Grid.toRows)
private def box17503_15_gram221_run8 : Option (Grid 11) := box17503_15_gram221_run8Rows.map Grid.ofRows
private theorem box17503_15_gram221_run8_eq : (box17503_15_gram221_run0.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1a25182a021a07296927692a172a1a25121a0)) = box17503_15_gram221_run8 := by decide +kernel

private def box17503_15_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram221_run8.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1a251))).map Grid.toRows)
private def box17503_15_gram221_run16 : Option (Grid 11) := box17503_15_gram221_run16Rows.map Grid.ofRows
private theorem box17503_15_gram221_run16_eq : (box17503_15_gram221_run8.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a1a251)) = box17503_15_gram221_run16 := by decide +kernel

private theorem box17503_15_gram221_run : box17503_15_gram220_left.bind (run row17503Orientation.signs 24 0xa29772969276a285976292a172a1a25182a021a07296927692a172a1a25121a0a98051a85187518387a1a08190818031) = box17503_15_gram221_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa29772969276a285976292a172a1a25182a021a07296927692a172a1a25121a0a98051a85187518387a1a08190818031 box17503_15_gram221_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa29772969276a285976292a172a1a25182a021a07296927692a172a1a25121a0 box17503_15_gram221_run8_eq (box17503_15_gram221_run16_eq))

def box17503_15_gram221 : Tree 11 := .close 24 0xa29772969276a285976292a172a1a25182a021a07296927692a172a1a25121a0a98051a85187518387a1a08190818031
private theorem box17503_15_gram221_checked : box17503_15_gram221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram220_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram221_run (by decide +kernel)

private def box17503_15_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram220_right.bind (run row17503Orientation.signs 8 0x21a7729692a1a251218051a897a121a0a980512050a89184718387a184a1a08190818031))).map Grid.toRows)
private def box17503_15_gram222_run0 : Option (Grid 11) := box17503_15_gram222_run0Rows.map Grid.ofRows
private theorem box17503_15_gram222_run0_eq : (box17503_15_gram220_right.bind (run row17503Orientation.signs 8 0x21a7729692a1a251218051a897a121a0a980512050a89184718387a184a1a08190818031)) = box17503_15_gram222_run0 := by decide +kernel

private def box17503_15_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram222_run0.bind (run row17503Orientation.signs 8 0x21a7729692a1a251218051a897a121a0a9805120))).map Grid.toRows)
private def box17503_15_gram222_run8 : Option (Grid 11) := box17503_15_gram222_run8Rows.map Grid.ofRows
private theorem box17503_15_gram222_run8_eq : (box17503_15_gram222_run0.bind (run row17503Orientation.signs 8 0x21a7729692a1a251218051a897a121a0a9805120)) = box17503_15_gram222_run8 := by decide +kernel

private def box17503_15_gram222_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram222_run8.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_15_gram222_run16 : Option (Grid 11) := box17503_15_gram222_run16Rows.map Grid.ofRows
private theorem box17503_15_gram222_run16_eq : (box17503_15_gram222_run8.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_15_gram222_run16 := by decide +kernel

private theorem box17503_15_gram222_run : box17503_15_gram220_right.bind (run row17503Orientation.signs 18 0x21a7729692a1a251218051a897a121a0a980512050a89184718387a184a1a08190818031) = box17503_15_gram222_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a7729692a1a251218051a897a121a0a980512050a89184718387a184a1a08190818031 box17503_15_gram222_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7729692a1a251218051a897a121a0a9805120 box17503_15_gram222_run8_eq (box17503_15_gram222_run16_eq))

def box17503_15_gram222 : Tree 11 := .close 18 0x21a7729692a1a251218051a897a121a0a980512050a89184718387a184a1a08190818031
private theorem box17503_15_gram222_checked : box17503_15_gram222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram220_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram222_run (by decide +kernel)

def box17503_15_gram220 : Tree 11 := .split 8 0x97a1a98053a890a1a98075a891a8a081 1 8 (141423225660397) box17503_15_gram221 box17503_15_gram222
private theorem box17503_15_gram220_checked : box17503_15_gram220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram219_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram220_run box17503_15_gram220_left_eq box17503_15_gram220_right_eq box17503_15_gram221_checked box17503_15_gram222_checked

private def box17503_15_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram219_right.bind (run row17503Orientation.signs 8 0xa28590a1a980512050a8918484a1a081))).map Grid.toRows)
private def box17503_15_gram223_run0 : Option (Grid 11) := box17503_15_gram223_run0Rows.map Grid.ofRows
private theorem box17503_15_gram223_run0_eq : (box17503_15_gram219_right.bind (run row17503Orientation.signs 8 0xa28590a1a980512050a8918484a1a081)) = box17503_15_gram223_run0 := by decide +kernel

private theorem box17503_15_gram223_run : box17503_15_gram219_right.bind (run row17503Orientation.signs 8 0xa28590a1a980512050a8918484a1a081) = box17503_15_gram223_run0 :=
  box17503_15_gram223_run0_eq

private def box17503_15_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram223_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram223_left : Option (Grid 11) := box17503_15_gram223_leftRows.map Grid.ofRows
private theorem box17503_15_gram223_left_eq : splitChild? row17503Orientation.signs box17503_15_gram223_run0 0 0 1 8 (141423225660397) false = box17503_15_gram223_left := by decide +kernel

private def box17503_15_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram223_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram223_right : Option (Grid 11) := box17503_15_gram223_rightRows.map Grid.ofRows
private theorem box17503_15_gram223_right_eq : splitChild? row17503Orientation.signs box17503_15_gram223_run0 0 0 1 8 (141423225660397) true = box17503_15_gram223_right := by decide +kernel

private def box17503_15_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram223_left.bind (run row17503Orientation.signs 8 0xa2977296927672a5a285976292a172a1a25182a021a07296927697a175a192a172a1a25121a0a98051a8918484a1a08190818031))).map Grid.toRows)
private def box17503_15_gram224_run0 : Option (Grid 11) := box17503_15_gram224_run0Rows.map Grid.ofRows
private theorem box17503_15_gram224_run0_eq : (box17503_15_gram223_left.bind (run row17503Orientation.signs 8 0xa2977296927672a5a285976292a172a1a25182a021a07296927697a175a192a172a1a25121a0a98051a8918484a1a08190818031)) = box17503_15_gram224_run0 := by decide +kernel

private def box17503_15_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram224_run0.bind (run row17503Orientation.signs 8 0xa2977296927672a5a285976292a172a1a25182a021a07296927697a175a192a172a1a251))).map Grid.toRows)
private def box17503_15_gram224_run8 : Option (Grid 11) := box17503_15_gram224_run8Rows.map Grid.ofRows
private theorem box17503_15_gram224_run8_eq : (box17503_15_gram224_run0.bind (run row17503Orientation.signs 8 0xa2977296927672a5a285976292a172a1a25182a021a07296927697a175a192a172a1a251)) = box17503_15_gram224_run8 := by decide +kernel

private def box17503_15_gram224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram224_run8.bind (run row17503Orientation.signs 8 0xa2977296927672a5a285976292a172a1a25182a0))).map Grid.toRows)
private def box17503_15_gram224_run16 : Option (Grid 11) := box17503_15_gram224_run16Rows.map Grid.ofRows
private theorem box17503_15_gram224_run16_eq : (box17503_15_gram224_run8.bind (run row17503Orientation.signs 8 0xa2977296927672a5a285976292a172a1a25182a0)) = box17503_15_gram224_run16 := by decide +kernel

private def box17503_15_gram224_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram224_run16.bind (run row17503Orientation.signs 2 0xa2977296))).map Grid.toRows)
private def box17503_15_gram224_run24 : Option (Grid 11) := box17503_15_gram224_run24Rows.map Grid.ofRows
private theorem box17503_15_gram224_run24_eq : (box17503_15_gram224_run16.bind (run row17503Orientation.signs 2 0xa2977296)) = box17503_15_gram224_run24 := by decide +kernel

private theorem box17503_15_gram224_run : box17503_15_gram223_left.bind (run row17503Orientation.signs 26 0xa2977296927672a5a285976292a172a1a25182a021a07296927697a175a192a172a1a25121a0a98051a8918484a1a08190818031) = box17503_15_gram224_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa2977296927672a5a285976292a172a1a25182a021a07296927697a175a192a172a1a25121a0a98051a8918484a1a08190818031 box17503_15_gram224_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa2977296927672a5a285976292a172a1a25182a021a07296927697a175a192a172a1a251 box17503_15_gram224_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa2977296927672a5a285976292a172a1a25182a0 box17503_15_gram224_run16_eq (box17503_15_gram224_run24_eq)))

def box17503_15_gram224 : Tree 11 := .close 26 0xa2977296927672a5a285976292a172a1a25182a021a07296927697a175a192a172a1a25121a0a98051a8918484a1a08190818031
private theorem box17503_15_gram224_checked : box17503_15_gram224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram223_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram224_run (by decide +kernel)

private def box17503_15_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram223_right.bind (run row17503Orientation.signs 8 0x927692a172a1a25121a0a28597a182a0a98051a8a08190818031))).map Grid.toRows)
private def box17503_15_gram225_run0 : Option (Grid 11) := box17503_15_gram225_run0Rows.map Grid.ofRows
private theorem box17503_15_gram225_run0_eq : (box17503_15_gram223_right.bind (run row17503Orientation.signs 8 0x927692a172a1a25121a0a28597a182a0a98051a8a08190818031)) = box17503_15_gram225_run0 := by decide +kernel

private def box17503_15_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram225_run0.bind (run row17503Orientation.signs 5 0x927692a172a1a25121a0))).map Grid.toRows)
private def box17503_15_gram225_run8 : Option (Grid 11) := box17503_15_gram225_run8Rows.map Grid.ofRows
private theorem box17503_15_gram225_run8_eq : (box17503_15_gram225_run0.bind (run row17503Orientation.signs 5 0x927692a172a1a25121a0)) = box17503_15_gram225_run8 := by decide +kernel

private theorem box17503_15_gram225_run : box17503_15_gram223_right.bind (run row17503Orientation.signs 13 0x927692a172a1a25121a0a28597a182a0a98051a8a08190818031) = box17503_15_gram225_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927692a172a1a25121a0a28597a182a0a98051a8a08190818031 box17503_15_gram225_run0_eq (box17503_15_gram225_run8_eq)

def box17503_15_gram225 : Tree 11 := .close 13 0x927692a172a1a25121a0a28597a182a0a98051a8a08190818031
private theorem box17503_15_gram225_checked : box17503_15_gram225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram223_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram225_run (by decide +kernel)

def box17503_15_gram223 : Tree 11 := .split 8 0xa28590a1a980512050a8918484a1a081 1 8 (141423225660397) box17503_15_gram224 box17503_15_gram225
private theorem box17503_15_gram223_checked : box17503_15_gram223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram219_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram223_run box17503_15_gram223_left_eq box17503_15_gram223_right_eq box17503_15_gram224_checked box17503_15_gram225_checked

def box17503_15_gram219 : Tree 11 := .split 4 0xa041908393819184 8 10 (-164259653656738) box17503_15_gram220 box17503_15_gram223
private theorem box17503_15_gram219_checked : box17503_15_gram219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram215_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram219_run box17503_15_gram219_left_eq box17503_15_gram219_right_eq box17503_15_gram220_checked box17503_15_gram223_checked

def box17503_15_gram215 : Tree 11 := .split 4 0x4031438184a18031 1 10 (66030530111298) box17503_15_gram216 box17503_15_gram219
private theorem box17503_15_gram215_checked : box17503_15_gram215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram203_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram215_run box17503_15_gram215_left_eq box17503_15_gram215_right_eq box17503_15_gram216_checked box17503_15_gram219_checked

def box17503_15_gram203 : Tree 11 := .split 0 0x0 1 8 (129488755795221) box17503_15_gram204 box17503_15_gram215
private theorem box17503_15_gram203_checked : box17503_15_gram203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram187_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram203_run box17503_15_gram203_left_eq box17503_15_gram203_right_eq box17503_15_gram204_checked box17503_15_gram215_checked

def box17503_15_gram187 : Tree 11 := .split 0 0x0 8 10 (-176538294099918) box17503_15_gram188 box17503_15_gram203
theorem box17503_15_gram187_checked : box17503_15_gram187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram186_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram187_run box17503_15_gram187_left_eq box17503_15_gram187_right_eq box17503_15_gram188_checked box17503_15_gram203_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
