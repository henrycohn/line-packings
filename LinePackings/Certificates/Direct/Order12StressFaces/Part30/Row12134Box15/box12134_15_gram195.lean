module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15.Bounds

/-! # Gram checks for row 12134 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12134_15_gram195_run : box12134_15_gram157_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram157_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram157_right

private def box12134_15_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram157_right 0 0 3 10 (-74831993377562) false).map Grid.toRows)
private def box12134_15_gram195_left : Option (Grid 12) := box12134_15_gram195_leftRows.map Grid.ofRows
private theorem box12134_15_gram195_left_eq : splitChild? row12134Orientation.signs box12134_15_gram157_right 0 0 3 10 (-74831993377562) false = box12134_15_gram195_left := by decide +kernel

private def box12134_15_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram157_right 0 0 3 10 (-74831993377562) true).map Grid.toRows)
private def box12134_15_gram195_right : Option (Grid 12) := box12134_15_gram195_rightRows.map Grid.ofRows
private theorem box12134_15_gram195_right_eq : splitChild? row12134Orientation.signs box12134_15_gram157_right 0 0 3 10 (-74831993377562) true = box12134_15_gram195_right := by decide +kernel

private theorem box12134_15_gram196_run : box12134_15_gram195_left.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram195_left :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram195_left

private def box12134_15_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram195_left 0 0 9 10 (74831993377561) false).map Grid.toRows)
private def box12134_15_gram196_left : Option (Grid 12) := box12134_15_gram196_leftRows.map Grid.ofRows
private theorem box12134_15_gram196_left_eq : splitChild? row12134Orientation.signs box12134_15_gram195_left 0 0 9 10 (74831993377561) false = box12134_15_gram196_left := by decide +kernel

private def box12134_15_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram195_left 0 0 9 10 (74831993377561) true).map Grid.toRows)
private def box12134_15_gram196_right : Option (Grid 12) := box12134_15_gram196_rightRows.map Grid.ofRows
private theorem box12134_15_gram196_right_eq : splitChild? row12134Orientation.signs box12134_15_gram195_left 0 0 9 10 (74831993377561) true = box12134_15_gram196_right := by decide +kernel

private def box12134_15_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram196_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_15_gram197_run0 : Option (Grid 12) := box12134_15_gram197_run0Rows.map Grid.ofRows
private theorem box12134_15_gram197_run0_eq : (box12134_15_gram196_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_15_gram197_run0 := by decide +kernel

private theorem box12134_15_gram197_run : box12134_15_gram196_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_15_gram197_run0 :=
  box12134_15_gram197_run0_eq

def box12134_15_gram197 : Tree 12 := .close 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_15_gram197_checked : box12134_15_gram197.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram196_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram197_run (by decide +kernel)

private def box12134_15_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram196_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_15_gram198_run0 : Option (Grid 12) := box12134_15_gram198_run0Rows.map Grid.ofRows
private theorem box12134_15_gram198_run0_eq : (box12134_15_gram196_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_15_gram198_run0 := by decide +kernel

private theorem box12134_15_gram198_run : box12134_15_gram196_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_15_gram198_run0 :=
  box12134_15_gram198_run0_eq

private def box12134_15_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram198_run0 0 0 3 9 (187221046937459) false).map Grid.toRows)
private def box12134_15_gram198_left : Option (Grid 12) := box12134_15_gram198_leftRows.map Grid.ofRows
private theorem box12134_15_gram198_left_eq : splitChild? row12134Orientation.signs box12134_15_gram198_run0 0 0 3 9 (187221046937459) false = box12134_15_gram198_left := by decide +kernel

private def box12134_15_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram198_run0 0 0 3 9 (187221046937459) true).map Grid.toRows)
private def box12134_15_gram198_right : Option (Grid 12) := box12134_15_gram198_rightRows.map Grid.ofRows
private theorem box12134_15_gram198_right_eq : splitChild? row12134Orientation.signs box12134_15_gram198_run0 0 0 3 9 (187221046937459) true = box12134_15_gram198_right := by decide +kernel

private def box12134_15_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram198_left.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_15_gram199_run0 : Option (Grid 12) := box12134_15_gram199_run0Rows.map Grid.ofRows
private theorem box12134_15_gram199_run0_eq : (box12134_15_gram198_left.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_15_gram199_run0 := by decide +kernel

private theorem box12134_15_gram199_run : box12134_15_gram198_left.bind (run row12134Orientation.signs 2 0x81939183) = box12134_15_gram199_run0 :=
  box12134_15_gram199_run0_eq

private def box12134_15_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram199_run0 0 0 3 10 (-97309804089542) false).map Grid.toRows)
private def box12134_15_gram199_left : Option (Grid 12) := box12134_15_gram199_leftRows.map Grid.ofRows
private theorem box12134_15_gram199_left_eq : splitChild? row12134Orientation.signs box12134_15_gram199_run0 0 0 3 10 (-97309804089542) false = box12134_15_gram199_left := by decide +kernel

private def box12134_15_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram199_run0 0 0 3 10 (-97309804089542) true).map Grid.toRows)
private def box12134_15_gram199_right : Option (Grid 12) := box12134_15_gram199_rightRows.map Grid.ofRows
private theorem box12134_15_gram199_right_eq : splitChild? row12134Orientation.signs box12134_15_gram199_run0 0 0 3 10 (-97309804089542) true = box12134_15_gram199_right := by decide +kernel

private def box12134_15_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram199_left.bind (run row12134Orientation.signs 15 0xa09490a340a3a073904370814031439884718173903143a787a391a3a893))).map Grid.toRows)
private def box12134_15_gram200_run0 : Option (Grid 12) := box12134_15_gram200_run0Rows.map Grid.ofRows
private theorem box12134_15_gram200_run0_eq : (box12134_15_gram199_left.bind (run row12134Orientation.signs 15 0xa09490a340a3a073904370814031439884718173903143a787a391a3a893)) = box12134_15_gram200_run0 := by decide +kernel

private theorem box12134_15_gram200_run : box12134_15_gram199_left.bind (run row12134Orientation.signs 15 0xa09490a340a3a073904370814031439884718173903143a787a391a3a893) = box12134_15_gram200_run0 :=
  box12134_15_gram200_run0_eq

def box12134_15_gram200 : Tree 12 := .close 15 0xa09490a340a3a073904370814031439884718173903143a787a391a3a893
private theorem box12134_15_gram200_checked : box12134_15_gram200.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram199_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram200_run (by decide +kernel)

private theorem box12134_15_gram201_run : box12134_15_gram199_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram199_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram199_right

private def box12134_15_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram199_right 0 0 9 10 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram201_left : Option (Grid 12) := box12134_15_gram201_leftRows.map Grid.ofRows
private theorem box12134_15_gram201_left_eq : splitChild? row12134Orientation.signs box12134_15_gram199_right 0 0 9 10 (97309804089540) false = box12134_15_gram201_left := by decide +kernel

private def box12134_15_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram199_right 0 0 9 10 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram201_right : Option (Grid 12) := box12134_15_gram201_rightRows.map Grid.ofRows
private theorem box12134_15_gram201_right_eq : splitChild? row12134Orientation.signs box12134_15_gram199_right 0 0 9 10 (97309804089540) true = box12134_15_gram201_right := by decide +kernel

private def box12134_15_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram201_left.bind (run row12134Orientation.signs 1 0x43a9))).map Grid.toRows)
private def box12134_15_gram202_run0 : Option (Grid 12) := box12134_15_gram202_run0Rows.map Grid.ofRows
private theorem box12134_15_gram202_run0_eq : (box12134_15_gram201_left.bind (run row12134Orientation.signs 1 0x43a9)) = box12134_15_gram202_run0 := by decide +kernel

private theorem box12134_15_gram202_run : box12134_15_gram201_left.bind (run row12134Orientation.signs 1 0x43a9) = box12134_15_gram202_run0 :=
  box12134_15_gram202_run0_eq

private def box12134_15_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram202_run0 0 0 3 9 (175982141581469) false).map Grid.toRows)
private def box12134_15_gram202_left : Option (Grid 12) := box12134_15_gram202_leftRows.map Grid.ofRows
private theorem box12134_15_gram202_left_eq : splitChild? row12134Orientation.signs box12134_15_gram202_run0 0 0 3 9 (175982141581469) false = box12134_15_gram202_left := by decide +kernel

private def box12134_15_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram202_run0 0 0 3 9 (175982141581469) true).map Grid.toRows)
private def box12134_15_gram202_right : Option (Grid 12) := box12134_15_gram202_rightRows.map Grid.ofRows
private theorem box12134_15_gram202_right_eq : splitChild? row12134Orientation.signs box12134_15_gram202_run0 0 0 3 9 (175982141581469) true = box12134_15_gram202_right := by decide +kernel

private def box12134_15_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram202_left.bind (run row12134Orientation.signs 20 0x40734031431070a940a990a4a09497a390a39783a073a043904370819031403143a987a3a8938193))).map Grid.toRows)
private def box12134_15_gram203_run0 : Option (Grid 12) := box12134_15_gram203_run0Rows.map Grid.ofRows
private theorem box12134_15_gram203_run0_eq : (box12134_15_gram202_left.bind (run row12134Orientation.signs 20 0x40734031431070a940a990a4a09497a390a39783a073a043904370819031403143a987a3a8938193)) = box12134_15_gram203_run0 := by decide +kernel

private theorem box12134_15_gram203_run : box12134_15_gram202_left.bind (run row12134Orientation.signs 20 0x40734031431070a940a990a4a09497a390a39783a073a043904370819031403143a987a3a8938193) = box12134_15_gram203_run0 :=
  box12134_15_gram203_run0_eq

def box12134_15_gram203 : Tree 12 := .close 20 0x40734031431070a940a990a4a09497a390a39783a073a043904370819031403143a987a3a8938193
private theorem box12134_15_gram203_checked : box12134_15_gram203.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram202_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram203_run (by decide +kernel)

private def box12134_15_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram202_right.bind (run row12134Orientation.signs 19 0x4031431043a940a9439890a4a0934081849090a490a38173a0737081408187a3a89384938193))).map Grid.toRows)
private def box12134_15_gram204_run0 : Option (Grid 12) := box12134_15_gram204_run0Rows.map Grid.ofRows
private theorem box12134_15_gram204_run0_eq : (box12134_15_gram202_right.bind (run row12134Orientation.signs 19 0x4031431043a940a9439890a4a0934081849090a490a38173a0737081408187a3a89384938193)) = box12134_15_gram204_run0 := by decide +kernel

private theorem box12134_15_gram204_run : box12134_15_gram202_right.bind (run row12134Orientation.signs 19 0x4031431043a940a9439890a4a0934081849090a490a38173a0737081408187a3a89384938193) = box12134_15_gram204_run0 :=
  box12134_15_gram204_run0_eq

def box12134_15_gram204 : Tree 12 := .close 19 0x4031431043a940a9439890a4a0934081849090a490a38173a0737081408187a3a89384938193
private theorem box12134_15_gram204_checked : box12134_15_gram204.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram202_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram204_run (by decide +kernel)

def box12134_15_gram202 : Tree 12 := .split 1 0x43a9 3 9 (175982141581469) box12134_15_gram203 box12134_15_gram204
private theorem box12134_15_gram202_checked : box12134_15_gram202.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram201_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram202_run box12134_15_gram202_left_eq box12134_15_gram202_right_eq box12134_15_gram203_checked box12134_15_gram204_checked

private def box12134_15_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram201_right.bind (run row12134Orientation.signs 17 0x30a1a031a09490a3a093a073708140819031a1949183817384b9b8a9b4a987a3a893))).map Grid.toRows)
private def box12134_15_gram205_run0 : Option (Grid 12) := box12134_15_gram205_run0Rows.map Grid.ofRows
private theorem box12134_15_gram205_run0_eq : (box12134_15_gram201_right.bind (run row12134Orientation.signs 17 0x30a1a031a09490a3a093a073708140819031a1949183817384b9b8a9b4a987a3a893)) = box12134_15_gram205_run0 := by decide +kernel

private theorem box12134_15_gram205_run : box12134_15_gram201_right.bind (run row12134Orientation.signs 17 0x30a1a031a09490a3a093a073708140819031a1949183817384b9b8a9b4a987a3a893) = box12134_15_gram205_run0 :=
  box12134_15_gram205_run0_eq

def box12134_15_gram205 : Tree 12 := .close 17 0x30a1a031a09490a3a093a073708140819031a1949183817384b9b8a9b4a987a3a893
private theorem box12134_15_gram205_checked : box12134_15_gram205.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram201_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram205_run (by decide +kernel)

def box12134_15_gram201 : Tree 12 := .split 0 0x0 9 10 (97309804089540) box12134_15_gram202 box12134_15_gram205
private theorem box12134_15_gram201_checked : box12134_15_gram201.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram199_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram201_run box12134_15_gram201_left_eq box12134_15_gram201_right_eq box12134_15_gram202_checked box12134_15_gram205_checked

def box12134_15_gram199 : Tree 12 := .split 2 0x81939183 3 10 (-97309804089542) box12134_15_gram200 box12134_15_gram201
private theorem box12134_15_gram199_checked : box12134_15_gram199.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram198_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram199_run box12134_15_gram199_left_eq box12134_15_gram199_right_eq box12134_15_gram200_checked box12134_15_gram201_checked

private def box12134_15_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram198_right.bind (run row12134Orientation.signs 9 0x4031431070819031403143a9439881939183))).map Grid.toRows)
private def box12134_15_gram206_run0 : Option (Grid 12) := box12134_15_gram206_run0Rows.map Grid.ofRows
private theorem box12134_15_gram206_run0_eq : (box12134_15_gram198_right.bind (run row12134Orientation.signs 9 0x4031431070819031403143a9439881939183)) = box12134_15_gram206_run0 := by decide +kernel

private theorem box12134_15_gram206_run : box12134_15_gram198_right.bind (run row12134Orientation.signs 9 0x4031431070819031403143a9439881939183) = box12134_15_gram206_run0 :=
  box12134_15_gram206_run0_eq

private def box12134_15_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram206_run0 0 0 3 10 (-97309804089542) false).map Grid.toRows)
private def box12134_15_gram206_left : Option (Grid 12) := box12134_15_gram206_leftRows.map Grid.ofRows
private theorem box12134_15_gram206_left_eq : splitChild? row12134Orientation.signs box12134_15_gram206_run0 0 0 3 10 (-97309804089542) false = box12134_15_gram206_left := by decide +kernel

private def box12134_15_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram206_run0 0 0 3 10 (-97309804089542) true).map Grid.toRows)
private def box12134_15_gram206_right : Option (Grid 12) := box12134_15_gram206_rightRows.map Grid.ofRows
private theorem box12134_15_gram206_right_eq : splitChild? row12134Orientation.signs box12134_15_gram206_run0 0 0 3 10 (-97309804089542) true = box12134_15_gram206_right := by decide +kernel

private def box12134_15_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram206_left.bind (run row12134Orientation.signs 12 0x90a490a3a07370814081849087a390a3a893a07340314310))).map Grid.toRows)
private def box12134_15_gram207_run0 : Option (Grid 12) := box12134_15_gram207_run0Rows.map Grid.ofRows
private theorem box12134_15_gram207_run0_eq : (box12134_15_gram206_left.bind (run row12134Orientation.signs 12 0x90a490a3a07370814081849087a390a3a893a07340314310)) = box12134_15_gram207_run0 := by decide +kernel

private theorem box12134_15_gram207_run : box12134_15_gram206_left.bind (run row12134Orientation.signs 12 0x90a490a3a07370814081849087a390a3a893a07340314310) = box12134_15_gram207_run0 :=
  box12134_15_gram207_run0_eq

def box12134_15_gram207 : Tree 12 := .close 12 0x90a490a3a07370814081849087a390a3a893a07340314310
private theorem box12134_15_gram207_checked : box12134_15_gram207.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram206_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram207_run (by decide +kernel)

private def box12134_15_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram206_right.bind (run row12134Orientation.signs 8 0x40314310a07370814031431087a3a893))).map Grid.toRows)
private def box12134_15_gram208_run0 : Option (Grid 12) := box12134_15_gram208_run0Rows.map Grid.ofRows
private theorem box12134_15_gram208_run0_eq : (box12134_15_gram206_right.bind (run row12134Orientation.signs 8 0x40314310a07370814031431087a3a893)) = box12134_15_gram208_run0 := by decide +kernel

private theorem box12134_15_gram208_run : box12134_15_gram206_right.bind (run row12134Orientation.signs 8 0x40314310a07370814031431087a3a893) = box12134_15_gram208_run0 :=
  box12134_15_gram208_run0_eq

private def box12134_15_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram208_run0 0 0 9 10 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram208_left : Option (Grid 12) := box12134_15_gram208_leftRows.map Grid.ofRows
private theorem box12134_15_gram208_left_eq : splitChild? row12134Orientation.signs box12134_15_gram208_run0 0 0 9 10 (97309804089540) false = box12134_15_gram208_left := by decide +kernel

private def box12134_15_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram208_run0 0 0 9 10 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram208_right : Option (Grid 12) := box12134_15_gram208_rightRows.map Grid.ofRows
private theorem box12134_15_gram208_right_eq : splitChild? row12134Orientation.signs box12134_15_gram208_run0 0 0 9 10 (97309804089540) true = box12134_15_gram208_right := by decide +kernel

private def box12134_15_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram208_left.bind (run row12134Orientation.signs 17 0x4390431040a990a490a3a093a073708140818741849090a44081849084b9b8a990a3))).map Grid.toRows)
private def box12134_15_gram209_run0 : Option (Grid 12) := box12134_15_gram209_run0Rows.map Grid.ofRows
private theorem box12134_15_gram209_run0_eq : (box12134_15_gram208_left.bind (run row12134Orientation.signs 17 0x4390431040a990a490a3a093a073708140818741849090a44081849084b9b8a990a3)) = box12134_15_gram209_run0 := by decide +kernel

private theorem box12134_15_gram209_run : box12134_15_gram208_left.bind (run row12134Orientation.signs 17 0x4390431040a990a490a3a093a073708140818741849090a44081849084b9b8a990a3) = box12134_15_gram209_run0 :=
  box12134_15_gram209_run0_eq

def box12134_15_gram209 : Tree 12 := .close 17 0x4390431040a990a490a3a093a073708140818741849090a44081849084b9b8a990a3
private theorem box12134_15_gram209_checked : box12134_15_gram209.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram208_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram209_run (by decide +kernel)

private def box12134_15_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram208_right.bind (run row12134Orientation.signs 9 0xa041a031a13040a990a4a194a09490a3a093))).map Grid.toRows)
private def box12134_15_gram210_run0 : Option (Grid 12) := box12134_15_gram210_run0Rows.map Grid.ofRows
private theorem box12134_15_gram210_run0_eq : (box12134_15_gram208_right.bind (run row12134Orientation.signs 9 0xa041a031a13040a990a4a194a09490a3a093)) = box12134_15_gram210_run0 := by decide +kernel

private theorem box12134_15_gram210_run : box12134_15_gram208_right.bind (run row12134Orientation.signs 9 0xa041a031a13040a990a4a194a09490a3a093) = box12134_15_gram210_run0 :=
  box12134_15_gram210_run0_eq

def box12134_15_gram210 : Tree 12 := .close 9 0xa041a031a13040a990a4a194a09490a3a093
private theorem box12134_15_gram210_checked : box12134_15_gram210.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram208_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram210_run (by decide +kernel)

def box12134_15_gram208 : Tree 12 := .split 8 0x40314310a07370814031431087a3a893 9 10 (97309804089540) box12134_15_gram209 box12134_15_gram210
private theorem box12134_15_gram208_checked : box12134_15_gram208.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram206_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram208_run box12134_15_gram208_left_eq box12134_15_gram208_right_eq box12134_15_gram209_checked box12134_15_gram210_checked

def box12134_15_gram206 : Tree 12 := .split 9 0x4031431070819031403143a9439881939183 3 10 (-97309804089542) box12134_15_gram207 box12134_15_gram208
private theorem box12134_15_gram206_checked : box12134_15_gram206.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram198_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram206_run box12134_15_gram206_left_eq box12134_15_gram206_right_eq box12134_15_gram207_checked box12134_15_gram208_checked

def box12134_15_gram198 : Tree 12 := .split 2 0x84b9b4a9 3 9 (187221046937459) box12134_15_gram199 box12134_15_gram206
private theorem box12134_15_gram198_checked : box12134_15_gram198.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram196_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram198_run box12134_15_gram198_left_eq box12134_15_gram198_right_eq box12134_15_gram199_checked box12134_15_gram206_checked

def box12134_15_gram196 : Tree 12 := .split 0 0x0 9 10 (74831993377561) box12134_15_gram197 box12134_15_gram198
private theorem box12134_15_gram196_checked : box12134_15_gram196.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram195_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram196_run box12134_15_gram196_left_eq box12134_15_gram196_right_eq box12134_15_gram197_checked box12134_15_gram198_checked

private theorem box12134_15_gram211_run : box12134_15_gram195_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram195_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram195_right

private def box12134_15_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram195_right 0 0 9 10 (74831993377561) false).map Grid.toRows)
private def box12134_15_gram211_left : Option (Grid 12) := box12134_15_gram211_leftRows.map Grid.ofRows
private theorem box12134_15_gram211_left_eq : splitChild? row12134Orientation.signs box12134_15_gram195_right 0 0 9 10 (74831993377561) false = box12134_15_gram211_left := by decide +kernel

private def box12134_15_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram195_right 0 0 9 10 (74831993377561) true).map Grid.toRows)
private def box12134_15_gram211_right : Option (Grid 12) := box12134_15_gram211_rightRows.map Grid.ofRows
private theorem box12134_15_gram211_right_eq : splitChild? row12134Orientation.signs box12134_15_gram195_right 0 0 9 10 (74831993377561) true = box12134_15_gram211_right := by decide +kernel

private def box12134_15_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram211_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_15_gram212_run0 : Option (Grid 12) := box12134_15_gram212_run0Rows.map Grid.ofRows
private theorem box12134_15_gram212_run0_eq : (box12134_15_gram211_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_15_gram212_run0 := by decide +kernel

private theorem box12134_15_gram212_run : box12134_15_gram211_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_15_gram212_run0 :=
  box12134_15_gram212_run0_eq

def box12134_15_gram212 : Tree 12 := .close 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_15_gram212_checked : box12134_15_gram212.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram211_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram212_run (by decide +kernel)

private def box12134_15_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram211_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_15_gram213_run0 : Option (Grid 12) := box12134_15_gram213_run0Rows.map Grid.ofRows
private theorem box12134_15_gram213_run0_eq : (box12134_15_gram211_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_15_gram213_run0 := by decide +kernel

private theorem box12134_15_gram213_run : box12134_15_gram211_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_15_gram213_run0 :=
  box12134_15_gram213_run0_eq

private def box12134_15_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram213_run0 0 0 3 9 (187221046937459) false).map Grid.toRows)
private def box12134_15_gram213_left : Option (Grid 12) := box12134_15_gram213_leftRows.map Grid.ofRows
private theorem box12134_15_gram213_left_eq : splitChild? row12134Orientation.signs box12134_15_gram213_run0 0 0 3 9 (187221046937459) false = box12134_15_gram213_left := by decide +kernel

private def box12134_15_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram213_run0 0 0 3 9 (187221046937459) true).map Grid.toRows)
private def box12134_15_gram213_right : Option (Grid 12) := box12134_15_gram213_rightRows.map Grid.ofRows
private theorem box12134_15_gram213_right_eq : splitChild? row12134Orientation.signs box12134_15_gram213_run0 0 0 3 9 (187221046937459) true = box12134_15_gram213_right := by decide +kernel

private theorem box12134_15_gram214_run : box12134_15_gram213_left.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram213_left :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram213_left

private def box12134_15_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram213_left 0 0 3 10 (-52354182665582) false).map Grid.toRows)
private def box12134_15_gram214_left : Option (Grid 12) := box12134_15_gram214_leftRows.map Grid.ofRows
private theorem box12134_15_gram214_left_eq : splitChild? row12134Orientation.signs box12134_15_gram213_left 0 0 3 10 (-52354182665582) false = box12134_15_gram214_left := by decide +kernel

private def box12134_15_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram213_left 0 0 3 10 (-52354182665582) true).map Grid.toRows)
private def box12134_15_gram214_right : Option (Grid 12) := box12134_15_gram214_rightRows.map Grid.ofRows
private theorem box12134_15_gram214_right_eq : splitChild? row12134Orientation.signs box12134_15_gram213_left 0 0 3 10 (-52354182665582) true = box12134_15_gram214_right := by decide +kernel

private theorem box12134_15_gram215_run : box12134_15_gram214_left.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram214_left :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram214_left

private def box12134_15_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram214_left 0 0 9 10 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram215_left : Option (Grid 12) := box12134_15_gram215_leftRows.map Grid.ofRows
private theorem box12134_15_gram215_left_eq : splitChild? row12134Orientation.signs box12134_15_gram214_left 0 0 9 10 (97309804089540) false = box12134_15_gram215_left := by decide +kernel

private def box12134_15_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram214_left 0 0 9 10 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram215_right : Option (Grid 12) := box12134_15_gram215_rightRows.map Grid.ofRows
private theorem box12134_15_gram215_right_eq : splitChild? row12134Orientation.signs box12134_15_gram214_left 0 0 9 10 (97309804089540) true = box12134_15_gram215_right := by decide +kernel

private theorem box12134_15_gram216_run : box12134_15_gram215_left.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram215_left :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram215_left

private def box12134_15_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram215_left 0 0 3 9 (175982141581469) false).map Grid.toRows)
private def box12134_15_gram216_left : Option (Grid 12) := box12134_15_gram216_leftRows.map Grid.ofRows
private theorem box12134_15_gram216_left_eq : splitChild? row12134Orientation.signs box12134_15_gram215_left 0 0 3 9 (175982141581469) false = box12134_15_gram216_left := by decide +kernel

private def box12134_15_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram215_left 0 0 3 9 (175982141581469) true).map Grid.toRows)
private def box12134_15_gram216_right : Option (Grid 12) := box12134_15_gram216_rightRows.map Grid.ofRows
private theorem box12134_15_gram216_right_eq : splitChild? row12134Orientation.signs box12134_15_gram215_left 0 0 3 9 (175982141581469) true = box12134_15_gram216_right := by decide +kernel

private def box12134_15_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram216_left.bind (run row12134Orientation.signs 25 0xa3203210a094403121a0a1304310a09490a3a073403143a97093439190314310917497a39783408184a987a3a89381939183))).map Grid.toRows)
private def box12134_15_gram217_run0 : Option (Grid 12) := box12134_15_gram217_run0Rows.map Grid.ofRows
private theorem box12134_15_gram217_run0_eq : (box12134_15_gram216_left.bind (run row12134Orientation.signs 25 0xa3203210a094403121a0a1304310a09490a3a073403143a97093439190314310917497a39783408184a987a3a89381939183)) = box12134_15_gram217_run0 := by decide +kernel

private theorem box12134_15_gram217_run : box12134_15_gram216_left.bind (run row12134Orientation.signs 25 0xa3203210a094403121a0a1304310a09490a3a073403143a97093439190314310917497a39783408184a987a3a89381939183) = box12134_15_gram217_run0 :=
  box12134_15_gram217_run0_eq

def box12134_15_gram217 : Tree 12 := .close 25 0xa3203210a094403121a0a1304310a09490a3a073403143a97093439190314310917497a39783408184a987a3a89381939183
private theorem box12134_15_gram217_checked : box12134_15_gram217.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram216_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram217_run (by decide +kernel)

private def box12134_15_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram216_right.bind (run row12134Orientation.signs 16 0x4398408184934310408184934310439897837081408184a987a3a89381939183))).map Grid.toRows)
private def box12134_15_gram218_run0 : Option (Grid 12) := box12134_15_gram218_run0Rows.map Grid.ofRows
private theorem box12134_15_gram218_run0_eq : (box12134_15_gram216_right.bind (run row12134Orientation.signs 16 0x4398408184934310408184934310439897837081408184a987a3a89381939183)) = box12134_15_gram218_run0 := by decide +kernel

private theorem box12134_15_gram218_run : box12134_15_gram216_right.bind (run row12134Orientation.signs 16 0x4398408184934310408184934310439897837081408184a987a3a89381939183) = box12134_15_gram218_run0 :=
  box12134_15_gram218_run0_eq

private def box12134_15_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram218_run0 0 0 3 10 (-63593088021572) false).map Grid.toRows)
private def box12134_15_gram218_left : Option (Grid 12) := box12134_15_gram218_leftRows.map Grid.ofRows
private theorem box12134_15_gram218_left_eq : splitChild? row12134Orientation.signs box12134_15_gram218_run0 0 0 3 10 (-63593088021572) false = box12134_15_gram218_left := by decide +kernel

private def box12134_15_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram218_run0 0 0 3 10 (-63593088021572) true).map Grid.toRows)
private def box12134_15_gram218_right : Option (Grid 12) := box12134_15_gram218_rightRows.map Grid.ofRows
private theorem box12134_15_gram218_right_eq : splitChild? row12134Orientation.signs box12134_15_gram218_run0 0 0 3 10 (-63593088021572) true = box12134_15_gram218_right := by decide +kernel

private def box12134_15_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram218_left.bind (run row12134Orientation.signs 9 0xa09490a3a07370919031403143a9917497a3))).map Grid.toRows)
private def box12134_15_gram219_run0 : Option (Grid 12) := box12134_15_gram219_run0Rows.map Grid.ofRows
private theorem box12134_15_gram219_run0_eq : (box12134_15_gram218_left.bind (run row12134Orientation.signs 9 0xa09490a3a07370919031403143a9917497a3)) = box12134_15_gram219_run0 := by decide +kernel

private theorem box12134_15_gram219_run : box12134_15_gram218_left.bind (run row12134Orientation.signs 9 0xa09490a3a07370919031403143a9917497a3) = box12134_15_gram219_run0 :=
  box12134_15_gram219_run0_eq

def box12134_15_gram219 : Tree 12 := .close 9 0xa09490a3a07370919031403143a9917497a3
private theorem box12134_15_gram219_checked : box12134_15_gram219.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram218_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram219_run (by decide +kernel)

private def box12134_15_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram218_right.bind (run row12134Orientation.signs 14 0xa09490a3a07370919041403143a94398917497a390a38493a0734310))).map Grid.toRows)
private def box12134_15_gram220_run0 : Option (Grid 12) := box12134_15_gram220_run0Rows.map Grid.ofRows
private theorem box12134_15_gram220_run0_eq : (box12134_15_gram218_right.bind (run row12134Orientation.signs 14 0xa09490a3a07370919041403143a94398917497a390a38493a0734310)) = box12134_15_gram220_run0 := by decide +kernel

private theorem box12134_15_gram220_run : box12134_15_gram218_right.bind (run row12134Orientation.signs 14 0xa09490a3a07370919041403143a94398917497a390a38493a0734310) = box12134_15_gram220_run0 :=
  box12134_15_gram220_run0_eq

def box12134_15_gram220 : Tree 12 := .close 14 0xa09490a3a07370919041403143a94398917497a390a38493a0734310
private theorem box12134_15_gram220_checked : box12134_15_gram220.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram218_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram220_run (by decide +kernel)

def box12134_15_gram218 : Tree 12 := .split 16 0x4398408184934310408184934310439897837081408184a987a3a89381939183 3 10 (-63593088021572) box12134_15_gram219 box12134_15_gram220
private theorem box12134_15_gram218_checked : box12134_15_gram218.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram216_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram218_run box12134_15_gram218_left_eq box12134_15_gram218_right_eq box12134_15_gram219_checked box12134_15_gram220_checked

def box12134_15_gram216 : Tree 12 := .split 0 0x0 3 9 (175982141581469) box12134_15_gram217 box12134_15_gram218
private theorem box12134_15_gram216_checked : box12134_15_gram216.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram215_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram216_run box12134_15_gram216_left_eq box12134_15_gram216_right_eq box12134_15_gram217_checked box12134_15_gram218_checked

private theorem box12134_15_gram221_run : box12134_15_gram215_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram215_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram215_right

private def box12134_15_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram215_right 0 0 3 9 (175982141581469) false).map Grid.toRows)
private def box12134_15_gram221_left : Option (Grid 12) := box12134_15_gram221_leftRows.map Grid.ofRows
private theorem box12134_15_gram221_left_eq : splitChild? row12134Orientation.signs box12134_15_gram215_right 0 0 3 9 (175982141581469) false = box12134_15_gram221_left := by decide +kernel

private def box12134_15_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram215_right 0 0 3 9 (175982141581469) true).map Grid.toRows)
private def box12134_15_gram221_right : Option (Grid 12) := box12134_15_gram221_rightRows.map Grid.ofRows
private theorem box12134_15_gram221_right_eq : splitChild? row12134Orientation.signs box12134_15_gram215_right 0 0 3 9 (175982141581469) true = box12134_15_gram221_right := by decide +kernel

private def box12134_15_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram221_left.bind (run row12134Orientation.signs 16 0x4390431040a990a4a09490a3a073a04370819031403143a987a3a89381939183))).map Grid.toRows)
private def box12134_15_gram222_run0 : Option (Grid 12) := box12134_15_gram222_run0Rows.map Grid.ofRows
private theorem box12134_15_gram222_run0_eq : (box12134_15_gram221_left.bind (run row12134Orientation.signs 16 0x4390431040a990a4a09490a3a073a04370819031403143a987a3a89381939183)) = box12134_15_gram222_run0 := by decide +kernel

private theorem box12134_15_gram222_run : box12134_15_gram221_left.bind (run row12134Orientation.signs 16 0x4390431040a990a4a09490a3a073a04370819031403143a987a3a89381939183) = box12134_15_gram222_run0 :=
  box12134_15_gram222_run0_eq

def box12134_15_gram222 : Tree 12 := .close 16 0x4390431040a990a4a09490a3a073a04370819031403143a987a3a89381939183
private theorem box12134_15_gram222_checked : box12134_15_gram222.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram221_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram222_run (by decide +kernel)

private def box12134_15_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram221_right.bind (run row12134Orientation.signs 21 0xa91091a490a440a1a031a130a094408190a38493a093a0737081903143a94398a19487a3a89381939183))).map Grid.toRows)
private def box12134_15_gram223_run0 : Option (Grid 12) := box12134_15_gram223_run0Rows.map Grid.ofRows
private theorem box12134_15_gram223_run0_eq : (box12134_15_gram221_right.bind (run row12134Orientation.signs 21 0xa91091a490a440a1a031a130a094408190a38493a093a0737081903143a94398a19487a3a89381939183)) = box12134_15_gram223_run0 := by decide +kernel

private theorem box12134_15_gram223_run : box12134_15_gram221_right.bind (run row12134Orientation.signs 21 0xa91091a490a440a1a031a130a094408190a38493a093a0737081903143a94398a19487a3a89381939183) = box12134_15_gram223_run0 :=
  box12134_15_gram223_run0_eq

def box12134_15_gram223 : Tree 12 := .close 21 0xa91091a490a440a1a031a130a094408190a38493a093a0737081903143a94398a19487a3a89381939183
private theorem box12134_15_gram223_checked : box12134_15_gram223.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram221_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram223_run (by decide +kernel)

def box12134_15_gram221 : Tree 12 := .split 0 0x0 3 9 (175982141581469) box12134_15_gram222 box12134_15_gram223
private theorem box12134_15_gram221_checked : box12134_15_gram221.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram215_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram221_run box12134_15_gram221_left_eq box12134_15_gram221_right_eq box12134_15_gram222_checked box12134_15_gram223_checked

def box12134_15_gram215 : Tree 12 := .split 0 0x0 9 10 (97309804089540) box12134_15_gram216 box12134_15_gram221
private theorem box12134_15_gram215_checked : box12134_15_gram215.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram214_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram215_run box12134_15_gram215_left_eq box12134_15_gram215_right_eq box12134_15_gram216_checked box12134_15_gram221_checked

private def box12134_15_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram214_right.bind (run row12134Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box12134_15_gram224_run0 : Option (Grid 12) := box12134_15_gram224_run0Rows.map Grid.ofRows
private theorem box12134_15_gram224_run0_eq : (box12134_15_gram214_right.bind (run row12134Orientation.signs 1 0x87a3)) = box12134_15_gram224_run0 := by decide +kernel

private theorem box12134_15_gram224_run : box12134_15_gram214_right.bind (run row12134Orientation.signs 1 0x87a3) = box12134_15_gram224_run0 :=
  box12134_15_gram224_run0_eq

private def box12134_15_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram224_run0 0 0 9 10 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram224_left : Option (Grid 12) := box12134_15_gram224_leftRows.map Grid.ofRows
private theorem box12134_15_gram224_left_eq : splitChild? row12134Orientation.signs box12134_15_gram224_run0 0 0 9 10 (97309804089540) false = box12134_15_gram224_left := by decide +kernel

private def box12134_15_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram224_run0 0 0 9 10 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram224_right : Option (Grid 12) := box12134_15_gram224_rightRows.map Grid.ofRows
private theorem box12134_15_gram224_right_eq : splitChild? row12134Orientation.signs box12134_15_gram224_run0 0 0 9 10 (97309804089540) true = box12134_15_gram224_right := by decide +kernel

private def box12134_15_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram224_left.bind (run row12134Orientation.signs 2 0x87a3a893))).map Grid.toRows)
private def box12134_15_gram225_run0 : Option (Grid 12) := box12134_15_gram225_run0Rows.map Grid.ofRows
private theorem box12134_15_gram225_run0_eq : (box12134_15_gram224_left.bind (run row12134Orientation.signs 2 0x87a3a893)) = box12134_15_gram225_run0 := by decide +kernel

private theorem box12134_15_gram225_run : box12134_15_gram224_left.bind (run row12134Orientation.signs 2 0x87a3a893) = box12134_15_gram225_run0 :=
  box12134_15_gram225_run0_eq

private def box12134_15_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram225_run0 0 0 3 9 (175982141581469) false).map Grid.toRows)
private def box12134_15_gram225_left : Option (Grid 12) := box12134_15_gram225_leftRows.map Grid.ofRows
private theorem box12134_15_gram225_left_eq : splitChild? row12134Orientation.signs box12134_15_gram225_run0 0 0 3 9 (175982141581469) false = box12134_15_gram225_left := by decide +kernel

private def box12134_15_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram225_run0 0 0 3 9 (175982141581469) true).map Grid.toRows)
private def box12134_15_gram225_right : Option (Grid 12) := box12134_15_gram225_rightRows.map Grid.ofRows
private theorem box12134_15_gram225_right_eq : splitChild? row12134Orientation.signs box12134_15_gram225_run0 0 0 3 9 (175982141581469) true = box12134_15_gram225_right := by decide +kernel

private def box12134_15_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram225_left.bind (run row12134Orientation.signs 5 0x304143a9439191749783))).map Grid.toRows)
private def box12134_15_gram226_run0 : Option (Grid 12) := box12134_15_gram226_run0Rows.map Grid.ofRows
private theorem box12134_15_gram226_run0_eq : (box12134_15_gram225_left.bind (run row12134Orientation.signs 5 0x304143a9439191749783)) = box12134_15_gram226_run0 := by decide +kernel

private theorem box12134_15_gram226_run : box12134_15_gram225_left.bind (run row12134Orientation.signs 5 0x304143a9439191749783) = box12134_15_gram226_run0 :=
  box12134_15_gram226_run0_eq

def box12134_15_gram226 : Tree 12 := .close 5 0x304143a9439191749783
private theorem box12134_15_gram226_checked : box12134_15_gram226.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram225_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram226_run (by decide +kernel)

private def box12134_15_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram225_right.bind (run row12134Orientation.signs 6 0x304143a94391917497839183))).map Grid.toRows)
private def box12134_15_gram227_run0 : Option (Grid 12) := box12134_15_gram227_run0Rows.map Grid.ofRows
private theorem box12134_15_gram227_run0_eq : (box12134_15_gram225_right.bind (run row12134Orientation.signs 6 0x304143a94391917497839183)) = box12134_15_gram227_run0 := by decide +kernel

private theorem box12134_15_gram227_run : box12134_15_gram225_right.bind (run row12134Orientation.signs 6 0x304143a94391917497839183) = box12134_15_gram227_run0 :=
  box12134_15_gram227_run0_eq

def box12134_15_gram227 : Tree 12 := .close 6 0x304143a94391917497839183
private theorem box12134_15_gram227_checked : box12134_15_gram227.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram225_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram227_run (by decide +kernel)

def box12134_15_gram225 : Tree 12 := .split 2 0x87a3a893 3 9 (175982141581469) box12134_15_gram226 box12134_15_gram227
private theorem box12134_15_gram225_checked : box12134_15_gram225.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram224_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram225_run box12134_15_gram225_left_eq box12134_15_gram225_right_eq box12134_15_gram226_checked box12134_15_gram227_checked

private theorem box12134_15_gram228_run : box12134_15_gram224_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram224_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram224_right

private def box12134_15_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram224_right 0 0 3 9 (175982141581469) false).map Grid.toRows)
private def box12134_15_gram228_left : Option (Grid 12) := box12134_15_gram228_leftRows.map Grid.ofRows
private theorem box12134_15_gram228_left_eq : splitChild? row12134Orientation.signs box12134_15_gram224_right 0 0 3 9 (175982141581469) false = box12134_15_gram228_left := by decide +kernel

private def box12134_15_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram224_right 0 0 3 9 (175982141581469) true).map Grid.toRows)
private def box12134_15_gram228_right : Option (Grid 12) := box12134_15_gram228_rightRows.map Grid.ofRows
private theorem box12134_15_gram228_right_eq : splitChild? row12134Orientation.signs box12134_15_gram224_right 0 0 3 9 (175982141581469) true = box12134_15_gram228_right := by decide +kernel

private def box12134_15_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram228_left.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_15_gram229_run0 : Option (Grid 12) := box12134_15_gram229_run0Rows.map Grid.ofRows
private theorem box12134_15_gram229_run0_eq : (box12134_15_gram228_left.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_15_gram229_run0 := by decide +kernel

private theorem box12134_15_gram229_run : box12134_15_gram228_left.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_15_gram229_run0 :=
  box12134_15_gram229_run0_eq

def box12134_15_gram229 : Tree 12 := .close 2 0x304143a9
private theorem box12134_15_gram229_checked : box12134_15_gram229.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram228_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram229_run (by decide +kernel)

private def box12134_15_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram228_right.bind (run row12134Orientation.signs 7 0x304143a94391917497a397839183))).map Grid.toRows)
private def box12134_15_gram230_run0 : Option (Grid 12) := box12134_15_gram230_run0Rows.map Grid.ofRows
private theorem box12134_15_gram230_run0_eq : (box12134_15_gram228_right.bind (run row12134Orientation.signs 7 0x304143a94391917497a397839183)) = box12134_15_gram230_run0 := by decide +kernel

private theorem box12134_15_gram230_run : box12134_15_gram228_right.bind (run row12134Orientation.signs 7 0x304143a94391917497a397839183) = box12134_15_gram230_run0 :=
  box12134_15_gram230_run0_eq

def box12134_15_gram230 : Tree 12 := .close 7 0x304143a94391917497a397839183
private theorem box12134_15_gram230_checked : box12134_15_gram230.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram228_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram230_run (by decide +kernel)

def box12134_15_gram228 : Tree 12 := .split 0 0x0 3 9 (175982141581469) box12134_15_gram229 box12134_15_gram230
private theorem box12134_15_gram228_checked : box12134_15_gram228.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram224_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram228_run box12134_15_gram228_left_eq box12134_15_gram228_right_eq box12134_15_gram229_checked box12134_15_gram230_checked

def box12134_15_gram224 : Tree 12 := .split 1 0x87a3 9 10 (97309804089540) box12134_15_gram225 box12134_15_gram228
private theorem box12134_15_gram224_checked : box12134_15_gram224.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram214_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram224_run box12134_15_gram224_left_eq box12134_15_gram224_right_eq box12134_15_gram225_checked box12134_15_gram228_checked

def box12134_15_gram214 : Tree 12 := .split 0 0x0 3 10 (-52354182665582) box12134_15_gram215 box12134_15_gram224
private theorem box12134_15_gram214_checked : box12134_15_gram214.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram213_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram214_run box12134_15_gram214_left_eq box12134_15_gram214_right_eq box12134_15_gram215_checked box12134_15_gram224_checked

private def box12134_15_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram213_right.bind (run row12134Orientation.signs 11 0x40314310403143104031431090314031439881939183))).map Grid.toRows)
private def box12134_15_gram231_run0 : Option (Grid 12) := box12134_15_gram231_run0Rows.map Grid.ofRows
private theorem box12134_15_gram231_run0_eq : (box12134_15_gram213_right.bind (run row12134Orientation.signs 11 0x40314310403143104031431090314031439881939183)) = box12134_15_gram231_run0 := by decide +kernel

private theorem box12134_15_gram231_run : box12134_15_gram213_right.bind (run row12134Orientation.signs 11 0x40314310403143104031431090314031439881939183) = box12134_15_gram231_run0 :=
  box12134_15_gram231_run0_eq

private def box12134_15_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram231_run0 0 0 3 10 (-52354182665582) false).map Grid.toRows)
private def box12134_15_gram231_left : Option (Grid 12) := box12134_15_gram231_leftRows.map Grid.ofRows
private theorem box12134_15_gram231_left_eq : splitChild? row12134Orientation.signs box12134_15_gram231_run0 0 0 3 10 (-52354182665582) false = box12134_15_gram231_left := by decide +kernel

private def box12134_15_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram231_run0 0 0 3 10 (-52354182665582) true).map Grid.toRows)
private def box12134_15_gram231_right : Option (Grid 12) := box12134_15_gram231_rightRows.map Grid.ofRows
private theorem box12134_15_gram231_right_eq : splitChild? row12134Orientation.signs box12134_15_gram231_run0 0 0 3 10 (-52354182665582) true = box12134_15_gram231_right := by decide +kernel

private def box12134_15_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram231_left.bind (run row12134Orientation.signs 8 0x40314310403143104031431040314310))).map Grid.toRows)
private def box12134_15_gram232_run0 : Option (Grid 12) := box12134_15_gram232_run0Rows.map Grid.ofRows
private theorem box12134_15_gram232_run0_eq : (box12134_15_gram231_left.bind (run row12134Orientation.signs 8 0x40314310403143104031431040314310)) = box12134_15_gram232_run0 := by decide +kernel

private theorem box12134_15_gram232_run : box12134_15_gram231_left.bind (run row12134Orientation.signs 8 0x40314310403143104031431040314310) = box12134_15_gram232_run0 :=
  box12134_15_gram232_run0_eq

private def box12134_15_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram232_run0 0 0 9 10 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram232_left : Option (Grid 12) := box12134_15_gram232_leftRows.map Grid.ofRows
private theorem box12134_15_gram232_left_eq : splitChild? row12134Orientation.signs box12134_15_gram232_run0 0 0 9 10 (97309804089540) false = box12134_15_gram232_left := by decide +kernel

private def box12134_15_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram232_run0 0 0 9 10 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram232_right : Option (Grid 12) := box12134_15_gram232_rightRows.map Grid.ofRows
private theorem box12134_15_gram232_right_eq : splitChild? row12134Orientation.signs box12134_15_gram232_run0 0 0 9 10 (97309804089540) true = box12134_15_gram232_right := by decide +kernel

private def box12134_15_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram232_left.bind (run row12134Orientation.signs 13 0x403143104031431040314398a073708184b9b8a9b4a987a3a893))).map Grid.toRows)
private def box12134_15_gram233_run0 : Option (Grid 12) := box12134_15_gram233_run0Rows.map Grid.ofRows
private theorem box12134_15_gram233_run0_eq : (box12134_15_gram232_left.bind (run row12134Orientation.signs 13 0x403143104031431040314398a073708184b9b8a9b4a987a3a893)) = box12134_15_gram233_run0 := by decide +kernel

private theorem box12134_15_gram233_run : box12134_15_gram232_left.bind (run row12134Orientation.signs 13 0x403143104031431040314398a073708184b9b8a9b4a987a3a893) = box12134_15_gram233_run0 :=
  box12134_15_gram233_run0_eq

private def box12134_15_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram233_run0 0 0 3 9 (198459952293449) false).map Grid.toRows)
private def box12134_15_gram233_left : Option (Grid 12) := box12134_15_gram233_leftRows.map Grid.ofRows
private theorem box12134_15_gram233_left_eq : splitChild? row12134Orientation.signs box12134_15_gram233_run0 0 0 3 9 (198459952293449) false = box12134_15_gram233_left := by decide +kernel

private def box12134_15_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram233_run0 0 0 3 9 (198459952293449) true).map Grid.toRows)
private def box12134_15_gram233_right : Option (Grid 12) := box12134_15_gram233_rightRows.map Grid.ofRows
private theorem box12134_15_gram233_right_eq : splitChild? row12134Orientation.signs box12134_15_gram233_run0 0 0 3 9 (198459952293449) true = box12134_15_gram233_right := by decide +kernel

private def box12134_15_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram233_left.bind (run row12134Orientation.signs 32 0x90414031431043a940a9439891a490a490a3a07340818490a13070a990a4a094a0934081849090a490a39783a07370814081849087a390a3a8938193903140314310))).map Grid.toRows)
private def box12134_15_gram234_run0 : Option (Grid 12) := box12134_15_gram234_run0Rows.map Grid.ofRows
private theorem box12134_15_gram234_run0_eq : (box12134_15_gram233_left.bind (run row12134Orientation.signs 32 0x90414031431043a940a9439891a490a490a3a07340818490a13070a990a4a094a0934081849090a490a39783a07370814081849087a390a3a8938193903140314310)) = box12134_15_gram234_run0 := by decide +kernel

private def box12134_15_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram234_run0.bind (run row12134Orientation.signs 1 0x9041))).map Grid.toRows)
private def box12134_15_gram234_run32 : Option (Grid 12) := box12134_15_gram234_run32Rows.map Grid.ofRows
private theorem box12134_15_gram234_run32_eq : (box12134_15_gram234_run0.bind (run row12134Orientation.signs 1 0x9041)) = box12134_15_gram234_run32 := by decide +kernel

private theorem box12134_15_gram234_run : box12134_15_gram233_left.bind (run row12134Orientation.signs 33 0x90414031431043a940a9439891a490a490a3a07340818490a13070a990a4a094a0934081849090a490a39783a07370814081849087a390a3a8938193903140314310) = box12134_15_gram234_run32 :=
  run_from_eq row12134Orientation.signs 32 1 0x90414031431043a940a9439891a490a490a3a07340818490a13070a990a4a094a0934081849090a490a39783a07370814081849087a390a3a8938193903140314310 box12134_15_gram234_run0_eq (box12134_15_gram234_run32_eq)

def box12134_15_gram234 : Tree 12 := .close 33 0x90414031431043a940a9439891a490a490a3a07340818490a13070a990a4a094a0934081849090a490a39783a07370814081849087a390a3a8938193903140314310
private theorem box12134_15_gram234_checked : box12134_15_gram234.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram233_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram234_run (by decide +kernel)

private def box12134_15_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram233_right.bind (run row12134Orientation.signs 16 0x431043a940a9439890a4a0944081849090a4a093a07370814081849090a38193))).map Grid.toRows)
private def box12134_15_gram235_run0 : Option (Grid 12) := box12134_15_gram235_run0Rows.map Grid.ofRows
private theorem box12134_15_gram235_run0_eq : (box12134_15_gram233_right.bind (run row12134Orientation.signs 16 0x431043a940a9439890a4a0944081849090a4a093a07370814081849090a38193)) = box12134_15_gram235_run0 := by decide +kernel

private theorem box12134_15_gram235_run : box12134_15_gram233_right.bind (run row12134Orientation.signs 16 0x431043a940a9439890a4a0944081849090a4a093a07370814081849090a38193) = box12134_15_gram235_run0 :=
  box12134_15_gram235_run0_eq

def box12134_15_gram235 : Tree 12 := .close 16 0x431043a940a9439890a4a0944081849090a4a093a07370814081849090a38193
private theorem box12134_15_gram235_checked : box12134_15_gram235.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram233_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram235_run (by decide +kernel)

def box12134_15_gram233 : Tree 12 := .split 13 0x403143104031431040314398a073708184b9b8a9b4a987a3a893 3 9 (198459952293449) box12134_15_gram234 box12134_15_gram235
private theorem box12134_15_gram233_checked : box12134_15_gram233.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram232_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram233_run box12134_15_gram233_left_eq box12134_15_gram233_right_eq box12134_15_gram234_checked box12134_15_gram235_checked

private def box12134_15_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram232_right.bind (run row12134Orientation.signs 22 0xa031a130a310a094a0934081849090a4a07370814081849081a390a3a073708184b9b8a9b4a9a19487a3a893))).map Grid.toRows)
private def box12134_15_gram236_run0 : Option (Grid 12) := box12134_15_gram236_run0Rows.map Grid.ofRows
private theorem box12134_15_gram236_run0_eq : (box12134_15_gram232_right.bind (run row12134Orientation.signs 22 0xa031a130a310a094a0934081849090a4a07370814081849081a390a3a073708184b9b8a9b4a9a19487a3a893)) = box12134_15_gram236_run0 := by decide +kernel

private theorem box12134_15_gram236_run : box12134_15_gram232_right.bind (run row12134Orientation.signs 22 0xa031a130a310a094a0934081849090a4a07370814081849081a390a3a073708184b9b8a9b4a9a19487a3a893) = box12134_15_gram236_run0 :=
  box12134_15_gram236_run0_eq

def box12134_15_gram236 : Tree 12 := .close 22 0xa031a130a310a094a0934081849090a4a07370814081849081a390a3a073708184b9b8a9b4a9a19487a3a893
private theorem box12134_15_gram236_checked : box12134_15_gram236.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram232_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram236_run (by decide +kernel)

def box12134_15_gram232 : Tree 12 := .split 8 0x40314310403143104031431040314310 9 10 (97309804089540) box12134_15_gram233 box12134_15_gram236
private theorem box12134_15_gram232_checked : box12134_15_gram232.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram231_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram232_run box12134_15_gram232_left_eq box12134_15_gram232_right_eq box12134_15_gram233_checked box12134_15_gram236_checked

private def box12134_15_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram231_right.bind (run row12134Orientation.signs 1 0xa073))).map Grid.toRows)
private def box12134_15_gram237_run0 : Option (Grid 12) := box12134_15_gram237_run0Rows.map Grid.ofRows
private theorem box12134_15_gram237_run0_eq : (box12134_15_gram231_right.bind (run row12134Orientation.signs 1 0xa073)) = box12134_15_gram237_run0 := by decide +kernel

private theorem box12134_15_gram237_run : box12134_15_gram231_right.bind (run row12134Orientation.signs 1 0xa073) = box12134_15_gram237_run0 :=
  box12134_15_gram237_run0_eq

private def box12134_15_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram237_run0 0 0 9 10 (97309804089540) false).map Grid.toRows)
private def box12134_15_gram237_left : Option (Grid 12) := box12134_15_gram237_leftRows.map Grid.ofRows
private theorem box12134_15_gram237_left_eq : splitChild? row12134Orientation.signs box12134_15_gram237_run0 0 0 9 10 (97309804089540) false = box12134_15_gram237_left := by decide +kernel

private def box12134_15_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram237_run0 0 0 9 10 (97309804089540) true).map Grid.toRows)
private def box12134_15_gram237_right : Option (Grid 12) := box12134_15_gram237_rightRows.map Grid.ofRows
private theorem box12134_15_gram237_right_eq : splitChild? row12134Orientation.signs box12134_15_gram237_run0 0 0 9 10 (97309804089540) true = box12134_15_gram237_right := by decide +kernel

private def box12134_15_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram237_left.bind (run row12134Orientation.signs 2 0x87a3a893))).map Grid.toRows)
private def box12134_15_gram238_run0 : Option (Grid 12) := box12134_15_gram238_run0Rows.map Grid.ofRows
private theorem box12134_15_gram238_run0_eq : (box12134_15_gram237_left.bind (run row12134Orientation.signs 2 0x87a3a893)) = box12134_15_gram238_run0 := by decide +kernel

private theorem box12134_15_gram238_run : box12134_15_gram237_left.bind (run row12134Orientation.signs 2 0x87a3a893) = box12134_15_gram238_run0 :=
  box12134_15_gram238_run0_eq

private def box12134_15_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram238_run0 0 0 3 9 (198459952293449) false).map Grid.toRows)
private def box12134_15_gram238_left : Option (Grid 12) := box12134_15_gram238_leftRows.map Grid.ofRows
private theorem box12134_15_gram238_left_eq : splitChild? row12134Orientation.signs box12134_15_gram238_run0 0 0 3 9 (198459952293449) false = box12134_15_gram238_left := by decide +kernel

private def box12134_15_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram238_run0 0 0 3 9 (198459952293449) true).map Grid.toRows)
private def box12134_15_gram238_right : Option (Grid 12) := box12134_15_gram238_rightRows.map Grid.ofRows
private theorem box12134_15_gram238_right_eq : splitChild? row12134Orientation.signs box12134_15_gram238_run0 0 0 3 9 (198459952293449) true = box12134_15_gram238_right := by decide +kernel

private def box12134_15_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram238_left.bind (run row12134Orientation.signs 22 0xa3203210a03121a0a1302130a3203210a03121a0a130a031a094a09340819031a19491748493819397839183))).map Grid.toRows)
private def box12134_15_gram239_run0 : Option (Grid 12) := box12134_15_gram239_run0Rows.map Grid.ofRows
private theorem box12134_15_gram239_run0_eq : (box12134_15_gram238_left.bind (run row12134Orientation.signs 22 0xa3203210a03121a0a1302130a3203210a03121a0a130a031a094a09340819031a19491748493819397839183)) = box12134_15_gram239_run0 := by decide +kernel

private theorem box12134_15_gram239_run : box12134_15_gram238_left.bind (run row12134Orientation.signs 22 0xa3203210a03121a0a1302130a3203210a03121a0a130a031a094a09340819031a19491748493819397839183) = box12134_15_gram239_run0 :=
  box12134_15_gram239_run0_eq

def box12134_15_gram239 : Tree 12 := .close 22 0xa3203210a03121a0a1302130a3203210a03121a0a130a031a094a09340819031a19491748493819397839183
private theorem box12134_15_gram239_checked : box12134_15_gram239.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram238_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram239_run (by decide +kernel)

private def box12134_15_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram238_right.bind (run row12134Orientation.signs 13 0xa073a031a130a32070a3a031a194a094a0939031917497839183))).map Grid.toRows)
private def box12134_15_gram240_run0 : Option (Grid 12) := box12134_15_gram240_run0Rows.map Grid.ofRows
private theorem box12134_15_gram240_run0_eq : (box12134_15_gram238_right.bind (run row12134Orientation.signs 13 0xa073a031a130a32070a3a031a194a094a0939031917497839183)) = box12134_15_gram240_run0 := by decide +kernel

private theorem box12134_15_gram240_run : box12134_15_gram238_right.bind (run row12134Orientation.signs 13 0xa073a031a130a32070a3a031a194a094a0939031917497839183) = box12134_15_gram240_run0 :=
  box12134_15_gram240_run0_eq

def box12134_15_gram240 : Tree 12 := .close 13 0xa073a031a130a32070a3a031a194a094a0939031917497839183
private theorem box12134_15_gram240_checked : box12134_15_gram240.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram238_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram240_run (by decide +kernel)

def box12134_15_gram238 : Tree 12 := .split 2 0x87a3a893 3 9 (198459952293449) box12134_15_gram239 box12134_15_gram240
private theorem box12134_15_gram238_checked : box12134_15_gram238.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram237_left = true :=
  Tree.checkToFrom_split_eq box12134_15_gram238_run box12134_15_gram238_left_eq box12134_15_gram238_right_eq box12134_15_gram239_checked box12134_15_gram240_checked

private def box12134_15_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram237_right.bind (run row12134Orientation.signs 1 0xa194))).map Grid.toRows)
private def box12134_15_gram241_run0 : Option (Grid 12) := box12134_15_gram241_run0Rows.map Grid.ofRows
private theorem box12134_15_gram241_run0_eq : (box12134_15_gram237_right.bind (run row12134Orientation.signs 1 0xa194)) = box12134_15_gram241_run0 := by decide +kernel

private theorem box12134_15_gram241_run : box12134_15_gram237_right.bind (run row12134Orientation.signs 1 0xa194) = box12134_15_gram241_run0 :=
  box12134_15_gram241_run0_eq

private def box12134_15_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram241_run0 0 0 3 9 (198459952293449) false).map Grid.toRows)
private def box12134_15_gram241_left : Option (Grid 12) := box12134_15_gram241_leftRows.map Grid.ofRows
private theorem box12134_15_gram241_left_eq : splitChild? row12134Orientation.signs box12134_15_gram241_run0 0 0 3 9 (198459952293449) false = box12134_15_gram241_left := by decide +kernel

private def box12134_15_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram241_run0 0 0 3 9 (198459952293449) true).map Grid.toRows)
private def box12134_15_gram241_right : Option (Grid 12) := box12134_15_gram241_rightRows.map Grid.ofRows
private theorem box12134_15_gram241_right_eq : splitChild? row12134Orientation.signs box12134_15_gram241_run0 0 0 3 9 (198459952293449) true = box12134_15_gram241_right := by decide +kernel

private def box12134_15_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram241_left.bind (run row12134Orientation.signs 6 0xa320a210a031a093903191a3))).map Grid.toRows)
private def box12134_15_gram242_run0 : Option (Grid 12) := box12134_15_gram242_run0Rows.map Grid.ofRows
private theorem box12134_15_gram242_run0_eq : (box12134_15_gram241_left.bind (run row12134Orientation.signs 6 0xa320a210a031a093903191a3)) = box12134_15_gram242_run0 := by decide +kernel

private theorem box12134_15_gram242_run : box12134_15_gram241_left.bind (run row12134Orientation.signs 6 0xa320a210a031a093903191a3) = box12134_15_gram242_run0 :=
  box12134_15_gram242_run0_eq

def box12134_15_gram242 : Tree 12 := .close 6 0xa320a210a031a093903191a3
private theorem box12134_15_gram242_checked : box12134_15_gram242.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram241_left = true :=
  Tree.checkToFrom_close_eq box12134_15_gram242_run (by decide +kernel)

private def box12134_15_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram241_right.bind (run row12134Orientation.signs 6 0xa320a031a041a19491a39183))).map Grid.toRows)
private def box12134_15_gram243_run0 : Option (Grid 12) := box12134_15_gram243_run0Rows.map Grid.ofRows
private theorem box12134_15_gram243_run0_eq : (box12134_15_gram241_right.bind (run row12134Orientation.signs 6 0xa320a031a041a19491a39183)) = box12134_15_gram243_run0 := by decide +kernel

private theorem box12134_15_gram243_run : box12134_15_gram241_right.bind (run row12134Orientation.signs 6 0xa320a031a041a19491a39183) = box12134_15_gram243_run0 :=
  box12134_15_gram243_run0_eq

def box12134_15_gram243 : Tree 12 := .close 6 0xa320a031a041a19491a39183
private theorem box12134_15_gram243_checked : box12134_15_gram243.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram241_right = true :=
  Tree.checkToFrom_close_eq box12134_15_gram243_run (by decide +kernel)

def box12134_15_gram241 : Tree 12 := .split 1 0xa194 3 9 (198459952293449) box12134_15_gram242 box12134_15_gram243
private theorem box12134_15_gram241_checked : box12134_15_gram241.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram237_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram241_run box12134_15_gram241_left_eq box12134_15_gram241_right_eq box12134_15_gram242_checked box12134_15_gram243_checked

def box12134_15_gram237 : Tree 12 := .split 1 0xa073 9 10 (97309804089540) box12134_15_gram238 box12134_15_gram241
private theorem box12134_15_gram237_checked : box12134_15_gram237.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram231_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram237_run box12134_15_gram237_left_eq box12134_15_gram237_right_eq box12134_15_gram238_checked box12134_15_gram241_checked

def box12134_15_gram231 : Tree 12 := .split 11 0x40314310403143104031431090314031439881939183 3 10 (-52354182665582) box12134_15_gram232 box12134_15_gram237
private theorem box12134_15_gram231_checked : box12134_15_gram231.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram213_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram231_run box12134_15_gram231_left_eq box12134_15_gram231_right_eq box12134_15_gram232_checked box12134_15_gram237_checked

def box12134_15_gram213 : Tree 12 := .split 2 0x84b9b4a9 3 9 (187221046937459) box12134_15_gram214 box12134_15_gram231
private theorem box12134_15_gram213_checked : box12134_15_gram213.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram211_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram213_run box12134_15_gram213_left_eq box12134_15_gram213_right_eq box12134_15_gram214_checked box12134_15_gram231_checked

def box12134_15_gram211 : Tree 12 := .split 0 0x0 9 10 (74831993377561) box12134_15_gram212 box12134_15_gram213
private theorem box12134_15_gram211_checked : box12134_15_gram211.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram195_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram211_run box12134_15_gram211_left_eq box12134_15_gram211_right_eq box12134_15_gram212_checked box12134_15_gram213_checked

def box12134_15_gram195 : Tree 12 := .split 0 0x0 3 10 (-74831993377562) box12134_15_gram196 box12134_15_gram211
theorem box12134_15_gram195_checked : box12134_15_gram195.checkToFrom row12134Orientation.signs (fun _ => false) box12134_15_gram157_right = true :=
  Tree.checkToFrom_split_eq box12134_15_gram195_run box12134_15_gram195_left_eq box12134_15_gram195_right_eq box12134_15_gram196_checked box12134_15_gram211_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
