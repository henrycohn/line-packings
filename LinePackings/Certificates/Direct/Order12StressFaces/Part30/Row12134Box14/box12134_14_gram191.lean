module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.Bounds

/-! # Gram checks for row 12134 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12134_14_gram191_run : box12134_14_gram153_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram153_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram153_right

private def box12134_14_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram153_right 0 0 3 10 (-73916127129659) false).map Grid.toRows)
private def box12134_14_gram191_left : Option (Grid 12) := box12134_14_gram191_leftRows.map Grid.ofRows
private theorem box12134_14_gram191_left_eq : splitChild? row12134Orientation.signs box12134_14_gram153_right 0 0 3 10 (-73916127129659) false = box12134_14_gram191_left := by decide +kernel

private def box12134_14_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram153_right 0 0 3 10 (-73916127129659) true).map Grid.toRows)
private def box12134_14_gram191_right : Option (Grid 12) := box12134_14_gram191_rightRows.map Grid.ofRows
private theorem box12134_14_gram191_right_eq : splitChild? row12134Orientation.signs box12134_14_gram153_right 0 0 3 10 (-73916127129659) true = box12134_14_gram191_right := by decide +kernel

private theorem box12134_14_gram192_run : box12134_14_gram191_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram191_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram191_left

private def box12134_14_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram191_left 0 0 9 10 (73916127129659) false).map Grid.toRows)
private def box12134_14_gram192_left : Option (Grid 12) := box12134_14_gram192_leftRows.map Grid.ofRows
private theorem box12134_14_gram192_left_eq : splitChild? row12134Orientation.signs box12134_14_gram191_left 0 0 9 10 (73916127129659) false = box12134_14_gram192_left := by decide +kernel

private def box12134_14_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram191_left 0 0 9 10 (73916127129659) true).map Grid.toRows)
private def box12134_14_gram192_right : Option (Grid 12) := box12134_14_gram192_rightRows.map Grid.ofRows
private theorem box12134_14_gram192_right_eq : splitChild? row12134Orientation.signs box12134_14_gram191_left 0 0 9 10 (73916127129659) true = box12134_14_gram192_right := by decide +kernel

private def box12134_14_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram192_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_14_gram193_run0 : Option (Grid 12) := box12134_14_gram193_run0Rows.map Grid.ofRows
private theorem box12134_14_gram193_run0_eq : (box12134_14_gram192_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_14_gram193_run0 := by decide +kernel

private theorem box12134_14_gram193_run : box12134_14_gram192_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_14_gram193_run0 :=
  box12134_14_gram193_run0_eq

def box12134_14_gram193 : Tree 12 := .close 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_14_gram193_checked : box12134_14_gram193.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram192_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram193_run (by decide +kernel)

private def box12134_14_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram192_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_14_gram194_run0 : Option (Grid 12) := box12134_14_gram194_run0Rows.map Grid.ofRows
private theorem box12134_14_gram194_run0_eq : (box12134_14_gram192_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_14_gram194_run0 := by decide +kernel

private theorem box12134_14_gram194_run : box12134_14_gram192_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_14_gram194_run0 :=
  box12134_14_gram194_run0_eq

private def box12134_14_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram194_run0 0 0 3 9 (186760539307031) false).map Grid.toRows)
private def box12134_14_gram194_left : Option (Grid 12) := box12134_14_gram194_leftRows.map Grid.ofRows
private theorem box12134_14_gram194_left_eq : splitChild? row12134Orientation.signs box12134_14_gram194_run0 0 0 3 9 (186760539307031) false = box12134_14_gram194_left := by decide +kernel

private def box12134_14_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram194_run0 0 0 3 9 (186760539307031) true).map Grid.toRows)
private def box12134_14_gram194_right : Option (Grid 12) := box12134_14_gram194_rightRows.map Grid.ofRows
private theorem box12134_14_gram194_right_eq : splitChild? row12134Orientation.signs box12134_14_gram194_run0 0 0 3 9 (186760539307031) true = box12134_14_gram194_right := by decide +kernel

private def box12134_14_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram194_left.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_14_gram195_run0 : Option (Grid 12) := box12134_14_gram195_run0Rows.map Grid.ofRows
private theorem box12134_14_gram195_run0_eq : (box12134_14_gram194_left.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_14_gram195_run0 := by decide +kernel

private theorem box12134_14_gram195_run : box12134_14_gram194_left.bind (run row12134Orientation.signs 2 0x81939183) = box12134_14_gram195_run0 :=
  box12134_14_gram195_run0_eq

private def box12134_14_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram195_run0 0 0 3 10 (-96485009565134) false).map Grid.toRows)
private def box12134_14_gram195_left : Option (Grid 12) := box12134_14_gram195_leftRows.map Grid.ofRows
private theorem box12134_14_gram195_left_eq : splitChild? row12134Orientation.signs box12134_14_gram195_run0 0 0 3 10 (-96485009565134) false = box12134_14_gram195_left := by decide +kernel

private def box12134_14_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram195_run0 0 0 3 10 (-96485009565134) true).map Grid.toRows)
private def box12134_14_gram195_right : Option (Grid 12) := box12134_14_gram195_rightRows.map Grid.ofRows
private theorem box12134_14_gram195_right_eq : splitChild? row12134Orientation.signs box12134_14_gram195_run0 0 0 3 10 (-96485009565134) true = box12134_14_gram195_right := by decide +kernel

private def box12134_14_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram195_left.bind (run row12134Orientation.signs 15 0xa09490a3a073a0439043708140314398847190319183817343a787a3a893))).map Grid.toRows)
private def box12134_14_gram196_run0 : Option (Grid 12) := box12134_14_gram196_run0Rows.map Grid.ofRows
private theorem box12134_14_gram196_run0_eq : (box12134_14_gram195_left.bind (run row12134Orientation.signs 15 0xa09490a3a073a0439043708140314398847190319183817343a787a3a893)) = box12134_14_gram196_run0 := by decide +kernel

private theorem box12134_14_gram196_run : box12134_14_gram195_left.bind (run row12134Orientation.signs 15 0xa09490a3a073a0439043708140314398847190319183817343a787a3a893) = box12134_14_gram196_run0 :=
  box12134_14_gram196_run0_eq

def box12134_14_gram196 : Tree 12 := .close 15 0xa09490a3a073a0439043708140314398847190319183817343a787a3a893
private theorem box12134_14_gram196_checked : box12134_14_gram196.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram195_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram196_run (by decide +kernel)

private theorem box12134_14_gram197_run : box12134_14_gram195_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram195_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram195_right

private def box12134_14_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram195_right 0 0 9 10 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram197_left : Option (Grid 12) := box12134_14_gram197_leftRows.map Grid.ofRows
private theorem box12134_14_gram197_left_eq : splitChild? row12134Orientation.signs box12134_14_gram195_right 0 0 9 10 (96485009565133) false = box12134_14_gram197_left := by decide +kernel

private def box12134_14_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram195_right 0 0 9 10 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram197_right : Option (Grid 12) := box12134_14_gram197_rightRows.map Grid.ofRows
private theorem box12134_14_gram197_right_eq : splitChild? row12134Orientation.signs box12134_14_gram195_right 0 0 9 10 (96485009565133) true = box12134_14_gram197_right := by decide +kernel

private theorem box12134_14_gram198_run : box12134_14_gram197_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram197_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram197_left

private def box12134_14_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram197_left 0 0 3 10 (-85200568347397) false).map Grid.toRows)
private def box12134_14_gram198_left : Option (Grid 12) := box12134_14_gram198_leftRows.map Grid.ofRows
private theorem box12134_14_gram198_left_eq : splitChild? row12134Orientation.signs box12134_14_gram197_left 0 0 3 10 (-85200568347397) false = box12134_14_gram198_left := by decide +kernel

private def box12134_14_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram197_left 0 0 3 10 (-85200568347397) true).map Grid.toRows)
private def box12134_14_gram198_right : Option (Grid 12) := box12134_14_gram198_rightRows.map Grid.ofRows
private theorem box12134_14_gram198_right_eq : splitChild? row12134Orientation.signs box12134_14_gram197_left 0 0 3 10 (-85200568347397) true = box12134_14_gram198_right := by decide +kernel

private def box12134_14_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram198_left.bind (run row12134Orientation.signs 10 0x91a7a1947194917497a397839183817387a3a893))).map Grid.toRows)
private def box12134_14_gram199_run0 : Option (Grid 12) := box12134_14_gram199_run0Rows.map Grid.ofRows
private theorem box12134_14_gram199_run0_eq : (box12134_14_gram198_left.bind (run row12134Orientation.signs 10 0x91a7a1947194917497a397839183817387a3a893)) = box12134_14_gram199_run0 := by decide +kernel

private theorem box12134_14_gram199_run : box12134_14_gram198_left.bind (run row12134Orientation.signs 10 0x91a7a1947194917497a397839183817387a3a893) = box12134_14_gram199_run0 :=
  box12134_14_gram199_run0_eq

def box12134_14_gram199 : Tree 12 := .close 10 0x91a7a1947194917497a397839183817387a3a893
private theorem box12134_14_gram199_checked : box12134_14_gram199.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram198_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram199_run (by decide +kernel)

private def box12134_14_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram198_right.bind (run row12134Orientation.signs 14 0xa910a1949173a07370919031917497a390a39783a073708187a3a893))).map Grid.toRows)
private def box12134_14_gram200_run0 : Option (Grid 12) := box12134_14_gram200_run0Rows.map Grid.ofRows
private theorem box12134_14_gram200_run0_eq : (box12134_14_gram198_right.bind (run row12134Orientation.signs 14 0xa910a1949173a07370919031917497a390a39783a073708187a3a893)) = box12134_14_gram200_run0 := by decide +kernel

private theorem box12134_14_gram200_run : box12134_14_gram198_right.bind (run row12134Orientation.signs 14 0xa910a1949173a07370919031917497a390a39783a073708187a3a893) = box12134_14_gram200_run0 :=
  box12134_14_gram200_run0_eq

def box12134_14_gram200 : Tree 12 := .close 14 0xa910a1949173a07370919031917497a390a39783a073708187a3a893
private theorem box12134_14_gram200_checked : box12134_14_gram200.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram198_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram200_run (by decide +kernel)

def box12134_14_gram198 : Tree 12 := .split 0 0x0 3 10 (-85200568347397) box12134_14_gram199 box12134_14_gram200
private theorem box12134_14_gram198_checked : box12134_14_gram198.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram197_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram198_run box12134_14_gram198_left_eq box12134_14_gram198_right_eq box12134_14_gram199_checked box12134_14_gram200_checked

private def box12134_14_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram197_right.bind (run row12134Orientation.signs 19 0x30a1a031a09490a3a093a073708140819031a19491838173403184b9b8a9b4a943a987a3a893))).map Grid.toRows)
private def box12134_14_gram201_run0 : Option (Grid 12) := box12134_14_gram201_run0Rows.map Grid.ofRows
private theorem box12134_14_gram201_run0_eq : (box12134_14_gram197_right.bind (run row12134Orientation.signs 19 0x30a1a031a09490a3a093a073708140819031a19491838173403184b9b8a9b4a943a987a3a893)) = box12134_14_gram201_run0 := by decide +kernel

private theorem box12134_14_gram201_run : box12134_14_gram197_right.bind (run row12134Orientation.signs 19 0x30a1a031a09490a3a093a073708140819031a19491838173403184b9b8a9b4a943a987a3a893) = box12134_14_gram201_run0 :=
  box12134_14_gram201_run0_eq

def box12134_14_gram201 : Tree 12 := .close 19 0x30a1a031a09490a3a093a073708140819031a19491838173403184b9b8a9b4a943a987a3a893
private theorem box12134_14_gram201_checked : box12134_14_gram201.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram197_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram201_run (by decide +kernel)

def box12134_14_gram197 : Tree 12 := .split 0 0x0 9 10 (96485009565133) box12134_14_gram198 box12134_14_gram201
private theorem box12134_14_gram197_checked : box12134_14_gram197.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram195_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram197_run box12134_14_gram197_left_eq box12134_14_gram197_right_eq box12134_14_gram198_checked box12134_14_gram201_checked

def box12134_14_gram195 : Tree 12 := .split 2 0x81939183 3 10 (-96485009565134) box12134_14_gram196 box12134_14_gram197
private theorem box12134_14_gram195_checked : box12134_14_gram195.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram194_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram195_run box12134_14_gram195_left_eq box12134_14_gram195_right_eq box12134_14_gram196_checked box12134_14_gram197_checked

private def box12134_14_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram194_right.bind (run row12134Orientation.signs 12 0x4031431040314310708187319031403143a9439881939183))).map Grid.toRows)
private def box12134_14_gram202_run0 : Option (Grid 12) := box12134_14_gram202_run0Rows.map Grid.ofRows
private theorem box12134_14_gram202_run0_eq : (box12134_14_gram194_right.bind (run row12134Orientation.signs 12 0x4031431040314310708187319031403143a9439881939183)) = box12134_14_gram202_run0 := by decide +kernel

private theorem box12134_14_gram202_run : box12134_14_gram194_right.bind (run row12134Orientation.signs 12 0x4031431040314310708187319031403143a9439881939183) = box12134_14_gram202_run0 :=
  box12134_14_gram202_run0_eq

private def box12134_14_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram202_run0 0 0 3 10 (-96485009565134) false).map Grid.toRows)
private def box12134_14_gram202_left : Option (Grid 12) := box12134_14_gram202_leftRows.map Grid.ofRows
private theorem box12134_14_gram202_left_eq : splitChild? row12134Orientation.signs box12134_14_gram202_run0 0 0 3 10 (-96485009565134) false = box12134_14_gram202_left := by decide +kernel

private def box12134_14_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram202_run0 0 0 3 10 (-96485009565134) true).map Grid.toRows)
private def box12134_14_gram202_right : Option (Grid 12) := box12134_14_gram202_rightRows.map Grid.ofRows
private theorem box12134_14_gram202_right_eq : splitChild? row12134Orientation.signs box12134_14_gram202_run0 0 0 3 10 (-96485009565134) true = box12134_14_gram202_right := by decide +kernel

private def box12134_14_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram202_left.bind (run row12134Orientation.signs 10 0x90a490a3a07370814081849087a390a3a893a073))).map Grid.toRows)
private def box12134_14_gram203_run0 : Option (Grid 12) := box12134_14_gram203_run0Rows.map Grid.ofRows
private theorem box12134_14_gram203_run0_eq : (box12134_14_gram202_left.bind (run row12134Orientation.signs 10 0x90a490a3a07370814081849087a390a3a893a073)) = box12134_14_gram203_run0 := by decide +kernel

private theorem box12134_14_gram203_run : box12134_14_gram202_left.bind (run row12134Orientation.signs 10 0x90a490a3a07370814081849087a390a3a893a073) = box12134_14_gram203_run0 :=
  box12134_14_gram203_run0_eq

def box12134_14_gram203 : Tree 12 := .close 10 0x90a490a3a07370814081849087a390a3a893a073
private theorem box12134_14_gram203_checked : box12134_14_gram203.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram202_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram203_run (by decide +kernel)

private def box12134_14_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram202_right.bind (run row12134Orientation.signs 23 0xa09490a3a07390a4708487a34081a890849090a4a0934081849090a490a3a07370814031431087a3a89340314310))).map Grid.toRows)
private def box12134_14_gram204_run0 : Option (Grid 12) := box12134_14_gram204_run0Rows.map Grid.ofRows
private theorem box12134_14_gram204_run0_eq : (box12134_14_gram202_right.bind (run row12134Orientation.signs 23 0xa09490a3a07390a4708487a34081a890849090a4a0934081849090a490a3a07370814031431087a3a89340314310)) = box12134_14_gram204_run0 := by decide +kernel

private theorem box12134_14_gram204_run : box12134_14_gram202_right.bind (run row12134Orientation.signs 23 0xa09490a3a07390a4708487a34081a890849090a4a0934081849090a490a3a07370814031431087a3a89340314310) = box12134_14_gram204_run0 :=
  box12134_14_gram204_run0_eq

def box12134_14_gram204 : Tree 12 := .close 23 0xa09490a3a07390a4708487a34081a890849090a4a0934081849090a490a3a07370814031431087a3a89340314310
private theorem box12134_14_gram204_checked : box12134_14_gram204.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram202_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram204_run (by decide +kernel)

def box12134_14_gram202 : Tree 12 := .split 12 0x4031431040314310708187319031403143a9439881939183 3 10 (-96485009565134) box12134_14_gram203 box12134_14_gram204
private theorem box12134_14_gram202_checked : box12134_14_gram202.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram194_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram202_run box12134_14_gram202_left_eq box12134_14_gram202_right_eq box12134_14_gram203_checked box12134_14_gram204_checked

def box12134_14_gram194 : Tree 12 := .split 2 0x84b9b4a9 3 9 (186760539307031) box12134_14_gram195 box12134_14_gram202
private theorem box12134_14_gram194_checked : box12134_14_gram194.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram192_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram194_run box12134_14_gram194_left_eq box12134_14_gram194_right_eq box12134_14_gram195_checked box12134_14_gram202_checked

def box12134_14_gram192 : Tree 12 := .split 0 0x0 9 10 (73916127129659) box12134_14_gram193 box12134_14_gram194
private theorem box12134_14_gram192_checked : box12134_14_gram192.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram191_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram192_run box12134_14_gram192_left_eq box12134_14_gram192_right_eq box12134_14_gram193_checked box12134_14_gram194_checked

private theorem box12134_14_gram205_run : box12134_14_gram191_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram191_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram191_right

private def box12134_14_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram191_right 0 0 9 10 (73916127129659) false).map Grid.toRows)
private def box12134_14_gram205_left : Option (Grid 12) := box12134_14_gram205_leftRows.map Grid.ofRows
private theorem box12134_14_gram205_left_eq : splitChild? row12134Orientation.signs box12134_14_gram191_right 0 0 9 10 (73916127129659) false = box12134_14_gram205_left := by decide +kernel

private def box12134_14_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram191_right 0 0 9 10 (73916127129659) true).map Grid.toRows)
private def box12134_14_gram205_right : Option (Grid 12) := box12134_14_gram205_rightRows.map Grid.ofRows
private theorem box12134_14_gram205_right_eq : splitChild? row12134Orientation.signs box12134_14_gram191_right 0 0 9 10 (73916127129659) true = box12134_14_gram205_right := by decide +kernel

private def box12134_14_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram205_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_14_gram206_run0 : Option (Grid 12) := box12134_14_gram206_run0Rows.map Grid.ofRows
private theorem box12134_14_gram206_run0_eq : (box12134_14_gram205_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_14_gram206_run0 := by decide +kernel

private theorem box12134_14_gram206_run : box12134_14_gram205_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_14_gram206_run0 :=
  box12134_14_gram206_run0_eq

def box12134_14_gram206 : Tree 12 := .close 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_14_gram206_checked : box12134_14_gram206.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram205_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram206_run (by decide +kernel)

private def box12134_14_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram205_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_14_gram207_run0 : Option (Grid 12) := box12134_14_gram207_run0Rows.map Grid.ofRows
private theorem box12134_14_gram207_run0_eq : (box12134_14_gram205_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_14_gram207_run0 := by decide +kernel

private theorem box12134_14_gram207_run : box12134_14_gram205_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_14_gram207_run0 :=
  box12134_14_gram207_run0_eq

private def box12134_14_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram207_run0 0 0 3 9 (186760539307031) false).map Grid.toRows)
private def box12134_14_gram207_left : Option (Grid 12) := box12134_14_gram207_leftRows.map Grid.ofRows
private theorem box12134_14_gram207_left_eq : splitChild? row12134Orientation.signs box12134_14_gram207_run0 0 0 3 9 (186760539307031) false = box12134_14_gram207_left := by decide +kernel

private def box12134_14_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram207_run0 0 0 3 9 (186760539307031) true).map Grid.toRows)
private def box12134_14_gram207_right : Option (Grid 12) := box12134_14_gram207_rightRows.map Grid.ofRows
private theorem box12134_14_gram207_right_eq : splitChild? row12134Orientation.signs box12134_14_gram207_run0 0 0 3 9 (186760539307031) true = box12134_14_gram207_right := by decide +kernel

private def box12134_14_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram207_left.bind (run row12134Orientation.signs 3 0x903181939183))).map Grid.toRows)
private def box12134_14_gram208_run0 : Option (Grid 12) := box12134_14_gram208_run0Rows.map Grid.ofRows
private theorem box12134_14_gram208_run0_eq : (box12134_14_gram207_left.bind (run row12134Orientation.signs 3 0x903181939183)) = box12134_14_gram208_run0 := by decide +kernel

private theorem box12134_14_gram208_run : box12134_14_gram207_left.bind (run row12134Orientation.signs 3 0x903181939183) = box12134_14_gram208_run0 :=
  box12134_14_gram208_run0_eq

private def box12134_14_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram208_run0 0 0 3 10 (-51347244694185) false).map Grid.toRows)
private def box12134_14_gram208_left : Option (Grid 12) := box12134_14_gram208_leftRows.map Grid.ofRows
private theorem box12134_14_gram208_left_eq : splitChild? row12134Orientation.signs box12134_14_gram208_run0 0 0 3 10 (-51347244694185) false = box12134_14_gram208_left := by decide +kernel

private def box12134_14_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram208_run0 0 0 3 10 (-51347244694185) true).map Grid.toRows)
private def box12134_14_gram208_right : Option (Grid 12) := box12134_14_gram208_rightRows.map Grid.ofRows
private theorem box12134_14_gram208_right_eq : splitChild? row12134Orientation.signs box12134_14_gram208_run0 0 0 3 10 (-51347244694185) true = box12134_14_gram208_right := by decide +kernel

private theorem box12134_14_gram209_run : box12134_14_gram208_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram208_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram208_left

private def box12134_14_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram208_left 0 0 9 10 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram209_left : Option (Grid 12) := box12134_14_gram209_leftRows.map Grid.ofRows
private theorem box12134_14_gram209_left_eq : splitChild? row12134Orientation.signs box12134_14_gram208_left 0 0 9 10 (96485009565133) false = box12134_14_gram209_left := by decide +kernel

private def box12134_14_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram208_left 0 0 9 10 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram209_right : Option (Grid 12) := box12134_14_gram209_rightRows.map Grid.ofRows
private theorem box12134_14_gram209_right_eq : splitChild? row12134Orientation.signs box12134_14_gram208_left 0 0 9 10 (96485009565133) true = box12134_14_gram209_right := by decide +kernel

private theorem box12134_14_gram210_run : box12134_14_gram209_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram209_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram209_left

private def box12134_14_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram209_left 0 0 3 9 (175476098089294) false).map Grid.toRows)
private def box12134_14_gram210_left : Option (Grid 12) := box12134_14_gram210_leftRows.map Grid.ofRows
private theorem box12134_14_gram210_left_eq : splitChild? row12134Orientation.signs box12134_14_gram209_left 0 0 3 9 (175476098089294) false = box12134_14_gram210_left := by decide +kernel

private def box12134_14_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram209_left 0 0 3 9 (175476098089294) true).map Grid.toRows)
private def box12134_14_gram210_right : Option (Grid 12) := box12134_14_gram210_rightRows.map Grid.ofRows
private theorem box12134_14_gram210_right_eq : splitChild? row12134Orientation.signs box12134_14_gram209_left 0 0 3 9 (175476098089294) true = box12134_14_gram210_right := by decide +kernel

private def box12134_14_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram210_left.bind (run row12134Orientation.signs 22 0x30a7a09470a34031431070a9a09490a3a073403143a97093439190314310917497a39783408184a987a3a893))).map Grid.toRows)
private def box12134_14_gram211_run0 : Option (Grid 12) := box12134_14_gram211_run0Rows.map Grid.ofRows
private theorem box12134_14_gram211_run0_eq : (box12134_14_gram210_left.bind (run row12134Orientation.signs 22 0x30a7a09470a34031431070a9a09490a3a073403143a97093439190314310917497a39783408184a987a3a893)) = box12134_14_gram211_run0 := by decide +kernel

private theorem box12134_14_gram211_run : box12134_14_gram210_left.bind (run row12134Orientation.signs 22 0x30a7a09470a34031431070a9a09490a3a073403143a97093439190314310917497a39783408184a987a3a893) = box12134_14_gram211_run0 :=
  box12134_14_gram211_run0_eq

def box12134_14_gram211 : Tree 12 := .close 22 0x30a7a09470a34031431070a9a09490a3a073403143a97093439190314310917497a39783408184a987a3a893
private theorem box12134_14_gram211_checked : box12134_14_gram211.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram210_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram211_run (by decide +kernel)

private def box12134_14_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram210_right.bind (run row12134Orientation.signs 19 0x84934398849343104398408184934310439840818493431043987081408184a987a3a8938193))).map Grid.toRows)
private def box12134_14_gram212_run0 : Option (Grid 12) := box12134_14_gram212_run0Rows.map Grid.ofRows
private theorem box12134_14_gram212_run0_eq : (box12134_14_gram210_right.bind (run row12134Orientation.signs 19 0x84934398849343104398408184934310439840818493431043987081408184a987a3a8938193)) = box12134_14_gram212_run0 := by decide +kernel

private theorem box12134_14_gram212_run : box12134_14_gram210_right.bind (run row12134Orientation.signs 19 0x84934398849343104398408184934310439840818493431043987081408184a987a3a8938193) = box12134_14_gram212_run0 :=
  box12134_14_gram212_run0_eq

private def box12134_14_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram212_run0 0 0 3 10 (-62631685911922) false).map Grid.toRows)
private def box12134_14_gram212_left : Option (Grid 12) := box12134_14_gram212_leftRows.map Grid.ofRows
private theorem box12134_14_gram212_left_eq : splitChild? row12134Orientation.signs box12134_14_gram212_run0 0 0 3 10 (-62631685911922) false = box12134_14_gram212_left := by decide +kernel

private def box12134_14_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram212_run0 0 0 3 10 (-62631685911922) true).map Grid.toRows)
private def box12134_14_gram212_right : Option (Grid 12) := box12134_14_gram212_rightRows.map Grid.ofRows
private theorem box12134_14_gram212_right_eq : splitChild? row12134Orientation.signs box12134_14_gram212_run0 0 0 3 10 (-62631685911922) true = box12134_14_gram212_right := by decide +kernel

private def box12134_14_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram212_left.bind (run row12134Orientation.signs 9 0xa09490a34031431043a990a4a093a0734081))).map Grid.toRows)
private def box12134_14_gram213_run0 : Option (Grid 12) := box12134_14_gram213_run0Rows.map Grid.ofRows
private theorem box12134_14_gram213_run0_eq : (box12134_14_gram212_left.bind (run row12134Orientation.signs 9 0xa09490a34031431043a990a4a093a0734081)) = box12134_14_gram213_run0 := by decide +kernel

private theorem box12134_14_gram213_run : box12134_14_gram212_left.bind (run row12134Orientation.signs 9 0xa09490a34031431043a990a4a093a0734081) = box12134_14_gram213_run0 :=
  box12134_14_gram213_run0_eq

def box12134_14_gram213 : Tree 12 := .close 9 0xa09490a34031431043a990a4a093a0734081
private theorem box12134_14_gram213_checked : box12134_14_gram213.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram212_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram213_run (by decide +kernel)

private def box12134_14_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram212_right.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_14_gram214_run0 : Option (Grid 12) := box12134_14_gram214_run0Rows.map Grid.ofRows
private theorem box12134_14_gram214_run0_eq : (box12134_14_gram212_right.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_14_gram214_run0 := by decide +kernel

private theorem box12134_14_gram214_run : box12134_14_gram212_right.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_14_gram214_run0 :=
  box12134_14_gram214_run0_eq

def box12134_14_gram214 : Tree 12 := .close 2 0x304143a9
private theorem box12134_14_gram214_checked : box12134_14_gram214.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram212_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram214_run (by decide +kernel)

def box12134_14_gram212 : Tree 12 := .split 19 0x84934398849343104398408184934310439840818493431043987081408184a987a3a8938193 3 10 (-62631685911922) box12134_14_gram213 box12134_14_gram214
private theorem box12134_14_gram212_checked : box12134_14_gram212.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram210_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram212_run box12134_14_gram212_left_eq box12134_14_gram212_right_eq box12134_14_gram213_checked box12134_14_gram214_checked

def box12134_14_gram210 : Tree 12 := .split 0 0x0 3 9 (175476098089294) box12134_14_gram211 box12134_14_gram212
private theorem box12134_14_gram210_checked : box12134_14_gram210.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram209_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram210_run box12134_14_gram210_left_eq box12134_14_gram210_right_eq box12134_14_gram211_checked box12134_14_gram212_checked

private theorem box12134_14_gram215_run : box12134_14_gram209_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram209_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram209_right

private def box12134_14_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram209_right 0 0 9 10 (107769450782870) false).map Grid.toRows)
private def box12134_14_gram215_left : Option (Grid 12) := box12134_14_gram215_leftRows.map Grid.ofRows
private theorem box12134_14_gram215_left_eq : splitChild? row12134Orientation.signs box12134_14_gram209_right 0 0 9 10 (107769450782870) false = box12134_14_gram215_left := by decide +kernel

private def box12134_14_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram209_right 0 0 9 10 (107769450782870) true).map Grid.toRows)
private def box12134_14_gram215_right : Option (Grid 12) := box12134_14_gram215_rightRows.map Grid.ofRows
private theorem box12134_14_gram215_right_eq : splitChild? row12134Orientation.signs box12134_14_gram209_right 0 0 9 10 (107769450782870) true = box12134_14_gram215_right := by decide +kernel

private def box12134_14_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram215_left.bind (run row12134Orientation.signs 12 0x304140a990a4a09490a3a073a0437081403143a987a3a893))).map Grid.toRows)
private def box12134_14_gram216_run0 : Option (Grid 12) := box12134_14_gram216_run0Rows.map Grid.ofRows
private theorem box12134_14_gram216_run0_eq : (box12134_14_gram215_left.bind (run row12134Orientation.signs 12 0x304140a990a4a09490a3a073a0437081403143a987a3a893)) = box12134_14_gram216_run0 := by decide +kernel

private theorem box12134_14_gram216_run : box12134_14_gram215_left.bind (run row12134Orientation.signs 12 0x304140a990a4a09490a3a073a0437081403143a987a3a893) = box12134_14_gram216_run0 :=
  box12134_14_gram216_run0_eq

def box12134_14_gram216 : Tree 12 := .close 12 0x304140a990a4a09490a3a073a0437081403143a987a3a893
private theorem box12134_14_gram216_checked : box12134_14_gram216.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram215_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram216_run (by decide +kernel)

private def box12134_14_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram215_right.bind (run row12134Orientation.signs 8 0xa07370814081819384b9b8a9b4a991a4))).map Grid.toRows)
private def box12134_14_gram217_run0 : Option (Grid 12) := box12134_14_gram217_run0Rows.map Grid.ofRows
private theorem box12134_14_gram217_run0_eq : (box12134_14_gram215_right.bind (run row12134Orientation.signs 8 0xa07370814081819384b9b8a9b4a991a4)) = box12134_14_gram217_run0 := by decide +kernel

private theorem box12134_14_gram217_run : box12134_14_gram215_right.bind (run row12134Orientation.signs 8 0xa07370814081819384b9b8a9b4a991a4) = box12134_14_gram217_run0 :=
  box12134_14_gram217_run0_eq

private def box12134_14_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram217_run0 0 0 3 9 (175476098089294) false).map Grid.toRows)
private def box12134_14_gram217_left : Option (Grid 12) := box12134_14_gram217_leftRows.map Grid.ofRows
private theorem box12134_14_gram217_left_eq : splitChild? row12134Orientation.signs box12134_14_gram217_run0 0 0 3 9 (175476098089294) false = box12134_14_gram217_left := by decide +kernel

private def box12134_14_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram217_run0 0 0 3 9 (175476098089294) true).map Grid.toRows)
private def box12134_14_gram217_right : Option (Grid 12) := box12134_14_gram217_rightRows.map Grid.ofRows
private theorem box12134_14_gram217_right_eq : splitChild? row12134Orientation.signs box12134_14_gram217_run0 0 0 3 9 (175476098089294) true = box12134_14_gram217_right := by decide +kernel

private def box12134_14_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram217_left.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_14_gram218_run0 : Option (Grid 12) := box12134_14_gram218_run0Rows.map Grid.ofRows
private theorem box12134_14_gram218_run0_eq : (box12134_14_gram217_left.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_14_gram218_run0 := by decide +kernel

private theorem box12134_14_gram218_run : box12134_14_gram217_left.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_14_gram218_run0 :=
  box12134_14_gram218_run0_eq

def box12134_14_gram218 : Tree 12 := .close 2 0x304143a9
private theorem box12134_14_gram218_checked : box12134_14_gram218.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram217_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram218_run (by decide +kernel)

private def box12134_14_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram217_right.bind (run row12134Orientation.signs 9 0x30a1a031a130a194a09490a3a09391839031))).map Grid.toRows)
private def box12134_14_gram219_run0 : Option (Grid 12) := box12134_14_gram219_run0Rows.map Grid.ofRows
private theorem box12134_14_gram219_run0_eq : (box12134_14_gram217_right.bind (run row12134Orientation.signs 9 0x30a1a031a130a194a09490a3a09391839031)) = box12134_14_gram219_run0 := by decide +kernel

private theorem box12134_14_gram219_run : box12134_14_gram217_right.bind (run row12134Orientation.signs 9 0x30a1a031a130a194a09490a3a09391839031) = box12134_14_gram219_run0 :=
  box12134_14_gram219_run0_eq

def box12134_14_gram219 : Tree 12 := .close 9 0x30a1a031a130a194a09490a3a09391839031
private theorem box12134_14_gram219_checked : box12134_14_gram219.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram217_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram219_run (by decide +kernel)

def box12134_14_gram217 : Tree 12 := .split 8 0xa07370814081819384b9b8a9b4a991a4 3 9 (175476098089294) box12134_14_gram218 box12134_14_gram219
private theorem box12134_14_gram217_checked : box12134_14_gram217.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram215_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram217_run box12134_14_gram217_left_eq box12134_14_gram217_right_eq box12134_14_gram218_checked box12134_14_gram219_checked

def box12134_14_gram215 : Tree 12 := .split 0 0x0 9 10 (107769450782870) box12134_14_gram216 box12134_14_gram217
private theorem box12134_14_gram215_checked : box12134_14_gram215.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram209_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram215_run box12134_14_gram215_left_eq box12134_14_gram215_right_eq box12134_14_gram216_checked box12134_14_gram217_checked

def box12134_14_gram209 : Tree 12 := .split 0 0x0 9 10 (96485009565133) box12134_14_gram210 box12134_14_gram215
private theorem box12134_14_gram209_checked : box12134_14_gram209.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram208_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram209_run box12134_14_gram209_left_eq box12134_14_gram209_right_eq box12134_14_gram210_checked box12134_14_gram215_checked

private theorem box12134_14_gram220_run : box12134_14_gram208_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram208_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram208_right

private def box12134_14_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram208_right 0 0 9 10 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram220_left : Option (Grid 12) := box12134_14_gram220_leftRows.map Grid.ofRows
private theorem box12134_14_gram220_left_eq : splitChild? row12134Orientation.signs box12134_14_gram208_right 0 0 9 10 (96485009565133) false = box12134_14_gram220_left := by decide +kernel

private def box12134_14_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram208_right 0 0 9 10 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram220_right : Option (Grid 12) := box12134_14_gram220_rightRows.map Grid.ofRows
private theorem box12134_14_gram220_right_eq : splitChild? row12134Orientation.signs box12134_14_gram208_right 0 0 9 10 (96485009565133) true = box12134_14_gram220_right := by decide +kernel

private def box12134_14_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram220_left.bind (run row12134Orientation.signs 9 0x53984391b19491749783b4a997a387a3a893))).map Grid.toRows)
private def box12134_14_gram221_run0 : Option (Grid 12) := box12134_14_gram221_run0Rows.map Grid.ofRows
private theorem box12134_14_gram221_run0_eq : (box12134_14_gram220_left.bind (run row12134Orientation.signs 9 0x53984391b19491749783b4a997a387a3a893)) = box12134_14_gram221_run0 := by decide +kernel

private theorem box12134_14_gram221_run : box12134_14_gram220_left.bind (run row12134Orientation.signs 9 0x53984391b19491749783b4a997a387a3a893) = box12134_14_gram221_run0 :=
  box12134_14_gram221_run0_eq

private def box12134_14_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram221_run0 0 0 3 10 (-40062803476448) false).map Grid.toRows)
private def box12134_14_gram221_left : Option (Grid 12) := box12134_14_gram221_leftRows.map Grid.ofRows
private theorem box12134_14_gram221_left_eq : splitChild? row12134Orientation.signs box12134_14_gram221_run0 0 0 3 10 (-40062803476448) false = box12134_14_gram221_left := by decide +kernel

private def box12134_14_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram221_run0 0 0 3 10 (-40062803476448) true).map Grid.toRows)
private def box12134_14_gram221_right : Option (Grid 12) := box12134_14_gram221_rightRows.map Grid.ofRows
private theorem box12134_14_gram221_right_eq : splitChild? row12134Orientation.signs box12134_14_gram221_run0 0 0 3 10 (-40062803476448) true = box12134_14_gram221_right := by decide +kernel

private theorem box12134_14_gram222_run : box12134_14_gram221_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram221_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram221_left

private def box12134_14_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram221_left 0 0 3 9 (175476098089294) false).map Grid.toRows)
private def box12134_14_gram222_left : Option (Grid 12) := box12134_14_gram222_leftRows.map Grid.ofRows
private theorem box12134_14_gram222_left_eq : splitChild? row12134Orientation.signs box12134_14_gram221_left 0 0 3 9 (175476098089294) false = box12134_14_gram222_left := by decide +kernel

private def box12134_14_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram221_left 0 0 3 9 (175476098089294) true).map Grid.toRows)
private def box12134_14_gram222_right : Option (Grid 12) := box12134_14_gram222_rightRows.map Grid.ofRows
private theorem box12134_14_gram222_right_eq : splitChild? row12134Orientation.signs box12134_14_gram221_left 0 0 3 9 (175476098089294) true = box12134_14_gram222_right := by decide +kernel

private def box12134_14_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram222_left.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_14_gram223_run0 : Option (Grid 12) := box12134_14_gram223_run0Rows.map Grid.ofRows
private theorem box12134_14_gram223_run0_eq : (box12134_14_gram222_left.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_14_gram223_run0 := by decide +kernel

private theorem box12134_14_gram223_run : box12134_14_gram222_left.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_14_gram223_run0 :=
  box12134_14_gram223_run0_eq

def box12134_14_gram223 : Tree 12 := .close 2 0x304143a9
private theorem box12134_14_gram223_checked : box12134_14_gram223.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram222_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram223_run (by decide +kernel)

private def box12134_14_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram222_right.bind (run row12134Orientation.signs 3 0x304143a94391))).map Grid.toRows)
private def box12134_14_gram224_run0 : Option (Grid 12) := box12134_14_gram224_run0Rows.map Grid.ofRows
private theorem box12134_14_gram224_run0_eq : (box12134_14_gram222_right.bind (run row12134Orientation.signs 3 0x304143a94391)) = box12134_14_gram224_run0 := by decide +kernel

private theorem box12134_14_gram224_run : box12134_14_gram222_right.bind (run row12134Orientation.signs 3 0x304143a94391) = box12134_14_gram224_run0 :=
  box12134_14_gram224_run0_eq

def box12134_14_gram224 : Tree 12 := .close 3 0x304143a94391
private theorem box12134_14_gram224_checked : box12134_14_gram224.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram222_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram224_run (by decide +kernel)

def box12134_14_gram222 : Tree 12 := .split 0 0x0 3 9 (175476098089294) box12134_14_gram223 box12134_14_gram224
private theorem box12134_14_gram222_checked : box12134_14_gram222.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram221_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram222_run box12134_14_gram222_left_eq box12134_14_gram222_right_eq box12134_14_gram223_checked box12134_14_gram224_checked

private def box12134_14_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram221_right.bind (run row12134Orientation.signs 7 0x304143a943bab371b3a9b76575a3))).map Grid.toRows)
private def box12134_14_gram225_run0 : Option (Grid 12) := box12134_14_gram225_run0Rows.map Grid.ofRows
private theorem box12134_14_gram225_run0_eq : (box12134_14_gram221_right.bind (run row12134Orientation.signs 7 0x304143a943bab371b3a9b76575a3)) = box12134_14_gram225_run0 := by decide +kernel

private theorem box12134_14_gram225_run : box12134_14_gram221_right.bind (run row12134Orientation.signs 7 0x304143a943bab371b3a9b76575a3) = box12134_14_gram225_run0 :=
  box12134_14_gram225_run0_eq

def box12134_14_gram225 : Tree 12 := .close 7 0x304143a943bab371b3a9b76575a3
private theorem box12134_14_gram225_checked : box12134_14_gram225.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram221_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram225_run (by decide +kernel)

def box12134_14_gram221 : Tree 12 := .split 9 0x53984391b19491749783b4a997a387a3a893 3 10 (-40062803476448) box12134_14_gram222 box12134_14_gram225
private theorem box12134_14_gram221_checked : box12134_14_gram221.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram220_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram221_run box12134_14_gram221_left_eq box12134_14_gram221_right_eq box12134_14_gram222_checked box12134_14_gram225_checked

private theorem box12134_14_gram226_run : box12134_14_gram220_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram220_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram220_right

private def box12134_14_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram220_right 0 0 3 10 (-40062803476448) false).map Grid.toRows)
private def box12134_14_gram226_left : Option (Grid 12) := box12134_14_gram226_leftRows.map Grid.ofRows
private theorem box12134_14_gram226_left_eq : splitChild? row12134Orientation.signs box12134_14_gram220_right 0 0 3 10 (-40062803476448) false = box12134_14_gram226_left := by decide +kernel

private def box12134_14_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram220_right 0 0 3 10 (-40062803476448) true).map Grid.toRows)
private def box12134_14_gram226_right : Option (Grid 12) := box12134_14_gram226_rightRows.map Grid.ofRows
private theorem box12134_14_gram226_right_eq : splitChild? row12134Orientation.signs box12134_14_gram220_right 0 0 3 10 (-40062803476448) true = box12134_14_gram226_right := by decide +kernel

private theorem box12134_14_gram227_run : box12134_14_gram226_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram226_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram226_left

private def box12134_14_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram226_left 0 0 9 10 (107769450782870) false).map Grid.toRows)
private def box12134_14_gram227_left : Option (Grid 12) := box12134_14_gram227_leftRows.map Grid.ofRows
private theorem box12134_14_gram227_left_eq : splitChild? row12134Orientation.signs box12134_14_gram226_left 0 0 9 10 (107769450782870) false = box12134_14_gram227_left := by decide +kernel

private def box12134_14_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram226_left 0 0 9 10 (107769450782870) true).map Grid.toRows)
private def box12134_14_gram227_right : Option (Grid 12) := box12134_14_gram227_rightRows.map Grid.ofRows
private theorem box12134_14_gram227_right_eq : splitChild? row12134Orientation.signs box12134_14_gram226_left 0 0 9 10 (107769450782870) true = box12134_14_gram227_right := by decide +kernel

private def box12134_14_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram227_left.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_14_gram228_run0 : Option (Grid 12) := box12134_14_gram228_run0Rows.map Grid.ofRows
private theorem box12134_14_gram228_run0_eq : (box12134_14_gram227_left.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_14_gram228_run0 := by decide +kernel

private theorem box12134_14_gram228_run : box12134_14_gram227_left.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_14_gram228_run0 :=
  box12134_14_gram228_run0_eq

def box12134_14_gram228 : Tree 12 := .close 2 0x304143a9
private theorem box12134_14_gram228_checked : box12134_14_gram228.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram227_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram228_run (by decide +kernel)

private def box12134_14_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram227_right.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_14_gram229_run0 : Option (Grid 12) := box12134_14_gram229_run0Rows.map Grid.ofRows
private theorem box12134_14_gram229_run0_eq : (box12134_14_gram227_right.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_14_gram229_run0 := by decide +kernel

private theorem box12134_14_gram229_run : box12134_14_gram227_right.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_14_gram229_run0 :=
  box12134_14_gram229_run0_eq

def box12134_14_gram229 : Tree 12 := .close 2 0x304143a9
private theorem box12134_14_gram229_checked : box12134_14_gram229.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram227_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram229_run (by decide +kernel)

def box12134_14_gram227 : Tree 12 := .split 0 0x0 9 10 (107769450782870) box12134_14_gram228 box12134_14_gram229
private theorem box12134_14_gram227_checked : box12134_14_gram227.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram226_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram227_run box12134_14_gram227_left_eq box12134_14_gram227_right_eq box12134_14_gram228_checked box12134_14_gram229_checked

private def box12134_14_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram226_right.bind (run row12134Orientation.signs 3 0x304143a943a7))).map Grid.toRows)
private def box12134_14_gram230_run0 : Option (Grid 12) := box12134_14_gram230_run0Rows.map Grid.ofRows
private theorem box12134_14_gram230_run0_eq : (box12134_14_gram226_right.bind (run row12134Orientation.signs 3 0x304143a943a7)) = box12134_14_gram230_run0 := by decide +kernel

private theorem box12134_14_gram230_run : box12134_14_gram226_right.bind (run row12134Orientation.signs 3 0x304143a943a7) = box12134_14_gram230_run0 :=
  box12134_14_gram230_run0_eq

def box12134_14_gram230 : Tree 12 := .close 3 0x304143a943a7
private theorem box12134_14_gram230_checked : box12134_14_gram230.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram226_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram230_run (by decide +kernel)

def box12134_14_gram226 : Tree 12 := .split 0 0x0 3 10 (-40062803476448) box12134_14_gram227 box12134_14_gram230
private theorem box12134_14_gram226_checked : box12134_14_gram226.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram220_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram226_run box12134_14_gram226_left_eq box12134_14_gram226_right_eq box12134_14_gram227_checked box12134_14_gram230_checked

def box12134_14_gram220 : Tree 12 := .split 0 0x0 9 10 (96485009565133) box12134_14_gram221 box12134_14_gram226
private theorem box12134_14_gram220_checked : box12134_14_gram220.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram208_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram220_run box12134_14_gram220_left_eq box12134_14_gram220_right_eq box12134_14_gram221_checked box12134_14_gram226_checked

def box12134_14_gram208 : Tree 12 := .split 3 0x903181939183 3 10 (-51347244694185) box12134_14_gram209 box12134_14_gram220
private theorem box12134_14_gram208_checked : box12134_14_gram208.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram207_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram208_run box12134_14_gram208_left_eq box12134_14_gram208_right_eq box12134_14_gram209_checked box12134_14_gram220_checked

private def box12134_14_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram207_right.bind (run row12134Orientation.signs 6 0x903140314398a19481939183))).map Grid.toRows)
private def box12134_14_gram231_run0 : Option (Grid 12) := box12134_14_gram231_run0Rows.map Grid.ofRows
private theorem box12134_14_gram231_run0_eq : (box12134_14_gram207_right.bind (run row12134Orientation.signs 6 0x903140314398a19481939183)) = box12134_14_gram231_run0 := by decide +kernel

private theorem box12134_14_gram231_run : box12134_14_gram207_right.bind (run row12134Orientation.signs 6 0x903140314398a19481939183) = box12134_14_gram231_run0 :=
  box12134_14_gram231_run0_eq

private def box12134_14_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram231_run0 0 0 3 10 (-51347244694185) false).map Grid.toRows)
private def box12134_14_gram231_left : Option (Grid 12) := box12134_14_gram231_leftRows.map Grid.ofRows
private theorem box12134_14_gram231_left_eq : splitChild? row12134Orientation.signs box12134_14_gram231_run0 0 0 3 10 (-51347244694185) false = box12134_14_gram231_left := by decide +kernel

private def box12134_14_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram231_run0 0 0 3 10 (-51347244694185) true).map Grid.toRows)
private def box12134_14_gram231_right : Option (Grid 12) := box12134_14_gram231_rightRows.map Grid.ofRows
private theorem box12134_14_gram231_right_eq : splitChild? row12134Orientation.signs box12134_14_gram231_run0 0 0 3 10 (-51347244694185) true = box12134_14_gram231_right := by decide +kernel

private def box12134_14_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram231_left.bind (run row12134Orientation.signs 12 0x4031431040314310a07370814031431087a392a340314310))).map Grid.toRows)
private def box12134_14_gram232_run0 : Option (Grid 12) := box12134_14_gram232_run0Rows.map Grid.ofRows
private theorem box12134_14_gram232_run0_eq : (box12134_14_gram231_left.bind (run row12134Orientation.signs 12 0x4031431040314310a07370814031431087a392a340314310)) = box12134_14_gram232_run0 := by decide +kernel

private theorem box12134_14_gram232_run : box12134_14_gram231_left.bind (run row12134Orientation.signs 12 0x4031431040314310a07370814031431087a392a340314310) = box12134_14_gram232_run0 :=
  box12134_14_gram232_run0_eq

private def box12134_14_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram232_run0 0 0 9 10 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram232_left : Option (Grid 12) := box12134_14_gram232_leftRows.map Grid.ofRows
private theorem box12134_14_gram232_left_eq : splitChild? row12134Orientation.signs box12134_14_gram232_run0 0 0 9 10 (96485009565133) false = box12134_14_gram232_left := by decide +kernel

private def box12134_14_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram232_run0 0 0 9 10 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram232_right : Option (Grid 12) := box12134_14_gram232_rightRows.map Grid.ofRows
private theorem box12134_14_gram232_right_eq : splitChild? row12134Orientation.signs box12134_14_gram232_run0 0 0 9 10 (96485009565133) true = box12134_14_gram232_right := by decide +kernel

private def box12134_14_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram232_left.bind (run row12134Orientation.signs 32 0xb1a491a4b0a490a487a3978340818741a03121a0a8908490a13090a4a094a0934081849090a44081849090a44081849090a4403143104398403184904310439890a4a04140318490431043984031849043104031431040314398b19490a3a073708184b9b8a9b4a9b3a987a3a893))).map Grid.toRows)
private def box12134_14_gram233_run0 : Option (Grid 12) := box12134_14_gram233_run0Rows.map Grid.ofRows
private theorem box12134_14_gram233_run0_eq : (box12134_14_gram232_left.bind (run row12134Orientation.signs 32 0xb1a491a4b0a490a487a3978340818741a03121a0a8908490a13090a4a094a0934081849090a44081849090a44081849090a4403143104398403184904310439890a4a04140318490431043984031849043104031431040314398b19490a3a073708184b9b8a9b4a9b3a987a3a893)) = box12134_14_gram233_run0 := by decide +kernel

private def box12134_14_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram233_run0.bind (run row12134Orientation.signs 23 0xb1a491a4b0a490a487a3978340818741a03121a0a8908490a13090a4a094a0934081849090a44081849090a44081))).map Grid.toRows)
private def box12134_14_gram233_run32 : Option (Grid 12) := box12134_14_gram233_run32Rows.map Grid.ofRows
private theorem box12134_14_gram233_run32_eq : (box12134_14_gram233_run0.bind (run row12134Orientation.signs 23 0xb1a491a4b0a490a487a3978340818741a03121a0a8908490a13090a4a094a0934081849090a44081849090a44081)) = box12134_14_gram233_run32 := by decide +kernel

private theorem box12134_14_gram233_run : box12134_14_gram232_left.bind (run row12134Orientation.signs 55 0xb1a491a4b0a490a487a3978340818741a03121a0a8908490a13090a4a094a0934081849090a44081849090a44081849090a4403143104398403184904310439890a4a04140318490431043984031849043104031431040314398b19490a3a073708184b9b8a9b4a9b3a987a3a893) = box12134_14_gram233_run32 :=
  run_from_eq row12134Orientation.signs 32 23 0xb1a491a4b0a490a487a3978340818741a03121a0a8908490a13090a4a094a0934081849090a44081849090a44081849090a4403143104398403184904310439890a4a04140318490431043984031849043104031431040314398b19490a3a073708184b9b8a9b4a9b3a987a3a893 box12134_14_gram233_run0_eq (box12134_14_gram233_run32_eq)

private def box12134_14_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram233_run32 0 0 3 9 (198044980524768) false).map Grid.toRows)
private def box12134_14_gram233_left : Option (Grid 12) := box12134_14_gram233_leftRows.map Grid.ofRows
private theorem box12134_14_gram233_left_eq : splitChild? row12134Orientation.signs box12134_14_gram233_run32 0 0 3 9 (198044980524768) false = box12134_14_gram233_left := by decide +kernel

private def box12134_14_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram233_run32 0 0 3 9 (198044980524768) true).map Grid.toRows)
private def box12134_14_gram233_right : Option (Grid 12) := box12134_14_gram233_rightRows.map Grid.ofRows
private theorem box12134_14_gram233_right_eq : splitChild? row12134Orientation.signs box12134_14_gram233_run32 0 0 3 9 (198044980524768) true = box12134_14_gram233_right := by decide +kernel

private def box12134_14_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram233_left.bind (run row12134Orientation.signs 24 0xa3203210219772b691a4a09497a390a371939783a073b7a28791709140819731b231b3a021a084908190a13021303210))).map Grid.toRows)
private def box12134_14_gram234_run0 : Option (Grid 12) := box12134_14_gram234_run0Rows.map Grid.ofRows
private theorem box12134_14_gram234_run0_eq : (box12134_14_gram233_left.bind (run row12134Orientation.signs 24 0xa3203210219772b691a4a09497a390a371939783a073b7a28791709140819731b231b3a021a084908190a13021303210)) = box12134_14_gram234_run0 := by decide +kernel

private theorem box12134_14_gram234_run : box12134_14_gram233_left.bind (run row12134Orientation.signs 24 0xa3203210219772b691a4a09497a390a371939783a073b7a28791709140819731b231b3a021a084908190a13021303210) = box12134_14_gram234_run0 :=
  box12134_14_gram234_run0_eq

def box12134_14_gram234 : Tree 12 := .close 24 0xa3203210219772b691a4a09497a390a371939783a073b7a28791709140819731b231b3a021a084908190a13021303210
private theorem box12134_14_gram234_checked : box12134_14_gram234.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram233_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram234_run (by decide +kernel)

private def box12134_14_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram233_right.bind (run row12134Orientation.signs 14 0x30a7a09490a370a3a09370939783a073879170914081904197318190))).map Grid.toRows)
private def box12134_14_gram235_run0 : Option (Grid 12) := box12134_14_gram235_run0Rows.map Grid.ofRows
private theorem box12134_14_gram235_run0_eq : (box12134_14_gram233_right.bind (run row12134Orientation.signs 14 0x30a7a09490a370a3a09370939783a073879170914081904197318190)) = box12134_14_gram235_run0 := by decide +kernel

private theorem box12134_14_gram235_run : box12134_14_gram233_right.bind (run row12134Orientation.signs 14 0x30a7a09490a370a3a09370939783a073879170914081904197318190) = box12134_14_gram235_run0 :=
  box12134_14_gram235_run0_eq

def box12134_14_gram235 : Tree 12 := .close 14 0x30a7a09490a370a3a09370939783a073879170914081904197318190
private theorem box12134_14_gram235_checked : box12134_14_gram235.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram233_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram235_run (by decide +kernel)

def box12134_14_gram233 : Tree 12 := .split 55 0xb1a491a4b0a490a487a3978340818741a03121a0a8908490a13090a4a094a0934081849090a44081849090a44081849090a4403143104398403184904310439890a4a04140318490431043984031849043104031431040314398b19490a3a073708184b9b8a9b4a9b3a987a3a893 3 9 (198044980524768) box12134_14_gram234 box12134_14_gram235
private theorem box12134_14_gram233_checked : box12134_14_gram233.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram232_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram233_run box12134_14_gram233_left_eq box12134_14_gram233_right_eq box12134_14_gram234_checked box12134_14_gram235_checked

private def box12134_14_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram232_right.bind (run row12134Orientation.signs 22 0x40314390431040a990a490a3a093a07370814081849090a481a34081849084b9b8a9b4a990a4a19490a3a893))).map Grid.toRows)
private def box12134_14_gram236_run0 : Option (Grid 12) := box12134_14_gram236_run0Rows.map Grid.ofRows
private theorem box12134_14_gram236_run0_eq : (box12134_14_gram232_right.bind (run row12134Orientation.signs 22 0x40314390431040a990a490a3a093a07370814081849090a481a34081849084b9b8a9b4a990a4a19490a3a893)) = box12134_14_gram236_run0 := by decide +kernel

private theorem box12134_14_gram236_run : box12134_14_gram232_right.bind (run row12134Orientation.signs 22 0x40314390431040a990a490a3a093a07370814081849090a481a34081849084b9b8a9b4a990a4a19490a3a893) = box12134_14_gram236_run0 :=
  box12134_14_gram236_run0_eq

def box12134_14_gram236 : Tree 12 := .close 22 0x40314390431040a990a490a3a093a07370814081849090a481a34081849084b9b8a9b4a990a4a19490a3a893
private theorem box12134_14_gram236_checked : box12134_14_gram236.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram232_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram236_run (by decide +kernel)

def box12134_14_gram232 : Tree 12 := .split 12 0x4031431040314310a07370814031431087a392a340314310 9 10 (96485009565133) box12134_14_gram233 box12134_14_gram236
private theorem box12134_14_gram232_checked : box12134_14_gram232.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram231_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram232_run box12134_14_gram232_left_eq box12134_14_gram232_right_eq box12134_14_gram233_checked box12134_14_gram236_checked

private def box12134_14_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram231_right.bind (run row12134Orientation.signs 1 0xa073))).map Grid.toRows)
private def box12134_14_gram237_run0 : Option (Grid 12) := box12134_14_gram237_run0Rows.map Grid.ofRows
private theorem box12134_14_gram237_run0_eq : (box12134_14_gram231_right.bind (run row12134Orientation.signs 1 0xa073)) = box12134_14_gram237_run0 := by decide +kernel

private theorem box12134_14_gram237_run : box12134_14_gram231_right.bind (run row12134Orientation.signs 1 0xa073) = box12134_14_gram237_run0 :=
  box12134_14_gram237_run0_eq

private def box12134_14_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram237_run0 0 0 9 10 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram237_left : Option (Grid 12) := box12134_14_gram237_leftRows.map Grid.ofRows
private theorem box12134_14_gram237_left_eq : splitChild? row12134Orientation.signs box12134_14_gram237_run0 0 0 9 10 (96485009565133) false = box12134_14_gram237_left := by decide +kernel

private def box12134_14_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram237_run0 0 0 9 10 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram237_right : Option (Grid 12) := box12134_14_gram237_rightRows.map Grid.ofRows
private theorem box12134_14_gram237_right_eq : splitChild? row12134Orientation.signs box12134_14_gram237_run0 0 0 9 10 (96485009565133) true = box12134_14_gram237_right := by decide +kernel

private def box12134_14_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram237_left.bind (run row12134Orientation.signs 2 0x40314310))).map Grid.toRows)
private def box12134_14_gram238_run0 : Option (Grid 12) := box12134_14_gram238_run0Rows.map Grid.ofRows
private theorem box12134_14_gram238_run0_eq : (box12134_14_gram237_left.bind (run row12134Orientation.signs 2 0x40314310)) = box12134_14_gram238_run0 := by decide +kernel

private theorem box12134_14_gram238_run : box12134_14_gram237_left.bind (run row12134Orientation.signs 2 0x40314310) = box12134_14_gram238_run0 :=
  box12134_14_gram238_run0_eq

private def box12134_14_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram238_run0 0 0 3 9 (198044980524768) false).map Grid.toRows)
private def box12134_14_gram238_left : Option (Grid 12) := box12134_14_gram238_leftRows.map Grid.ofRows
private theorem box12134_14_gram238_left_eq : splitChild? row12134Orientation.signs box12134_14_gram238_run0 0 0 3 9 (198044980524768) false = box12134_14_gram238_left := by decide +kernel

private def box12134_14_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram238_run0 0 0 3 9 (198044980524768) true).map Grid.toRows)
private def box12134_14_gram238_right : Option (Grid 12) := box12134_14_gram238_rightRows.map Grid.ofRows
private theorem box12134_14_gram238_right_eq : splitChild? row12134Orientation.signs box12134_14_gram238_run0 0 0 3 9 (198044980524768) true = box12134_14_gram238_right := by decide +kernel

private def box12134_14_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram238_left.bind (run row12134Orientation.signs 25 0xa073a031a130a3203210a03121a0a1307081a031a197a0948193a0939783903140314398a19487a391a3a893849391834310))).map Grid.toRows)
private def box12134_14_gram239_run0 : Option (Grid 12) := box12134_14_gram239_run0Rows.map Grid.ofRows
private theorem box12134_14_gram239_run0_eq : (box12134_14_gram238_left.bind (run row12134Orientation.signs 25 0xa073a031a130a3203210a03121a0a1307081a031a197a0948193a0939783903140314398a19487a391a3a893849391834310)) = box12134_14_gram239_run0 := by decide +kernel

private theorem box12134_14_gram239_run : box12134_14_gram238_left.bind (run row12134Orientation.signs 25 0xa073a031a130a3203210a03121a0a1307081a031a197a0948193a0939783903140314398a19487a391a3a893849391834310) = box12134_14_gram239_run0 :=
  box12134_14_gram239_run0_eq

def box12134_14_gram239 : Tree 12 := .close 25 0xa073a031a130a3203210a03121a0a1307081a031a197a0948193a0939783903140314398a19487a391a3a893849391834310
private theorem box12134_14_gram239_checked : box12134_14_gram239.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram238_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram239_run (by decide +kernel)

private def box12134_14_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram238_right.bind (run row12134Orientation.signs 18 0xa073a031a130a320a210a031a194a094a093708190314031439891a38493918390834310))).map Grid.toRows)
private def box12134_14_gram240_run0 : Option (Grid 12) := box12134_14_gram240_run0Rows.map Grid.ofRows
private theorem box12134_14_gram240_run0_eq : (box12134_14_gram238_right.bind (run row12134Orientation.signs 18 0xa073a031a130a320a210a031a194a094a093708190314031439891a38493918390834310)) = box12134_14_gram240_run0 := by decide +kernel

private theorem box12134_14_gram240_run : box12134_14_gram238_right.bind (run row12134Orientation.signs 18 0xa073a031a130a320a210a031a194a094a093708190314031439891a38493918390834310) = box12134_14_gram240_run0 :=
  box12134_14_gram240_run0_eq

def box12134_14_gram240 : Tree 12 := .close 18 0xa073a031a130a320a210a031a194a094a093708190314031439891a38493918390834310
private theorem box12134_14_gram240_checked : box12134_14_gram240.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram238_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram240_run (by decide +kernel)

def box12134_14_gram238 : Tree 12 := .split 2 0x40314310 3 9 (198044980524768) box12134_14_gram239 box12134_14_gram240
private theorem box12134_14_gram238_checked : box12134_14_gram238.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram237_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram238_run box12134_14_gram238_left_eq box12134_14_gram238_right_eq box12134_14_gram239_checked box12134_14_gram240_checked

private def box12134_14_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram237_right.bind (run row12134Orientation.signs 1 0xa194))).map Grid.toRows)
private def box12134_14_gram241_run0 : Option (Grid 12) := box12134_14_gram241_run0Rows.map Grid.ofRows
private theorem box12134_14_gram241_run0_eq : (box12134_14_gram237_right.bind (run row12134Orientation.signs 1 0xa194)) = box12134_14_gram241_run0 := by decide +kernel

private theorem box12134_14_gram241_run : box12134_14_gram237_right.bind (run row12134Orientation.signs 1 0xa194) = box12134_14_gram241_run0 :=
  box12134_14_gram241_run0_eq

private def box12134_14_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram241_run0 0 0 3 9 (198044980524768) false).map Grid.toRows)
private def box12134_14_gram241_left : Option (Grid 12) := box12134_14_gram241_leftRows.map Grid.ofRows
private theorem box12134_14_gram241_left_eq : splitChild? row12134Orientation.signs box12134_14_gram241_run0 0 0 3 9 (198044980524768) false = box12134_14_gram241_left := by decide +kernel

private def box12134_14_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram241_run0 0 0 3 9 (198044980524768) true).map Grid.toRows)
private def box12134_14_gram241_right : Option (Grid 12) := box12134_14_gram241_rightRows.map Grid.ofRows
private theorem box12134_14_gram241_right_eq : splitChild? row12134Orientation.signs box12134_14_gram241_run0 0 0 3 9 (198044980524768) true = box12134_14_gram241_right := by decide +kernel

private def box12134_14_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram241_left.bind (run row12134Orientation.signs 4 0x304143a9439191a3))).map Grid.toRows)
private def box12134_14_gram242_run0 : Option (Grid 12) := box12134_14_gram242_run0Rows.map Grid.ofRows
private theorem box12134_14_gram242_run0_eq : (box12134_14_gram241_left.bind (run row12134Orientation.signs 4 0x304143a9439191a3)) = box12134_14_gram242_run0 := by decide +kernel

private theorem box12134_14_gram242_run : box12134_14_gram241_left.bind (run row12134Orientation.signs 4 0x304143a9439191a3) = box12134_14_gram242_run0 :=
  box12134_14_gram242_run0_eq

def box12134_14_gram242 : Tree 12 := .close 4 0x304143a9439191a3
private theorem box12134_14_gram242_checked : box12134_14_gram242.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram241_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram242_run (by decide +kernel)

private def box12134_14_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram241_right.bind (run row12134Orientation.signs 12 0x30a1a031a130a081a04140314310a19491a381a3a8939183))).map Grid.toRows)
private def box12134_14_gram243_run0 : Option (Grid 12) := box12134_14_gram243_run0Rows.map Grid.ofRows
private theorem box12134_14_gram243_run0_eq : (box12134_14_gram241_right.bind (run row12134Orientation.signs 12 0x30a1a031a130a081a04140314310a19491a381a3a8939183)) = box12134_14_gram243_run0 := by decide +kernel

private theorem box12134_14_gram243_run : box12134_14_gram241_right.bind (run row12134Orientation.signs 12 0x30a1a031a130a081a04140314310a19491a381a3a8939183) = box12134_14_gram243_run0 :=
  box12134_14_gram243_run0_eq

def box12134_14_gram243 : Tree 12 := .close 12 0x30a1a031a130a081a04140314310a19491a381a3a8939183
private theorem box12134_14_gram243_checked : box12134_14_gram243.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram241_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram243_run (by decide +kernel)

def box12134_14_gram241 : Tree 12 := .split 1 0xa194 3 9 (198044980524768) box12134_14_gram242 box12134_14_gram243
private theorem box12134_14_gram241_checked : box12134_14_gram241.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram237_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram241_run box12134_14_gram241_left_eq box12134_14_gram241_right_eq box12134_14_gram242_checked box12134_14_gram243_checked

def box12134_14_gram237 : Tree 12 := .split 1 0xa073 9 10 (96485009565133) box12134_14_gram238 box12134_14_gram241
private theorem box12134_14_gram237_checked : box12134_14_gram237.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram231_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram237_run box12134_14_gram237_left_eq box12134_14_gram237_right_eq box12134_14_gram238_checked box12134_14_gram241_checked

def box12134_14_gram231 : Tree 12 := .split 6 0x903140314398a19481939183 3 10 (-51347244694185) box12134_14_gram232 box12134_14_gram237
private theorem box12134_14_gram231_checked : box12134_14_gram231.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram207_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram231_run box12134_14_gram231_left_eq box12134_14_gram231_right_eq box12134_14_gram232_checked box12134_14_gram237_checked

def box12134_14_gram207 : Tree 12 := .split 2 0x84b9b4a9 3 9 (186760539307031) box12134_14_gram208 box12134_14_gram231
private theorem box12134_14_gram207_checked : box12134_14_gram207.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram205_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram207_run box12134_14_gram207_left_eq box12134_14_gram207_right_eq box12134_14_gram208_checked box12134_14_gram231_checked

def box12134_14_gram205 : Tree 12 := .split 0 0x0 9 10 (73916127129659) box12134_14_gram206 box12134_14_gram207
private theorem box12134_14_gram205_checked : box12134_14_gram205.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram191_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram205_run box12134_14_gram205_left_eq box12134_14_gram205_right_eq box12134_14_gram206_checked box12134_14_gram207_checked

def box12134_14_gram191 : Tree 12 := .split 0 0x0 3 10 (-73916127129659) box12134_14_gram192 box12134_14_gram205
theorem box12134_14_gram191_checked : box12134_14_gram191.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram153_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram191_run box12134_14_gram191_left_eq box12134_14_gram191_right_eq box12134_14_gram192_checked box12134_14_gram205_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
