module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box06.Bounds

/-! # Gram checks for row 12134 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_6_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram132_right.bind (run row12134Orientation.signs 2 0x91a4a894))).map Grid.toRows)
private def box12134_6_gram190_run0 : Option (Grid 12) := box12134_6_gram190_run0Rows.map Grid.ofRows
private theorem box12134_6_gram190_run0_eq : (box12134_6_gram132_right.bind (run row12134Orientation.signs 2 0x91a4a894)) = box12134_6_gram190_run0 := by decide +kernel

private theorem box12134_6_gram190_run : box12134_6_gram132_right.bind (run row12134Orientation.signs 2 0x91a4a894) = box12134_6_gram190_run0 :=
  box12134_6_gram190_run0_eq

private def box12134_6_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram190_run0 0 0 3 9 (159796477886776) false).map Grid.toRows)
private def box12134_6_gram190_left : Option (Grid 12) := box12134_6_gram190_leftRows.map Grid.ofRows
private theorem box12134_6_gram190_left_eq : splitChild? row12134Orientation.signs box12134_6_gram190_run0 0 0 3 9 (159796477886776) false = box12134_6_gram190_left := by decide +kernel

private def box12134_6_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram190_run0 0 0 3 9 (159796477886776) true).map Grid.toRows)
private def box12134_6_gram190_right : Option (Grid 12) := box12134_6_gram190_rightRows.map Grid.ofRows
private theorem box12134_6_gram190_right_eq : splitChild? row12134Orientation.signs box12134_6_gram190_run0 0 0 3 9 (159796477886776) true = box12134_6_gram190_right := by decide +kernel

private theorem box12134_6_gram191_run : box12134_6_gram190_left.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram190_left :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram190_left

private def box12134_6_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram190_left 0 0 3 10 (-66641564686245) false).map Grid.toRows)
private def box12134_6_gram191_left : Option (Grid 12) := box12134_6_gram191_leftRows.map Grid.ofRows
private theorem box12134_6_gram191_left_eq : splitChild? row12134Orientation.signs box12134_6_gram190_left 0 0 3 10 (-66641564686245) false = box12134_6_gram191_left := by decide +kernel

private def box12134_6_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram190_left 0 0 3 10 (-66641564686245) true).map Grid.toRows)
private def box12134_6_gram191_right : Option (Grid 12) := box12134_6_gram191_rightRows.map Grid.ofRows
private theorem box12134_6_gram191_right_eq : splitChild? row12134Orientation.signs box12134_6_gram190_left 0 0 3 10 (-66641564686245) true = box12134_6_gram191_right := by decide +kernel

private theorem box12134_6_gram192_run : box12134_6_gram191_left.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram191_left :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram191_left

private def box12134_6_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram191_left 0 0 9 10 (159796477886776) false).map Grid.toRows)
private def box12134_6_gram192_left : Option (Grid 12) := box12134_6_gram192_leftRows.map Grid.ofRows
private theorem box12134_6_gram192_left_eq : splitChild? row12134Orientation.signs box12134_6_gram191_left 0 0 9 10 (159796477886776) false = box12134_6_gram192_left := by decide +kernel

private def box12134_6_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram191_left 0 0 9 10 (159796477886776) true).map Grid.toRows)
private def box12134_6_gram192_right : Option (Grid 12) := box12134_6_gram192_rightRows.map Grid.ofRows
private theorem box12134_6_gram192_right_eq : splitChild? row12134Orientation.signs box12134_6_gram191_left 0 0 9 10 (159796477886776) true = box12134_6_gram192_right := by decide +kernel

private theorem box12134_6_gram193_run : box12134_6_gram192_left.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram192_left :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram192_left

private def box12134_6_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram192_left 0 0 3 9 (136507749586643) false).map Grid.toRows)
private def box12134_6_gram193_left : Option (Grid 12) := box12134_6_gram193_leftRows.map Grid.ofRows
private theorem box12134_6_gram193_left_eq : splitChild? row12134Orientation.signs box12134_6_gram192_left 0 0 3 9 (136507749586643) false = box12134_6_gram193_left := by decide +kernel

private def box12134_6_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram192_left 0 0 3 9 (136507749586643) true).map Grid.toRows)
private def box12134_6_gram193_right : Option (Grid 12) := box12134_6_gram193_rightRows.map Grid.ofRows
private theorem box12134_6_gram193_right_eq : splitChild? row12134Orientation.signs box12134_6_gram192_left 0 0 3 9 (136507749586643) true = box12134_6_gram193_right := by decide +kernel

private def box12134_6_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram193_left.bind (run row12134Orientation.signs 5 0x817387a3a89381939031))).map Grid.toRows)
private def box12134_6_gram194_run0 : Option (Grid 12) := box12134_6_gram194_run0Rows.map Grid.ofRows
private theorem box12134_6_gram194_run0_eq : (box12134_6_gram193_left.bind (run row12134Orientation.signs 5 0x817387a3a89381939031)) = box12134_6_gram194_run0 := by decide +kernel

private theorem box12134_6_gram194_run : box12134_6_gram193_left.bind (run row12134Orientation.signs 5 0x817387a3a89381939031) = box12134_6_gram194_run0 :=
  box12134_6_gram194_run0_eq

private def box12134_6_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram194_run0 0 0 3 10 (-89930292986378) false).map Grid.toRows)
private def box12134_6_gram194_left : Option (Grid 12) := box12134_6_gram194_leftRows.map Grid.ofRows
private theorem box12134_6_gram194_left_eq : splitChild? row12134Orientation.signs box12134_6_gram194_run0 0 0 3 10 (-89930292986378) false = box12134_6_gram194_left := by decide +kernel

private def box12134_6_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram194_run0 0 0 3 10 (-89930292986378) true).map Grid.toRows)
private def box12134_6_gram194_right : Option (Grid 12) := box12134_6_gram194_rightRows.map Grid.ofRows
private theorem box12134_6_gram194_right_eq : splitChild? row12134Orientation.signs box12134_6_gram194_run0 0 0 3 10 (-89930292986378) true = box12134_6_gram194_right := by decide +kernel

private def box12134_6_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram194_left.bind (run row12134Orientation.signs 11 0xa83181a0a810a19491838173a073708187a3a893a093))).map Grid.toRows)
private def box12134_6_gram195_run0 : Option (Grid 12) := box12134_6_gram195_run0Rows.map Grid.ofRows
private theorem box12134_6_gram195_run0_eq : (box12134_6_gram194_left.bind (run row12134Orientation.signs 11 0xa83181a0a810a19491838173a073708187a3a893a093)) = box12134_6_gram195_run0 := by decide +kernel

private theorem box12134_6_gram195_run : box12134_6_gram194_left.bind (run row12134Orientation.signs 11 0xa83181a0a810a19491838173a073708187a3a893a093) = box12134_6_gram195_run0 :=
  box12134_6_gram195_run0_eq

def box12134_6_gram195 : Tree 12 := .close 11 0xa83181a0a810a19491838173a073708187a3a893a093
private theorem box12134_6_gram195_checked : box12134_6_gram195.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram194_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram195_run (by decide +kernel)

private def box12134_6_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram194_right.bind (run row12134Orientation.signs 15 0xa041a031403143104398a19491838173a07370818471403143a987a3a893))).map Grid.toRows)
private def box12134_6_gram196_run0 : Option (Grid 12) := box12134_6_gram196_run0Rows.map Grid.ofRows
private theorem box12134_6_gram196_run0_eq : (box12134_6_gram194_right.bind (run row12134Orientation.signs 15 0xa041a031403143104398a19491838173a07370818471403143a987a3a893)) = box12134_6_gram196_run0 := by decide +kernel

private theorem box12134_6_gram196_run : box12134_6_gram194_right.bind (run row12134Orientation.signs 15 0xa041a031403143104398a19491838173a07370818471403143a987a3a893) = box12134_6_gram196_run0 :=
  box12134_6_gram196_run0_eq

def box12134_6_gram196 : Tree 12 := .close 15 0xa041a031403143104398a19491838173a07370818471403143a987a3a893
private theorem box12134_6_gram196_checked : box12134_6_gram196.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram194_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram196_run (by decide +kernel)

def box12134_6_gram194 : Tree 12 := .split 5 0x817387a3a89381939031 3 10 (-89930292986378) box12134_6_gram195 box12134_6_gram196
private theorem box12134_6_gram194_checked : box12134_6_gram194.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram193_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram194_run box12134_6_gram194_left_eq box12134_6_gram194_right_eq box12134_6_gram195_checked box12134_6_gram196_checked

private def box12134_6_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram193_right.bind (run row12134Orientation.signs 23 0xa093a073a39090a4708487a38493a0934031a890431090a44031439890a3a07370818471873187a3a89381939183))).map Grid.toRows)
private def box12134_6_gram197_run0 : Option (Grid 12) := box12134_6_gram197_run0Rows.map Grid.ofRows
private theorem box12134_6_gram197_run0_eq : (box12134_6_gram193_right.bind (run row12134Orientation.signs 23 0xa093a073a39090a4708487a38493a0934031a890431090a44031439890a3a07370818471873187a3a89381939183)) = box12134_6_gram197_run0 := by decide +kernel

private theorem box12134_6_gram197_run : box12134_6_gram193_right.bind (run row12134Orientation.signs 23 0xa093a073a39090a4708487a38493a0934031a890431090a44031439890a3a07370818471873187a3a89381939183) = box12134_6_gram197_run0 :=
  box12134_6_gram197_run0_eq

def box12134_6_gram197 : Tree 12 := .close 23 0xa093a073a39090a4708487a38493a0934031a890431090a44031439890a3a07370818471873187a3a89381939183
private theorem box12134_6_gram197_checked : box12134_6_gram197.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram193_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram197_run (by decide +kernel)

def box12134_6_gram193 : Tree 12 := .split 0 0x0 3 9 (136507749586643) box12134_6_gram194 box12134_6_gram197
private theorem box12134_6_gram193_checked : box12134_6_gram193.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram192_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram193_run box12134_6_gram193_left_eq box12134_6_gram193_right_eq box12134_6_gram194_checked box12134_6_gram197_checked

private def box12134_6_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram192_right.bind (run row12134Orientation.signs 20 0xa871874181a7a895a194917487a3819391838173973195ba84baa8b9b4a997a491a4a19487a3a893))).map Grid.toRows)
private def box12134_6_gram198_run0 : Option (Grid 12) := box12134_6_gram198_run0Rows.map Grid.ofRows
private theorem box12134_6_gram198_run0_eq : (box12134_6_gram192_right.bind (run row12134Orientation.signs 20 0xa871874181a7a895a194917487a3819391838173973195ba84baa8b9b4a997a491a4a19487a3a893)) = box12134_6_gram198_run0 := by decide +kernel

private theorem box12134_6_gram198_run : box12134_6_gram192_right.bind (run row12134Orientation.signs 20 0xa871874181a7a895a194917487a3819391838173973195ba84baa8b9b4a997a491a4a19487a3a893) = box12134_6_gram198_run0 :=
  box12134_6_gram198_run0_eq

def box12134_6_gram198 : Tree 12 := .close 20 0xa871874181a7a895a194917487a3819391838173973195ba84baa8b9b4a997a491a4a19487a3a893
private theorem box12134_6_gram198_checked : box12134_6_gram198.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram192_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram198_run (by decide +kernel)

def box12134_6_gram192 : Tree 12 := .split 0 0x0 9 10 (159796477886776) box12134_6_gram193 box12134_6_gram198
private theorem box12134_6_gram192_checked : box12134_6_gram192.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram191_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram192_run box12134_6_gram192_left_eq box12134_6_gram192_right_eq box12134_6_gram193_checked box12134_6_gram198_checked

private theorem box12134_6_gram199_run : box12134_6_gram191_right.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram191_right :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram191_right

private def box12134_6_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram191_right 0 0 9 10 (159796477886776) false).map Grid.toRows)
private def box12134_6_gram199_left : Option (Grid 12) := box12134_6_gram199_leftRows.map Grid.ofRows
private theorem box12134_6_gram199_left_eq : splitChild? row12134Orientation.signs box12134_6_gram191_right 0 0 9 10 (159796477886776) false = box12134_6_gram199_left := by decide +kernel

private def box12134_6_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram191_right 0 0 9 10 (159796477886776) true).map Grid.toRows)
private def box12134_6_gram199_right : Option (Grid 12) := box12134_6_gram199_rightRows.map Grid.ofRows
private theorem box12134_6_gram199_right_eq : splitChild? row12134Orientation.signs box12134_6_gram191_right 0 0 9 10 (159796477886776) true = box12134_6_gram199_right := by decide +kernel

private def box12134_6_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram199_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_6_gram200_run0 : Option (Grid 12) := box12134_6_gram200_run0Rows.map Grid.ofRows
private theorem box12134_6_gram200_run0_eq : (box12134_6_gram199_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_6_gram200_run0 := by decide +kernel

private theorem box12134_6_gram200_run : box12134_6_gram199_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_6_gram200_run0 :=
  box12134_6_gram200_run0_eq

private def box12134_6_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram200_run0 0 0 3 10 (-43352836386112) false).map Grid.toRows)
private def box12134_6_gram200_left : Option (Grid 12) := box12134_6_gram200_leftRows.map Grid.ofRows
private theorem box12134_6_gram200_left_eq : splitChild? row12134Orientation.signs box12134_6_gram200_run0 0 0 3 10 (-43352836386112) false = box12134_6_gram200_left := by decide +kernel

private def box12134_6_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram200_run0 0 0 3 10 (-43352836386112) true).map Grid.toRows)
private def box12134_6_gram200_right : Option (Grid 12) := box12134_6_gram200_rightRows.map Grid.ofRows
private theorem box12134_6_gram200_right_eq : splitChild? row12134Orientation.signs box12134_6_gram200_run0 0 0 3 10 (-43352836386112) true = box12134_6_gram200_right := by decide +kernel

private def box12134_6_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram200_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_6_gram201_run0 : Option (Grid 12) := box12134_6_gram201_run0Rows.map Grid.ofRows
private theorem box12134_6_gram201_run0_eq : (box12134_6_gram200_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_6_gram201_run0 := by decide +kernel

private theorem box12134_6_gram201_run : box12134_6_gram200_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_6_gram201_run0 :=
  box12134_6_gram201_run0_eq

private def box12134_6_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram201_run0 0 0 3 9 (136507749586643) false).map Grid.toRows)
private def box12134_6_gram201_left : Option (Grid 12) := box12134_6_gram201_leftRows.map Grid.ofRows
private theorem box12134_6_gram201_left_eq : splitChild? row12134Orientation.signs box12134_6_gram201_run0 0 0 3 9 (136507749586643) false = box12134_6_gram201_left := by decide +kernel

private def box12134_6_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram201_run0 0 0 3 9 (136507749586643) true).map Grid.toRows)
private def box12134_6_gram201_right : Option (Grid 12) := box12134_6_gram201_rightRows.map Grid.ofRows
private theorem box12134_6_gram201_right_eq : splitChild? row12134Orientation.signs box12134_6_gram201_run0 0 0 3 9 (136507749586643) true = box12134_6_gram201_right := by decide +kernel

private def box12134_6_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram201_left.bind (run row12134Orientation.signs 24 0xa93090a4a39490a3a0734031431070848493a0934031431090a4a0737081403143ba43a9b39887a3a8938193a0939031))).map Grid.toRows)
private def box12134_6_gram202_run0 : Option (Grid 12) := box12134_6_gram202_run0Rows.map Grid.ofRows
private theorem box12134_6_gram202_run0_eq : (box12134_6_gram201_left.bind (run row12134Orientation.signs 24 0xa93090a4a39490a3a0734031431070848493a0934031431090a4a0737081403143ba43a9b39887a3a8938193a0939031)) = box12134_6_gram202_run0 := by decide +kernel

private theorem box12134_6_gram202_run : box12134_6_gram201_left.bind (run row12134Orientation.signs 24 0xa93090a4a39490a3a0734031431070848493a0934031431090a4a0737081403143ba43a9b39887a3a8938193a0939031) = box12134_6_gram202_run0 :=
  box12134_6_gram202_run0_eq

def box12134_6_gram202 : Tree 12 := .close 24 0xa93090a4a39490a3a0734031431070848493a0934031431090a4a0737081403143ba43a9b39887a3a8938193a0939031
private theorem box12134_6_gram202_checked : box12134_6_gram202.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram201_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram202_run (by decide +kernel)

private def box12134_6_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram201_right.bind (run row12134Orientation.signs 19 0xa0944031439090a440314310403143a9439890a3a093a07370818471903187a3a89381939183))).map Grid.toRows)
private def box12134_6_gram203_run0 : Option (Grid 12) := box12134_6_gram203_run0Rows.map Grid.ofRows
private theorem box12134_6_gram203_run0_eq : (box12134_6_gram201_right.bind (run row12134Orientation.signs 19 0xa0944031439090a440314310403143a9439890a3a093a07370818471903187a3a89381939183)) = box12134_6_gram203_run0 := by decide +kernel

private theorem box12134_6_gram203_run : box12134_6_gram201_right.bind (run row12134Orientation.signs 19 0xa0944031439090a440314310403143a9439890a3a093a07370818471903187a3a89381939183) = box12134_6_gram203_run0 :=
  box12134_6_gram203_run0_eq

def box12134_6_gram203 : Tree 12 := .close 19 0xa0944031439090a440314310403143a9439890a3a093a07370818471903187a3a89381939183
private theorem box12134_6_gram203_checked : box12134_6_gram203.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram201_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram203_run (by decide +kernel)

def box12134_6_gram201 : Tree 12 := .split 1 0xb3a7 3 9 (136507749586643) box12134_6_gram202 box12134_6_gram203
private theorem box12134_6_gram201_checked : box12134_6_gram201.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram200_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram201_run box12134_6_gram201_left_eq box12134_6_gram201_right_eq box12134_6_gram202_checked box12134_6_gram203_checked

private def box12134_6_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram200_right.bind (run row12134Orientation.signs 14 0xa394a9434310a39440314310403143a943919174978391a487a3a173))).map Grid.toRows)
private def box12134_6_gram204_run0 : Option (Grid 12) := box12134_6_gram204_run0Rows.map Grid.ofRows
private theorem box12134_6_gram204_run0_eq : (box12134_6_gram200_right.bind (run row12134Orientation.signs 14 0xa394a9434310a39440314310403143a943919174978391a487a3a173)) = box12134_6_gram204_run0 := by decide +kernel

private theorem box12134_6_gram204_run : box12134_6_gram200_right.bind (run row12134Orientation.signs 14 0xa394a9434310a39440314310403143a943919174978391a487a3a173) = box12134_6_gram204_run0 :=
  box12134_6_gram204_run0_eq

def box12134_6_gram204 : Tree 12 := .close 14 0xa394a9434310a39440314310403143a943919174978391a487a3a173
private theorem box12134_6_gram204_checked : box12134_6_gram204.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram200_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram204_run (by decide +kernel)

def box12134_6_gram200 : Tree 12 := .split 1 0xb4a9 3 10 (-43352836386112) box12134_6_gram201 box12134_6_gram204
private theorem box12134_6_gram200_checked : box12134_6_gram200.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram199_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram200_run box12134_6_gram200_left_eq box12134_6_gram200_right_eq box12134_6_gram201_checked box12134_6_gram204_checked

private def box12134_6_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram199_right.bind (run row12134Orientation.signs 7 0xa8959174973195ba97a491a4a194))).map Grid.toRows)
private def box12134_6_gram205_run0 : Option (Grid 12) := box12134_6_gram205_run0Rows.map Grid.ofRows
private theorem box12134_6_gram205_run0_eq : (box12134_6_gram199_right.bind (run row12134Orientation.signs 7 0xa8959174973195ba97a491a4a194)) = box12134_6_gram205_run0 := by decide +kernel

private theorem box12134_6_gram205_run : box12134_6_gram199_right.bind (run row12134Orientation.signs 7 0xa8959174973195ba97a491a4a194) = box12134_6_gram205_run0 :=
  box12134_6_gram205_run0_eq

private def box12134_6_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram205_run0 0 0 3 10 (-43352836386112) false).map Grid.toRows)
private def box12134_6_gram205_left : Option (Grid 12) := box12134_6_gram205_leftRows.map Grid.ofRows
private theorem box12134_6_gram205_left_eq : splitChild? row12134Orientation.signs box12134_6_gram205_run0 0 0 3 10 (-43352836386112) false = box12134_6_gram205_left := by decide +kernel

private def box12134_6_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram205_run0 0 0 3 10 (-43352836386112) true).map Grid.toRows)
private def box12134_6_gram205_right : Option (Grid 12) := box12134_6_gram205_rightRows.map Grid.ofRows
private theorem box12134_6_gram205_right_eq : splitChild? row12134Orientation.signs box12134_6_gram205_run0 0 0 3 10 (-43352836386112) true = box12134_6_gram205_right := by decide +kernel

private def box12134_6_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram205_left.bind (run row12134Orientation.signs 6 0x81a7a19481939183817387a3))).map Grid.toRows)
private def box12134_6_gram206_run0 : Option (Grid 12) := box12134_6_gram206_run0Rows.map Grid.ofRows
private theorem box12134_6_gram206_run0_eq : (box12134_6_gram205_left.bind (run row12134Orientation.signs 6 0x81a7a19481939183817387a3)) = box12134_6_gram206_run0 := by decide +kernel

private theorem box12134_6_gram206_run : box12134_6_gram205_left.bind (run row12134Orientation.signs 6 0x81a7a19481939183817387a3) = box12134_6_gram206_run0 :=
  box12134_6_gram206_run0_eq

def box12134_6_gram206 : Tree 12 := .close 6 0x81a7a19481939183817387a3
private theorem box12134_6_gram206_checked : box12134_6_gram206.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram205_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram206_run (by decide +kernel)

private def box12134_6_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram205_right.bind (run row12134Orientation.signs 8 0x40314310403143919174978387a3a073))).map Grid.toRows)
private def box12134_6_gram207_run0 : Option (Grid 12) := box12134_6_gram207_run0Rows.map Grid.ofRows
private theorem box12134_6_gram207_run0_eq : (box12134_6_gram205_right.bind (run row12134Orientation.signs 8 0x40314310403143919174978387a3a073)) = box12134_6_gram207_run0 := by decide +kernel

private theorem box12134_6_gram207_run : box12134_6_gram205_right.bind (run row12134Orientation.signs 8 0x40314310403143919174978387a3a073) = box12134_6_gram207_run0 :=
  box12134_6_gram207_run0_eq

private def box12134_6_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram207_run0 0 0 3 9 (136507749586643) false).map Grid.toRows)
private def box12134_6_gram207_left : Option (Grid 12) := box12134_6_gram207_leftRows.map Grid.ofRows
private theorem box12134_6_gram207_left_eq : splitChild? row12134Orientation.signs box12134_6_gram207_run0 0 0 3 9 (136507749586643) false = box12134_6_gram207_left := by decide +kernel

private def box12134_6_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram207_run0 0 0 3 9 (136507749586643) true).map Grid.toRows)
private def box12134_6_gram207_right : Option (Grid 12) := box12134_6_gram207_rightRows.map Grid.ofRows
private theorem box12134_6_gram207_right_eq : splitChild? row12134Orientation.signs box12134_6_gram207_run0 0 0 3 9 (136507749586643) true = box12134_6_gram207_right := by decide +kernel

private def box12134_6_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram207_left.bind (run row12134Orientation.signs 20 0xa043403143904310a0b9b095b0a490a4a094a081403143a95098a19490a38193a093a98390314310))).map Grid.toRows)
private def box12134_6_gram208_run0 : Option (Grid 12) := box12134_6_gram208_run0Rows.map Grid.ofRows
private theorem box12134_6_gram208_run0_eq : (box12134_6_gram207_left.bind (run row12134Orientation.signs 20 0xa043403143904310a0b9b095b0a490a4a094a081403143a95098a19490a38193a093a98390314310)) = box12134_6_gram208_run0 := by decide +kernel

private theorem box12134_6_gram208_run : box12134_6_gram207_left.bind (run row12134Orientation.signs 20 0xa043403143904310a0b9b095b0a490a4a094a081403143a95098a19490a38193a093a98390314310) = box12134_6_gram208_run0 :=
  box12134_6_gram208_run0_eq

def box12134_6_gram208 : Tree 12 := .close 20 0xa043403143904310a0b9b095b0a490a4a094a081403143a95098a19490a38193a093a98390314310
private theorem box12134_6_gram208_checked : box12134_6_gram208.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram207_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram208_run (by decide +kernel)

private def box12134_6_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram207_right.bind (run row12134Orientation.signs 21 0xa04343a140314390a130a320431090a4a194a09490a39041403143a9a093a98391834391904140314310))).map Grid.toRows)
private def box12134_6_gram209_run0 : Option (Grid 12) := box12134_6_gram209_run0Rows.map Grid.ofRows
private theorem box12134_6_gram209_run0_eq : (box12134_6_gram207_right.bind (run row12134Orientation.signs 21 0xa04343a140314390a130a320431090a4a194a09490a39041403143a9a093a98391834391904140314310)) = box12134_6_gram209_run0 := by decide +kernel

private theorem box12134_6_gram209_run : box12134_6_gram207_right.bind (run row12134Orientation.signs 21 0xa04343a140314390a130a320431090a4a194a09490a39041403143a9a093a98391834391904140314310) = box12134_6_gram209_run0 :=
  box12134_6_gram209_run0_eq

def box12134_6_gram209 : Tree 12 := .close 21 0xa04343a140314390a130a320431090a4a194a09490a39041403143a9a093a98391834391904140314310
private theorem box12134_6_gram209_checked : box12134_6_gram209.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram207_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram209_run (by decide +kernel)

def box12134_6_gram207 : Tree 12 := .split 8 0x40314310403143919174978387a3a073 3 9 (136507749586643) box12134_6_gram208 box12134_6_gram209
private theorem box12134_6_gram207_checked : box12134_6_gram207.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram205_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram207_run box12134_6_gram207_left_eq box12134_6_gram207_right_eq box12134_6_gram208_checked box12134_6_gram209_checked

def box12134_6_gram205 : Tree 12 := .split 7 0xa8959174973195ba97a491a4a194 3 10 (-43352836386112) box12134_6_gram206 box12134_6_gram207
private theorem box12134_6_gram205_checked : box12134_6_gram205.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram199_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram205_run box12134_6_gram205_left_eq box12134_6_gram205_right_eq box12134_6_gram206_checked box12134_6_gram207_checked

def box12134_6_gram199 : Tree 12 := .split 0 0x0 9 10 (159796477886776) box12134_6_gram200 box12134_6_gram205
private theorem box12134_6_gram199_checked : box12134_6_gram199.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram191_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram199_run box12134_6_gram199_left_eq box12134_6_gram199_right_eq box12134_6_gram200_checked box12134_6_gram205_checked

def box12134_6_gram191 : Tree 12 := .split 0 0x0 3 10 (-66641564686245) box12134_6_gram192 box12134_6_gram199
private theorem box12134_6_gram191_checked : box12134_6_gram191.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram190_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram191_run box12134_6_gram191_left_eq box12134_6_gram191_right_eq box12134_6_gram192_checked box12134_6_gram199_checked

private def box12134_6_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram190_right.bind (run row12134Orientation.signs 3 0x903181939183))).map Grid.toRows)
private def box12134_6_gram210_run0 : Option (Grid 12) := box12134_6_gram210_run0Rows.map Grid.ofRows
private theorem box12134_6_gram210_run0_eq : (box12134_6_gram190_right.bind (run row12134Orientation.signs 3 0x903181939183)) = box12134_6_gram210_run0 := by decide +kernel

private theorem box12134_6_gram210_run : box12134_6_gram190_right.bind (run row12134Orientation.signs 3 0x903181939183) = box12134_6_gram210_run0 :=
  box12134_6_gram210_run0_eq

private def box12134_6_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram210_run0 0 0 3 10 (-66641564686245) false).map Grid.toRows)
private def box12134_6_gram210_left : Option (Grid 12) := box12134_6_gram210_leftRows.map Grid.ofRows
private theorem box12134_6_gram210_left_eq : splitChild? row12134Orientation.signs box12134_6_gram210_run0 0 0 3 10 (-66641564686245) false = box12134_6_gram210_left := by decide +kernel

private def box12134_6_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram210_run0 0 0 3 10 (-66641564686245) true).map Grid.toRows)
private def box12134_6_gram210_right : Option (Grid 12) := box12134_6_gram210_rightRows.map Grid.ofRows
private theorem box12134_6_gram210_right_eq : splitChild? row12134Orientation.signs box12134_6_gram210_run0 0 0 3 10 (-66641564686245) true = box12134_6_gram210_right := by decide +kernel

private def box12134_6_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram210_left.bind (run row12134Orientation.signs 3 0xa073708187a3))).map Grid.toRows)
private def box12134_6_gram211_run0 : Option (Grid 12) := box12134_6_gram211_run0Rows.map Grid.ofRows
private theorem box12134_6_gram211_run0_eq : (box12134_6_gram210_left.bind (run row12134Orientation.signs 3 0xa073708187a3)) = box12134_6_gram211_run0 := by decide +kernel

private theorem box12134_6_gram211_run : box12134_6_gram210_left.bind (run row12134Orientation.signs 3 0xa073708187a3) = box12134_6_gram211_run0 :=
  box12134_6_gram211_run0_eq

private def box12134_6_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram211_run0 0 0 9 10 (152682500657952) false).map Grid.toRows)
private def box12134_6_gram211_left : Option (Grid 12) := box12134_6_gram211_leftRows.map Grid.ofRows
private theorem box12134_6_gram211_left_eq : splitChild? row12134Orientation.signs box12134_6_gram211_run0 0 0 9 10 (152682500657952) false = box12134_6_gram211_left := by decide +kernel

private def box12134_6_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram211_run0 0 0 9 10 (152682500657952) true).map Grid.toRows)
private def box12134_6_gram211_right : Option (Grid 12) := box12134_6_gram211_rightRows.map Grid.ofRows
private theorem box12134_6_gram211_right_eq : splitChild? row12134Orientation.signs box12134_6_gram211_run0 0 0 9 10 (152682500657952) true = box12134_6_gram211_right := by decide +kernel

private theorem box12134_6_gram212_run : box12134_6_gram211_left.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram211_left :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram211_left

private def box12134_6_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram211_left 0 0 3 9 (183085206186909) false).map Grid.toRows)
private def box12134_6_gram212_left : Option (Grid 12) := box12134_6_gram212_leftRows.map Grid.ofRows
private theorem box12134_6_gram212_left_eq : splitChild? row12134Orientation.signs box12134_6_gram211_left 0 0 3 9 (183085206186909) false = box12134_6_gram212_left := by decide +kernel

private def box12134_6_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram211_left 0 0 3 9 (183085206186909) true).map Grid.toRows)
private def box12134_6_gram212_right : Option (Grid 12) := box12134_6_gram212_rightRows.map Grid.ofRows
private theorem box12134_6_gram212_right_eq : splitChild? row12134Orientation.signs box12134_6_gram211_left 0 0 3 9 (183085206186909) true = box12134_6_gram212_right := by decide +kernel

private def box12134_6_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram212_left.bind (run row12134Orientation.signs 12 0xa0944031439890a3a093a0737081847187a3a89381939031))).map Grid.toRows)
private def box12134_6_gram213_run0 : Option (Grid 12) := box12134_6_gram213_run0Rows.map Grid.ofRows
private theorem box12134_6_gram213_run0_eq : (box12134_6_gram212_left.bind (run row12134Orientation.signs 12 0xa0944031439890a3a093a0737081847187a3a89381939031)) = box12134_6_gram213_run0 := by decide +kernel

private theorem box12134_6_gram213_run : box12134_6_gram212_left.bind (run row12134Orientation.signs 12 0xa0944031439890a3a093a0737081847187a3a89381939031) = box12134_6_gram213_run0 :=
  box12134_6_gram213_run0_eq

def box12134_6_gram213 : Tree 12 := .close 12 0xa0944031439890a3a093a0737081847187a3a89381939031
private theorem box12134_6_gram213_checked : box12134_6_gram213.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram212_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram213_run (by decide +kernel)

private def box12134_6_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram212_right.bind (run row12134Orientation.signs 11 0x817387a1a8718731a810a19487a3a8938193a0939183))).map Grid.toRows)
private def box12134_6_gram214_run0 : Option (Grid 12) := box12134_6_gram214_run0Rows.map Grid.ofRows
private theorem box12134_6_gram214_run0_eq : (box12134_6_gram212_right.bind (run row12134Orientation.signs 11 0x817387a1a8718731a810a19487a3a8938193a0939183)) = box12134_6_gram214_run0 := by decide +kernel

private theorem box12134_6_gram214_run : box12134_6_gram212_right.bind (run row12134Orientation.signs 11 0x817387a1a8718731a810a19487a3a8938193a0939183) = box12134_6_gram214_run0 :=
  box12134_6_gram214_run0_eq

def box12134_6_gram214 : Tree 12 := .close 11 0x817387a1a8718731a810a19487a3a8938193a0939183
private theorem box12134_6_gram214_checked : box12134_6_gram214.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram212_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram214_run (by decide +kernel)

def box12134_6_gram212 : Tree 12 := .split 0 0x0 3 9 (183085206186909) box12134_6_gram213 box12134_6_gram214
private theorem box12134_6_gram212_checked : box12134_6_gram212.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram211_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram212_run box12134_6_gram212_left_eq box12134_6_gram212_right_eq box12134_6_gram213_checked box12134_6_gram214_checked

private def box12134_6_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram211_right.bind (run row12134Orientation.signs 17 0xa873a85387a187919741973153a9539881a797a591a4a894a19487a395a391a3a893))).map Grid.toRows)
private def box12134_6_gram215_run0 : Option (Grid 12) := box12134_6_gram215_run0Rows.map Grid.ofRows
private theorem box12134_6_gram215_run0_eq : (box12134_6_gram211_right.bind (run row12134Orientation.signs 17 0xa873a85387a187919741973153a9539881a797a591a4a894a19487a395a391a3a893)) = box12134_6_gram215_run0 := by decide +kernel

private theorem box12134_6_gram215_run : box12134_6_gram211_right.bind (run row12134Orientation.signs 17 0xa873a85387a187919741973153a9539881a797a591a4a894a19487a395a391a3a893) = box12134_6_gram215_run0 :=
  box12134_6_gram215_run0_eq

def box12134_6_gram215 : Tree 12 := .close 17 0xa873a85387a187919741973153a9539881a797a591a4a894a19487a395a391a3a893
private theorem box12134_6_gram215_checked : box12134_6_gram215.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram211_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram215_run (by decide +kernel)

def box12134_6_gram211 : Tree 12 := .split 3 0xa073708187a3 9 10 (152682500657952) box12134_6_gram212 box12134_6_gram215
private theorem box12134_6_gram211_checked : box12134_6_gram211.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram210_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram211_run box12134_6_gram211_left_eq box12134_6_gram211_right_eq box12134_6_gram212_checked box12134_6_gram215_checked

private def box12134_6_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram210_right.bind (run row12134Orientation.signs 1 0xa073))).map Grid.toRows)
private def box12134_6_gram216_run0 : Option (Grid 12) := box12134_6_gram216_run0Rows.map Grid.ofRows
private theorem box12134_6_gram216_run0_eq : (box12134_6_gram210_right.bind (run row12134Orientation.signs 1 0xa073)) = box12134_6_gram216_run0 := by decide +kernel

private theorem box12134_6_gram216_run : box12134_6_gram210_right.bind (run row12134Orientation.signs 1 0xa073) = box12134_6_gram216_run0 :=
  box12134_6_gram216_run0_eq

private def box12134_6_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram216_run0 0 0 9 10 (156661023754352) false).map Grid.toRows)
private def box12134_6_gram216_left : Option (Grid 12) := box12134_6_gram216_leftRows.map Grid.ofRows
private theorem box12134_6_gram216_left_eq : splitChild? row12134Orientation.signs box12134_6_gram216_run0 0 0 9 10 (156661023754352) false = box12134_6_gram216_left := by decide +kernel

private def box12134_6_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram216_run0 0 0 9 10 (156661023754352) true).map Grid.toRows)
private def box12134_6_gram216_right : Option (Grid 12) := box12134_6_gram216_rightRows.map Grid.ofRows
private theorem box12134_6_gram216_right_eq : splitChild? row12134Orientation.signs box12134_6_gram216_run0 0 0 9 10 (156661023754352) true = box12134_6_gram216_right := by decide +kernel

private def box12134_6_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram216_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_6_gram217_run0 : Option (Grid 12) := box12134_6_gram217_run0Rows.map Grid.ofRows
private theorem box12134_6_gram217_run0_eq : (box12134_6_gram216_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_6_gram217_run0 := by decide +kernel

private theorem box12134_6_gram217_run : box12134_6_gram216_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_6_gram217_run0 :=
  box12134_6_gram217_run0_eq

private def box12134_6_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram217_run0 0 0 3 9 (183085206186909) false).map Grid.toRows)
private def box12134_6_gram217_left : Option (Grid 12) := box12134_6_gram217_leftRows.map Grid.ofRows
private theorem box12134_6_gram217_left_eq : splitChild? row12134Orientation.signs box12134_6_gram217_run0 0 0 3 9 (183085206186909) false = box12134_6_gram217_left := by decide +kernel

private def box12134_6_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram217_run0 0 0 3 9 (183085206186909) true).map Grid.toRows)
private def box12134_6_gram217_right : Option (Grid 12) := box12134_6_gram217_rightRows.map Grid.ofRows
private theorem box12134_6_gram217_right_eq : splitChild? row12134Orientation.signs box12134_6_gram217_run0 0 0 3 9 (183085206186909) true = box12134_6_gram217_right := by decide +kernel

private def box12134_6_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram217_left.bind (run row12134Orientation.signs 6 0x7081b1a4a194819391839031))).map Grid.toRows)
private def box12134_6_gram218_run0 : Option (Grid 12) := box12134_6_gram218_run0Rows.map Grid.ofRows
private theorem box12134_6_gram218_run0_eq : (box12134_6_gram217_left.bind (run row12134Orientation.signs 6 0x7081b1a4a194819391839031)) = box12134_6_gram218_run0 := by decide +kernel

private theorem box12134_6_gram218_run : box12134_6_gram217_left.bind (run row12134Orientation.signs 6 0x7081b1a4a194819391839031) = box12134_6_gram218_run0 :=
  box12134_6_gram218_run0_eq

private def box12134_6_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram218_run0 0 0 3 10 (-43352836386112) false).map Grid.toRows)
private def box12134_6_gram218_left : Option (Grid 12) := box12134_6_gram218_leftRows.map Grid.ofRows
private theorem box12134_6_gram218_left_eq : splitChild? row12134Orientation.signs box12134_6_gram218_run0 0 0 3 10 (-43352836386112) false = box12134_6_gram218_left := by decide +kernel

private def box12134_6_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram218_run0 0 0 3 10 (-43352836386112) true).map Grid.toRows)
private def box12134_6_gram218_right : Option (Grid 12) := box12134_6_gram218_rightRows.map Grid.ofRows
private theorem box12134_6_gram218_right_eq : splitChild? row12134Orientation.signs box12134_6_gram218_run0 0 0 3 10 (-43352836386112) true = box12134_6_gram218_right := by decide +kernel

private def box12134_6_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram218_left.bind (run row12134Orientation.signs 20 0x80a1a041a0314031439881a38493a073708184718731a81043bab3a787a381a3a893a093a073b3a1))).map Grid.toRows)
private def box12134_6_gram219_run0 : Option (Grid 12) := box12134_6_gram219_run0Rows.map Grid.ofRows
private theorem box12134_6_gram219_run0_eq : (box12134_6_gram218_left.bind (run row12134Orientation.signs 20 0x80a1a041a0314031439881a38493a073708184718731a81043bab3a787a381a3a893a093a073b3a1)) = box12134_6_gram219_run0 := by decide +kernel

private theorem box12134_6_gram219_run : box12134_6_gram218_left.bind (run row12134Orientation.signs 20 0x80a1a041a0314031439881a38493a073708184718731a81043bab3a787a381a3a893a093a073b3a1) = box12134_6_gram219_run0 :=
  box12134_6_gram219_run0_eq

def box12134_6_gram219 : Tree 12 := .close 20 0x80a1a041a0314031439881a38493a073708184718731a81043bab3a787a381a3a893a093a073b3a1
private theorem box12134_6_gram219_checked : box12134_6_gram219.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram218_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram219_run (by decide +kernel)

private def box12134_6_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram218_right.bind (run row12134Orientation.signs 7 0xa320a031a09390319174978387a3))).map Grid.toRows)
private def box12134_6_gram220_run0 : Option (Grid 12) := box12134_6_gram220_run0Rows.map Grid.ofRows
private theorem box12134_6_gram220_run0_eq : (box12134_6_gram218_right.bind (run row12134Orientation.signs 7 0xa320a031a09390319174978387a3)) = box12134_6_gram220_run0 := by decide +kernel

private theorem box12134_6_gram220_run : box12134_6_gram218_right.bind (run row12134Orientation.signs 7 0xa320a031a09390319174978387a3) = box12134_6_gram220_run0 :=
  box12134_6_gram220_run0_eq

def box12134_6_gram220 : Tree 12 := .close 7 0xa320a031a09390319174978387a3
private theorem box12134_6_gram220_checked : box12134_6_gram220.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram218_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram220_run (by decide +kernel)

def box12134_6_gram218 : Tree 12 := .split 6 0x7081b1a4a194819391839031 3 10 (-43352836386112) box12134_6_gram219 box12134_6_gram220
private theorem box12134_6_gram218_checked : box12134_6_gram218.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram217_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram218_run box12134_6_gram218_left_eq box12134_6_gram218_right_eq box12134_6_gram219_checked box12134_6_gram220_checked

private def box12134_6_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram217_right.bind (run row12134Orientation.signs 9 0xa310a031a0414031439884a1a19481939183))).map Grid.toRows)
private def box12134_6_gram221_run0 : Option (Grid 12) := box12134_6_gram221_run0Rows.map Grid.ofRows
private theorem box12134_6_gram221_run0_eq : (box12134_6_gram217_right.bind (run row12134Orientation.signs 9 0xa310a031a0414031439884a1a19481939183)) = box12134_6_gram221_run0 := by decide +kernel

private theorem box12134_6_gram221_run : box12134_6_gram217_right.bind (run row12134Orientation.signs 9 0xa310a031a0414031439884a1a19481939183) = box12134_6_gram221_run0 :=
  box12134_6_gram221_run0_eq

def box12134_6_gram221 : Tree 12 := .close 9 0xa310a031a0414031439884a1a19481939183
private theorem box12134_6_gram221_checked : box12134_6_gram221.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram217_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram221_run (by decide +kernel)

def box12134_6_gram217 : Tree 12 := .split 1 0xb4a9 3 9 (183085206186909) box12134_6_gram218 box12134_6_gram221
private theorem box12134_6_gram217_checked : box12134_6_gram217.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram216_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram217_run box12134_6_gram217_left_eq box12134_6_gram217_right_eq box12134_6_gram218_checked box12134_6_gram221_checked

private def box12134_6_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram216_right.bind (run row12134Orientation.signs 23 0xa3203210219772959174978387a1a081a041403175a997a5a895a19481a343919741973195baa8b991a4a19492a3))).map Grid.toRows)
private def box12134_6_gram222_run0 : Option (Grid 12) := box12134_6_gram222_run0Rows.map Grid.ofRows
private theorem box12134_6_gram222_run0_eq : (box12134_6_gram216_right.bind (run row12134Orientation.signs 23 0xa3203210219772959174978387a1a081a041403175a997a5a895a19481a343919741973195baa8b991a4a19492a3)) = box12134_6_gram222_run0 := by decide +kernel

private theorem box12134_6_gram222_run : box12134_6_gram216_right.bind (run row12134Orientation.signs 23 0xa3203210219772959174978387a1a081a041403175a997a5a895a19481a343919741973195baa8b991a4a19492a3) = box12134_6_gram222_run0 :=
  box12134_6_gram222_run0_eq

def box12134_6_gram222 : Tree 12 := .close 23 0xa3203210219772959174978387a1a081a041403175a997a5a895a19481a343919741973195baa8b991a4a19492a3
private theorem box12134_6_gram222_checked : box12134_6_gram222.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram216_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram222_run (by decide +kernel)

def box12134_6_gram216 : Tree 12 := .split 1 0xa073 9 10 (156661023754352) box12134_6_gram217 box12134_6_gram222
private theorem box12134_6_gram216_checked : box12134_6_gram216.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram210_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram216_run box12134_6_gram216_left_eq box12134_6_gram216_right_eq box12134_6_gram217_checked box12134_6_gram222_checked

def box12134_6_gram210 : Tree 12 := .split 3 0x903181939183 3 10 (-66641564686245) box12134_6_gram211 box12134_6_gram216
private theorem box12134_6_gram210_checked : box12134_6_gram210.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram190_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram210_run box12134_6_gram210_left_eq box12134_6_gram210_right_eq box12134_6_gram211_checked box12134_6_gram216_checked

def box12134_6_gram190 : Tree 12 := .split 2 0x91a4a894 3 9 (159796477886776) box12134_6_gram191 box12134_6_gram210
theorem box12134_6_gram190_checked : box12134_6_gram190.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram132_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram190_run box12134_6_gram190_left_eq box12134_6_gram190_right_eq box12134_6_gram191_checked box12134_6_gram210_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
