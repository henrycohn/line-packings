module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box05.Bounds

/-! # Gram checks for row 12134 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_5_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram138_right.bind (run row12134Orientation.signs 2 0x91a4a894))).map Grid.toRows)
private def box12134_5_gram192_run0 : Option (Grid 12) := box12134_5_gram192_run0Rows.map Grid.ofRows
private theorem box12134_5_gram192_run0_eq : (box12134_5_gram138_right.bind (run row12134Orientation.signs 2 0x91a4a894)) = box12134_5_gram192_run0 := by decide +kernel

private theorem box12134_5_gram192_run : box12134_5_gram138_right.bind (run row12134Orientation.signs 2 0x91a4a894) = box12134_5_gram192_run0 :=
  box12134_5_gram192_run0_eq

private def box12134_5_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram192_run0 0 0 3 9 (159249262494504) false).map Grid.toRows)
private def box12134_5_gram192_left : Option (Grid 12) := box12134_5_gram192_leftRows.map Grid.ofRows
private theorem box12134_5_gram192_left_eq : splitChild? row12134Orientation.signs box12134_5_gram192_run0 0 0 3 9 (159249262494504) false = box12134_5_gram192_left := by decide +kernel

private def box12134_5_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram192_run0 0 0 3 9 (159249262494504) true).map Grid.toRows)
private def box12134_5_gram192_right : Option (Grid 12) := box12134_5_gram192_rightRows.map Grid.ofRows
private theorem box12134_5_gram192_right_eq : splitChild? row12134Orientation.signs box12134_5_gram192_run0 0 0 3 9 (159249262494504) true = box12134_5_gram192_right := by decide +kernel

private theorem box12134_5_gram193_run : box12134_5_gram192_left.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram192_left :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram192_left

private def box12134_5_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram192_left 0 0 3 10 (-65738790323292) false).map Grid.toRows)
private def box12134_5_gram193_left : Option (Grid 12) := box12134_5_gram193_leftRows.map Grid.ofRows
private theorem box12134_5_gram193_left_eq : splitChild? row12134Orientation.signs box12134_5_gram192_left 0 0 3 10 (-65738790323292) false = box12134_5_gram193_left := by decide +kernel

private def box12134_5_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram192_left 0 0 3 10 (-65738790323292) true).map Grid.toRows)
private def box12134_5_gram193_right : Option (Grid 12) := box12134_5_gram193_rightRows.map Grid.ofRows
private theorem box12134_5_gram193_right_eq : splitChild? row12134Orientation.signs box12134_5_gram192_left 0 0 3 10 (-65738790323292) true = box12134_5_gram193_right := by decide +kernel

private theorem box12134_5_gram194_run : box12134_5_gram193_left.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram193_left :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram193_left

private def box12134_5_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram193_left 0 0 9 10 (159249262494504) false).map Grid.toRows)
private def box12134_5_gram194_left : Option (Grid 12) := box12134_5_gram194_leftRows.map Grid.ofRows
private theorem box12134_5_gram194_left_eq : splitChild? row12134Orientation.signs box12134_5_gram193_left 0 0 9 10 (159249262494504) false = box12134_5_gram194_left := by decide +kernel

private def box12134_5_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram193_left 0 0 9 10 (159249262494504) true).map Grid.toRows)
private def box12134_5_gram194_right : Option (Grid 12) := box12134_5_gram194_rightRows.map Grid.ofRows
private theorem box12134_5_gram194_right_eq : splitChild? row12134Orientation.signs box12134_5_gram193_left 0 0 9 10 (159249262494504) true = box12134_5_gram194_right := by decide +kernel

private theorem box12134_5_gram195_run : box12134_5_gram194_left.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram194_left :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram194_left

private def box12134_5_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram194_left 0 0 3 9 (135871644451701) false).map Grid.toRows)
private def box12134_5_gram195_left : Option (Grid 12) := box12134_5_gram195_leftRows.map Grid.ofRows
private theorem box12134_5_gram195_left_eq : splitChild? row12134Orientation.signs box12134_5_gram194_left 0 0 3 9 (135871644451701) false = box12134_5_gram195_left := by decide +kernel

private def box12134_5_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram194_left 0 0 3 9 (135871644451701) true).map Grid.toRows)
private def box12134_5_gram195_right : Option (Grid 12) := box12134_5_gram195_rightRows.map Grid.ofRows
private theorem box12134_5_gram195_right_eq : splitChild? row12134Orientation.signs box12134_5_gram194_left 0 0 3 9 (135871644451701) true = box12134_5_gram195_right := by decide +kernel

private def box12134_5_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram195_left.bind (run row12134Orientation.signs 2 0x81939031))).map Grid.toRows)
private def box12134_5_gram196_run0 : Option (Grid 12) := box12134_5_gram196_run0Rows.map Grid.ofRows
private theorem box12134_5_gram196_run0_eq : (box12134_5_gram195_left.bind (run row12134Orientation.signs 2 0x81939031)) = box12134_5_gram196_run0 := by decide +kernel

private theorem box12134_5_gram196_run : box12134_5_gram195_left.bind (run row12134Orientation.signs 2 0x81939031) = box12134_5_gram196_run0 :=
  box12134_5_gram196_run0_eq

private def box12134_5_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram196_run0 0 0 3 10 (-89116408366095) false).map Grid.toRows)
private def box12134_5_gram196_left : Option (Grid 12) := box12134_5_gram196_leftRows.map Grid.ofRows
private theorem box12134_5_gram196_left_eq : splitChild? row12134Orientation.signs box12134_5_gram196_run0 0 0 3 10 (-89116408366095) false = box12134_5_gram196_left := by decide +kernel

private def box12134_5_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram196_run0 0 0 3 10 (-89116408366095) true).map Grid.toRows)
private def box12134_5_gram196_right : Option (Grid 12) := box12134_5_gram196_rightRows.map Grid.ofRows
private theorem box12134_5_gram196_right_eq : splitChild? row12134Orientation.signs box12134_5_gram196_run0 0 0 3 10 (-89116408366095) true = box12134_5_gram196_right := by decide +kernel

private def box12134_5_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram196_left.bind (run row12134Orientation.signs 11 0xa83181a0a810a19491838173a073708187a3a893a093))).map Grid.toRows)
private def box12134_5_gram197_run0 : Option (Grid 12) := box12134_5_gram197_run0Rows.map Grid.ofRows
private theorem box12134_5_gram197_run0_eq : (box12134_5_gram196_left.bind (run row12134Orientation.signs 11 0xa83181a0a810a19491838173a073708187a3a893a093)) = box12134_5_gram197_run0 := by decide +kernel

private theorem box12134_5_gram197_run : box12134_5_gram196_left.bind (run row12134Orientation.signs 11 0xa83181a0a810a19491838173a073708187a3a893a093) = box12134_5_gram197_run0 :=
  box12134_5_gram197_run0_eq

def box12134_5_gram197 : Tree 12 := .close 11 0xa83181a0a810a19491838173a073708187a3a893a093
private theorem box12134_5_gram197_checked : box12134_5_gram197.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram196_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram197_run (by decide +kernel)

private def box12134_5_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram196_right.bind (run row12134Orientation.signs 15 0xa041a031403143104398a19491838173a07370818471403143a987a3a893))).map Grid.toRows)
private def box12134_5_gram198_run0 : Option (Grid 12) := box12134_5_gram198_run0Rows.map Grid.ofRows
private theorem box12134_5_gram198_run0_eq : (box12134_5_gram196_right.bind (run row12134Orientation.signs 15 0xa041a031403143104398a19491838173a07370818471403143a987a3a893)) = box12134_5_gram198_run0 := by decide +kernel

private theorem box12134_5_gram198_run : box12134_5_gram196_right.bind (run row12134Orientation.signs 15 0xa041a031403143104398a19491838173a07370818471403143a987a3a893) = box12134_5_gram198_run0 :=
  box12134_5_gram198_run0_eq

def box12134_5_gram198 : Tree 12 := .close 15 0xa041a031403143104398a19491838173a07370818471403143a987a3a893
private theorem box12134_5_gram198_checked : box12134_5_gram198.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram196_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram198_run (by decide +kernel)

def box12134_5_gram196 : Tree 12 := .split 2 0x81939031 3 10 (-89116408366095) box12134_5_gram197 box12134_5_gram198
private theorem box12134_5_gram196_checked : box12134_5_gram196.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram195_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram196_run box12134_5_gram196_left_eq box12134_5_gram196_right_eq box12134_5_gram197_checked box12134_5_gram198_checked

private def box12134_5_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram195_right.bind (run row12134Orientation.signs 17 0xa93090a490a3a073708140314310403143988471873187a3a8938193a09391839031))).map Grid.toRows)
private def box12134_5_gram199_run0 : Option (Grid 12) := box12134_5_gram199_run0Rows.map Grid.ofRows
private theorem box12134_5_gram199_run0_eq : (box12134_5_gram195_right.bind (run row12134Orientation.signs 17 0xa93090a490a3a073708140314310403143988471873187a3a8938193a09391839031)) = box12134_5_gram199_run0 := by decide +kernel

private theorem box12134_5_gram199_run : box12134_5_gram195_right.bind (run row12134Orientation.signs 17 0xa93090a490a3a073708140314310403143988471873187a3a8938193a09391839031) = box12134_5_gram199_run0 :=
  box12134_5_gram199_run0_eq

def box12134_5_gram199 : Tree 12 := .close 17 0xa93090a490a3a073708140314310403143988471873187a3a8938193a09391839031
private theorem box12134_5_gram199_checked : box12134_5_gram199.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram195_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram199_run (by decide +kernel)

def box12134_5_gram195 : Tree 12 := .split 0 0x0 3 9 (135871644451701) box12134_5_gram196 box12134_5_gram199
private theorem box12134_5_gram195_checked : box12134_5_gram195.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram194_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram195_run box12134_5_gram195_left_eq box12134_5_gram195_right_eq box12134_5_gram196_checked box12134_5_gram199_checked

private def box12134_5_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram194_right.bind (run row12134Orientation.signs 18 0x87a1a871874181a7a895a19487a381939183817395ba84baa8b9b4a991a4a19487a3a893))).map Grid.toRows)
private def box12134_5_gram200_run0 : Option (Grid 12) := box12134_5_gram200_run0Rows.map Grid.ofRows
private theorem box12134_5_gram200_run0_eq : (box12134_5_gram194_right.bind (run row12134Orientation.signs 18 0x87a1a871874181a7a895a19487a381939183817395ba84baa8b9b4a991a4a19487a3a893)) = box12134_5_gram200_run0 := by decide +kernel

private theorem box12134_5_gram200_run : box12134_5_gram194_right.bind (run row12134Orientation.signs 18 0x87a1a871874181a7a895a19487a381939183817395ba84baa8b9b4a991a4a19487a3a893) = box12134_5_gram200_run0 :=
  box12134_5_gram200_run0_eq

def box12134_5_gram200 : Tree 12 := .close 18 0x87a1a871874181a7a895a19487a381939183817395ba84baa8b9b4a991a4a19487a3a893
private theorem box12134_5_gram200_checked : box12134_5_gram200.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram194_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram200_run (by decide +kernel)

def box12134_5_gram194 : Tree 12 := .split 0 0x0 9 10 (159249262494504) box12134_5_gram195 box12134_5_gram200
private theorem box12134_5_gram194_checked : box12134_5_gram194.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram193_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram194_run box12134_5_gram194_left_eq box12134_5_gram194_right_eq box12134_5_gram195_checked box12134_5_gram200_checked

private def box12134_5_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram193_right.bind (run row12134Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box12134_5_gram201_run0 : Option (Grid 12) := box12134_5_gram201_run0Rows.map Grid.ofRows
private theorem box12134_5_gram201_run0_eq : (box12134_5_gram193_right.bind (run row12134Orientation.signs 1 0x87a3)) = box12134_5_gram201_run0 := by decide +kernel

private theorem box12134_5_gram201_run : box12134_5_gram193_right.bind (run row12134Orientation.signs 1 0x87a3) = box12134_5_gram201_run0 :=
  box12134_5_gram201_run0_eq

private def box12134_5_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram201_run0 0 0 9 10 (159249262494504) false).map Grid.toRows)
private def box12134_5_gram201_left : Option (Grid 12) := box12134_5_gram201_leftRows.map Grid.ofRows
private theorem box12134_5_gram201_left_eq : splitChild? row12134Orientation.signs box12134_5_gram201_run0 0 0 9 10 (159249262494504) false = box12134_5_gram201_left := by decide +kernel

private def box12134_5_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram201_run0 0 0 9 10 (159249262494504) true).map Grid.toRows)
private def box12134_5_gram201_right : Option (Grid 12) := box12134_5_gram201_rightRows.map Grid.ofRows
private theorem box12134_5_gram201_right_eq : splitChild? row12134Orientation.signs box12134_5_gram201_run0 0 0 9 10 (159249262494504) true = box12134_5_gram201_right := by decide +kernel

private theorem box12134_5_gram202_run : box12134_5_gram201_left.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram201_left :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram201_left

private def box12134_5_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram201_left 0 0 3 9 (135871644451701) false).map Grid.toRows)
private def box12134_5_gram202_left : Option (Grid 12) := box12134_5_gram202_leftRows.map Grid.ofRows
private theorem box12134_5_gram202_left_eq : splitChild? row12134Orientation.signs box12134_5_gram201_left 0 0 3 9 (135871644451701) false = box12134_5_gram202_left := by decide +kernel

private def box12134_5_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram201_left 0 0 3 9 (135871644451701) true).map Grid.toRows)
private def box12134_5_gram202_right : Option (Grid 12) := box12134_5_gram202_rightRows.map Grid.ofRows
private theorem box12134_5_gram202_right_eq : splitChild? row12134Orientation.signs box12134_5_gram201_left 0 0 3 9 (135871644451701) true = box12134_5_gram202_right := by decide +kernel

private def box12134_5_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram202_left.bind (run row12134Orientation.signs 16 0xa09490a3a073a943a043431090a4a394708440314310849340314310403143a9))).map Grid.toRows)
private def box12134_5_gram203_run0 : Option (Grid 12) := box12134_5_gram203_run0Rows.map Grid.ofRows
private theorem box12134_5_gram203_run0_eq : (box12134_5_gram202_left.bind (run row12134Orientation.signs 16 0xa09490a3a073a943a043431090a4a394708440314310849340314310403143a9)) = box12134_5_gram203_run0 := by decide +kernel

private theorem box12134_5_gram203_run : box12134_5_gram202_left.bind (run row12134Orientation.signs 16 0xa09490a3a073a943a043431090a4a394708440314310849340314310403143a9) = box12134_5_gram203_run0 :=
  box12134_5_gram203_run0_eq

def box12134_5_gram203 : Tree 12 := .close 16 0xa09490a3a073a943a043431090a4a394708440314310849340314310403143a9
private theorem box12134_5_gram203_checked : box12134_5_gram203.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram202_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram203_run (by decide +kernel)

private def box12134_5_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram202_right.bind (run row12134Orientation.signs 2 0x81939783))).map Grid.toRows)
private def box12134_5_gram204_run0 : Option (Grid 12) := box12134_5_gram204_run0Rows.map Grid.ofRows
private theorem box12134_5_gram204_run0_eq : (box12134_5_gram202_right.bind (run row12134Orientation.signs 2 0x81939783)) = box12134_5_gram204_run0 := by decide +kernel

private theorem box12134_5_gram204_run : box12134_5_gram202_right.bind (run row12134Orientation.signs 2 0x81939783) = box12134_5_gram204_run0 :=
  box12134_5_gram204_run0_eq

private def box12134_5_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram204_run0 0 0 3 10 (-42361172280489) false).map Grid.toRows)
private def box12134_5_gram204_left : Option (Grid 12) := box12134_5_gram204_leftRows.map Grid.ofRows
private theorem box12134_5_gram204_left_eq : splitChild? row12134Orientation.signs box12134_5_gram204_run0 0 0 3 10 (-42361172280489) false = box12134_5_gram204_left := by decide +kernel

private def box12134_5_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram204_run0 0 0 3 10 (-42361172280489) true).map Grid.toRows)
private def box12134_5_gram204_right : Option (Grid 12) := box12134_5_gram204_rightRows.map Grid.ofRows
private theorem box12134_5_gram204_right_eq : splitChild? row12134Orientation.signs box12134_5_gram204_run0 0 0 3 10 (-42361172280489) true = box12134_5_gram204_right := by decide +kernel

private def box12134_5_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram204_left.bind (run row12134Orientation.signs 17 0xa09490a3a073708140314310819343919031403143a9439891749783847187a3a893))).map Grid.toRows)
private def box12134_5_gram205_run0 : Option (Grid 12) := box12134_5_gram205_run0Rows.map Grid.ofRows
private theorem box12134_5_gram205_run0_eq : (box12134_5_gram204_left.bind (run row12134Orientation.signs 17 0xa09490a3a073708140314310819343919031403143a9439891749783847187a3a893)) = box12134_5_gram205_run0 := by decide +kernel

private theorem box12134_5_gram205_run : box12134_5_gram204_left.bind (run row12134Orientation.signs 17 0xa09490a3a073708140314310819343919031403143a9439891749783847187a3a893) = box12134_5_gram205_run0 :=
  box12134_5_gram205_run0_eq

def box12134_5_gram205 : Tree 12 := .close 17 0xa09490a3a073708140314310819343919031403143a9439891749783847187a3a893
private theorem box12134_5_gram205_checked : box12134_5_gram205.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram204_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram205_run (by decide +kernel)

private def box12134_5_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram204_right.bind (run row12134Orientation.signs 8 0xa394a9434310403143a94391917497a3))).map Grid.toRows)
private def box12134_5_gram206_run0 : Option (Grid 12) := box12134_5_gram206_run0Rows.map Grid.ofRows
private theorem box12134_5_gram206_run0_eq : (box12134_5_gram204_right.bind (run row12134Orientation.signs 8 0xa394a9434310403143a94391917497a3)) = box12134_5_gram206_run0 := by decide +kernel

private theorem box12134_5_gram206_run : box12134_5_gram204_right.bind (run row12134Orientation.signs 8 0xa394a9434310403143a94391917497a3) = box12134_5_gram206_run0 :=
  box12134_5_gram206_run0_eq

def box12134_5_gram206 : Tree 12 := .close 8 0xa394a9434310403143a94391917497a3
private theorem box12134_5_gram206_checked : box12134_5_gram206.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram204_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram206_run (by decide +kernel)

def box12134_5_gram204 : Tree 12 := .split 2 0x81939783 3 10 (-42361172280489) box12134_5_gram205 box12134_5_gram206
private theorem box12134_5_gram204_checked : box12134_5_gram204.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram202_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram204_run box12134_5_gram204_left_eq box12134_5_gram204_right_eq box12134_5_gram205_checked box12134_5_gram206_checked

def box12134_5_gram202 : Tree 12 := .split 0 0x0 3 9 (135871644451701) box12134_5_gram203 box12134_5_gram204
private theorem box12134_5_gram202_checked : box12134_5_gram202.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram201_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram202_run box12134_5_gram202_left_eq box12134_5_gram202_right_eq box12134_5_gram203_checked box12134_5_gram204_checked

private def box12134_5_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram201_right.bind (run row12134Orientation.signs 16 0x4031431040314310403143919174973197a5a8959174973195ba97a491a4a194))).map Grid.toRows)
private def box12134_5_gram207_run0 : Option (Grid 12) := box12134_5_gram207_run0Rows.map Grid.ofRows
private theorem box12134_5_gram207_run0_eq : (box12134_5_gram201_right.bind (run row12134Orientation.signs 16 0x4031431040314310403143919174973197a5a8959174973195ba97a491a4a194)) = box12134_5_gram207_run0 := by decide +kernel

private theorem box12134_5_gram207_run : box12134_5_gram201_right.bind (run row12134Orientation.signs 16 0x4031431040314310403143919174973197a5a8959174973195ba97a491a4a194) = box12134_5_gram207_run0 :=
  box12134_5_gram207_run0_eq

private def box12134_5_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram207_run0 0 0 3 9 (135871644451701) false).map Grid.toRows)
private def box12134_5_gram207_left : Option (Grid 12) := box12134_5_gram207_leftRows.map Grid.ofRows
private theorem box12134_5_gram207_left_eq : splitChild? row12134Orientation.signs box12134_5_gram207_run0 0 0 3 9 (135871644451701) false = box12134_5_gram207_left := by decide +kernel

private def box12134_5_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram207_run0 0 0 3 9 (135871644451701) true).map Grid.toRows)
private def box12134_5_gram207_right : Option (Grid 12) := box12134_5_gram207_rightRows.map Grid.ofRows
private theorem box12134_5_gram207_right_eq : splitChild? row12134Orientation.signs box12134_5_gram207_run0 0 0 3 9 (135871644451701) true = box12134_5_gram207_right := by decide +kernel

private def box12134_5_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram207_left.bind (run row12134Orientation.signs 32 0xa194a09491748193a9839783a07390314031a850874091434391a08170814310a194917487a384938193978391434391874140314310a895917487a38493819397839143439187414031849095804310a8959174849397834391874190314031849095804310917487a3849381939783439187419731903140314310a89591748493978387414031849095804310509884938193439190314031431091749783873140314310819343914081917484939783873143108193a093903140314310))).map Grid.toRows)
private def box12134_5_gram208_run0 : Option (Grid 12) := box12134_5_gram208_run0Rows.map Grid.ofRows
private theorem box12134_5_gram208_run0_eq : (box12134_5_gram207_left.bind (run row12134Orientation.signs 32 0xa194a09491748193a9839783a07390314031a850874091434391a08170814310a194917487a384938193978391434391874140314310a895917487a38493819397839143439187414031849095804310a8959174849397834391874190314031849095804310917487a3849381939783439187419731903140314310a89591748493978387414031849095804310509884938193439190314031431091749783873140314310819343914081917484939783873143108193a093903140314310)) = box12134_5_gram208_run0 := by decide +kernel

private def box12134_5_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram208_run0.bind (run row12134Orientation.signs 32 0xa194a09491748193a9839783a07390314031a850874091434391a08170814310a194917487a384938193978391434391874140314310a895917487a38493819397839143439187414031849095804310a8959174849397834391874190314031849095804310917487a3849381939783439187419731903140314310a8959174))).map Grid.toRows)
private def box12134_5_gram208_run32 : Option (Grid 12) := box12134_5_gram208_run32Rows.map Grid.ofRows
private theorem box12134_5_gram208_run32_eq : (box12134_5_gram208_run0.bind (run row12134Orientation.signs 32 0xa194a09491748193a9839783a07390314031a850874091434391a08170814310a194917487a384938193978391434391874140314310a895917487a38493819397839143439187414031849095804310a8959174849397834391874190314031849095804310917487a3849381939783439187419731903140314310a8959174)) = box12134_5_gram208_run32 := by decide +kernel

private def box12134_5_gram208_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram208_run32.bind (run row12134Orientation.signs 32 0xa194a09491748193a9839783a07390314031a850874091434391a08170814310a194917487a384938193978391434391874140314310a895917487a384938193))).map Grid.toRows)
private def box12134_5_gram208_run64 : Option (Grid 12) := box12134_5_gram208_run64Rows.map Grid.ofRows
private theorem box12134_5_gram208_run64_eq : (box12134_5_gram208_run32.bind (run row12134Orientation.signs 32 0xa194a09491748193a9839783a07390314031a850874091434391a08170814310a194917487a384938193978391434391874140314310a895917487a384938193)) = box12134_5_gram208_run64 := by decide +kernel

private theorem box12134_5_gram208_run : box12134_5_gram207_left.bind (run row12134Orientation.signs 96 0xa194a09491748193a9839783a07390314031a850874091434391a08170814310a194917487a384938193978391434391874140314310a895917487a38493819397839143439187414031849095804310a8959174849397834391874190314031849095804310917487a3849381939783439187419731903140314310a89591748493978387414031849095804310509884938193439190314031431091749783873140314310819343914081917484939783873143108193a093903140314310) = box12134_5_gram208_run64 :=
  run_from_eq row12134Orientation.signs 32 64 0xa194a09491748193a9839783a07390314031a850874091434391a08170814310a194917487a384938193978391434391874140314310a895917487a38493819397839143439187414031849095804310a8959174849397834391874190314031849095804310917487a3849381939783439187419731903140314310a89591748493978387414031849095804310509884938193439190314031431091749783873140314310819343914081917484939783873143108193a093903140314310 box12134_5_gram208_run0_eq (run_from_eq row12134Orientation.signs 32 32 0xa194a09491748193a9839783a07390314031a850874091434391a08170814310a194917487a384938193978391434391874140314310a895917487a38493819397839143439187414031849095804310a8959174849397834391874190314031849095804310917487a3849381939783439187419731903140314310a8959174 box12134_5_gram208_run32_eq (box12134_5_gram208_run64_eq))

private def box12134_5_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram208_run64 0 0 3 10 (-45258729861852) false).map Grid.toRows)
private def box12134_5_gram208_left : Option (Grid 12) := box12134_5_gram208_leftRows.map Grid.ofRows
private theorem box12134_5_gram208_left_eq : splitChild? row12134Orientation.signs box12134_5_gram208_run64 0 0 3 10 (-45258729861852) false = box12134_5_gram208_left := by decide +kernel

private def box12134_5_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram208_run64 0 0 3 10 (-45258729861852) true).map Grid.toRows)
private def box12134_5_gram208_right : Option (Grid 12) := box12134_5_gram208_rightRows.map Grid.ofRows
private theorem box12134_5_gram208_right_eq : splitChild? row12134Orientation.signs box12134_5_gram208_run64 0 0 3 10 (-45258729861852) true = box12134_5_gram208_right := by decide +kernel

private def box12134_5_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram208_left.bind (run row12134Orientation.signs 3 0xa073a031a130))).map Grid.toRows)
private def box12134_5_gram209_run0 : Option (Grid 12) := box12134_5_gram209_run0Rows.map Grid.ofRows
private theorem box12134_5_gram209_run0_eq : (box12134_5_gram208_left.bind (run row12134Orientation.signs 3 0xa073a031a130)) = box12134_5_gram209_run0 := by decide +kernel

private theorem box12134_5_gram209_run : box12134_5_gram208_left.bind (run row12134Orientation.signs 3 0xa073a031a130) = box12134_5_gram209_run0 :=
  box12134_5_gram209_run0_eq

def box12134_5_gram209 : Tree 12 := .close 3 0xa073a031a130
private theorem box12134_5_gram209_checked : box12134_5_gram209.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram208_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram209_run (by decide +kernel)

private def box12134_5_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram208_right.bind (run row12134Orientation.signs 6 0xa0737081a031a130a320a210))).map Grid.toRows)
private def box12134_5_gram210_run0 : Option (Grid 12) := box12134_5_gram210_run0Rows.map Grid.ofRows
private theorem box12134_5_gram210_run0_eq : (box12134_5_gram208_right.bind (run row12134Orientation.signs 6 0xa0737081a031a130a320a210)) = box12134_5_gram210_run0 := by decide +kernel

private theorem box12134_5_gram210_run : box12134_5_gram208_right.bind (run row12134Orientation.signs 6 0xa0737081a031a130a320a210) = box12134_5_gram210_run0 :=
  box12134_5_gram210_run0_eq

def box12134_5_gram210 : Tree 12 := .close 6 0xa0737081a031a130a320a210
private theorem box12134_5_gram210_checked : box12134_5_gram210.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram208_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram210_run (by decide +kernel)

def box12134_5_gram208 : Tree 12 := .split 96 0xa194a09491748193a9839783a07390314031a850874091434391a08170814310a194917487a384938193978391434391874140314310a895917487a38493819397839143439187414031849095804310a8959174849397834391874190314031849095804310917487a3849381939783439187419731903140314310a89591748493978387414031849095804310509884938193439190314031431091749783873140314310819343914081917484939783873143108193a093903140314310 3 10 (-45258729861852) box12134_5_gram209 box12134_5_gram210
private theorem box12134_5_gram208_checked : box12134_5_gram208.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram207_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram208_run box12134_5_gram208_left_eq box12134_5_gram208_right_eq box12134_5_gram209_checked box12134_5_gram210_checked

private def box12134_5_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram207_right.bind (run row12134Orientation.signs 32 0xa0b9b0a9b0a490a4a09490a3a983a07370814031a8508740a3204310a210a0948493a983439190414031a8504310917497834391a081874140314310a19484938193a093918390834391903140314310))).map Grid.toRows)
private def box12134_5_gram211_run0 : Option (Grid 12) := box12134_5_gram211_run0Rows.map Grid.ofRows
private theorem box12134_5_gram211_run0_eq : (box12134_5_gram207_right.bind (run row12134Orientation.signs 32 0xa0b9b0a9b0a490a4a09490a3a983a07370814031a8508740a3204310a210a0948493a983439190414031a8504310917497834391a081874140314310a19484938193a093918390834391903140314310)) = box12134_5_gram211_run0 := by decide +kernel

private def box12134_5_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram211_run0.bind (run row12134Orientation.signs 8 0xa0b9b0a9b0a490a4a09490a3a983a073))).map Grid.toRows)
private def box12134_5_gram211_run32 : Option (Grid 12) := box12134_5_gram211_run32Rows.map Grid.ofRows
private theorem box12134_5_gram211_run32_eq : (box12134_5_gram211_run0.bind (run row12134Orientation.signs 8 0xa0b9b0a9b0a490a4a09490a3a983a073)) = box12134_5_gram211_run32 := by decide +kernel

private theorem box12134_5_gram211_run : box12134_5_gram207_right.bind (run row12134Orientation.signs 40 0xa0b9b0a9b0a490a4a09490a3a983a07370814031a8508740a3204310a210a0948493a983439190414031a8504310917497834391a081874140314310a19484938193a093918390834391903140314310) = box12134_5_gram211_run32 :=
  run_from_eq row12134Orientation.signs 32 8 0xa0b9b0a9b0a490a4a09490a3a983a07370814031a8508740a3204310a210a0948493a983439190414031a8504310917497834391a081874140314310a19484938193a093918390834391903140314310 box12134_5_gram211_run0_eq (box12134_5_gram211_run32_eq)

def box12134_5_gram211 : Tree 12 := .close 40 0xa0b9b0a9b0a490a4a09490a3a983a07370814031a8508740a3204310a210a0948493a983439190414031a8504310917497834391a081874140314310a19484938193a093918390834391903140314310
private theorem box12134_5_gram211_checked : box12134_5_gram211.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram207_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram211_run (by decide +kernel)

def box12134_5_gram207 : Tree 12 := .split 16 0x4031431040314310403143919174973197a5a8959174973195ba97a491a4a194 3 9 (135871644451701) box12134_5_gram208 box12134_5_gram211
private theorem box12134_5_gram207_checked : box12134_5_gram207.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram201_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram207_run box12134_5_gram207_left_eq box12134_5_gram207_right_eq box12134_5_gram208_checked box12134_5_gram211_checked

def box12134_5_gram201 : Tree 12 := .split 1 0x87a3 9 10 (159249262494504) box12134_5_gram202 box12134_5_gram207
private theorem box12134_5_gram201_checked : box12134_5_gram201.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram193_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram201_run box12134_5_gram201_left_eq box12134_5_gram201_right_eq box12134_5_gram202_checked box12134_5_gram207_checked

def box12134_5_gram193 : Tree 12 := .split 0 0x0 3 10 (-65738790323292) box12134_5_gram194 box12134_5_gram201
private theorem box12134_5_gram193_checked : box12134_5_gram193.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram192_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram193_run box12134_5_gram193_left_eq box12134_5_gram193_right_eq box12134_5_gram194_checked box12134_5_gram201_checked

private def box12134_5_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram192_right.bind (run row12134Orientation.signs 3 0x903181939183))).map Grid.toRows)
private def box12134_5_gram212_run0 : Option (Grid 12) := box12134_5_gram212_run0Rows.map Grid.ofRows
private theorem box12134_5_gram212_run0_eq : (box12134_5_gram192_right.bind (run row12134Orientation.signs 3 0x903181939183)) = box12134_5_gram212_run0 := by decide +kernel

private theorem box12134_5_gram212_run : box12134_5_gram192_right.bind (run row12134Orientation.signs 3 0x903181939183) = box12134_5_gram212_run0 :=
  box12134_5_gram212_run0_eq

private def box12134_5_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram212_run0 0 0 3 10 (-65738790323292) false).map Grid.toRows)
private def box12134_5_gram212_left : Option (Grid 12) := box12134_5_gram212_leftRows.map Grid.ofRows
private theorem box12134_5_gram212_left_eq : splitChild? row12134Orientation.signs box12134_5_gram212_run0 0 0 3 10 (-65738790323292) false = box12134_5_gram212_left := by decide +kernel

private def box12134_5_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram212_run0 0 0 3 10 (-65738790323292) true).map Grid.toRows)
private def box12134_5_gram212_right : Option (Grid 12) := box12134_5_gram212_rightRows.map Grid.ofRows
private theorem box12134_5_gram212_right_eq : splitChild? row12134Orientation.signs box12134_5_gram212_run0 0 0 3 10 (-65738790323292) true = box12134_5_gram212_right := by decide +kernel

private def box12134_5_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram212_left.bind (run row12134Orientation.signs 4 0xa073708187a3a983))).map Grid.toRows)
private def box12134_5_gram213_run0 : Option (Grid 12) := box12134_5_gram213_run0Rows.map Grid.ofRows
private theorem box12134_5_gram213_run0_eq : (box12134_5_gram212_left.bind (run row12134Orientation.signs 4 0xa073708187a3a983)) = box12134_5_gram213_run0 := by decide +kernel

private theorem box12134_5_gram213_run : box12134_5_gram212_left.bind (run row12134Orientation.signs 4 0xa073708187a3a983) = box12134_5_gram213_run0 :=
  box12134_5_gram213_run0_eq

private def box12134_5_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram213_run0 0 0 9 10 (153013196450941) false).map Grid.toRows)
private def box12134_5_gram213_left : Option (Grid 12) := box12134_5_gram213_leftRows.map Grid.ofRows
private theorem box12134_5_gram213_left_eq : splitChild? row12134Orientation.signs box12134_5_gram213_run0 0 0 9 10 (153013196450941) false = box12134_5_gram213_left := by decide +kernel

private def box12134_5_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram213_run0 0 0 9 10 (153013196450941) true).map Grid.toRows)
private def box12134_5_gram213_right : Option (Grid 12) := box12134_5_gram213_rightRows.map Grid.ofRows
private theorem box12134_5_gram213_right_eq : splitChild? row12134Orientation.signs box12134_5_gram213_run0 0 0 9 10 (153013196450941) true = box12134_5_gram213_right := by decide +kernel

private theorem box12134_5_gram214_run : box12134_5_gram213_left.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram213_left :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram213_left

private def box12134_5_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram213_left 0 0 3 9 (182626880537307) false).map Grid.toRows)
private def box12134_5_gram214_left : Option (Grid 12) := box12134_5_gram214_leftRows.map Grid.ofRows
private theorem box12134_5_gram214_left_eq : splitChild? row12134Orientation.signs box12134_5_gram213_left 0 0 3 9 (182626880537307) false = box12134_5_gram214_left := by decide +kernel

private def box12134_5_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram213_left 0 0 3 9 (182626880537307) true).map Grid.toRows)
private def box12134_5_gram214_right : Option (Grid 12) := box12134_5_gram214_rightRows.map Grid.ofRows
private theorem box12134_5_gram214_right_eq : splitChild? row12134Orientation.signs box12134_5_gram213_left 0 0 3 9 (182626880537307) true = box12134_5_gram214_right := by decide +kernel

private def box12134_5_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram214_left.bind (run row12134Orientation.signs 12 0xa0944031439890a3a093a0737081847187a3a89381939031))).map Grid.toRows)
private def box12134_5_gram215_run0 : Option (Grid 12) := box12134_5_gram215_run0Rows.map Grid.ofRows
private theorem box12134_5_gram215_run0_eq : (box12134_5_gram214_left.bind (run row12134Orientation.signs 12 0xa0944031439890a3a093a0737081847187a3a89381939031)) = box12134_5_gram215_run0 := by decide +kernel

private theorem box12134_5_gram215_run : box12134_5_gram214_left.bind (run row12134Orientation.signs 12 0xa0944031439890a3a093a0737081847187a3a89381939031) = box12134_5_gram215_run0 :=
  box12134_5_gram215_run0_eq

def box12134_5_gram215 : Tree 12 := .close 12 0xa0944031439890a3a093a0737081847187a3a89381939031
private theorem box12134_5_gram215_checked : box12134_5_gram215.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram214_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram215_run (by decide +kernel)

private def box12134_5_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram214_right.bind (run row12134Orientation.signs 11 0x817387a1a8718731a810a19487a3a8938193a0939183))).map Grid.toRows)
private def box12134_5_gram216_run0 : Option (Grid 12) := box12134_5_gram216_run0Rows.map Grid.ofRows
private theorem box12134_5_gram216_run0_eq : (box12134_5_gram214_right.bind (run row12134Orientation.signs 11 0x817387a1a8718731a810a19487a3a8938193a0939183)) = box12134_5_gram216_run0 := by decide +kernel

private theorem box12134_5_gram216_run : box12134_5_gram214_right.bind (run row12134Orientation.signs 11 0x817387a1a8718731a810a19487a3a8938193a0939183) = box12134_5_gram216_run0 :=
  box12134_5_gram216_run0_eq

def box12134_5_gram216 : Tree 12 := .close 11 0x817387a1a8718731a810a19487a3a8938193a0939183
private theorem box12134_5_gram216_checked : box12134_5_gram216.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram214_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram216_run (by decide +kernel)

def box12134_5_gram214 : Tree 12 := .split 0 0x0 3 9 (182626880537307) box12134_5_gram215 box12134_5_gram216
private theorem box12134_5_gram214_checked : box12134_5_gram214.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram213_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram214_run box12134_5_gram214_left_eq box12134_5_gram214_right_eq box12134_5_gram215_checked box12134_5_gram216_checked

private def box12134_5_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram213_right.bind (run row12134Orientation.signs 14 0xa873a853875387a187919741973153a9539897a591a4a894a19491a3))).map Grid.toRows)
private def box12134_5_gram217_run0 : Option (Grid 12) := box12134_5_gram217_run0Rows.map Grid.ofRows
private theorem box12134_5_gram217_run0_eq : (box12134_5_gram213_right.bind (run row12134Orientation.signs 14 0xa873a853875387a187919741973153a9539897a591a4a894a19491a3)) = box12134_5_gram217_run0 := by decide +kernel

private theorem box12134_5_gram217_run : box12134_5_gram213_right.bind (run row12134Orientation.signs 14 0xa873a853875387a187919741973153a9539897a591a4a894a19491a3) = box12134_5_gram217_run0 :=
  box12134_5_gram217_run0_eq

def box12134_5_gram217 : Tree 12 := .close 14 0xa873a853875387a187919741973153a9539897a591a4a894a19491a3
private theorem box12134_5_gram217_checked : box12134_5_gram217.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram213_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram217_run (by decide +kernel)

def box12134_5_gram213 : Tree 12 := .split 4 0xa073708187a3a983 9 10 (153013196450941) box12134_5_gram214 box12134_5_gram217
private theorem box12134_5_gram213_checked : box12134_5_gram213.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram212_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram213_run box12134_5_gram213_left_eq box12134_5_gram213_right_eq box12134_5_gram214_checked box12134_5_gram217_checked

private def box12134_5_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram212_right.bind (run row12134Orientation.signs 2 0x87a3a073))).map Grid.toRows)
private def box12134_5_gram218_run0 : Option (Grid 12) := box12134_5_gram218_run0Rows.map Grid.ofRows
private theorem box12134_5_gram218_run0_eq : (box12134_5_gram212_right.bind (run row12134Orientation.signs 2 0x87a3a073)) = box12134_5_gram218_run0 := by decide +kernel

private theorem box12134_5_gram218_run : box12134_5_gram212_right.bind (run row12134Orientation.signs 2 0x87a3a073) = box12134_5_gram218_run0 :=
  box12134_5_gram218_run0_eq

private def box12134_5_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram218_run0 0 0 9 10 (156946393852400) false).map Grid.toRows)
private def box12134_5_gram218_left : Option (Grid 12) := box12134_5_gram218_leftRows.map Grid.ofRows
private theorem box12134_5_gram218_left_eq : splitChild? row12134Orientation.signs box12134_5_gram218_run0 0 0 9 10 (156946393852400) false = box12134_5_gram218_left := by decide +kernel

private def box12134_5_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram218_run0 0 0 9 10 (156946393852400) true).map Grid.toRows)
private def box12134_5_gram218_right : Option (Grid 12) := box12134_5_gram218_rightRows.map Grid.ofRows
private theorem box12134_5_gram218_right_eq : splitChild? row12134Orientation.signs box12134_5_gram218_run0 0 0 9 10 (156946393852400) true = box12134_5_gram218_right := by decide +kernel

private theorem box12134_5_gram219_run : box12134_5_gram218_left.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram218_left :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram218_left

private def box12134_5_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram218_left 0 0 3 9 (182626880537307) false).map Grid.toRows)
private def box12134_5_gram219_left : Option (Grid 12) := box12134_5_gram219_leftRows.map Grid.ofRows
private theorem box12134_5_gram219_left_eq : splitChild? row12134Orientation.signs box12134_5_gram218_left 0 0 3 9 (182626880537307) false = box12134_5_gram219_left := by decide +kernel

private def box12134_5_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram218_left 0 0 3 9 (182626880537307) true).map Grid.toRows)
private def box12134_5_gram219_right : Option (Grid 12) := box12134_5_gram219_rightRows.map Grid.ofRows
private theorem box12134_5_gram219_right_eq : splitChild? row12134Orientation.signs box12134_5_gram218_left 0 0 3 9 (182626880537307) true = box12134_5_gram219_right := by decide +kernel

private def box12134_5_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram219_left.bind (run row12134Orientation.signs 22 0xa0737081a031a320a031a094a093908190314031917481939783879143919741917497838731a19481939183))).map Grid.toRows)
private def box12134_5_gram220_run0 : Option (Grid 12) := box12134_5_gram220_run0Rows.map Grid.ofRows
private theorem box12134_5_gram220_run0_eq : (box12134_5_gram219_left.bind (run row12134Orientation.signs 22 0xa0737081a031a320a031a094a093908190314031917481939783879143919741917497838731a19481939183)) = box12134_5_gram220_run0 := by decide +kernel

private theorem box12134_5_gram220_run : box12134_5_gram219_left.bind (run row12134Orientation.signs 22 0xa0737081a031a320a031a094a093908190314031917481939783879143919741917497838731a19481939183) = box12134_5_gram220_run0 :=
  box12134_5_gram220_run0_eq

def box12134_5_gram220 : Tree 12 := .close 22 0xa0737081a031a320a031a094a093908190314031917481939783879143919741917497838731a19481939183
private theorem box12134_5_gram220_checked : box12134_5_gram220.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram219_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram220_run (by decide +kernel)

private def box12134_5_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram219_right.bind (run row12134Orientation.signs 17 0x30a1a031a130a081a041403143108193439140314398a19491749783918397419731))).map Grid.toRows)
private def box12134_5_gram221_run0 : Option (Grid 12) := box12134_5_gram221_run0Rows.map Grid.ofRows
private theorem box12134_5_gram221_run0_eq : (box12134_5_gram219_right.bind (run row12134Orientation.signs 17 0x30a1a031a130a081a041403143108193439140314398a19491749783918397419731)) = box12134_5_gram221_run0 := by decide +kernel

private theorem box12134_5_gram221_run : box12134_5_gram219_right.bind (run row12134Orientation.signs 17 0x30a1a031a130a081a041403143108193439140314398a19491749783918397419731) = box12134_5_gram221_run0 :=
  box12134_5_gram221_run0_eq

def box12134_5_gram221 : Tree 12 := .close 17 0x30a1a031a130a081a041403143108193439140314398a19491749783918397419731
private theorem box12134_5_gram221_checked : box12134_5_gram221.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram219_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram221_run (by decide +kernel)

def box12134_5_gram219 : Tree 12 := .split 0 0x0 3 9 (182626880537307) box12134_5_gram220 box12134_5_gram221
private theorem box12134_5_gram219_checked : box12134_5_gram219.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram218_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram219_run box12134_5_gram219_left_eq box12134_5_gram219_right_eq box12134_5_gram220_checked box12134_5_gram221_checked

private def box12134_5_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram218_right.bind (run row12134Orientation.signs 23 0xa3203210219772959174a081a871a0418731403175a997a5a895a19481a343919741973195baa8b991a4a19492a3))).map Grid.toRows)
private def box12134_5_gram222_run0 : Option (Grid 12) := box12134_5_gram222_run0Rows.map Grid.ofRows
private theorem box12134_5_gram222_run0_eq : (box12134_5_gram218_right.bind (run row12134Orientation.signs 23 0xa3203210219772959174a081a871a0418731403175a997a5a895a19481a343919741973195baa8b991a4a19492a3)) = box12134_5_gram222_run0 := by decide +kernel

private theorem box12134_5_gram222_run : box12134_5_gram218_right.bind (run row12134Orientation.signs 23 0xa3203210219772959174a081a871a0418731403175a997a5a895a19481a343919741973195baa8b991a4a19492a3) = box12134_5_gram222_run0 :=
  box12134_5_gram222_run0_eq

def box12134_5_gram222 : Tree 12 := .close 23 0xa3203210219772959174a081a871a0418731403175a997a5a895a19481a343919741973195baa8b991a4a19492a3
private theorem box12134_5_gram222_checked : box12134_5_gram222.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram218_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram222_run (by decide +kernel)

def box12134_5_gram218 : Tree 12 := .split 2 0x87a3a073 9 10 (156946393852400) box12134_5_gram219 box12134_5_gram222
private theorem box12134_5_gram218_checked : box12134_5_gram218.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram212_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram218_run box12134_5_gram218_left_eq box12134_5_gram218_right_eq box12134_5_gram219_checked box12134_5_gram222_checked

def box12134_5_gram212 : Tree 12 := .split 3 0x903181939183 3 10 (-65738790323292) box12134_5_gram213 box12134_5_gram218
private theorem box12134_5_gram212_checked : box12134_5_gram212.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram192_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram212_run box12134_5_gram212_left_eq box12134_5_gram212_right_eq box12134_5_gram213_checked box12134_5_gram218_checked

def box12134_5_gram192 : Tree 12 := .split 2 0x91a4a894 3 9 (159249262494504) box12134_5_gram193 box12134_5_gram212
theorem box12134_5_gram192_checked : box12134_5_gram192.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram138_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram192_run box12134_5_gram192_left_eq box12134_5_gram192_right_eq box12134_5_gram193_checked box12134_5_gram212_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
