module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.Bounds

/-! # Gram checks for row 12133 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_1_gram188_run : box12133_1_gram150_right.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram150_right :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram150_right

private def box12133_1_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram150_right 0 0 4 8 (93639293047800) false).map Grid.toRows)
private def box12133_1_gram188_left : Option (Grid 12) := box12133_1_gram188_leftRows.map Grid.ofRows
private theorem box12133_1_gram188_left_eq : splitChild? row12133Orientation.signs box12133_1_gram150_right 0 0 4 8 (93639293047800) false = box12133_1_gram188_left := by decide +kernel

private def box12133_1_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram150_right 0 0 4 8 (93639293047800) true).map Grid.toRows)
private def box12133_1_gram188_right : Option (Grid 12) := box12133_1_gram188_rightRows.map Grid.ofRows
private theorem box12133_1_gram188_right_eq : splitChild? row12133Orientation.signs box12133_1_gram150_right 0 0 4 8 (93639293047800) true = box12133_1_gram188_right := by decide +kernel

private def box12133_1_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram188_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_1_gram189_run0 : Option (Grid 12) := box12133_1_gram189_run0Rows.map Grid.ofRows
private theorem box12133_1_gram189_run0_eq : (box12133_1_gram188_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_1_gram189_run0 := by decide +kernel

private theorem box12133_1_gram189_run : box12133_1_gram188_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_1_gram189_run0 :=
  box12133_1_gram189_run0_eq

private def box12133_1_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram189_run0 0 0 1 10 (157065249771694) false).map Grid.toRows)
private def box12133_1_gram189_left : Option (Grid 12) := box12133_1_gram189_leftRows.map Grid.ofRows
private theorem box12133_1_gram189_left_eq : splitChild? row12133Orientation.signs box12133_1_gram189_run0 0 0 1 10 (157065249771694) false = box12133_1_gram189_left := by decide +kernel

private def box12133_1_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram189_run0 0 0 1 10 (157065249771694) true).map Grid.toRows)
private def box12133_1_gram189_right : Option (Grid 12) := box12133_1_gram189_rightRows.map Grid.ofRows
private theorem box12133_1_gram189_right_eq : splitChild? row12133Orientation.signs box12133_1_gram189_run0 0 0 1 10 (157065249771694) true = box12133_1_gram189_right := by decide +kernel

private theorem box12133_1_gram190_run : box12133_1_gram189_left.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram189_left :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram189_left

private def box12133_1_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram189_left 0 0 1 8 (158265958901298) false).map Grid.toRows)
private def box12133_1_gram190_left : Option (Grid 12) := box12133_1_gram190_leftRows.map Grid.ofRows
private theorem box12133_1_gram190_left_eq : splitChild? row12133Orientation.signs box12133_1_gram189_left 0 0 1 8 (158265958901298) false = box12133_1_gram190_left := by decide +kernel

private def box12133_1_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram189_left 0 0 1 8 (158265958901298) true).map Grid.toRows)
private def box12133_1_gram190_right : Option (Grid 12) := box12133_1_gram190_rightRows.map Grid.ofRows
private theorem box12133_1_gram190_right_eq : splitChild? row12133Orientation.signs box12133_1_gram189_left 0 0 1 8 (158265958901298) true = box12133_1_gram190_right := by decide +kernel

private theorem box12133_1_gram191_run : box12133_1_gram190_left.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram190_left :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram190_left

private def box12133_1_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram190_left 0 0 4 8 (54160013638720) false).map Grid.toRows)
private def box12133_1_gram191_left : Option (Grid 12) := box12133_1_gram191_leftRows.map Grid.ofRows
private theorem box12133_1_gram191_left_eq : splitChild? row12133Orientation.signs box12133_1_gram190_left 0 0 4 8 (54160013638720) false = box12133_1_gram191_left := by decide +kernel

private def box12133_1_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram190_left 0 0 4 8 (54160013638720) true).map Grid.toRows)
private def box12133_1_gram191_right : Option (Grid 12) := box12133_1_gram191_rightRows.map Grid.ofRows
private theorem box12133_1_gram191_right_eq : splitChild? row12133Orientation.signs box12133_1_gram190_left 0 0 4 8 (54160013638720) true = box12133_1_gram191_right := by decide +kernel

private def box12133_1_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram191_left.bind (run row12133Orientation.signs 2 0x90319184))).map Grid.toRows)
private def box12133_1_gram192_run0 : Option (Grid 12) := box12133_1_gram192_run0Rows.map Grid.ofRows
private theorem box12133_1_gram192_run0_eq : (box12133_1_gram191_left.bind (run row12133Orientation.signs 2 0x90319184)) = box12133_1_gram192_run0 := by decide +kernel

private theorem box12133_1_gram192_run : box12133_1_gram191_left.bind (run row12133Orientation.signs 2 0x90319184) = box12133_1_gram192_run0 :=
  box12133_1_gram192_run0_eq

private def box12133_1_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram192_run0 0 0 1 10 (133334497181351) false).map Grid.toRows)
private def box12133_1_gram192_left : Option (Grid 12) := box12133_1_gram192_leftRows.map Grid.ofRows
private theorem box12133_1_gram192_left_eq : splitChild? row12133Orientation.signs box12133_1_gram192_run0 0 0 1 10 (133334497181351) false = box12133_1_gram192_left := by decide +kernel

private def box12133_1_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram192_run0 0 0 1 10 (133334497181351) true).map Grid.toRows)
private def box12133_1_gram192_right : Option (Grid 12) := box12133_1_gram192_rightRows.map Grid.ofRows
private theorem box12133_1_gram192_right_eq : splitChild? row12133Orientation.signs box12133_1_gram192_run0 0 0 1 10 (133334497181351) true = box12133_1_gram192_right := by decide +kernel

private def box12133_1_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram192_left.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_1_gram193_run0 : Option (Grid 12) := box12133_1_gram193_run0Rows.map Grid.ofRows
private theorem box12133_1_gram193_run0_eq : (box12133_1_gram192_left.bind (run row12133Orientation.signs 1 0xa941)) = box12133_1_gram193_run0 := by decide +kernel

private theorem box12133_1_gram193_run : box12133_1_gram192_left.bind (run row12133Orientation.signs 1 0xa941) = box12133_1_gram193_run0 :=
  box12133_1_gram193_run0_eq

private def box12133_1_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram193_run0 0 0 1 8 (135135560875757) false).map Grid.toRows)
private def box12133_1_gram193_left : Option (Grid 12) := box12133_1_gram193_leftRows.map Grid.ofRows
private theorem box12133_1_gram193_left_eq : splitChild? row12133Orientation.signs box12133_1_gram193_run0 0 0 1 8 (135135560875757) false = box12133_1_gram193_left := by decide +kernel

private def box12133_1_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram193_run0 0 0 1 8 (135135560875757) true).map Grid.toRows)
private def box12133_1_gram193_right : Option (Grid 12) := box12133_1_gram193_rightRows.map Grid.ofRows
private theorem box12133_1_gram193_right_eq : splitChild? row12133Orientation.signs box12133_1_gram193_run0 0 0 1 8 (135135560875757) true = box12133_1_gram193_right := by decide +kernel

private def box12133_1_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram193_left.bind (run row12133Orientation.signs 9 0xb5805398b098509890849381908140818031))).map Grid.toRows)
private def box12133_1_gram194_run0 : Option (Grid 12) := box12133_1_gram194_run0Rows.map Grid.ofRows
private theorem box12133_1_gram194_run0_eq : (box12133_1_gram193_left.bind (run row12133Orientation.signs 9 0xb5805398b098509890849381908140818031)) = box12133_1_gram194_run0 := by decide +kernel

private theorem box12133_1_gram194_run : box12133_1_gram193_left.bind (run row12133Orientation.signs 9 0xb5805398b098509890849381908140818031) = box12133_1_gram194_run0 :=
  box12133_1_gram194_run0_eq

private def box12133_1_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram194_run0 0 0 4 8 (34420373934180) false).map Grid.toRows)
private def box12133_1_gram194_left : Option (Grid 12) := box12133_1_gram194_leftRows.map Grid.ofRows
private theorem box12133_1_gram194_left_eq : splitChild? row12133Orientation.signs box12133_1_gram194_run0 0 0 4 8 (34420373934180) false = box12133_1_gram194_left := by decide +kernel

private def box12133_1_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram194_run0 0 0 4 8 (34420373934180) true).map Grid.toRows)
private def box12133_1_gram194_right : Option (Grid 12) := box12133_1_gram194_rightRows.map Grid.ofRows
private theorem box12133_1_gram194_right_eq : splitChild? row12133Orientation.signs box12133_1_gram194_run0 0 0 4 8 (34420373934180) true = box12133_1_gram194_right := by decide +kernel

private def box12133_1_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram194_left.bind (run row12133Orientation.signs 16 0xb05250a1b581a041b23151a9b398b198b09851a4938491849084548343814081))).map Grid.toRows)
private def box12133_1_gram195_run0 : Option (Grid 12) := box12133_1_gram195_run0Rows.map Grid.ofRows
private theorem box12133_1_gram195_run0_eq : (box12133_1_gram194_left.bind (run row12133Orientation.signs 16 0xb05250a1b581a041b23151a9b398b198b09851a4938491849084548343814081)) = box12133_1_gram195_run0 := by decide +kernel

private theorem box12133_1_gram195_run : box12133_1_gram194_left.bind (run row12133Orientation.signs 16 0xb05250a1b581a041b23151a9b398b198b09851a4938491849084548343814081) = box12133_1_gram195_run0 :=
  box12133_1_gram195_run0_eq

def box12133_1_gram195 : Tree 12 := .close 16 0xb05250a1b581a041b23151a9b398b198b09851a4938491849084548343814081
private theorem box12133_1_gram195_checked : box12133_1_gram195.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram194_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram195_run (by decide +kernel)

private def box12133_1_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram194_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_1_gram196_run0 : Option (Grid 12) := box12133_1_gram196_run0Rows.map Grid.ofRows
private theorem box12133_1_gram196_run0_eq : (box12133_1_gram194_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_1_gram196_run0 := by decide +kernel

private theorem box12133_1_gram196_run : box12133_1_gram194_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_1_gram196_run0 :=
  box12133_1_gram196_run0_eq

def box12133_1_gram196 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_1_gram196_checked : box12133_1_gram196.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram194_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram196_run (by decide +kernel)

def box12133_1_gram194 : Tree 12 := .split 9 0xb5805398b098509890849381908140818031 4 8 (34420373934180) box12133_1_gram195 box12133_1_gram196
private theorem box12133_1_gram194_checked : box12133_1_gram194.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram193_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram194_run box12133_1_gram194_left_eq box12133_1_gram194_right_eq box12133_1_gram195_checked box12133_1_gram196_checked

private def box12133_1_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram193_right.bind (run row12133Orientation.signs 7 0x805151a951a45483539893814381))).map Grid.toRows)
private def box12133_1_gram197_run0 : Option (Grid 12) := box12133_1_gram197_run0Rows.map Grid.ofRows
private theorem box12133_1_gram197_run0_eq : (box12133_1_gram193_right.bind (run row12133Orientation.signs 7 0x805151a951a45483539893814381)) = box12133_1_gram197_run0 := by decide +kernel

private theorem box12133_1_gram197_run : box12133_1_gram193_right.bind (run row12133Orientation.signs 7 0x805151a951a45483539893814381) = box12133_1_gram197_run0 :=
  box12133_1_gram197_run0_eq

def box12133_1_gram197 : Tree 12 := .close 7 0x805151a951a45483539893814381
private theorem box12133_1_gram197_checked : box12133_1_gram197.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram193_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram197_run (by decide +kernel)

def box12133_1_gram193 : Tree 12 := .split 1 0xa941 1 8 (135135560875757) box12133_1_gram194 box12133_1_gram197
private theorem box12133_1_gram193_checked : box12133_1_gram193.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram192_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram193_run box12133_1_gram193_left_eq box12133_1_gram193_right_eq box12133_1_gram194_checked box12133_1_gram197_checked

private def box12133_1_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram192_right.bind (run row12133Orientation.signs 10 0x509890315398938493814381a894a941519891a4))).map Grid.toRows)
private def box12133_1_gram198_run0 : Option (Grid 12) := box12133_1_gram198_run0Rows.map Grid.ofRows
private theorem box12133_1_gram198_run0_eq : (box12133_1_gram192_right.bind (run row12133Orientation.signs 10 0x509890315398938493814381a894a941519891a4)) = box12133_1_gram198_run0 := by decide +kernel

private theorem box12133_1_gram198_run : box12133_1_gram192_right.bind (run row12133Orientation.signs 10 0x509890315398938493814381a894a941519891a4) = box12133_1_gram198_run0 :=
  box12133_1_gram198_run0_eq

private def box12133_1_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram198_run0 0 0 1 8 (134867009770795) false).map Grid.toRows)
private def box12133_1_gram198_left : Option (Grid 12) := box12133_1_gram198_leftRows.map Grid.ofRows
private theorem box12133_1_gram198_left_eq : splitChild? row12133Orientation.signs box12133_1_gram198_run0 0 0 1 8 (134867009770795) false = box12133_1_gram198_left := by decide +kernel

private def box12133_1_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram198_run0 0 0 1 8 (134867009770795) true).map Grid.toRows)
private def box12133_1_gram198_right : Option (Grid 12) := box12133_1_gram198_rightRows.map Grid.ofRows
private theorem box12133_1_gram198_right_eq : splitChild? row12133Orientation.signs box12133_1_gram198_run0 0 0 1 8 (134867009770795) true = box12133_1_gram198_right := by decide +kernel

private def box12133_1_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram198_left.bind (run row12133Orientation.signs 9 0xa1545483518354a153a951a4a39193814381))).map Grid.toRows)
private def box12133_1_gram199_run0 : Option (Grid 12) := box12133_1_gram199_run0Rows.map Grid.ofRows
private theorem box12133_1_gram199_run0_eq : (box12133_1_gram198_left.bind (run row12133Orientation.signs 9 0xa1545483518354a153a951a4a39193814381)) = box12133_1_gram199_run0 := by decide +kernel

private theorem box12133_1_gram199_run : box12133_1_gram198_left.bind (run row12133Orientation.signs 9 0xa1545483518354a153a951a4a39193814381) = box12133_1_gram199_run0 :=
  box12133_1_gram199_run0_eq

def box12133_1_gram199 : Tree 12 := .close 9 0xa1545483518354a153a951a4a39193814381
private theorem box12133_1_gram199_checked : box12133_1_gram199.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram198_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram199_run (by decide +kernel)

private def box12133_1_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram198_right.bind (run row12133Orientation.signs 17 0xa051503153a951a95198a09551a4a194918490845483a39193814381a08140818031))).map Grid.toRows)
private def box12133_1_gram200_run0 : Option (Grid 12) := box12133_1_gram200_run0Rows.map Grid.ofRows
private theorem box12133_1_gram200_run0_eq : (box12133_1_gram198_right.bind (run row12133Orientation.signs 17 0xa051503153a951a95198a09551a4a194918490845483a39193814381a08140818031)) = box12133_1_gram200_run0 := by decide +kernel

private theorem box12133_1_gram200_run : box12133_1_gram198_right.bind (run row12133Orientation.signs 17 0xa051503153a951a95198a09551a4a194918490845483a39193814381a08140818031) = box12133_1_gram200_run0 :=
  box12133_1_gram200_run0_eq

def box12133_1_gram200 : Tree 12 := .close 17 0xa051503153a951a95198a09551a4a194918490845483a39193814381a08140818031
private theorem box12133_1_gram200_checked : box12133_1_gram200.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram198_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram200_run (by decide +kernel)

def box12133_1_gram198 : Tree 12 := .split 10 0x509890315398938493814381a894a941519891a4 1 8 (134867009770795) box12133_1_gram199 box12133_1_gram200
private theorem box12133_1_gram198_checked : box12133_1_gram198.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram192_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram198_run box12133_1_gram198_left_eq box12133_1_gram198_right_eq box12133_1_gram199_checked box12133_1_gram200_checked

def box12133_1_gram192 : Tree 12 := .split 2 0x90319184 1 10 (133334497181351) box12133_1_gram193 box12133_1_gram198
private theorem box12133_1_gram192_checked : box12133_1_gram192.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram191_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram192_run box12133_1_gram192_left_eq box12133_1_gram192_right_eq box12133_1_gram193_checked box12133_1_gram198_checked

private def box12133_1_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram191_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081))).map Grid.toRows)
private def box12133_1_gram201_run0 : Option (Grid 12) := box12133_1_gram201_run0Rows.map Grid.ofRows
private theorem box12133_1_gram201_run0_eq : (box12133_1_gram191_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081)) = box12133_1_gram201_run0 := by decide +kernel

private theorem box12133_1_gram201_run : box12133_1_gram191_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081) = box12133_1_gram201_run0 :=
  box12133_1_gram201_run0_eq

private def box12133_1_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram201_run0 0 0 1 10 (133334497181351) false).map Grid.toRows)
private def box12133_1_gram201_left : Option (Grid 12) := box12133_1_gram201_leftRows.map Grid.ofRows
private theorem box12133_1_gram201_left_eq : splitChild? row12133Orientation.signs box12133_1_gram201_run0 0 0 1 10 (133334497181351) false = box12133_1_gram201_left := by decide +kernel

private def box12133_1_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram201_run0 0 0 1 10 (133334497181351) true).map Grid.toRows)
private def box12133_1_gram201_right : Option (Grid 12) := box12133_1_gram201_rightRows.map Grid.ofRows
private theorem box12133_1_gram201_right_eq : splitChild? row12133Orientation.signs box12133_1_gram201_run0 0 0 1 10 (133334497181351) true = box12133_1_gram201_right := by decide +kernel

private def box12133_1_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram201_left.bind (run row12133Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box12133_1_gram202_run0 : Option (Grid 12) := box12133_1_gram202_run0Rows.map Grid.ofRows
private theorem box12133_1_gram202_run0_eq : (box12133_1_gram201_left.bind (run row12133Orientation.signs 1 0xb1a4)) = box12133_1_gram202_run0 := by decide +kernel

private theorem box12133_1_gram202_run : box12133_1_gram201_left.bind (run row12133Orientation.signs 1 0xb1a4) = box12133_1_gram202_run0 :=
  box12133_1_gram202_run0_eq

private def box12133_1_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram202_run0 0 0 1 8 (135135560875757) false).map Grid.toRows)
private def box12133_1_gram202_left : Option (Grid 12) := box12133_1_gram202_leftRows.map Grid.ofRows
private theorem box12133_1_gram202_left_eq : splitChild? row12133Orientation.signs box12133_1_gram202_run0 0 0 1 8 (135135560875757) false = box12133_1_gram202_left := by decide +kernel

private def box12133_1_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram202_run0 0 0 1 8 (135135560875757) true).map Grid.toRows)
private def box12133_1_gram202_right : Option (Grid 12) := box12133_1_gram202_rightRows.map Grid.ofRows
private theorem box12133_1_gram202_right_eq : splitChild? row12133Orientation.signs box12133_1_gram202_run0 0 0 1 8 (135135560875757) true = box12133_1_gram202_right := by decide +kernel

private def box12133_1_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram202_left.bind (run row12133Orientation.signs 22 0xa2b1b2a1a251ba4151a991b851b8b19891a5b1a451a454b8ba85a941b5805198ba849184b0844081a8418031))).map Grid.toRows)
private def box12133_1_gram203_run0 : Option (Grid 12) := box12133_1_gram203_run0Rows.map Grid.ofRows
private theorem box12133_1_gram203_run0_eq : (box12133_1_gram202_left.bind (run row12133Orientation.signs 22 0xa2b1b2a1a251ba4151a991b851b8b19891a5b1a451a454b8ba85a941b5805198ba849184b0844081a8418031)) = box12133_1_gram203_run0 := by decide +kernel

private theorem box12133_1_gram203_run : box12133_1_gram202_left.bind (run row12133Orientation.signs 22 0xa2b1b2a1a251ba4151a991b851b8b19891a5b1a451a454b8ba85a941b5805198ba849184b0844081a8418031) = box12133_1_gram203_run0 :=
  box12133_1_gram203_run0_eq

def box12133_1_gram203 : Tree 12 := .close 22 0xa2b1b2a1a251ba4151a991b851b8b19891a5b1a451a454b8ba85a941b5805198ba849184b0844081a8418031
private theorem box12133_1_gram203_checked : box12133_1_gram203.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram202_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram203_run (by decide +kernel)

private def box12133_1_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram202_right.bind (run row12133Orientation.signs 14 0xba85a8b1b5a1ba41ba85b1a4b580b198ba859184b084ba81a8418031))).map Grid.toRows)
private def box12133_1_gram204_run0 : Option (Grid 12) := box12133_1_gram204_run0Rows.map Grid.ofRows
private theorem box12133_1_gram204_run0_eq : (box12133_1_gram202_right.bind (run row12133Orientation.signs 14 0xba85a8b1b5a1ba41ba85b1a4b580b198ba859184b084ba81a8418031)) = box12133_1_gram204_run0 := by decide +kernel

private theorem box12133_1_gram204_run : box12133_1_gram202_right.bind (run row12133Orientation.signs 14 0xba85a8b1b5a1ba41ba85b1a4b580b198ba859184b084ba81a8418031) = box12133_1_gram204_run0 :=
  box12133_1_gram204_run0_eq

def box12133_1_gram204 : Tree 12 := .close 14 0xba85a8b1b5a1ba41ba85b1a4b580b198ba859184b084ba81a8418031
private theorem box12133_1_gram204_checked : box12133_1_gram204.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram202_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram204_run (by decide +kernel)

def box12133_1_gram202 : Tree 12 := .split 1 0xb1a4 1 8 (135135560875757) box12133_1_gram203 box12133_1_gram204
private theorem box12133_1_gram202_checked : box12133_1_gram202.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram201_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram202_run box12133_1_gram202_left_eq box12133_1_gram202_right_eq box12133_1_gram203_checked box12133_1_gram204_checked

private def box12133_1_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram201_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841))).map Grid.toRows)
private def box12133_1_gram205_run0 : Option (Grid 12) := box12133_1_gram205_run0Rows.map Grid.ofRows
private theorem box12133_1_gram205_run0_eq : (box12133_1_gram201_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841)) = box12133_1_gram205_run0 := by decide +kernel

private theorem box12133_1_gram205_run : box12133_1_gram201_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841) = box12133_1_gram205_run0 :=
  box12133_1_gram205_run0_eq

def box12133_1_gram205 : Tree 12 := .close 9 0x108551a454b8b581b1a4ba8551a4ba84a841
private theorem box12133_1_gram205_checked : box12133_1_gram205.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram201_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram205_run (by decide +kernel)

def box12133_1_gram201 : Tree 12 := .split 4 0xb580b084b4984081 1 10 (133334497181351) box12133_1_gram202 box12133_1_gram205
private theorem box12133_1_gram201_checked : box12133_1_gram201.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram191_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram201_run box12133_1_gram201_left_eq box12133_1_gram201_right_eq box12133_1_gram202_checked box12133_1_gram205_checked

def box12133_1_gram191 : Tree 12 := .split 0 0x0 4 8 (54160013638720) box12133_1_gram192 box12133_1_gram201
private theorem box12133_1_gram191_checked : box12133_1_gram191.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram190_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram191_run box12133_1_gram191_left_eq box12133_1_gram191_right_eq box12133_1_gram192_checked box12133_1_gram201_checked

private def box12133_1_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram190_right.bind (run row12133Orientation.signs 4 0xa941918484318031))).map Grid.toRows)
private def box12133_1_gram206_run0 : Option (Grid 12) := box12133_1_gram206_run0Rows.map Grid.ofRows
private theorem box12133_1_gram206_run0_eq : (box12133_1_gram190_right.bind (run row12133Orientation.signs 4 0xa941918484318031)) = box12133_1_gram206_run0 := by decide +kernel

private theorem box12133_1_gram206_run : box12133_1_gram190_right.bind (run row12133Orientation.signs 4 0xa941918484318031) = box12133_1_gram206_run0 :=
  box12133_1_gram206_run0_eq

private def box12133_1_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram206_run0 0 0 4 8 (58986262868299) false).map Grid.toRows)
private def box12133_1_gram206_left : Option (Grid 12) := box12133_1_gram206_leftRows.map Grid.ofRows
private theorem box12133_1_gram206_left_eq : splitChild? row12133Orientation.signs box12133_1_gram206_run0 0 0 4 8 (58986262868299) false = box12133_1_gram206_left := by decide +kernel

private def box12133_1_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram206_run0 0 0 4 8 (58986262868299) true).map Grid.toRows)
private def box12133_1_gram206_right : Option (Grid 12) := box12133_1_gram206_rightRows.map Grid.ofRows
private theorem box12133_1_gram206_right_eq : splitChild? row12133Orientation.signs box12133_1_gram206_run0 0 0 4 8 (58986262868299) true = box12133_1_gram206_right := by decide +kernel

private def box12133_1_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram206_left.bind (run row12133Orientation.signs 17 0xa154548343b154a153a951a95398a3919381a941b498b1985198a194918481434381))).map Grid.toRows)
private def box12133_1_gram207_run0 : Option (Grid 12) := box12133_1_gram207_run0Rows.map Grid.ofRows
private theorem box12133_1_gram207_run0_eq : (box12133_1_gram206_left.bind (run row12133Orientation.signs 17 0xa154548343b154a153a951a95398a3919381a941b498b1985198a194918481434381)) = box12133_1_gram207_run0 := by decide +kernel

private theorem box12133_1_gram207_run : box12133_1_gram206_left.bind (run row12133Orientation.signs 17 0xa154548343b154a153a951a95398a3919381a941b498b1985198a194918481434381) = box12133_1_gram207_run0 :=
  box12133_1_gram207_run0_eq

def box12133_1_gram207 : Tree 12 := .close 17 0xa154548343b154a153a951a95398a3919381a941b498b1985198a194918481434381
private theorem box12133_1_gram207_checked : box12133_1_gram207.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram206_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram207_run (by decide +kernel)

private def box12133_1_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram206_right.bind (run row12133Orientation.signs 10 0xb580b084403143b1b38443b1ba84b498b1989184))).map Grid.toRows)
private def box12133_1_gram208_run0 : Option (Grid 12) := box12133_1_gram208_run0Rows.map Grid.ofRows
private theorem box12133_1_gram208_run0_eq : (box12133_1_gram206_right.bind (run row12133Orientation.signs 10 0xb580b084403143b1b38443b1ba84b498b1989184)) = box12133_1_gram208_run0 := by decide +kernel

private theorem box12133_1_gram208_run : box12133_1_gram206_right.bind (run row12133Orientation.signs 10 0xb580b084403143b1b38443b1ba84b498b1989184) = box12133_1_gram208_run0 :=
  box12133_1_gram208_run0_eq

private def box12133_1_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram208_run0 0 0 1 10 (133334497181351) false).map Grid.toRows)
private def box12133_1_gram208_left : Option (Grid 12) := box12133_1_gram208_leftRows.map Grid.ofRows
private theorem box12133_1_gram208_left_eq : splitChild? row12133Orientation.signs box12133_1_gram208_run0 0 0 1 10 (133334497181351) false = box12133_1_gram208_left := by decide +kernel

private def box12133_1_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram208_run0 0 0 1 10 (133334497181351) true).map Grid.toRows)
private def box12133_1_gram208_right : Option (Grid 12) := box12133_1_gram208_rightRows.map Grid.ofRows
private theorem box12133_1_gram208_right_eq : splitChild? row12133Orientation.signs box12133_1_gram208_run0 0 0 1 10 (133334497181351) true = box12133_1_gram208_right := by decide +kernel

private def box12133_1_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram208_left.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_1_gram209_run0 : Option (Grid 12) := box12133_1_gram209_run0Rows.map Grid.ofRows
private theorem box12133_1_gram209_run0_eq : (box12133_1_gram208_left.bind (run row12133Orientation.signs 1 0xa941)) = box12133_1_gram209_run0 := by decide +kernel

private theorem box12133_1_gram209_run : box12133_1_gram208_left.bind (run row12133Orientation.signs 1 0xa941) = box12133_1_gram209_run0 :=
  box12133_1_gram209_run0_eq

private def box12133_1_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram209_run0 0 0 1 8 (181396356926838) false).map Grid.toRows)
private def box12133_1_gram209_left : Option (Grid 12) := box12133_1_gram209_leftRows.map Grid.ofRows
private theorem box12133_1_gram209_left_eq : splitChild? row12133Orientation.signs box12133_1_gram209_run0 0 0 1 8 (181396356926838) false = box12133_1_gram209_left := by decide +kernel

private def box12133_1_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram209_run0 0 0 1 8 (181396356926838) true).map Grid.toRows)
private def box12133_1_gram209_right : Option (Grid 12) := box12133_1_gram209_rightRows.map Grid.ofRows
private theorem box12133_1_gram209_right_eq : splitChild? row12133Orientation.signs box12133_1_gram209_run0 0 0 1 8 (181396356926838) true = box12133_1_gram209_right := by decide +kernel

private def box12133_1_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram209_left.bind (run row12133Orientation.signs 14 0xa1b991b8b198ba85a8b481b4b1a4ba41b580b198ba85b084a8418031))).map Grid.toRows)
private def box12133_1_gram210_run0 : Option (Grid 12) := box12133_1_gram210_run0Rows.map Grid.ofRows
private theorem box12133_1_gram210_run0_eq : (box12133_1_gram209_left.bind (run row12133Orientation.signs 14 0xa1b991b8b198ba85a8b481b4b1a4ba41b580b198ba85b084a8418031)) = box12133_1_gram210_run0 := by decide +kernel

private theorem box12133_1_gram210_run : box12133_1_gram209_left.bind (run row12133Orientation.signs 14 0xa1b991b8b198ba85a8b481b4b1a4ba41b580b198ba85b084a8418031) = box12133_1_gram210_run0 :=
  box12133_1_gram210_run0_eq

def box12133_1_gram210 : Tree 12 := .close 14 0xa1b991b8b198ba85a8b481b4b1a4ba41b580b198ba85b084a8418031
private theorem box12133_1_gram210_checked : box12133_1_gram210.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram209_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram210_run (by decide +kernel)

private def box12133_1_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram209_right.bind (run row12133Orientation.signs 7 0x51a4519454b154a151a9b1985198))).map Grid.toRows)
private def box12133_1_gram211_run0 : Option (Grid 12) := box12133_1_gram211_run0Rows.map Grid.ofRows
private theorem box12133_1_gram211_run0_eq : (box12133_1_gram209_right.bind (run row12133Orientation.signs 7 0x51a4519454b154a151a9b1985198)) = box12133_1_gram211_run0 := by decide +kernel

private theorem box12133_1_gram211_run : box12133_1_gram209_right.bind (run row12133Orientation.signs 7 0x51a4519454b154a151a9b1985198) = box12133_1_gram211_run0 :=
  box12133_1_gram211_run0_eq

def box12133_1_gram211 : Tree 12 := .close 7 0x51a4519454b154a151a9b1985198
private theorem box12133_1_gram211_checked : box12133_1_gram211.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram209_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram211_run (by decide +kernel)

def box12133_1_gram209 : Tree 12 := .split 1 0xa941 1 8 (181396356926838) box12133_1_gram210 box12133_1_gram211
private theorem box12133_1_gram209_checked : box12133_1_gram209.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram208_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram209_run box12133_1_gram209_left_eq box12133_1_gram209_right_eq box12133_1_gram210_checked box12133_1_gram211_checked

private def box12133_1_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram208_right.bind (run row12133Orientation.signs 7 0x915454a151a9519891a451a4a941))).map Grid.toRows)
private def box12133_1_gram212_run0 : Option (Grid 12) := box12133_1_gram212_run0Rows.map Grid.ofRows
private theorem box12133_1_gram212_run0_eq : (box12133_1_gram208_right.bind (run row12133Orientation.signs 7 0x915454a151a9519891a451a4a941)) = box12133_1_gram212_run0 := by decide +kernel

private theorem box12133_1_gram212_run : box12133_1_gram208_right.bind (run row12133Orientation.signs 7 0x915454a151a9519891a451a4a941) = box12133_1_gram212_run0 :=
  box12133_1_gram212_run0_eq

def box12133_1_gram212 : Tree 12 := .close 7 0x915454a151a9519891a451a4a941
private theorem box12133_1_gram212_checked : box12133_1_gram212.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram208_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram212_run (by decide +kernel)

def box12133_1_gram208 : Tree 12 := .split 10 0xb580b084403143b1b38443b1ba84b498b1989184 1 10 (133334497181351) box12133_1_gram209 box12133_1_gram212
private theorem box12133_1_gram208_checked : box12133_1_gram208.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram206_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram208_run box12133_1_gram208_left_eq box12133_1_gram208_right_eq box12133_1_gram209_checked box12133_1_gram212_checked

def box12133_1_gram206 : Tree 12 := .split 4 0xa941918484318031 4 8 (58986262868299) box12133_1_gram207 box12133_1_gram208
private theorem box12133_1_gram206_checked : box12133_1_gram206.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram190_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram206_run box12133_1_gram206_left_eq box12133_1_gram206_right_eq box12133_1_gram207_checked box12133_1_gram208_checked

def box12133_1_gram190 : Tree 12 := .split 0 0x0 1 8 (158265958901298) box12133_1_gram191 box12133_1_gram206
private theorem box12133_1_gram190_checked : box12133_1_gram190.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram189_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram190_run box12133_1_gram190_left_eq box12133_1_gram190_right_eq box12133_1_gram191_checked box12133_1_gram206_checked

private def box12133_1_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram189_right.bind (run row12133Orientation.signs 3 0x91a451a4a941))).map Grid.toRows)
private def box12133_1_gram213_run0 : Option (Grid 12) := box12133_1_gram213_run0Rows.map Grid.ofRows
private theorem box12133_1_gram213_run0_eq : (box12133_1_gram189_right.bind (run row12133Orientation.signs 3 0x91a451a4a941)) = box12133_1_gram213_run0 := by decide +kernel

private theorem box12133_1_gram213_run : box12133_1_gram189_right.bind (run row12133Orientation.signs 3 0x91a451a4a941) = box12133_1_gram213_run0 :=
  box12133_1_gram213_run0_eq

private def box12133_1_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram213_run0 0 0 4 8 (54160013638720) false).map Grid.toRows)
private def box12133_1_gram213_left : Option (Grid 12) := box12133_1_gram213_leftRows.map Grid.ofRows
private theorem box12133_1_gram213_left_eq : splitChild? row12133Orientation.signs box12133_1_gram213_run0 0 0 4 8 (54160013638720) false = box12133_1_gram213_left := by decide +kernel

private def box12133_1_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram213_run0 0 0 4 8 (54160013638720) true).map Grid.toRows)
private def box12133_1_gram213_right : Option (Grid 12) := box12133_1_gram213_rightRows.map Grid.ofRows
private theorem box12133_1_gram213_right_eq : splitChild? row12133Orientation.signs box12133_1_gram213_run0 0 0 4 8 (54160013638720) true = box12133_1_gram213_right := by decide +kernel

private def box12133_1_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram213_left.bind (run row12133Orientation.signs 6 0x519454a154915198a1949184))).map Grid.toRows)
private def box12133_1_gram214_run0 : Option (Grid 12) := box12133_1_gram214_run0Rows.map Grid.ofRows
private theorem box12133_1_gram214_run0_eq : (box12133_1_gram213_left.bind (run row12133Orientation.signs 6 0x519454a154915198a1949184)) = box12133_1_gram214_run0 := by decide +kernel

private theorem box12133_1_gram214_run : box12133_1_gram213_left.bind (run row12133Orientation.signs 6 0x519454a154915198a1949184) = box12133_1_gram214_run0 :=
  box12133_1_gram214_run0_eq

def box12133_1_gram214 : Tree 12 := .close 6 0x519454a154915198a1949184
private theorem box12133_1_gram214_checked : box12133_1_gram214.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram213_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram214_run (by decide +kernel)

private def box12133_1_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram213_right.bind (run row12133Orientation.signs 4 0x91a4b194a941b498))).map Grid.toRows)
private def box12133_1_gram215_run0 : Option (Grid 12) := box12133_1_gram215_run0Rows.map Grid.ofRows
private theorem box12133_1_gram215_run0_eq : (box12133_1_gram213_right.bind (run row12133Orientation.signs 4 0x91a4b194a941b498)) = box12133_1_gram215_run0 := by decide +kernel

private theorem box12133_1_gram215_run : box12133_1_gram213_right.bind (run row12133Orientation.signs 4 0x91a4b194a941b498) = box12133_1_gram215_run0 :=
  box12133_1_gram215_run0_eq

private def box12133_1_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram215_run0 0 0 1 8 (150185109450883) false).map Grid.toRows)
private def box12133_1_gram215_left : Option (Grid 12) := box12133_1_gram215_leftRows.map Grid.ofRows
private theorem box12133_1_gram215_left_eq : splitChild? row12133Orientation.signs box12133_1_gram215_run0 0 0 1 8 (150185109450883) false = box12133_1_gram215_left := by decide +kernel

private def box12133_1_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram215_run0 0 0 1 8 (150185109450883) true).map Grid.toRows)
private def box12133_1_gram215_right : Option (Grid 12) := box12133_1_gram215_rightRows.map Grid.ofRows
private theorem box12133_1_gram215_right_eq : splitChild? row12133Orientation.signs box12133_1_gram215_run0 0 0 1 8 (150185109450883) true = box12133_1_gram215_right := by decide +kernel

private def box12133_1_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram215_left.bind (run row12133Orientation.signs 5 0x51a454b85198b581b198))).map Grid.toRows)
private def box12133_1_gram216_run0 : Option (Grid 12) := box12133_1_gram216_run0Rows.map Grid.ofRows
private theorem box12133_1_gram216_run0_eq : (box12133_1_gram215_left.bind (run row12133Orientation.signs 5 0x51a454b85198b581b198)) = box12133_1_gram216_run0 := by decide +kernel

private theorem box12133_1_gram216_run : box12133_1_gram215_left.bind (run row12133Orientation.signs 5 0x51a454b85198b581b198) = box12133_1_gram216_run0 :=
  box12133_1_gram216_run0_eq

def box12133_1_gram216 : Tree 12 := .close 5 0x51a454b85198b581b198
private theorem box12133_1_gram216_checked : box12133_1_gram216.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram215_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram216_run (by decide +kernel)

private def box12133_1_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram215_right.bind (run row12133Orientation.signs 7 0xa15454a154b85198a1949184b581))).map Grid.toRows)
private def box12133_1_gram217_run0 : Option (Grid 12) := box12133_1_gram217_run0Rows.map Grid.ofRows
private theorem box12133_1_gram217_run0_eq : (box12133_1_gram215_right.bind (run row12133Orientation.signs 7 0xa15454a154b85198a1949184b581)) = box12133_1_gram217_run0 := by decide +kernel

private theorem box12133_1_gram217_run : box12133_1_gram215_right.bind (run row12133Orientation.signs 7 0xa15454a154b85198a1949184b581) = box12133_1_gram217_run0 :=
  box12133_1_gram217_run0_eq

def box12133_1_gram217 : Tree 12 := .close 7 0xa15454a154b85198a1949184b581
private theorem box12133_1_gram217_checked : box12133_1_gram217.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram215_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram217_run (by decide +kernel)

def box12133_1_gram215 : Tree 12 := .split 4 0x91a4b194a941b498 1 8 (150185109450883) box12133_1_gram216 box12133_1_gram217
private theorem box12133_1_gram215_checked : box12133_1_gram215.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram213_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram215_run box12133_1_gram215_left_eq box12133_1_gram215_right_eq box12133_1_gram216_checked box12133_1_gram217_checked

def box12133_1_gram213 : Tree 12 := .split 3 0x91a451a4a941 4 8 (54160013638720) box12133_1_gram214 box12133_1_gram215
private theorem box12133_1_gram213_checked : box12133_1_gram213.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram189_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram213_run box12133_1_gram213_left_eq box12133_1_gram213_right_eq box12133_1_gram214_checked box12133_1_gram215_checked

def box12133_1_gram189 : Tree 12 := .split 1 0x9184 1 10 (157065249771694) box12133_1_gram190 box12133_1_gram213
private theorem box12133_1_gram189_checked : box12133_1_gram189.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram188_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram189_run box12133_1_gram189_left_eq box12133_1_gram189_right_eq box12133_1_gram190_checked box12133_1_gram213_checked

private def box12133_1_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram188_right.bind (run row12133Orientation.signs 32 0xb4324251325142b651a4a1545183b24354b8b498539864a742b6b3849384b59374b143b184b964b9b4985398b784b3849384b18443b184b9b498b194b384b184438184b9b49884b9b49884b9b498))).map Grid.toRows)
private def box12133_1_gram218_run0 : Option (Grid 12) := box12133_1_gram218_run0Rows.map Grid.ofRows
private theorem box12133_1_gram218_run0_eq : (box12133_1_gram188_right.bind (run row12133Orientation.signs 32 0xb4324251325142b651a4a1545183b24354b8b498539864a742b6b3849384b59374b143b184b964b9b4985398b784b3849384b18443b184b9b498b194b384b184438184b9b49884b9b49884b9b498)) = box12133_1_gram218_run0 := by decide +kernel

private def box12133_1_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram218_run0.bind (run row12133Orientation.signs 7 0xb4324251325142b651a4a1545183))).map Grid.toRows)
private def box12133_1_gram218_run32 : Option (Grid 12) := box12133_1_gram218_run32Rows.map Grid.ofRows
private theorem box12133_1_gram218_run32_eq : (box12133_1_gram218_run0.bind (run row12133Orientation.signs 7 0xb4324251325142b651a4a1545183)) = box12133_1_gram218_run32 := by decide +kernel

private theorem box12133_1_gram218_run : box12133_1_gram188_right.bind (run row12133Orientation.signs 39 0xb4324251325142b651a4a1545183b24354b8b498539864a742b6b3849384b59374b143b184b964b9b4985398b784b3849384b18443b184b9b498b194b384b184438184b9b49884b9b49884b9b498) = box12133_1_gram218_run32 :=
  run_from_eq row12133Orientation.signs 32 7 0xb4324251325142b651a4a1545183b24354b8b498539864a742b6b3849384b59374b143b184b964b9b4985398b784b3849384b18443b184b9b498b194b384b184438184b9b49884b9b49884b9b498 box12133_1_gram218_run0_eq (box12133_1_gram218_run32_eq)

def box12133_1_gram218 : Tree 12 := .close 39 0xb4324251325142b651a4a1545183b24354b8b498539864a742b6b3849384b59374b143b184b964b9b4985398b784b3849384b18443b184b9b498b194b384b184438184b9b49884b9b49884b9b498
private theorem box12133_1_gram218_checked : box12133_1_gram218.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram188_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram218_run (by decide +kernel)

def box12133_1_gram188 : Tree 12 := .split 0 0x0 4 8 (93639293047800) box12133_1_gram189 box12133_1_gram218
theorem box12133_1_gram188_checked : box12133_1_gram188.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram150_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram188_run box12133_1_gram188_left_eq box12133_1_gram188_right_eq box12133_1_gram189_checked box12133_1_gram218_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
