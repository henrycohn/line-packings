module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box02.Bounds

/-! # Gram checks for row 12133 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_2_gram196_run : box12133_2_gram158_right.bind (run row12133Orientation.signs 0 0x0) = box12133_2_gram158_right :=
  run_from_zero row12133Orientation.signs 0 box12133_2_gram158_right

private def box12133_2_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram158_right 0 0 4 8 (94421953301955) false).map Grid.toRows)
private def box12133_2_gram196_left : Option (Grid 12) := box12133_2_gram196_leftRows.map Grid.ofRows
private theorem box12133_2_gram196_left_eq : splitChild? row12133Orientation.signs box12133_2_gram158_right 0 0 4 8 (94421953301955) false = box12133_2_gram196_left := by decide +kernel

private def box12133_2_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram158_right 0 0 4 8 (94421953301955) true).map Grid.toRows)
private def box12133_2_gram196_right : Option (Grid 12) := box12133_2_gram196_rightRows.map Grid.ofRows
private theorem box12133_2_gram196_right_eq : splitChild? row12133Orientation.signs box12133_2_gram158_right 0 0 4 8 (94421953301955) true = box12133_2_gram196_right := by decide +kernel

private def box12133_2_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram196_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_2_gram197_run0 : Option (Grid 12) := box12133_2_gram197_run0Rows.map Grid.ofRows
private theorem box12133_2_gram197_run0_eq : (box12133_2_gram196_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_2_gram197_run0 := by decide +kernel

private theorem box12133_2_gram197_run : box12133_2_gram196_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_2_gram197_run0 :=
  box12133_2_gram197_run0_eq

private def box12133_2_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram197_run0 0 0 1 10 (157610525625455) false).map Grid.toRows)
private def box12133_2_gram197_left : Option (Grid 12) := box12133_2_gram197_leftRows.map Grid.ofRows
private theorem box12133_2_gram197_left_eq : splitChild? row12133Orientation.signs box12133_2_gram197_run0 0 0 1 10 (157610525625455) false = box12133_2_gram197_left := by decide +kernel

private def box12133_2_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram197_run0 0 0 1 10 (157610525625455) true).map Grid.toRows)
private def box12133_2_gram197_right : Option (Grid 12) := box12133_2_gram197_rightRows.map Grid.ofRows
private theorem box12133_2_gram197_right_eq : splitChild? row12133Orientation.signs box12133_2_gram197_run0 0 0 1 10 (157610525625455) true = box12133_2_gram197_right := by decide +kernel

private theorem box12133_2_gram198_run : box12133_2_gram197_left.bind (run row12133Orientation.signs 0 0x0) = box12133_2_gram197_left :=
  run_from_zero row12133Orientation.signs 0 box12133_2_gram197_left

private def box12133_2_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram197_left 0 0 1 8 (158793572483719) false).map Grid.toRows)
private def box12133_2_gram198_left : Option (Grid 12) := box12133_2_gram198_leftRows.map Grid.ofRows
private theorem box12133_2_gram198_left_eq : splitChild? row12133Orientation.signs box12133_2_gram197_left 0 0 1 8 (158793572483719) false = box12133_2_gram198_left := by decide +kernel

private def box12133_2_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram197_left 0 0 1 8 (158793572483719) true).map Grid.toRows)
private def box12133_2_gram198_right : Option (Grid 12) := box12133_2_gram198_rightRows.map Grid.ofRows
private theorem box12133_2_gram198_right_eq : splitChild? row12133Orientation.signs box12133_2_gram197_left 0 0 1 8 (158793572483719) true = box12133_2_gram198_right := by decide +kernel

private theorem box12133_2_gram199_run : box12133_2_gram198_left.bind (run row12133Orientation.signs 0 0x0) = box12133_2_gram198_left :=
  run_from_zero row12133Orientation.signs 0 box12133_2_gram198_left

private def box12133_2_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram198_left 0 0 4 8 (55087741612920) false).map Grid.toRows)
private def box12133_2_gram199_left : Option (Grid 12) := box12133_2_gram199_leftRows.map Grid.ofRows
private theorem box12133_2_gram199_left_eq : splitChild? row12133Orientation.signs box12133_2_gram198_left 0 0 4 8 (55087741612920) false = box12133_2_gram199_left := by decide +kernel

private def box12133_2_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram198_left 0 0 4 8 (55087741612920) true).map Grid.toRows)
private def box12133_2_gram199_right : Option (Grid 12) := box12133_2_gram199_rightRows.map Grid.ofRows
private theorem box12133_2_gram199_right_eq : splitChild? row12133Orientation.signs box12133_2_gram198_left 0 0 4 8 (55087741612920) true = box12133_2_gram199_right := by decide +kernel

private def box12133_2_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram199_left.bind (run row12133Orientation.signs 2 0x90319184))).map Grid.toRows)
private def box12133_2_gram200_run0 : Option (Grid 12) := box12133_2_gram200_run0Rows.map Grid.ofRows
private theorem box12133_2_gram200_run0_eq : (box12133_2_gram199_left.bind (run row12133Orientation.signs 2 0x90319184)) = box12133_2_gram200_run0 := by decide +kernel

private theorem box12133_2_gram200_run : box12133_2_gram199_left.bind (run row12133Orientation.signs 2 0x90319184) = box12133_2_gram200_run0 :=
  box12133_2_gram200_run0_eq

private def box12133_2_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram200_run0 0 0 1 10 (133967693008527) false).map Grid.toRows)
private def box12133_2_gram200_left : Option (Grid 12) := box12133_2_gram200_leftRows.map Grid.ofRows
private theorem box12133_2_gram200_left_eq : splitChild? row12133Orientation.signs box12133_2_gram200_run0 0 0 1 10 (133967693008527) false = box12133_2_gram200_left := by decide +kernel

private def box12133_2_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram200_run0 0 0 1 10 (133967693008527) true).map Grid.toRows)
private def box12133_2_gram200_right : Option (Grid 12) := box12133_2_gram200_rightRows.map Grid.ofRows
private theorem box12133_2_gram200_right_eq : splitChild? row12133Orientation.signs box12133_2_gram200_run0 0 0 1 10 (133967693008527) true = box12133_2_gram200_right := by decide +kernel

private def box12133_2_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram200_left.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_2_gram201_run0 : Option (Grid 12) := box12133_2_gram201_run0Rows.map Grid.ofRows
private theorem box12133_2_gram201_run0_eq : (box12133_2_gram200_left.bind (run row12133Orientation.signs 1 0xa941)) = box12133_2_gram201_run0 := by decide +kernel

private theorem box12133_2_gram201_run : box12133_2_gram200_left.bind (run row12133Orientation.signs 1 0xa941) = box12133_2_gram201_run0 :=
  box12133_2_gram201_run0_eq

private def box12133_2_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram201_run0 0 0 1 8 (135742263295922) false).map Grid.toRows)
private def box12133_2_gram201_left : Option (Grid 12) := box12133_2_gram201_leftRows.map Grid.ofRows
private theorem box12133_2_gram201_left_eq : splitChild? row12133Orientation.signs box12133_2_gram201_run0 0 0 1 8 (135742263295922) false = box12133_2_gram201_left := by decide +kernel

private def box12133_2_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram201_run0 0 0 1 8 (135742263295922) true).map Grid.toRows)
private def box12133_2_gram201_right : Option (Grid 12) := box12133_2_gram201_rightRows.map Grid.ofRows
private theorem box12133_2_gram201_right_eq : splitChild? row12133Orientation.signs box12133_2_gram201_run0 0 0 1 8 (135742263295922) true = box12133_2_gram201_right := by decide +kernel

private def box12133_2_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram201_left.bind (run row12133Orientation.signs 9 0xb5805398b098509890849381908140818031))).map Grid.toRows)
private def box12133_2_gram202_run0 : Option (Grid 12) := box12133_2_gram202_run0Rows.map Grid.ofRows
private theorem box12133_2_gram202_run0_eq : (box12133_2_gram201_left.bind (run row12133Orientation.signs 9 0xb5805398b098509890849381908140818031)) = box12133_2_gram202_run0 := by decide +kernel

private theorem box12133_2_gram202_run : box12133_2_gram201_left.bind (run row12133Orientation.signs 9 0xb5805398b098509890849381908140818031) = box12133_2_gram202_run0 :=
  box12133_2_gram202_run0_eq

private def box12133_2_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram202_run0 0 0 4 8 (35420635768403) false).map Grid.toRows)
private def box12133_2_gram202_left : Option (Grid 12) := box12133_2_gram202_leftRows.map Grid.ofRows
private theorem box12133_2_gram202_left_eq : splitChild? row12133Orientation.signs box12133_2_gram202_run0 0 0 4 8 (35420635768403) false = box12133_2_gram202_left := by decide +kernel

private def box12133_2_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram202_run0 0 0 4 8 (35420635768403) true).map Grid.toRows)
private def box12133_2_gram202_right : Option (Grid 12) := box12133_2_gram202_rightRows.map Grid.ofRows
private theorem box12133_2_gram202_right_eq : splitChild? row12133Orientation.signs box12133_2_gram202_run0 0 0 4 8 (35420635768403) true = box12133_2_gram202_right := by decide +kernel

private def box12133_2_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram202_left.bind (run row12133Orientation.signs 17 0xb052b2a150a1ba81b581a251a04151a951b8b198ba8551a4b184548343814081a841))).map Grid.toRows)
private def box12133_2_gram203_run0 : Option (Grid 12) := box12133_2_gram203_run0Rows.map Grid.ofRows
private theorem box12133_2_gram203_run0_eq : (box12133_2_gram202_left.bind (run row12133Orientation.signs 17 0xb052b2a150a1ba81b581a251a04151a951b8b198ba8551a4b184548343814081a841)) = box12133_2_gram203_run0 := by decide +kernel

private theorem box12133_2_gram203_run : box12133_2_gram202_left.bind (run row12133Orientation.signs 17 0xb052b2a150a1ba81b581a251a04151a951b8b198ba8551a4b184548343814081a841) = box12133_2_gram203_run0 :=
  box12133_2_gram203_run0_eq

def box12133_2_gram203 : Tree 12 := .close 17 0xb052b2a150a1ba81b581a251a04151a951b8b198ba8551a4b184548343814081a841
private theorem box12133_2_gram203_checked : box12133_2_gram203.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram202_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram203_run (by decide +kernel)

private def box12133_2_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram202_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_2_gram204_run0 : Option (Grid 12) := box12133_2_gram204_run0Rows.map Grid.ofRows
private theorem box12133_2_gram204_run0_eq : (box12133_2_gram202_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_2_gram204_run0 := by decide +kernel

private theorem box12133_2_gram204_run : box12133_2_gram202_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_2_gram204_run0 :=
  box12133_2_gram204_run0_eq

def box12133_2_gram204 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_2_gram204_checked : box12133_2_gram204.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram202_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram204_run (by decide +kernel)

def box12133_2_gram202 : Tree 12 := .split 9 0xb5805398b098509890849381908140818031 4 8 (35420635768403) box12133_2_gram203 box12133_2_gram204
private theorem box12133_2_gram202_checked : box12133_2_gram202.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram201_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram202_run box12133_2_gram202_left_eq box12133_2_gram202_right_eq box12133_2_gram203_checked box12133_2_gram204_checked

private def box12133_2_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram201_right.bind (run row12133Orientation.signs 7 0x805151a951a45483539893814381))).map Grid.toRows)
private def box12133_2_gram205_run0 : Option (Grid 12) := box12133_2_gram205_run0Rows.map Grid.ofRows
private theorem box12133_2_gram205_run0_eq : (box12133_2_gram201_right.bind (run row12133Orientation.signs 7 0x805151a951a45483539893814381)) = box12133_2_gram205_run0 := by decide +kernel

private theorem box12133_2_gram205_run : box12133_2_gram201_right.bind (run row12133Orientation.signs 7 0x805151a951a45483539893814381) = box12133_2_gram205_run0 :=
  box12133_2_gram205_run0_eq

def box12133_2_gram205 : Tree 12 := .close 7 0x805151a951a45483539893814381
private theorem box12133_2_gram205_checked : box12133_2_gram205.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram201_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram205_run (by decide +kernel)

def box12133_2_gram201 : Tree 12 := .split 1 0xa941 1 8 (135742263295922) box12133_2_gram202 box12133_2_gram205
private theorem box12133_2_gram201_checked : box12133_2_gram201.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram200_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram201_run box12133_2_gram201_left_eq box12133_2_gram201_right_eq box12133_2_gram202_checked box12133_2_gram205_checked

private def box12133_2_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram200_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4))).map Grid.toRows)
private def box12133_2_gram206_run0 : Option (Grid 12) := box12133_2_gram206_run0Rows.map Grid.ofRows
private theorem box12133_2_gram206_run0_eq : (box12133_2_gram200_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4)) = box12133_2_gram206_run0 := by decide +kernel

private theorem box12133_2_gram206_run : box12133_2_gram200_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4) = box12133_2_gram206_run0 :=
  box12133_2_gram206_run0_eq

private def box12133_2_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram206_run0 0 0 1 8 (135351799989695) false).map Grid.toRows)
private def box12133_2_gram206_left : Option (Grid 12) := box12133_2_gram206_leftRows.map Grid.ofRows
private theorem box12133_2_gram206_left_eq : splitChild? row12133Orientation.signs box12133_2_gram206_run0 0 0 1 8 (135351799989695) false = box12133_2_gram206_left := by decide +kernel

private def box12133_2_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram206_run0 0 0 1 8 (135351799989695) true).map Grid.toRows)
private def box12133_2_gram206_right : Option (Grid 12) := box12133_2_gram206_rightRows.map Grid.ofRows
private theorem box12133_2_gram206_right_eq : splitChild? row12133Orientation.signs box12133_2_gram206_run0 0 0 1 8 (135351799989695) true = box12133_2_gram206_right := by decide +kernel

private def box12133_2_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram206_left.bind (run row12133Orientation.signs 8 0xa15454835183438153a95398a3919381))).map Grid.toRows)
private def box12133_2_gram207_run0 : Option (Grid 12) := box12133_2_gram207_run0Rows.map Grid.ofRows
private theorem box12133_2_gram207_run0_eq : (box12133_2_gram206_left.bind (run row12133Orientation.signs 8 0xa15454835183438153a95398a3919381)) = box12133_2_gram207_run0 := by decide +kernel

private theorem box12133_2_gram207_run : box12133_2_gram206_left.bind (run row12133Orientation.signs 8 0xa15454835183438153a95398a3919381) = box12133_2_gram207_run0 :=
  box12133_2_gram207_run0_eq

def box12133_2_gram207 : Tree 12 := .close 8 0xa15454835183438153a95398a3919381
private theorem box12133_2_gram207_checked : box12133_2_gram207.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram206_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram207_run (by decide +kernel)

private def box12133_2_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram206_right.bind (run row12133Orientation.signs 3 0xa95151a95198))).map Grid.toRows)
private def box12133_2_gram208_run0 : Option (Grid 12) := box12133_2_gram208_run0Rows.map Grid.ofRows
private theorem box12133_2_gram208_run0_eq : (box12133_2_gram206_right.bind (run row12133Orientation.signs 3 0xa95151a95198)) = box12133_2_gram208_run0 := by decide +kernel

private theorem box12133_2_gram208_run : box12133_2_gram206_right.bind (run row12133Orientation.signs 3 0xa95151a95198) = box12133_2_gram208_run0 :=
  box12133_2_gram208_run0_eq

def box12133_2_gram208 : Tree 12 := .close 3 0xa95151a95198
private theorem box12133_2_gram208_checked : box12133_2_gram208.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram206_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram208_run (by decide +kernel)

def box12133_2_gram206 : Tree 12 := .split 5 0x54a1a941519891a451a4 1 8 (135351799989695) box12133_2_gram207 box12133_2_gram208
private theorem box12133_2_gram206_checked : box12133_2_gram206.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram200_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram206_run box12133_2_gram206_left_eq box12133_2_gram206_right_eq box12133_2_gram207_checked box12133_2_gram208_checked

def box12133_2_gram200 : Tree 12 := .split 2 0x90319184 1 10 (133967693008527) box12133_2_gram201 box12133_2_gram206
private theorem box12133_2_gram200_checked : box12133_2_gram200.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram199_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram200_run box12133_2_gram200_left_eq box12133_2_gram200_right_eq box12133_2_gram201_checked box12133_2_gram206_checked

private def box12133_2_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram199_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081))).map Grid.toRows)
private def box12133_2_gram209_run0 : Option (Grid 12) := box12133_2_gram209_run0Rows.map Grid.ofRows
private theorem box12133_2_gram209_run0_eq : (box12133_2_gram199_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081)) = box12133_2_gram209_run0 := by decide +kernel

private theorem box12133_2_gram209_run : box12133_2_gram199_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081) = box12133_2_gram209_run0 :=
  box12133_2_gram209_run0_eq

private def box12133_2_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram209_run0 0 0 1 10 (133967693008527) false).map Grid.toRows)
private def box12133_2_gram209_left : Option (Grid 12) := box12133_2_gram209_leftRows.map Grid.ofRows
private theorem box12133_2_gram209_left_eq : splitChild? row12133Orientation.signs box12133_2_gram209_run0 0 0 1 10 (133967693008527) false = box12133_2_gram209_left := by decide +kernel

private def box12133_2_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram209_run0 0 0 1 10 (133967693008527) true).map Grid.toRows)
private def box12133_2_gram209_right : Option (Grid 12) := box12133_2_gram209_rightRows.map Grid.ofRows
private theorem box12133_2_gram209_right_eq : splitChild? row12133Orientation.signs box12133_2_gram209_run0 0 0 1 10 (133967693008527) true = box12133_2_gram209_right := by decide +kernel

private def box12133_2_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram209_left.bind (run row12133Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box12133_2_gram210_run0 : Option (Grid 12) := box12133_2_gram210_run0Rows.map Grid.ofRows
private theorem box12133_2_gram210_run0_eq : (box12133_2_gram209_left.bind (run row12133Orientation.signs 1 0xb1a4)) = box12133_2_gram210_run0 := by decide +kernel

private theorem box12133_2_gram210_run : box12133_2_gram209_left.bind (run row12133Orientation.signs 1 0xb1a4) = box12133_2_gram210_run0 :=
  box12133_2_gram210_run0_eq

private def box12133_2_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram210_run0 0 0 1 8 (135742263295922) false).map Grid.toRows)
private def box12133_2_gram210_left : Option (Grid 12) := box12133_2_gram210_leftRows.map Grid.ofRows
private theorem box12133_2_gram210_left_eq : splitChild? row12133Orientation.signs box12133_2_gram210_run0 0 0 1 8 (135742263295922) false = box12133_2_gram210_left := by decide +kernel

private def box12133_2_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram210_run0 0 0 1 8 (135742263295922) true).map Grid.toRows)
private def box12133_2_gram210_right : Option (Grid 12) := box12133_2_gram210_rightRows.map Grid.ofRows
private theorem box12133_2_gram210_right_eq : splitChild? row12133Orientation.signs box12133_2_gram210_run0 0 0 1 8 (135742263295922) true = box12133_2_gram210_right := by decide +kernel

private def box12133_2_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram210_left.bind (run row12133Orientation.signs 15 0xa072a2b172b1b271ba41b731b198b1a4ba85b580ba84b0844081a8418031))).map Grid.toRows)
private def box12133_2_gram211_run0 : Option (Grid 12) := box12133_2_gram211_run0Rows.map Grid.ofRows
private theorem box12133_2_gram211_run0_eq : (box12133_2_gram210_left.bind (run row12133Orientation.signs 15 0xa072a2b172b1b271ba41b731b198b1a4ba85b580ba84b0844081a8418031)) = box12133_2_gram211_run0 := by decide +kernel

private theorem box12133_2_gram211_run : box12133_2_gram210_left.bind (run row12133Orientation.signs 15 0xa072a2b172b1b271ba41b731b198b1a4ba85b580ba84b0844081a8418031) = box12133_2_gram211_run0 :=
  box12133_2_gram211_run0_eq

def box12133_2_gram211 : Tree 12 := .close 15 0xa072a2b172b1b271ba41b731b198b1a4ba85b580ba84b0844081a8418031
private theorem box12133_2_gram211_checked : box12133_2_gram211.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram210_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram211_run (by decide +kernel)

private def box12133_2_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram210_right.bind (run row12133Orientation.signs 14 0xba85a8b1b5a1ba41ba85b1a4b580b198ba859184b084ba81a8418031))).map Grid.toRows)
private def box12133_2_gram212_run0 : Option (Grid 12) := box12133_2_gram212_run0Rows.map Grid.ofRows
private theorem box12133_2_gram212_run0_eq : (box12133_2_gram210_right.bind (run row12133Orientation.signs 14 0xba85a8b1b5a1ba41ba85b1a4b580b198ba859184b084ba81a8418031)) = box12133_2_gram212_run0 := by decide +kernel

private theorem box12133_2_gram212_run : box12133_2_gram210_right.bind (run row12133Orientation.signs 14 0xba85a8b1b5a1ba41ba85b1a4b580b198ba859184b084ba81a8418031) = box12133_2_gram212_run0 :=
  box12133_2_gram212_run0_eq

def box12133_2_gram212 : Tree 12 := .close 14 0xba85a8b1b5a1ba41ba85b1a4b580b198ba859184b084ba81a8418031
private theorem box12133_2_gram212_checked : box12133_2_gram212.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram210_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram212_run (by decide +kernel)

def box12133_2_gram210 : Tree 12 := .split 1 0xb1a4 1 8 (135742263295922) box12133_2_gram211 box12133_2_gram212
private theorem box12133_2_gram210_checked : box12133_2_gram210.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram209_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram210_run box12133_2_gram210_left_eq box12133_2_gram210_right_eq box12133_2_gram211_checked box12133_2_gram212_checked

private def box12133_2_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram209_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841))).map Grid.toRows)
private def box12133_2_gram213_run0 : Option (Grid 12) := box12133_2_gram213_run0Rows.map Grid.ofRows
private theorem box12133_2_gram213_run0_eq : (box12133_2_gram209_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841)) = box12133_2_gram213_run0 := by decide +kernel

private theorem box12133_2_gram213_run : box12133_2_gram209_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841) = box12133_2_gram213_run0 :=
  box12133_2_gram213_run0_eq

def box12133_2_gram213 : Tree 12 := .close 9 0x108551a454b8b581b1a4ba8551a4ba84a841
private theorem box12133_2_gram213_checked : box12133_2_gram213.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram209_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram213_run (by decide +kernel)

def box12133_2_gram209 : Tree 12 := .split 4 0xb580b084b4984081 1 10 (133967693008527) box12133_2_gram210 box12133_2_gram213
private theorem box12133_2_gram209_checked : box12133_2_gram209.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram199_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram209_run box12133_2_gram209_left_eq box12133_2_gram209_right_eq box12133_2_gram210_checked box12133_2_gram213_checked

def box12133_2_gram199 : Tree 12 := .split 0 0x0 4 8 (55087741612920) box12133_2_gram200 box12133_2_gram209
private theorem box12133_2_gram199_checked : box12133_2_gram199.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram198_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram199_run box12133_2_gram199_left_eq box12133_2_gram199_right_eq box12133_2_gram200_checked box12133_2_gram209_checked

private def box12133_2_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram198_right.bind (run row12133Orientation.signs 3 0xa94191848431))).map Grid.toRows)
private def box12133_2_gram214_run0 : Option (Grid 12) := box12133_2_gram214_run0Rows.map Grid.ofRows
private theorem box12133_2_gram214_run0_eq : (box12133_2_gram198_right.bind (run row12133Orientation.signs 3 0xa94191848431)) = box12133_2_gram214_run0 := by decide +kernel

private theorem box12133_2_gram214_run : box12133_2_gram198_right.bind (run row12133Orientation.signs 3 0xa94191848431) = box12133_2_gram214_run0 :=
  box12133_2_gram214_run0_eq

private def box12133_2_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram214_run0 0 0 4 8 (59782747630889) false).map Grid.toRows)
private def box12133_2_gram214_left : Option (Grid 12) := box12133_2_gram214_leftRows.map Grid.ofRows
private theorem box12133_2_gram214_left_eq : splitChild? row12133Orientation.signs box12133_2_gram214_run0 0 0 4 8 (59782747630889) false = box12133_2_gram214_left := by decide +kernel

private def box12133_2_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram214_run0 0 0 4 8 (59782747630889) true).map Grid.toRows)
private def box12133_2_gram214_right : Option (Grid 12) := box12133_2_gram214_rightRows.map Grid.ofRows
private theorem box12133_2_gram214_right_eq : splitChild? row12133Orientation.signs box12133_2_gram214_run0 0 0 4 8 (59782747630889) true = box12133_2_gram214_right := by decide +kernel

private def box12133_2_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram214_left.bind (run row12133Orientation.signs 17 0xa154548343b154a153a951a95398a3919381a941b498b1985198a194918481434381))).map Grid.toRows)
private def box12133_2_gram215_run0 : Option (Grid 12) := box12133_2_gram215_run0Rows.map Grid.ofRows
private theorem box12133_2_gram215_run0_eq : (box12133_2_gram214_left.bind (run row12133Orientation.signs 17 0xa154548343b154a153a951a95398a3919381a941b498b1985198a194918481434381)) = box12133_2_gram215_run0 := by decide +kernel

private theorem box12133_2_gram215_run : box12133_2_gram214_left.bind (run row12133Orientation.signs 17 0xa154548343b154a153a951a95398a3919381a941b498b1985198a194918481434381) = box12133_2_gram215_run0 :=
  box12133_2_gram215_run0_eq

def box12133_2_gram215 : Tree 12 := .close 17 0xa154548343b154a153a951a95398a3919381a941b498b1985198a194918481434381
private theorem box12133_2_gram215_checked : box12133_2_gram215.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram214_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram215_run (by decide +kernel)

private def box12133_2_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram214_right.bind (run row12133Orientation.signs 8 0xb580b0844031ba8443b1b498b1989184))).map Grid.toRows)
private def box12133_2_gram216_run0 : Option (Grid 12) := box12133_2_gram216_run0Rows.map Grid.ofRows
private theorem box12133_2_gram216_run0_eq : (box12133_2_gram214_right.bind (run row12133Orientation.signs 8 0xb580b0844031ba8443b1b498b1989184)) = box12133_2_gram216_run0 := by decide +kernel

private theorem box12133_2_gram216_run : box12133_2_gram214_right.bind (run row12133Orientation.signs 8 0xb580b0844031ba8443b1b498b1989184) = box12133_2_gram216_run0 :=
  box12133_2_gram216_run0_eq

private def box12133_2_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram216_run0 0 0 1 10 (133967693008527) false).map Grid.toRows)
private def box12133_2_gram216_left : Option (Grid 12) := box12133_2_gram216_leftRows.map Grid.ofRows
private theorem box12133_2_gram216_left_eq : splitChild? row12133Orientation.signs box12133_2_gram216_run0 0 0 1 10 (133967693008527) false = box12133_2_gram216_left := by decide +kernel

private def box12133_2_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram216_run0 0 0 1 10 (133967693008527) true).map Grid.toRows)
private def box12133_2_gram216_right : Option (Grid 12) := box12133_2_gram216_rightRows.map Grid.ofRows
private theorem box12133_2_gram216_right_eq : splitChild? row12133Orientation.signs box12133_2_gram216_run0 0 0 1 10 (133967693008527) true = box12133_2_gram216_right := by decide +kernel

private theorem box12133_2_gram217_run : box12133_2_gram216_left.bind (run row12133Orientation.signs 0 0x0) = box12133_2_gram216_left :=
  run_from_zero row12133Orientation.signs 0 box12133_2_gram216_left

private def box12133_2_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram216_left 0 0 1 8 (181844881671515) false).map Grid.toRows)
private def box12133_2_gram217_left : Option (Grid 12) := box12133_2_gram217_leftRows.map Grid.ofRows
private theorem box12133_2_gram217_left_eq : splitChild? row12133Orientation.signs box12133_2_gram216_left 0 0 1 8 (181844881671515) false = box12133_2_gram217_left := by decide +kernel

private def box12133_2_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram216_left 0 0 1 8 (181844881671515) true).map Grid.toRows)
private def box12133_2_gram217_right : Option (Grid 12) := box12133_2_gram217_rightRows.map Grid.ofRows
private theorem box12133_2_gram217_right_eq : splitChild? row12133Orientation.signs box12133_2_gram216_left 0 0 1 8 (181844881671515) true = box12133_2_gram217_right := by decide +kernel

private def box12133_2_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram217_left.bind (run row12133Orientation.signs 4 0xb841b1a4ba85a841))).map Grid.toRows)
private def box12133_2_gram218_run0 : Option (Grid 12) := box12133_2_gram218_run0Rows.map Grid.ofRows
private theorem box12133_2_gram218_run0_eq : (box12133_2_gram217_left.bind (run row12133Orientation.signs 4 0xb841b1a4ba85a841)) = box12133_2_gram218_run0 := by decide +kernel

private theorem box12133_2_gram218_run : box12133_2_gram217_left.bind (run row12133Orientation.signs 4 0xb841b1a4ba85a841) = box12133_2_gram218_run0 :=
  box12133_2_gram218_run0_eq

def box12133_2_gram218 : Tree 12 := .close 4 0xb841b1a4ba85a841
private theorem box12133_2_gram218_checked : box12133_2_gram218.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram217_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram218_run (by decide +kernel)

private def box12133_2_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram217_right.bind (run row12133Orientation.signs 7 0x51a4519454b154a1b19851989184))).map Grid.toRows)
private def box12133_2_gram219_run0 : Option (Grid 12) := box12133_2_gram219_run0Rows.map Grid.ofRows
private theorem box12133_2_gram219_run0_eq : (box12133_2_gram217_right.bind (run row12133Orientation.signs 7 0x51a4519454b154a1b19851989184)) = box12133_2_gram219_run0 := by decide +kernel

private theorem box12133_2_gram219_run : box12133_2_gram217_right.bind (run row12133Orientation.signs 7 0x51a4519454b154a1b19851989184) = box12133_2_gram219_run0 :=
  box12133_2_gram219_run0_eq

def box12133_2_gram219 : Tree 12 := .close 7 0x51a4519454b154a1b19851989184
private theorem box12133_2_gram219_checked : box12133_2_gram219.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram217_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram219_run (by decide +kernel)

def box12133_2_gram217 : Tree 12 := .split 0 0x0 1 8 (181844881671515) box12133_2_gram218 box12133_2_gram219
private theorem box12133_2_gram217_checked : box12133_2_gram217.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram216_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram217_run box12133_2_gram217_left_eq box12133_2_gram217_right_eq box12133_2_gram218_checked box12133_2_gram219_checked

private def box12133_2_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram216_right.bind (run row12133Orientation.signs 7 0x915454a151a9519891a451a4a941))).map Grid.toRows)
private def box12133_2_gram220_run0 : Option (Grid 12) := box12133_2_gram220_run0Rows.map Grid.ofRows
private theorem box12133_2_gram220_run0_eq : (box12133_2_gram216_right.bind (run row12133Orientation.signs 7 0x915454a151a9519891a451a4a941)) = box12133_2_gram220_run0 := by decide +kernel

private theorem box12133_2_gram220_run : box12133_2_gram216_right.bind (run row12133Orientation.signs 7 0x915454a151a9519891a451a4a941) = box12133_2_gram220_run0 :=
  box12133_2_gram220_run0_eq

def box12133_2_gram220 : Tree 12 := .close 7 0x915454a151a9519891a451a4a941
private theorem box12133_2_gram220_checked : box12133_2_gram220.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram216_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram220_run (by decide +kernel)

def box12133_2_gram216 : Tree 12 := .split 8 0xb580b0844031ba8443b1b498b1989184 1 10 (133967693008527) box12133_2_gram217 box12133_2_gram220
private theorem box12133_2_gram216_checked : box12133_2_gram216.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram214_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram216_run box12133_2_gram216_left_eq box12133_2_gram216_right_eq box12133_2_gram217_checked box12133_2_gram220_checked

def box12133_2_gram214 : Tree 12 := .split 3 0xa94191848431 4 8 (59782747630889) box12133_2_gram215 box12133_2_gram216
private theorem box12133_2_gram214_checked : box12133_2_gram214.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram198_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram214_run box12133_2_gram214_left_eq box12133_2_gram214_right_eq box12133_2_gram215_checked box12133_2_gram216_checked

def box12133_2_gram198 : Tree 12 := .split 0 0x0 1 8 (158793572483719) box12133_2_gram199 box12133_2_gram214
private theorem box12133_2_gram198_checked : box12133_2_gram198.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram197_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram198_run box12133_2_gram198_left_eq box12133_2_gram198_right_eq box12133_2_gram199_checked box12133_2_gram214_checked

private def box12133_2_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram197_right.bind (run row12133Orientation.signs 3 0x91a451a4a941))).map Grid.toRows)
private def box12133_2_gram221_run0 : Option (Grid 12) := box12133_2_gram221_run0Rows.map Grid.ofRows
private theorem box12133_2_gram221_run0_eq : (box12133_2_gram197_right.bind (run row12133Orientation.signs 3 0x91a451a4a941)) = box12133_2_gram221_run0 := by decide +kernel

private theorem box12133_2_gram221_run : box12133_2_gram197_right.bind (run row12133Orientation.signs 3 0x91a451a4a941) = box12133_2_gram221_run0 :=
  box12133_2_gram221_run0_eq

private def box12133_2_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram221_run0 0 0 4 8 (55087741612920) false).map Grid.toRows)
private def box12133_2_gram221_left : Option (Grid 12) := box12133_2_gram221_leftRows.map Grid.ofRows
private theorem box12133_2_gram221_left_eq : splitChild? row12133Orientation.signs box12133_2_gram221_run0 0 0 4 8 (55087741612920) false = box12133_2_gram221_left := by decide +kernel

private def box12133_2_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram221_run0 0 0 4 8 (55087741612920) true).map Grid.toRows)
private def box12133_2_gram221_right : Option (Grid 12) := box12133_2_gram221_rightRows.map Grid.ofRows
private theorem box12133_2_gram221_right_eq : splitChild? row12133Orientation.signs box12133_2_gram221_run0 0 0 4 8 (55087741612920) true = box12133_2_gram221_right := by decide +kernel

private def box12133_2_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram221_left.bind (run row12133Orientation.signs 9 0x5194918454a1849154915198a19481949184))).map Grid.toRows)
private def box12133_2_gram222_run0 : Option (Grid 12) := box12133_2_gram222_run0Rows.map Grid.ofRows
private theorem box12133_2_gram222_run0_eq : (box12133_2_gram221_left.bind (run row12133Orientation.signs 9 0x5194918454a1849154915198a19481949184)) = box12133_2_gram222_run0 := by decide +kernel

private theorem box12133_2_gram222_run : box12133_2_gram221_left.bind (run row12133Orientation.signs 9 0x5194918454a1849154915198a19481949184) = box12133_2_gram222_run0 :=
  box12133_2_gram222_run0_eq

def box12133_2_gram222 : Tree 12 := .close 9 0x5194918454a1849154915198a19481949184
private theorem box12133_2_gram222_checked : box12133_2_gram222.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram221_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram222_run (by decide +kernel)

private def box12133_2_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram221_right.bind (run row12133Orientation.signs 4 0x91a4b194a941b498))).map Grid.toRows)
private def box12133_2_gram223_run0 : Option (Grid 12) := box12133_2_gram223_run0Rows.map Grid.ofRows
private theorem box12133_2_gram223_run0_eq : (box12133_2_gram221_right.bind (run row12133Orientation.signs 4 0x91a4b194a941b498)) = box12133_2_gram223_run0 := by decide +kernel

private theorem box12133_2_gram223_run : box12133_2_gram221_right.bind (run row12133Orientation.signs 4 0x91a4b194a941b498) = box12133_2_gram223_run0 :=
  box12133_2_gram223_run0_eq

private def box12133_2_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram223_run0 0 0 1 8 (150640029252567) false).map Grid.toRows)
private def box12133_2_gram223_left : Option (Grid 12) := box12133_2_gram223_leftRows.map Grid.ofRows
private theorem box12133_2_gram223_left_eq : splitChild? row12133Orientation.signs box12133_2_gram223_run0 0 0 1 8 (150640029252567) false = box12133_2_gram223_left := by decide +kernel

private def box12133_2_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram223_run0 0 0 1 8 (150640029252567) true).map Grid.toRows)
private def box12133_2_gram223_right : Option (Grid 12) := box12133_2_gram223_rightRows.map Grid.ofRows
private theorem box12133_2_gram223_right_eq : splitChild? row12133Orientation.signs box12133_2_gram223_run0 0 0 1 8 (150640029252567) true = box12133_2_gram223_right := by decide +kernel

private def box12133_2_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram223_left.bind (run row12133Orientation.signs 5 0x51a454b85198b581b198))).map Grid.toRows)
private def box12133_2_gram224_run0 : Option (Grid 12) := box12133_2_gram224_run0Rows.map Grid.ofRows
private theorem box12133_2_gram224_run0_eq : (box12133_2_gram223_left.bind (run row12133Orientation.signs 5 0x51a454b85198b581b198)) = box12133_2_gram224_run0 := by decide +kernel

private theorem box12133_2_gram224_run : box12133_2_gram223_left.bind (run row12133Orientation.signs 5 0x51a454b85198b581b198) = box12133_2_gram224_run0 :=
  box12133_2_gram224_run0_eq

def box12133_2_gram224 : Tree 12 := .close 5 0x51a454b85198b581b198
private theorem box12133_2_gram224_checked : box12133_2_gram224.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram223_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram224_run (by decide +kernel)

private def box12133_2_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram223_right.bind (run row12133Orientation.signs 7 0xa15454a154b85198a1949184b581))).map Grid.toRows)
private def box12133_2_gram225_run0 : Option (Grid 12) := box12133_2_gram225_run0Rows.map Grid.ofRows
private theorem box12133_2_gram225_run0_eq : (box12133_2_gram223_right.bind (run row12133Orientation.signs 7 0xa15454a154b85198a1949184b581)) = box12133_2_gram225_run0 := by decide +kernel

private theorem box12133_2_gram225_run : box12133_2_gram223_right.bind (run row12133Orientation.signs 7 0xa15454a154b85198a1949184b581) = box12133_2_gram225_run0 :=
  box12133_2_gram225_run0_eq

def box12133_2_gram225 : Tree 12 := .close 7 0xa15454a154b85198a1949184b581
private theorem box12133_2_gram225_checked : box12133_2_gram225.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram223_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram225_run (by decide +kernel)

def box12133_2_gram223 : Tree 12 := .split 4 0x91a4b194a941b498 1 8 (150640029252567) box12133_2_gram224 box12133_2_gram225
private theorem box12133_2_gram223_checked : box12133_2_gram223.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram221_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram223_run box12133_2_gram223_left_eq box12133_2_gram223_right_eq box12133_2_gram224_checked box12133_2_gram225_checked

def box12133_2_gram221 : Tree 12 := .split 3 0x91a451a4a941 4 8 (55087741612920) box12133_2_gram222 box12133_2_gram223
private theorem box12133_2_gram221_checked : box12133_2_gram221.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram197_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram221_run box12133_2_gram221_left_eq box12133_2_gram221_right_eq box12133_2_gram222_checked box12133_2_gram223_checked

def box12133_2_gram197 : Tree 12 := .split 1 0x9184 1 10 (157610525625455) box12133_2_gram198 box12133_2_gram221
private theorem box12133_2_gram197_checked : box12133_2_gram197.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram196_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram197_run box12133_2_gram197_left_eq box12133_2_gram197_right_eq box12133_2_gram198_checked box12133_2_gram221_checked

private def box12133_2_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram196_right.bind (run row12133Orientation.signs 32 0xb43243b142513251539842b651a4b3849384a1545183b24343b184b954b8b498539864a742b69384b184b59374b143b184b964b9b4985398b3849384b18443b184b9b498b784b384b18443b184b9b498b194b18484b9b498438184b9b498))).map Grid.toRows)
private def box12133_2_gram226_run0 : Option (Grid 12) := box12133_2_gram226_run0Rows.map Grid.ofRows
private theorem box12133_2_gram226_run0_eq : (box12133_2_gram196_right.bind (run row12133Orientation.signs 32 0xb43243b142513251539842b651a4b3849384a1545183b24343b184b954b8b498539864a742b69384b184b59374b143b184b964b9b4985398b3849384b18443b184b9b498b784b384b18443b184b9b498b194b18484b9b498438184b9b498)) = box12133_2_gram226_run0 := by decide +kernel

private def box12133_2_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram226_run0.bind (run row12133Orientation.signs 15 0xb43243b142513251539842b651a4b3849384a1545183b24343b184b954b8))).map Grid.toRows)
private def box12133_2_gram226_run32 : Option (Grid 12) := box12133_2_gram226_run32Rows.map Grid.ofRows
private theorem box12133_2_gram226_run32_eq : (box12133_2_gram226_run0.bind (run row12133Orientation.signs 15 0xb43243b142513251539842b651a4b3849384a1545183b24343b184b954b8)) = box12133_2_gram226_run32 := by decide +kernel

private theorem box12133_2_gram226_run : box12133_2_gram196_right.bind (run row12133Orientation.signs 47 0xb43243b142513251539842b651a4b3849384a1545183b24343b184b954b8b498539864a742b69384b184b59374b143b184b964b9b4985398b3849384b18443b184b9b498b784b384b18443b184b9b498b194b18484b9b498438184b9b498) = box12133_2_gram226_run32 :=
  run_from_eq row12133Orientation.signs 32 15 0xb43243b142513251539842b651a4b3849384a1545183b24343b184b954b8b498539864a742b69384b184b59374b143b184b964b9b4985398b3849384b18443b184b9b498b784b384b18443b184b9b498b194b18484b9b498438184b9b498 box12133_2_gram226_run0_eq (box12133_2_gram226_run32_eq)

def box12133_2_gram226 : Tree 12 := .close 47 0xb43243b142513251539842b651a4b3849384a1545183b24343b184b954b8b498539864a742b69384b184b59374b143b184b964b9b4985398b3849384b18443b184b9b498b784b384b18443b184b9b498b194b18484b9b498438184b9b498
private theorem box12133_2_gram226_checked : box12133_2_gram226.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram196_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram226_run (by decide +kernel)

def box12133_2_gram196 : Tree 12 := .split 0 0x0 4 8 (94421953301955) box12133_2_gram197 box12133_2_gram226
theorem box12133_2_gram196_checked : box12133_2_gram196.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram158_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram196_run box12133_2_gram196_left_eq box12133_2_gram196_right_eq box12133_2_gram197_checked box12133_2_gram226_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
