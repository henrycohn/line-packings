module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.Bounds

/-! # Gram checks for row 12133 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_3_gram198_run : box12133_3_gram160_right.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram160_right :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram160_right

private def box12133_3_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram160_right 0 0 4 8 (95205771870564) false).map Grid.toRows)
private def box12133_3_gram198_left : Option (Grid 12) := box12133_3_gram198_leftRows.map Grid.ofRows
private theorem box12133_3_gram198_left_eq : splitChild? row12133Orientation.signs box12133_3_gram160_right 0 0 4 8 (95205771870564) false = box12133_3_gram198_left := by decide +kernel

private def box12133_3_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram160_right 0 0 4 8 (95205771870564) true).map Grid.toRows)
private def box12133_3_gram198_right : Option (Grid 12) := box12133_3_gram198_rightRows.map Grid.ofRows
private theorem box12133_3_gram198_right_eq : splitChild? row12133Orientation.signs box12133_3_gram160_right 0 0 4 8 (95205771870564) true = box12133_3_gram198_right := by decide +kernel

private def box12133_3_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram198_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_3_gram199_run0 : Option (Grid 12) := box12133_3_gram199_run0Rows.map Grid.ofRows
private theorem box12133_3_gram199_run0_eq : (box12133_3_gram198_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_3_gram199_run0 := by decide +kernel

private theorem box12133_3_gram199_run : box12133_3_gram198_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_3_gram199_run0 :=
  box12133_3_gram199_run0_eq

private def box12133_3_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram199_run0 0 0 1 10 (158156286363844) false).map Grid.toRows)
private def box12133_3_gram199_left : Option (Grid 12) := box12133_3_gram199_leftRows.map Grid.ofRows
private theorem box12133_3_gram199_left_eq : splitChild? row12133Orientation.signs box12133_3_gram199_run0 0 0 1 10 (158156286363844) false = box12133_3_gram199_left := by decide +kernel

private def box12133_3_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram199_run0 0 0 1 10 (158156286363844) true).map Grid.toRows)
private def box12133_3_gram199_right : Option (Grid 12) := box12133_3_gram199_rightRows.map Grid.ofRows
private theorem box12133_3_gram199_right_eq : splitChild? row12133Orientation.signs box12133_3_gram199_run0 0 0 1 10 (158156286363844) true = box12133_3_gram199_right := by decide +kernel

private theorem box12133_3_gram200_run : box12133_3_gram199_left.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram199_left :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram199_left

private def box12133_3_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram199_left 0 0 1 8 (159321850168625) false).map Grid.toRows)
private def box12133_3_gram200_left : Option (Grid 12) := box12133_3_gram200_leftRows.map Grid.ofRows
private theorem box12133_3_gram200_left_eq : splitChild? row12133Orientation.signs box12133_3_gram199_left 0 0 1 8 (159321850168625) false = box12133_3_gram200_left := by decide +kernel

private def box12133_3_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram199_left 0 0 1 8 (159321850168625) true).map Grid.toRows)
private def box12133_3_gram200_right : Option (Grid 12) := box12133_3_gram200_rightRows.map Grid.ofRows
private theorem box12133_3_gram200_right_eq : splitChild? row12133Orientation.signs box12133_3_gram199_left 0 0 1 8 (159321850168625) true = box12133_3_gram200_right := by decide +kernel

private theorem box12133_3_gram201_run : box12133_3_gram200_left.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram200_left :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram200_left

private def box12133_3_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram200_left 0 0 4 8 (56017018513603) false).map Grid.toRows)
private def box12133_3_gram201_left : Option (Grid 12) := box12133_3_gram201_leftRows.map Grid.ofRows
private theorem box12133_3_gram201_left_eq : splitChild? row12133Orientation.signs box12133_3_gram200_left 0 0 4 8 (56017018513603) false = box12133_3_gram201_left := by decide +kernel

private def box12133_3_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram200_left 0 0 4 8 (56017018513603) true).map Grid.toRows)
private def box12133_3_gram201_right : Option (Grid 12) := box12133_3_gram201_rightRows.map Grid.ofRows
private theorem box12133_3_gram201_right_eq : splitChild? row12133Orientation.signs box12133_3_gram200_left 0 0 4 8 (56017018513603) true = box12133_3_gram201_right := by decide +kernel

private def box12133_3_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram201_left.bind (run row12133Orientation.signs 2 0x90319184))).map Grid.toRows)
private def box12133_3_gram202_run0 : Option (Grid 12) := box12133_3_gram202_run0Rows.map Grid.ofRows
private theorem box12133_3_gram202_run0_eq : (box12133_3_gram201_left.bind (run row12133Orientation.signs 2 0x90319184)) = box12133_3_gram202_run0 := by decide +kernel

private theorem box12133_3_gram202_run : box12133_3_gram201_left.bind (run row12133Orientation.signs 2 0x90319184) = box12133_3_gram202_run0 :=
  box12133_3_gram202_run0_eq

private def box12133_3_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram202_run0 0 0 1 10 (134601616162643) false).map Grid.toRows)
private def box12133_3_gram202_left : Option (Grid 12) := box12133_3_gram202_leftRows.map Grid.ofRows
private theorem box12133_3_gram202_left_eq : splitChild? row12133Orientation.signs box12133_3_gram202_run0 0 0 1 10 (134601616162643) false = box12133_3_gram202_left := by decide +kernel

private def box12133_3_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram202_run0 0 0 1 10 (134601616162643) true).map Grid.toRows)
private def box12133_3_gram202_right : Option (Grid 12) := box12133_3_gram202_rightRows.map Grid.ofRows
private theorem box12133_3_gram202_right_eq : splitChild? row12133Orientation.signs box12133_3_gram202_run0 0 0 1 10 (134601616162643) true = box12133_3_gram202_right := by decide +kernel

private def box12133_3_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram202_left.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_3_gram203_run0 : Option (Grid 12) := box12133_3_gram203_run0Rows.map Grid.ofRows
private theorem box12133_3_gram203_run0_eq : (box12133_3_gram202_left.bind (run row12133Orientation.signs 1 0xa941)) = box12133_3_gram203_run0 := by decide +kernel

private theorem box12133_3_gram203_run : box12133_3_gram202_left.bind (run row12133Orientation.signs 1 0xa941) = box12133_3_gram203_run0 :=
  box12133_3_gram203_run0_eq

private def box12133_3_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram203_run0 0 0 1 8 (136349961869815) false).map Grid.toRows)
private def box12133_3_gram203_left : Option (Grid 12) := box12133_3_gram203_leftRows.map Grid.ofRows
private theorem box12133_3_gram203_left_eq : splitChild? row12133Orientation.signs box12133_3_gram203_run0 0 0 1 8 (136349961869815) false = box12133_3_gram203_left := by decide +kernel

private def box12133_3_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram203_run0 0 0 1 8 (136349961869815) true).map Grid.toRows)
private def box12133_3_gram203_right : Option (Grid 12) := box12133_3_gram203_rightRows.map Grid.ofRows
private theorem box12133_3_gram203_right_eq : splitChild? row12133Orientation.signs box12133_3_gram203_run0 0 0 1 8 (136349961869815) true = box12133_3_gram203_right := by decide +kernel

private def box12133_3_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram203_left.bind (run row12133Orientation.signs 9 0xb5805398b098509890849381908140818031))).map Grid.toRows)
private def box12133_3_gram204_run0 : Option (Grid 12) := box12133_3_gram204_run0Rows.map Grid.ofRows
private theorem box12133_3_gram204_run0_eq : (box12133_3_gram203_left.bind (run row12133Orientation.signs 9 0xb5805398b098509890849381908140818031)) = box12133_3_gram204_run0 := by decide +kernel

private theorem box12133_3_gram204_run : box12133_3_gram203_left.bind (run row12133Orientation.signs 9 0xb5805398b098509890849381908140818031) = box12133_3_gram204_run0 :=
  box12133_3_gram204_run0_eq

private def box12133_3_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram204_run0 0 0 4 8 (36422641835122) false).map Grid.toRows)
private def box12133_3_gram204_left : Option (Grid 12) := box12133_3_gram204_leftRows.map Grid.ofRows
private theorem box12133_3_gram204_left_eq : splitChild? row12133Orientation.signs box12133_3_gram204_run0 0 0 4 8 (36422641835122) false = box12133_3_gram204_left := by decide +kernel

private def box12133_3_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram204_run0 0 0 4 8 (36422641835122) true).map Grid.toRows)
private def box12133_3_gram204_right : Option (Grid 12) := box12133_3_gram204_rightRows.map Grid.ofRows
private theorem box12133_3_gram204_right_eq : splitChild? row12133Orientation.signs box12133_3_gram204_run0 0 0 4 8 (36422641835122) true = box12133_3_gram204_right := by decide +kernel

private def box12133_3_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram204_left.bind (run row12133Orientation.signs 17 0xb052b2a150a1ba81b581a251a04151a951b8b198ba8551a49184548343814081a841))).map Grid.toRows)
private def box12133_3_gram205_run0 : Option (Grid 12) := box12133_3_gram205_run0Rows.map Grid.ofRows
private theorem box12133_3_gram205_run0_eq : (box12133_3_gram204_left.bind (run row12133Orientation.signs 17 0xb052b2a150a1ba81b581a251a04151a951b8b198ba8551a49184548343814081a841)) = box12133_3_gram205_run0 := by decide +kernel

private theorem box12133_3_gram205_run : box12133_3_gram204_left.bind (run row12133Orientation.signs 17 0xb052b2a150a1ba81b581a251a04151a951b8b198ba8551a49184548343814081a841) = box12133_3_gram205_run0 :=
  box12133_3_gram205_run0_eq

def box12133_3_gram205 : Tree 12 := .close 17 0xb052b2a150a1ba81b581a251a04151a951b8b198ba8551a49184548343814081a841
private theorem box12133_3_gram205_checked : box12133_3_gram205.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram204_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram205_run (by decide +kernel)

private def box12133_3_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram204_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_3_gram206_run0 : Option (Grid 12) := box12133_3_gram206_run0Rows.map Grid.ofRows
private theorem box12133_3_gram206_run0_eq : (box12133_3_gram204_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_3_gram206_run0 := by decide +kernel

private theorem box12133_3_gram206_run : box12133_3_gram204_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_3_gram206_run0 :=
  box12133_3_gram206_run0_eq

def box12133_3_gram206 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_3_gram206_checked : box12133_3_gram206.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram204_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram206_run (by decide +kernel)

def box12133_3_gram204 : Tree 12 := .split 9 0xb5805398b098509890849381908140818031 4 8 (36422641835122) box12133_3_gram205 box12133_3_gram206
private theorem box12133_3_gram204_checked : box12133_3_gram204.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram203_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram204_run box12133_3_gram204_left_eq box12133_3_gram204_right_eq box12133_3_gram205_checked box12133_3_gram206_checked

private def box12133_3_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram203_right.bind (run row12133Orientation.signs 9 0x805151a951a45483a9415398918493814381))).map Grid.toRows)
private def box12133_3_gram207_run0 : Option (Grid 12) := box12133_3_gram207_run0Rows.map Grid.ofRows
private theorem box12133_3_gram207_run0_eq : (box12133_3_gram203_right.bind (run row12133Orientation.signs 9 0x805151a951a45483a9415398918493814381)) = box12133_3_gram207_run0 := by decide +kernel

private theorem box12133_3_gram207_run : box12133_3_gram203_right.bind (run row12133Orientation.signs 9 0x805151a951a45483a9415398918493814381) = box12133_3_gram207_run0 :=
  box12133_3_gram207_run0_eq

def box12133_3_gram207 : Tree 12 := .close 9 0x805151a951a45483a9415398918493814381
private theorem box12133_3_gram207_checked : box12133_3_gram207.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram203_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram207_run (by decide +kernel)

def box12133_3_gram203 : Tree 12 := .split 1 0xa941 1 8 (136349961869815) box12133_3_gram204 box12133_3_gram207
private theorem box12133_3_gram203_checked : box12133_3_gram203.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram202_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram203_run box12133_3_gram203_left_eq box12133_3_gram203_right_eq box12133_3_gram204_checked box12133_3_gram207_checked

private def box12133_3_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram202_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4))).map Grid.toRows)
private def box12133_3_gram208_run0 : Option (Grid 12) := box12133_3_gram208_run0Rows.map Grid.ofRows
private theorem box12133_3_gram208_run0_eq : (box12133_3_gram202_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4)) = box12133_3_gram208_run0 := by decide +kernel

private theorem box12133_3_gram208_run : box12133_3_gram202_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4) = box12133_3_gram208_run0 :=
  box12133_3_gram208_run0_eq

private def box12133_3_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram208_run0 0 0 1 8 (135838566457796) false).map Grid.toRows)
private def box12133_3_gram208_left : Option (Grid 12) := box12133_3_gram208_leftRows.map Grid.ofRows
private theorem box12133_3_gram208_left_eq : splitChild? row12133Orientation.signs box12133_3_gram208_run0 0 0 1 8 (135838566457796) false = box12133_3_gram208_left := by decide +kernel

private def box12133_3_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram208_run0 0 0 1 8 (135838566457796) true).map Grid.toRows)
private def box12133_3_gram208_right : Option (Grid 12) := box12133_3_gram208_rightRows.map Grid.ofRows
private theorem box12133_3_gram208_right_eq : splitChild? row12133Orientation.signs box12133_3_gram208_run0 0 0 1 8 (135838566457796) true = box12133_3_gram208_right := by decide +kernel

private def box12133_3_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram208_left.bind (run row12133Orientation.signs 8 0xa15454835183438153a95398a3919381))).map Grid.toRows)
private def box12133_3_gram209_run0 : Option (Grid 12) := box12133_3_gram209_run0Rows.map Grid.ofRows
private theorem box12133_3_gram209_run0_eq : (box12133_3_gram208_left.bind (run row12133Orientation.signs 8 0xa15454835183438153a95398a3919381)) = box12133_3_gram209_run0 := by decide +kernel

private theorem box12133_3_gram209_run : box12133_3_gram208_left.bind (run row12133Orientation.signs 8 0xa15454835183438153a95398a3919381) = box12133_3_gram209_run0 :=
  box12133_3_gram209_run0_eq

def box12133_3_gram209 : Tree 12 := .close 8 0xa15454835183438153a95398a3919381
private theorem box12133_3_gram209_checked : box12133_3_gram209.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram208_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram209_run (by decide +kernel)

private def box12133_3_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram208_right.bind (run row12133Orientation.signs 3 0xa95151a95198))).map Grid.toRows)
private def box12133_3_gram210_run0 : Option (Grid 12) := box12133_3_gram210_run0Rows.map Grid.ofRows
private theorem box12133_3_gram210_run0_eq : (box12133_3_gram208_right.bind (run row12133Orientation.signs 3 0xa95151a95198)) = box12133_3_gram210_run0 := by decide +kernel

private theorem box12133_3_gram210_run : box12133_3_gram208_right.bind (run row12133Orientation.signs 3 0xa95151a95198) = box12133_3_gram210_run0 :=
  box12133_3_gram210_run0_eq

def box12133_3_gram210 : Tree 12 := .close 3 0xa95151a95198
private theorem box12133_3_gram210_checked : box12133_3_gram210.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram208_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram210_run (by decide +kernel)

def box12133_3_gram208 : Tree 12 := .split 5 0x54a1a941519891a451a4 1 8 (135838566457796) box12133_3_gram209 box12133_3_gram210
private theorem box12133_3_gram208_checked : box12133_3_gram208.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram202_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram208_run box12133_3_gram208_left_eq box12133_3_gram208_right_eq box12133_3_gram209_checked box12133_3_gram210_checked

def box12133_3_gram202 : Tree 12 := .split 2 0x90319184 1 10 (134601616162643) box12133_3_gram203 box12133_3_gram208
private theorem box12133_3_gram202_checked : box12133_3_gram202.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram201_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram202_run box12133_3_gram202_left_eq box12133_3_gram202_right_eq box12133_3_gram203_checked box12133_3_gram208_checked

private def box12133_3_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram201_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081))).map Grid.toRows)
private def box12133_3_gram211_run0 : Option (Grid 12) := box12133_3_gram211_run0Rows.map Grid.ofRows
private theorem box12133_3_gram211_run0_eq : (box12133_3_gram201_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081)) = box12133_3_gram211_run0 := by decide +kernel

private theorem box12133_3_gram211_run : box12133_3_gram201_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081) = box12133_3_gram211_run0 :=
  box12133_3_gram211_run0_eq

private def box12133_3_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram211_run0 0 0 1 10 (134601616162643) false).map Grid.toRows)
private def box12133_3_gram211_left : Option (Grid 12) := box12133_3_gram211_leftRows.map Grid.ofRows
private theorem box12133_3_gram211_left_eq : splitChild? row12133Orientation.signs box12133_3_gram211_run0 0 0 1 10 (134601616162643) false = box12133_3_gram211_left := by decide +kernel

private def box12133_3_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram211_run0 0 0 1 10 (134601616162643) true).map Grid.toRows)
private def box12133_3_gram211_right : Option (Grid 12) := box12133_3_gram211_rightRows.map Grid.ofRows
private theorem box12133_3_gram211_right_eq : splitChild? row12133Orientation.signs box12133_3_gram211_run0 0 0 1 10 (134601616162643) true = box12133_3_gram211_right := by decide +kernel

private def box12133_3_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram211_left.bind (run row12133Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box12133_3_gram212_run0 : Option (Grid 12) := box12133_3_gram212_run0Rows.map Grid.ofRows
private theorem box12133_3_gram212_run0_eq : (box12133_3_gram211_left.bind (run row12133Orientation.signs 1 0xb1a4)) = box12133_3_gram212_run0 := by decide +kernel

private theorem box12133_3_gram212_run : box12133_3_gram211_left.bind (run row12133Orientation.signs 1 0xb1a4) = box12133_3_gram212_run0 :=
  box12133_3_gram212_run0_eq

private def box12133_3_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram212_run0 0 0 1 8 (136349961869815) false).map Grid.toRows)
private def box12133_3_gram212_left : Option (Grid 12) := box12133_3_gram212_leftRows.map Grid.ofRows
private theorem box12133_3_gram212_left_eq : splitChild? row12133Orientation.signs box12133_3_gram212_run0 0 0 1 8 (136349961869815) false = box12133_3_gram212_left := by decide +kernel

private def box12133_3_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram212_run0 0 0 1 8 (136349961869815) true).map Grid.toRows)
private def box12133_3_gram212_right : Option (Grid 12) := box12133_3_gram212_rightRows.map Grid.ofRows
private theorem box12133_3_gram212_right_eq : splitChild? row12133Orientation.signs box12133_3_gram212_run0 0 0 1 8 (136349961869815) true = box12133_3_gram212_right := by decide +kernel

private def box12133_3_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram212_left.bind (run row12133Orientation.signs 15 0xa072a2b172b1b271ba41b731b198b1a4ba85b580ba84b0844081a8418031))).map Grid.toRows)
private def box12133_3_gram213_run0 : Option (Grid 12) := box12133_3_gram213_run0Rows.map Grid.ofRows
private theorem box12133_3_gram213_run0_eq : (box12133_3_gram212_left.bind (run row12133Orientation.signs 15 0xa072a2b172b1b271ba41b731b198b1a4ba85b580ba84b0844081a8418031)) = box12133_3_gram213_run0 := by decide +kernel

private theorem box12133_3_gram213_run : box12133_3_gram212_left.bind (run row12133Orientation.signs 15 0xa072a2b172b1b271ba41b731b198b1a4ba85b580ba84b0844081a8418031) = box12133_3_gram213_run0 :=
  box12133_3_gram213_run0_eq

def box12133_3_gram213 : Tree 12 := .close 15 0xa072a2b172b1b271ba41b731b198b1a4ba85b580ba84b0844081a8418031
private theorem box12133_3_gram213_checked : box12133_3_gram213.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram212_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram213_run (by decide +kernel)

private def box12133_3_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram212_right.bind (run row12133Orientation.signs 14 0xba85a8b1b5a1ba41ba85b1a4b580b198ba859184b084ba81a8418031))).map Grid.toRows)
private def box12133_3_gram214_run0 : Option (Grid 12) := box12133_3_gram214_run0Rows.map Grid.ofRows
private theorem box12133_3_gram214_run0_eq : (box12133_3_gram212_right.bind (run row12133Orientation.signs 14 0xba85a8b1b5a1ba41ba85b1a4b580b198ba859184b084ba81a8418031)) = box12133_3_gram214_run0 := by decide +kernel

private theorem box12133_3_gram214_run : box12133_3_gram212_right.bind (run row12133Orientation.signs 14 0xba85a8b1b5a1ba41ba85b1a4b580b198ba859184b084ba81a8418031) = box12133_3_gram214_run0 :=
  box12133_3_gram214_run0_eq

def box12133_3_gram214 : Tree 12 := .close 14 0xba85a8b1b5a1ba41ba85b1a4b580b198ba859184b084ba81a8418031
private theorem box12133_3_gram214_checked : box12133_3_gram214.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram212_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram214_run (by decide +kernel)

def box12133_3_gram212 : Tree 12 := .split 1 0xb1a4 1 8 (136349961869815) box12133_3_gram213 box12133_3_gram214
private theorem box12133_3_gram212_checked : box12133_3_gram212.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram211_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram212_run box12133_3_gram212_left_eq box12133_3_gram212_right_eq box12133_3_gram213_checked box12133_3_gram214_checked

private def box12133_3_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram211_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841))).map Grid.toRows)
private def box12133_3_gram215_run0 : Option (Grid 12) := box12133_3_gram215_run0Rows.map Grid.ofRows
private theorem box12133_3_gram215_run0_eq : (box12133_3_gram211_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841)) = box12133_3_gram215_run0 := by decide +kernel

private theorem box12133_3_gram215_run : box12133_3_gram211_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841) = box12133_3_gram215_run0 :=
  box12133_3_gram215_run0_eq

def box12133_3_gram215 : Tree 12 := .close 9 0x108551a454b8b581b1a4ba8551a4ba84a841
private theorem box12133_3_gram215_checked : box12133_3_gram215.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram211_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram215_run (by decide +kernel)

def box12133_3_gram211 : Tree 12 := .split 4 0xb580b084b4984081 1 10 (134601616162643) box12133_3_gram212 box12133_3_gram215
private theorem box12133_3_gram211_checked : box12133_3_gram211.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram201_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram211_run box12133_3_gram211_left_eq box12133_3_gram211_right_eq box12133_3_gram212_checked box12133_3_gram215_checked

def box12133_3_gram201 : Tree 12 := .split 0 0x0 4 8 (56017018513603) box12133_3_gram202 box12133_3_gram211
private theorem box12133_3_gram201_checked : box12133_3_gram201.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram200_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram201_run box12133_3_gram201_left_eq box12133_3_gram201_right_eq box12133_3_gram202_checked box12133_3_gram211_checked

private def box12133_3_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram200_right.bind (run row12133Orientation.signs 3 0xa94191848431))).map Grid.toRows)
private def box12133_3_gram216_run0 : Option (Grid 12) := box12133_3_gram216_run0Rows.map Grid.ofRows
private theorem box12133_3_gram216_run0_eq : (box12133_3_gram200_right.bind (run row12133Orientation.signs 3 0xa94191848431)) = box12133_3_gram216_run0 := by decide +kernel

private theorem box12133_3_gram216_run : box12133_3_gram200_right.bind (run row12133Orientation.signs 3 0xa94191848431) = box12133_3_gram216_run0 :=
  box12133_3_gram216_run0_eq

private def box12133_3_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram216_run0 0 0 4 8 (60581678151844) false).map Grid.toRows)
private def box12133_3_gram216_left : Option (Grid 12) := box12133_3_gram216_leftRows.map Grid.ofRows
private theorem box12133_3_gram216_left_eq : splitChild? row12133Orientation.signs box12133_3_gram216_run0 0 0 4 8 (60581678151844) false = box12133_3_gram216_left := by decide +kernel

private def box12133_3_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram216_run0 0 0 4 8 (60581678151844) true).map Grid.toRows)
private def box12133_3_gram216_right : Option (Grid 12) := box12133_3_gram216_rightRows.map Grid.ofRows
private theorem box12133_3_gram216_right_eq : splitChild? row12133Orientation.signs box12133_3_gram216_run0 0 0 4 8 (60581678151844) true = box12133_3_gram216_right := by decide +kernel

private def box12133_3_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram216_left.bind (run row12133Orientation.signs 16 0xa154548354a1438153a951a953985198a194a3919381a941a194918481434381))).map Grid.toRows)
private def box12133_3_gram217_run0 : Option (Grid 12) := box12133_3_gram217_run0Rows.map Grid.ofRows
private theorem box12133_3_gram217_run0_eq : (box12133_3_gram216_left.bind (run row12133Orientation.signs 16 0xa154548354a1438153a951a953985198a194a3919381a941a194918481434381)) = box12133_3_gram217_run0 := by decide +kernel

private theorem box12133_3_gram217_run : box12133_3_gram216_left.bind (run row12133Orientation.signs 16 0xa154548354a1438153a951a953985198a194a3919381a941a194918481434381) = box12133_3_gram217_run0 :=
  box12133_3_gram217_run0_eq

def box12133_3_gram217 : Tree 12 := .close 16 0xa154548354a1438153a951a953985198a194a3919381a941a194918481434381
private theorem box12133_3_gram217_checked : box12133_3_gram217.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram216_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram217_run (by decide +kernel)

private def box12133_3_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram216_right.bind (run row12133Orientation.signs 10 0xb580b084403143b1b38443b1ba94b498b1989184))).map Grid.toRows)
private def box12133_3_gram218_run0 : Option (Grid 12) := box12133_3_gram218_run0Rows.map Grid.ofRows
private theorem box12133_3_gram218_run0_eq : (box12133_3_gram216_right.bind (run row12133Orientation.signs 10 0xb580b084403143b1b38443b1ba94b498b1989184)) = box12133_3_gram218_run0 := by decide +kernel

private theorem box12133_3_gram218_run : box12133_3_gram216_right.bind (run row12133Orientation.signs 10 0xb580b084403143b1b38443b1ba94b498b1989184) = box12133_3_gram218_run0 :=
  box12133_3_gram218_run0_eq

private def box12133_3_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram218_run0 0 0 1 10 (134601616162643) false).map Grid.toRows)
private def box12133_3_gram218_left : Option (Grid 12) := box12133_3_gram218_leftRows.map Grid.ofRows
private theorem box12133_3_gram218_left_eq : splitChild? row12133Orientation.signs box12133_3_gram218_run0 0 0 1 10 (134601616162643) false = box12133_3_gram218_left := by decide +kernel

private def box12133_3_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram218_run0 0 0 1 10 (134601616162643) true).map Grid.toRows)
private def box12133_3_gram218_right : Option (Grid 12) := box12133_3_gram218_rightRows.map Grid.ofRows
private theorem box12133_3_gram218_right_eq : splitChild? row12133Orientation.signs box12133_3_gram218_run0 0 0 1 10 (134601616162643) true = box12133_3_gram218_right := by decide +kernel

private theorem box12133_3_gram219_run : box12133_3_gram218_left.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram218_left :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram218_left

private def box12133_3_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram218_left 0 0 1 8 (182293738467435) false).map Grid.toRows)
private def box12133_3_gram219_left : Option (Grid 12) := box12133_3_gram219_leftRows.map Grid.ofRows
private theorem box12133_3_gram219_left_eq : splitChild? row12133Orientation.signs box12133_3_gram218_left 0 0 1 8 (182293738467435) false = box12133_3_gram219_left := by decide +kernel

private def box12133_3_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram218_left 0 0 1 8 (182293738467435) true).map Grid.toRows)
private def box12133_3_gram219_right : Option (Grid 12) := box12133_3_gram219_rightRows.map Grid.ofRows
private theorem box12133_3_gram219_right_eq : splitChild? row12133Orientation.signs box12133_3_gram218_left 0 0 1 8 (182293738467435) true = box12133_3_gram219_right := by decide +kernel

private def box12133_3_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram219_left.bind (run row12133Orientation.signs 4 0xb841b1a4ba85a841))).map Grid.toRows)
private def box12133_3_gram220_run0 : Option (Grid 12) := box12133_3_gram220_run0Rows.map Grid.ofRows
private theorem box12133_3_gram220_run0_eq : (box12133_3_gram219_left.bind (run row12133Orientation.signs 4 0xb841b1a4ba85a841)) = box12133_3_gram220_run0 := by decide +kernel

private theorem box12133_3_gram220_run : box12133_3_gram219_left.bind (run row12133Orientation.signs 4 0xb841b1a4ba85a841) = box12133_3_gram220_run0 :=
  box12133_3_gram220_run0_eq

def box12133_3_gram220 : Tree 12 := .close 4 0xb841b1a4ba85a841
private theorem box12133_3_gram220_checked : box12133_3_gram220.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram219_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram220_run (by decide +kernel)

private def box12133_3_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram219_right.bind (run row12133Orientation.signs 7 0x51a4519454b154a1b19851989184))).map Grid.toRows)
private def box12133_3_gram221_run0 : Option (Grid 12) := box12133_3_gram221_run0Rows.map Grid.ofRows
private theorem box12133_3_gram221_run0_eq : (box12133_3_gram219_right.bind (run row12133Orientation.signs 7 0x51a4519454b154a1b19851989184)) = box12133_3_gram221_run0 := by decide +kernel

private theorem box12133_3_gram221_run : box12133_3_gram219_right.bind (run row12133Orientation.signs 7 0x51a4519454b154a1b19851989184) = box12133_3_gram221_run0 :=
  box12133_3_gram221_run0_eq

def box12133_3_gram221 : Tree 12 := .close 7 0x51a4519454b154a1b19851989184
private theorem box12133_3_gram221_checked : box12133_3_gram221.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram219_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram221_run (by decide +kernel)

def box12133_3_gram219 : Tree 12 := .split 0 0x0 1 8 (182293738467435) box12133_3_gram220 box12133_3_gram221
private theorem box12133_3_gram219_checked : box12133_3_gram219.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram218_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram219_run box12133_3_gram219_left_eq box12133_3_gram219_right_eq box12133_3_gram220_checked box12133_3_gram221_checked

private def box12133_3_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram218_right.bind (run row12133Orientation.signs 7 0x915454a151a9519891a451a4a941))).map Grid.toRows)
private def box12133_3_gram222_run0 : Option (Grid 12) := box12133_3_gram222_run0Rows.map Grid.ofRows
private theorem box12133_3_gram222_run0_eq : (box12133_3_gram218_right.bind (run row12133Orientation.signs 7 0x915454a151a9519891a451a4a941)) = box12133_3_gram222_run0 := by decide +kernel

private theorem box12133_3_gram222_run : box12133_3_gram218_right.bind (run row12133Orientation.signs 7 0x915454a151a9519891a451a4a941) = box12133_3_gram222_run0 :=
  box12133_3_gram222_run0_eq

def box12133_3_gram222 : Tree 12 := .close 7 0x915454a151a9519891a451a4a941
private theorem box12133_3_gram222_checked : box12133_3_gram222.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram218_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram222_run (by decide +kernel)

def box12133_3_gram218 : Tree 12 := .split 10 0xb580b084403143b1b38443b1ba94b498b1989184 1 10 (134601616162643) box12133_3_gram219 box12133_3_gram222
private theorem box12133_3_gram218_checked : box12133_3_gram218.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram216_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram218_run box12133_3_gram218_left_eq box12133_3_gram218_right_eq box12133_3_gram219_checked box12133_3_gram222_checked

def box12133_3_gram216 : Tree 12 := .split 3 0xa94191848431 4 8 (60581678151844) box12133_3_gram217 box12133_3_gram218
private theorem box12133_3_gram216_checked : box12133_3_gram216.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram200_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram216_run box12133_3_gram216_left_eq box12133_3_gram216_right_eq box12133_3_gram217_checked box12133_3_gram218_checked

def box12133_3_gram200 : Tree 12 := .split 0 0x0 1 8 (159321850168625) box12133_3_gram201 box12133_3_gram216
private theorem box12133_3_gram200_checked : box12133_3_gram200.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram199_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram200_run box12133_3_gram200_left_eq box12133_3_gram200_right_eq box12133_3_gram201_checked box12133_3_gram216_checked

private def box12133_3_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram199_right.bind (run row12133Orientation.signs 4 0x91a4a94191a451a4))).map Grid.toRows)
private def box12133_3_gram223_run0 : Option (Grid 12) := box12133_3_gram223_run0Rows.map Grid.ofRows
private theorem box12133_3_gram223_run0_eq : (box12133_3_gram199_right.bind (run row12133Orientation.signs 4 0x91a4a94191a451a4)) = box12133_3_gram223_run0 := by decide +kernel

private theorem box12133_3_gram223_run : box12133_3_gram199_right.bind (run row12133Orientation.signs 4 0x91a4a94191a451a4) = box12133_3_gram223_run0 :=
  box12133_3_gram223_run0_eq

private def box12133_3_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram223_run0 0 0 4 8 (56017018513603) false).map Grid.toRows)
private def box12133_3_gram223_left : Option (Grid 12) := box12133_3_gram223_leftRows.map Grid.ofRows
private theorem box12133_3_gram223_left_eq : splitChild? row12133Orientation.signs box12133_3_gram223_run0 0 0 4 8 (56017018513603) false = box12133_3_gram223_left := by decide +kernel

private def box12133_3_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram223_run0 0 0 4 8 (56017018513603) true).map Grid.toRows)
private def box12133_3_gram223_right : Option (Grid 12) := box12133_3_gram223_rightRows.map Grid.ofRows
private theorem box12133_3_gram223_right_eq : splitChild? row12133Orientation.signs box12133_3_gram223_run0 0 0 4 8 (56017018513603) true = box12133_3_gram223_right := by decide +kernel

private def box12133_3_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram223_left.bind (run row12133Orientation.signs 9 0x5194918454a1849154915198a19481949184))).map Grid.toRows)
private def box12133_3_gram224_run0 : Option (Grid 12) := box12133_3_gram224_run0Rows.map Grid.ofRows
private theorem box12133_3_gram224_run0_eq : (box12133_3_gram223_left.bind (run row12133Orientation.signs 9 0x5194918454a1849154915198a19481949184)) = box12133_3_gram224_run0 := by decide +kernel

private theorem box12133_3_gram224_run : box12133_3_gram223_left.bind (run row12133Orientation.signs 9 0x5194918454a1849154915198a19481949184) = box12133_3_gram224_run0 :=
  box12133_3_gram224_run0_eq

def box12133_3_gram224 : Tree 12 := .close 9 0x5194918454a1849154915198a19481949184
private theorem box12133_3_gram224_checked : box12133_3_gram224.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram223_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram224_run (by decide +kernel)

private def box12133_3_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram223_right.bind (run row12133Orientation.signs 5 0x91a4b194a9415198b498))).map Grid.toRows)
private def box12133_3_gram225_run0 : Option (Grid 12) := box12133_3_gram225_run0Rows.map Grid.ofRows
private theorem box12133_3_gram225_run0_eq : (box12133_3_gram223_right.bind (run row12133Orientation.signs 5 0x91a4b194a9415198b498)) = box12133_3_gram225_run0 := by decide +kernel

private theorem box12133_3_gram225_run : box12133_3_gram223_right.bind (run row12133Orientation.signs 5 0x91a4b194a9415198b498) = box12133_3_gram225_run0 :=
  box12133_3_gram225_run0_eq

private def box12133_3_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram225_run0 0 0 1 8 (151096691017354) false).map Grid.toRows)
private def box12133_3_gram225_left : Option (Grid 12) := box12133_3_gram225_leftRows.map Grid.ofRows
private theorem box12133_3_gram225_left_eq : splitChild? row12133Orientation.signs box12133_3_gram225_run0 0 0 1 8 (151096691017354) false = box12133_3_gram225_left := by decide +kernel

private def box12133_3_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram225_run0 0 0 1 8 (151096691017354) true).map Grid.toRows)
private def box12133_3_gram225_right : Option (Grid 12) := box12133_3_gram225_rightRows.map Grid.ofRows
private theorem box12133_3_gram225_right_eq : splitChild? row12133Orientation.signs box12133_3_gram225_run0 0 0 1 8 (151096691017354) true = box12133_3_gram225_right := by decide +kernel

private def box12133_3_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram225_left.bind (run row12133Orientation.signs 4 0x51a454b8b581b198))).map Grid.toRows)
private def box12133_3_gram226_run0 : Option (Grid 12) := box12133_3_gram226_run0Rows.map Grid.ofRows
private theorem box12133_3_gram226_run0_eq : (box12133_3_gram225_left.bind (run row12133Orientation.signs 4 0x51a454b8b581b198)) = box12133_3_gram226_run0 := by decide +kernel

private theorem box12133_3_gram226_run : box12133_3_gram225_left.bind (run row12133Orientation.signs 4 0x51a454b8b581b198) = box12133_3_gram226_run0 :=
  box12133_3_gram226_run0_eq

def box12133_3_gram226 : Tree 12 := .close 4 0x51a454b8b581b198
private theorem box12133_3_gram226_checked : box12133_3_gram226.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram225_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram226_run (by decide +kernel)

private def box12133_3_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram225_right.bind (run row12133Orientation.signs 4 0xa15454b85198b581))).map Grid.toRows)
private def box12133_3_gram227_run0 : Option (Grid 12) := box12133_3_gram227_run0Rows.map Grid.ofRows
private theorem box12133_3_gram227_run0_eq : (box12133_3_gram225_right.bind (run row12133Orientation.signs 4 0xa15454b85198b581)) = box12133_3_gram227_run0 := by decide +kernel

private theorem box12133_3_gram227_run : box12133_3_gram225_right.bind (run row12133Orientation.signs 4 0xa15454b85198b581) = box12133_3_gram227_run0 :=
  box12133_3_gram227_run0_eq

def box12133_3_gram227 : Tree 12 := .close 4 0xa15454b85198b581
private theorem box12133_3_gram227_checked : box12133_3_gram227.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram225_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram227_run (by decide +kernel)

def box12133_3_gram225 : Tree 12 := .split 5 0x91a4b194a9415198b498 1 8 (151096691017354) box12133_3_gram226 box12133_3_gram227
private theorem box12133_3_gram225_checked : box12133_3_gram225.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram223_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram225_run box12133_3_gram225_left_eq box12133_3_gram225_right_eq box12133_3_gram226_checked box12133_3_gram227_checked

def box12133_3_gram223 : Tree 12 := .split 4 0x91a4a94191a451a4 4 8 (56017018513603) box12133_3_gram224 box12133_3_gram225
private theorem box12133_3_gram223_checked : box12133_3_gram223.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram199_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram223_run box12133_3_gram223_left_eq box12133_3_gram223_right_eq box12133_3_gram224_checked box12133_3_gram225_checked

def box12133_3_gram199 : Tree 12 := .split 1 0x9184 1 10 (158156286363844) box12133_3_gram200 box12133_3_gram223
private theorem box12133_3_gram199_checked : box12133_3_gram199.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram198_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram199_run box12133_3_gram199_left_eq box12133_3_gram199_right_eq box12133_3_gram200_checked box12133_3_gram223_checked

private def box12133_3_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram198_right.bind (run row12133Orientation.signs 32 0x21a4a254a15442b3b24354b142513251539842b651a4b38493845183b24343b154b8b49864a742b6b184b59374b184b964b9b4985398b784b3849384b18474b143b184b9b498b384b18443b184b9b498b18484b9b498b19484b9b498))).map Grid.toRows)
private def box12133_3_gram228_run0 : Option (Grid 12) := box12133_3_gram228_run0Rows.map Grid.ofRows
private theorem box12133_3_gram228_run0_eq : (box12133_3_gram198_right.bind (run row12133Orientation.signs 32 0x21a4a254a15442b3b24354b142513251539842b651a4b38493845183b24343b154b8b49864a742b6b184b59374b184b964b9b4985398b784b3849384b18474b143b184b9b498b384b18443b184b9b498b18484b9b498b19484b9b498)) = box12133_3_gram228_run0 := by decide +kernel

private def box12133_3_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram228_run0.bind (run row12133Orientation.signs 14 0x21a4a254a15442b3b24354b142513251539842b651a4b38493845183))).map Grid.toRows)
private def box12133_3_gram228_run32 : Option (Grid 12) := box12133_3_gram228_run32Rows.map Grid.ofRows
private theorem box12133_3_gram228_run32_eq : (box12133_3_gram228_run0.bind (run row12133Orientation.signs 14 0x21a4a254a15442b3b24354b142513251539842b651a4b38493845183)) = box12133_3_gram228_run32 := by decide +kernel

private theorem box12133_3_gram228_run : box12133_3_gram198_right.bind (run row12133Orientation.signs 46 0x21a4a254a15442b3b24354b142513251539842b651a4b38493845183b24343b154b8b49864a742b6b184b59374b184b964b9b4985398b784b3849384b18474b143b184b9b498b384b18443b184b9b498b18484b9b498b19484b9b498) = box12133_3_gram228_run32 :=
  run_from_eq row12133Orientation.signs 32 14 0x21a4a254a15442b3b24354b142513251539842b651a4b38493845183b24343b154b8b49864a742b6b184b59374b184b964b9b4985398b784b3849384b18474b143b184b9b498b384b18443b184b9b498b18484b9b498b19484b9b498 box12133_3_gram228_run0_eq (box12133_3_gram228_run32_eq)

def box12133_3_gram228 : Tree 12 := .close 46 0x21a4a254a15442b3b24354b142513251539842b651a4b38493845183b24343b154b8b49864a742b6b184b59374b184b964b9b4985398b784b3849384b18474b143b184b9b498b384b18443b184b9b498b18484b9b498b19484b9b498
private theorem box12133_3_gram228_checked : box12133_3_gram228.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram198_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram228_run (by decide +kernel)

def box12133_3_gram198 : Tree 12 := .split 0 0x0 4 8 (95205771870564) box12133_3_gram199 box12133_3_gram228
theorem box12133_3_gram198_checked : box12133_3_gram198.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram160_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram198_run box12133_3_gram198_left_eq box12133_3_gram198_right_eq box12133_3_gram199_checked box12133_3_gram228_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
