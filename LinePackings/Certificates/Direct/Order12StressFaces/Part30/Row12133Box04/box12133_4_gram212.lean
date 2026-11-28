module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.Bounds

/-! # Gram checks for row 12133 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_4_gram212_run : box12133_4_gram174_right.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram174_right :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram174_right

private def box12133_4_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram174_right 0 0 4 8 (95990748326034) false).map Grid.toRows)
private def box12133_4_gram212_left : Option (Grid 12) := box12133_4_gram212_leftRows.map Grid.ofRows
private theorem box12133_4_gram212_left_eq : splitChild? row12133Orientation.signs box12133_4_gram174_right 0 0 4 8 (95990748326034) false = box12133_4_gram212_left := by decide +kernel

private def box12133_4_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram174_right 0 0 4 8 (95990748326034) true).map Grid.toRows)
private def box12133_4_gram212_right : Option (Grid 12) := box12133_4_gram212_rightRows.map Grid.ofRows
private theorem box12133_4_gram212_right_eq : splitChild? row12133Orientation.signs box12133_4_gram174_right 0 0 4 8 (95990748326034) true = box12133_4_gram212_right := by decide +kernel

private def box12133_4_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram212_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_4_gram213_run0 : Option (Grid 12) := box12133_4_gram213_run0Rows.map Grid.ofRows
private theorem box12133_4_gram213_run0_eq : (box12133_4_gram212_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_4_gram213_run0 := by decide +kernel

private theorem box12133_4_gram213_run : box12133_4_gram212_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_4_gram213_run0 :=
  box12133_4_gram213_run0_eq

private def box12133_4_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram213_run0 0 0 1 10 (158702531986860) false).map Grid.toRows)
private def box12133_4_gram213_left : Option (Grid 12) := box12133_4_gram213_leftRows.map Grid.ofRows
private theorem box12133_4_gram213_left_eq : splitChild? row12133Orientation.signs box12133_4_gram213_run0 0 0 1 10 (158702531986860) false = box12133_4_gram213_left := by decide +kernel

private def box12133_4_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram213_run0 0 0 1 10 (158702531986860) true).map Grid.toRows)
private def box12133_4_gram213_right : Option (Grid 12) := box12133_4_gram213_rightRows.map Grid.ofRows
private theorem box12133_4_gram213_right_eq : splitChild? row12133Orientation.signs box12133_4_gram213_run0 0 0 1 10 (158702531986860) true = box12133_4_gram213_right := by decide +kernel

private theorem box12133_4_gram214_run : box12133_4_gram213_left.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram213_left :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram213_left

private def box12133_4_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram213_left 0 0 1 8 (159850790940001) false).map Grid.toRows)
private def box12133_4_gram214_left : Option (Grid 12) := box12133_4_gram214_leftRows.map Grid.ofRows
private theorem box12133_4_gram214_left_eq : splitChild? row12133Orientation.signs box12133_4_gram213_left 0 0 1 8 (159850790940001) false = box12133_4_gram214_left := by decide +kernel

private def box12133_4_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram213_left 0 0 1 8 (159850790940001) true).map Grid.toRows)
private def box12133_4_gram214_right : Option (Grid 12) := box12133_4_gram214_rightRows.map Grid.ofRows
private theorem box12133_4_gram214_right_eq : splitChild? row12133Orientation.signs box12133_4_gram213_left 0 0 1 8 (159850790940001) true = box12133_4_gram214_right := by decide +kernel

private def box12133_4_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram214_left.bind (run row12133Orientation.signs 1 0x9381))).map Grid.toRows)
private def box12133_4_gram215_run0 : Option (Grid 12) := box12133_4_gram215_run0Rows.map Grid.ofRows
private theorem box12133_4_gram215_run0_eq : (box12133_4_gram214_left.bind (run row12133Orientation.signs 1 0x9381)) = box12133_4_gram215_run0 := by decide +kernel

private theorem box12133_4_gram215_run : box12133_4_gram214_left.bind (run row12133Orientation.signs 1 0x9381) = box12133_4_gram215_run0 :=
  box12133_4_gram215_run0_eq

private def box12133_4_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram215_run0 0 0 4 8 (56947844126972) false).map Grid.toRows)
private def box12133_4_gram215_left : Option (Grid 12) := box12133_4_gram215_leftRows.map Grid.ofRows
private theorem box12133_4_gram215_left_eq : splitChild? row12133Orientation.signs box12133_4_gram215_run0 0 0 4 8 (56947844126972) false = box12133_4_gram215_left := by decide +kernel

private def box12133_4_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram215_run0 0 0 4 8 (56947844126972) true).map Grid.toRows)
private def box12133_4_gram215_right : Option (Grid 12) := box12133_4_gram215_rightRows.map Grid.ofRows
private theorem box12133_4_gram215_right_eq : splitChild? row12133Orientation.signs box12133_4_gram215_run0 0 0 4 8 (56947844126972) true = box12133_4_gram215_right := by decide +kernel

private def box12133_4_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram215_left.bind (run row12133Orientation.signs 4 0x9031b49893849184))).map Grid.toRows)
private def box12133_4_gram216_run0 : Option (Grid 12) := box12133_4_gram216_run0Rows.map Grid.ofRows
private theorem box12133_4_gram216_run0_eq : (box12133_4_gram215_left.bind (run row12133Orientation.signs 4 0x9031b49893849184)) = box12133_4_gram216_run0 := by decide +kernel

private theorem box12133_4_gram216_run : box12133_4_gram215_left.bind (run row12133Orientation.signs 4 0x9031b49893849184) = box12133_4_gram216_run0 :=
  box12133_4_gram216_run0_eq

private def box12133_4_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram216_run0 0 0 1 10 (135236266643701) false).map Grid.toRows)
private def box12133_4_gram216_left : Option (Grid 12) := box12133_4_gram216_leftRows.map Grid.ofRows
private theorem box12133_4_gram216_left_eq : splitChild? row12133Orientation.signs box12133_4_gram216_run0 0 0 1 10 (135236266643701) false = box12133_4_gram216_left := by decide +kernel

private def box12133_4_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram216_run0 0 0 1 10 (135236266643701) true).map Grid.toRows)
private def box12133_4_gram216_right : Option (Grid 12) := box12133_4_gram216_rightRows.map Grid.ofRows
private theorem box12133_4_gram216_right_eq : splitChild? row12133Orientation.signs box12133_4_gram216_run0 0 0 1 10 (135236266643701) true = box12133_4_gram216_right := by decide +kernel

private def box12133_4_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram216_left.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_4_gram217_run0 : Option (Grid 12) := box12133_4_gram217_run0Rows.map Grid.ofRows
private theorem box12133_4_gram217_run0_eq : (box12133_4_gram216_left.bind (run row12133Orientation.signs 1 0xa941)) = box12133_4_gram217_run0 := by decide +kernel

private theorem box12133_4_gram217_run : box12133_4_gram216_left.bind (run row12133Orientation.signs 1 0xa941) = box12133_4_gram217_run0 :=
  box12133_4_gram217_run0_eq

private def box12133_4_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram217_run0 0 0 1 8 (136958655073413) false).map Grid.toRows)
private def box12133_4_gram217_left : Option (Grid 12) := box12133_4_gram217_leftRows.map Grid.ofRows
private theorem box12133_4_gram217_left_eq : splitChild? row12133Orientation.signs box12133_4_gram217_run0 0 0 1 8 (136958655073413) false = box12133_4_gram217_left := by decide +kernel

private def box12133_4_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram217_run0 0 0 1 8 (136958655073413) true).map Grid.toRows)
private def box12133_4_gram217_right : Option (Grid 12) := box12133_4_gram217_rightRows.map Grid.ofRows
private theorem box12133_4_gram217_right_eq : splitChild? row12133Orientation.signs box12133_4_gram217_run0 0 0 1 8 (136958655073413) true = box12133_4_gram217_right := by decide +kernel

private def box12133_4_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram217_left.bind (run row12133Orientation.signs 10 0xb58053805398b098509890849381908140818031))).map Grid.toRows)
private def box12133_4_gram218_run0 : Option (Grid 12) := box12133_4_gram218_run0Rows.map Grid.ofRows
private theorem box12133_4_gram218_run0_eq : (box12133_4_gram217_left.bind (run row12133Orientation.signs 10 0xb58053805398b098509890849381908140818031)) = box12133_4_gram218_run0 := by decide +kernel

private theorem box12133_4_gram218_run : box12133_4_gram217_left.bind (run row12133Orientation.signs 10 0xb58053805398b098509890849381908140818031) = box12133_4_gram218_run0 :=
  box12133_4_gram218_run0_eq

private def box12133_4_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram218_run0 0 0 4 8 (37426392027441) false).map Grid.toRows)
private def box12133_4_gram218_left : Option (Grid 12) := box12133_4_gram218_leftRows.map Grid.ofRows
private theorem box12133_4_gram218_left_eq : splitChild? row12133Orientation.signs box12133_4_gram218_run0 0 0 4 8 (37426392027441) false = box12133_4_gram218_left := by decide +kernel

private def box12133_4_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram218_run0 0 0 4 8 (37426392027441) true).map Grid.toRows)
private def box12133_4_gram218_right : Option (Grid 12) := box12133_4_gram218_rightRows.map Grid.ofRows
private theorem box12133_4_gram218_right_eq : splitChild? row12133Orientation.signs box12133_4_gram218_run0 0 0 4 8 (37426392027441) true = box12133_4_gram218_right := by decide +kernel

private def box12133_4_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram218_left.bind (run row12133Orientation.signs 17 0xb052b2a1ba81b5815081a25151a9b1985198b098ba8551a49184908454834381a841))).map Grid.toRows)
private def box12133_4_gram219_run0 : Option (Grid 12) := box12133_4_gram219_run0Rows.map Grid.ofRows
private theorem box12133_4_gram219_run0_eq : (box12133_4_gram218_left.bind (run row12133Orientation.signs 17 0xb052b2a1ba81b5815081a25151a9b1985198b098ba8551a49184908454834381a841)) = box12133_4_gram219_run0 := by decide +kernel

private theorem box12133_4_gram219_run : box12133_4_gram218_left.bind (run row12133Orientation.signs 17 0xb052b2a1ba81b5815081a25151a9b1985198b098ba8551a49184908454834381a841) = box12133_4_gram219_run0 :=
  box12133_4_gram219_run0_eq

def box12133_4_gram219 : Tree 12 := .close 17 0xb052b2a1ba81b5815081a25151a9b1985198b098ba8551a49184908454834381a841
private theorem box12133_4_gram219_checked : box12133_4_gram219.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram218_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram219_run (by decide +kernel)

private def box12133_4_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram218_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_4_gram220_run0 : Option (Grid 12) := box12133_4_gram220_run0Rows.map Grid.ofRows
private theorem box12133_4_gram220_run0_eq : (box12133_4_gram218_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_4_gram220_run0 := by decide +kernel

private theorem box12133_4_gram220_run : box12133_4_gram218_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_4_gram220_run0 :=
  box12133_4_gram220_run0_eq

def box12133_4_gram220 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_4_gram220_checked : box12133_4_gram220.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram218_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram220_run (by decide +kernel)

def box12133_4_gram218 : Tree 12 := .split 10 0xb58053805398b098509890849381908140818031 4 8 (37426392027441) box12133_4_gram219 box12133_4_gram220
private theorem box12133_4_gram218_checked : box12133_4_gram218.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram217_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram218_run box12133_4_gram218_left_eq box12133_4_gram218_right_eq box12133_4_gram219_checked box12133_4_gram220_checked

private def box12133_4_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram217_right.bind (run row12133Orientation.signs 16 0x805151a951a454b8b493a941b580b09893849184908493814381908140818031))).map Grid.toRows)
private def box12133_4_gram221_run0 : Option (Grid 12) := box12133_4_gram221_run0Rows.map Grid.ofRows
private theorem box12133_4_gram221_run0_eq : (box12133_4_gram217_right.bind (run row12133Orientation.signs 16 0x805151a951a454b8b493a941b580b09893849184908493814381908140818031)) = box12133_4_gram221_run0 := by decide +kernel

private theorem box12133_4_gram221_run : box12133_4_gram217_right.bind (run row12133Orientation.signs 16 0x805151a951a454b8b493a941b580b09893849184908493814381908140818031) = box12133_4_gram221_run0 :=
  box12133_4_gram221_run0_eq

def box12133_4_gram221 : Tree 12 := .close 16 0x805151a951a454b8b493a941b580b09893849184908493814381908140818031
private theorem box12133_4_gram221_checked : box12133_4_gram221.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram217_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram221_run (by decide +kernel)

def box12133_4_gram217 : Tree 12 := .split 1 0xa941 1 8 (136958655073413) box12133_4_gram218 box12133_4_gram221
private theorem box12133_4_gram217_checked : box12133_4_gram217.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram216_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram217_run box12133_4_gram217_left_eq box12133_4_gram217_right_eq box12133_4_gram218_checked box12133_4_gram221_checked

private def box12133_4_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram216_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4))).map Grid.toRows)
private def box12133_4_gram222_run0 : Option (Grid 12) := box12133_4_gram222_run0Rows.map Grid.ofRows
private theorem box12133_4_gram222_run0_eq : (box12133_4_gram216_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4)) = box12133_4_gram222_run0 := by decide +kernel

private theorem box12133_4_gram222_run : box12133_4_gram216_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4) = box12133_4_gram222_run0 :=
  box12133_4_gram222_run0_eq

private def box12133_4_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram222_run0 0 0 1 8 (136327312009090) false).map Grid.toRows)
private def box12133_4_gram222_left : Option (Grid 12) := box12133_4_gram222_leftRows.map Grid.ofRows
private theorem box12133_4_gram222_left_eq : splitChild? row12133Orientation.signs box12133_4_gram222_run0 0 0 1 8 (136327312009090) false = box12133_4_gram222_left := by decide +kernel

private def box12133_4_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram222_run0 0 0 1 8 (136327312009090) true).map Grid.toRows)
private def box12133_4_gram222_right : Option (Grid 12) := box12133_4_gram222_rightRows.map Grid.ofRows
private theorem box12133_4_gram222_right_eq : splitChild? row12133Orientation.signs box12133_4_gram222_run0 0 0 1 8 (136327312009090) true = box12133_4_gram222_right := by decide +kernel

private def box12133_4_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram222_left.bind (run row12133Orientation.signs 9 0xa1545483518353a953989384a39193814381))).map Grid.toRows)
private def box12133_4_gram223_run0 : Option (Grid 12) := box12133_4_gram223_run0Rows.map Grid.ofRows
private theorem box12133_4_gram223_run0_eq : (box12133_4_gram222_left.bind (run row12133Orientation.signs 9 0xa1545483518353a953989384a39193814381)) = box12133_4_gram223_run0 := by decide +kernel

private theorem box12133_4_gram223_run : box12133_4_gram222_left.bind (run row12133Orientation.signs 9 0xa1545483518353a953989384a39193814381) = box12133_4_gram223_run0 :=
  box12133_4_gram223_run0_eq

def box12133_4_gram223 : Tree 12 := .close 9 0xa1545483518353a953989384a39193814381
private theorem box12133_4_gram223_checked : box12133_4_gram223.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram222_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram223_run (by decide +kernel)

private def box12133_4_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram222_right.bind (run row12133Orientation.signs 3 0xa95151a95198))).map Grid.toRows)
private def box12133_4_gram224_run0 : Option (Grid 12) := box12133_4_gram224_run0Rows.map Grid.ofRows
private theorem box12133_4_gram224_run0_eq : (box12133_4_gram222_right.bind (run row12133Orientation.signs 3 0xa95151a95198)) = box12133_4_gram224_run0 := by decide +kernel

private theorem box12133_4_gram224_run : box12133_4_gram222_right.bind (run row12133Orientation.signs 3 0xa95151a95198) = box12133_4_gram224_run0 :=
  box12133_4_gram224_run0_eq

def box12133_4_gram224 : Tree 12 := .close 3 0xa95151a95198
private theorem box12133_4_gram224_checked : box12133_4_gram224.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram222_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram224_run (by decide +kernel)

def box12133_4_gram222 : Tree 12 := .split 5 0x54a1a941519891a451a4 1 8 (136327312009090) box12133_4_gram223 box12133_4_gram224
private theorem box12133_4_gram222_checked : box12133_4_gram222.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram216_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram222_run box12133_4_gram222_left_eq box12133_4_gram222_right_eq box12133_4_gram223_checked box12133_4_gram224_checked

def box12133_4_gram216 : Tree 12 := .split 4 0x9031b49893849184 1 10 (135236266643701) box12133_4_gram217 box12133_4_gram222
private theorem box12133_4_gram216_checked : box12133_4_gram216.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram215_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram216_run box12133_4_gram216_left_eq box12133_4_gram216_right_eq box12133_4_gram217_checked box12133_4_gram222_checked

private def box12133_4_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram215_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081))).map Grid.toRows)
private def box12133_4_gram225_run0 : Option (Grid 12) := box12133_4_gram225_run0Rows.map Grid.ofRows
private theorem box12133_4_gram225_run0_eq : (box12133_4_gram215_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081)) = box12133_4_gram225_run0 := by decide +kernel

private theorem box12133_4_gram225_run : box12133_4_gram215_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081) = box12133_4_gram225_run0 :=
  box12133_4_gram225_run0_eq

private def box12133_4_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram225_run0 0 0 1 10 (135236266643701) false).map Grid.toRows)
private def box12133_4_gram225_left : Option (Grid 12) := box12133_4_gram225_leftRows.map Grid.ofRows
private theorem box12133_4_gram225_left_eq : splitChild? row12133Orientation.signs box12133_4_gram225_run0 0 0 1 10 (135236266643701) false = box12133_4_gram225_left := by decide +kernel

private def box12133_4_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram225_run0 0 0 1 10 (135236266643701) true).map Grid.toRows)
private def box12133_4_gram225_right : Option (Grid 12) := box12133_4_gram225_rightRows.map Grid.ofRows
private theorem box12133_4_gram225_right_eq : splitChild? row12133Orientation.signs box12133_4_gram225_run0 0 0 1 10 (135236266643701) true = box12133_4_gram225_right := by decide +kernel

private def box12133_4_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram225_left.bind (run row12133Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box12133_4_gram226_run0 : Option (Grid 12) := box12133_4_gram226_run0Rows.map Grid.ofRows
private theorem box12133_4_gram226_run0_eq : (box12133_4_gram225_left.bind (run row12133Orientation.signs 1 0xb1a4)) = box12133_4_gram226_run0 := by decide +kernel

private theorem box12133_4_gram226_run : box12133_4_gram225_left.bind (run row12133Orientation.signs 1 0xb1a4) = box12133_4_gram226_run0 :=
  box12133_4_gram226_run0_eq

private def box12133_4_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram226_run0 0 0 1 8 (136958655073413) false).map Grid.toRows)
private def box12133_4_gram226_left : Option (Grid 12) := box12133_4_gram226_leftRows.map Grid.ofRows
private theorem box12133_4_gram226_left_eq : splitChild? row12133Orientation.signs box12133_4_gram226_run0 0 0 1 8 (136958655073413) false = box12133_4_gram226_left := by decide +kernel

private def box12133_4_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram226_run0 0 0 1 8 (136958655073413) true).map Grid.toRows)
private def box12133_4_gram226_right : Option (Grid 12) := box12133_4_gram226_rightRows.map Grid.ofRows
private theorem box12133_4_gram226_right_eq : splitChild? row12133Orientation.signs box12133_4_gram226_run0 0 0 1 8 (136958655073413) true = box12133_4_gram226_right := by decide +kernel

private def box12133_4_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram226_left.bind (run row12133Orientation.signs 16 0xa072a2b172b1ba81b271b731b198b1a4ba85b580ba849184b0844081a8418031))).map Grid.toRows)
private def box12133_4_gram227_run0 : Option (Grid 12) := box12133_4_gram227_run0Rows.map Grid.ofRows
private theorem box12133_4_gram227_run0_eq : (box12133_4_gram226_left.bind (run row12133Orientation.signs 16 0xa072a2b172b1ba81b271b731b198b1a4ba85b580ba849184b0844081a8418031)) = box12133_4_gram227_run0 := by decide +kernel

private theorem box12133_4_gram227_run : box12133_4_gram226_left.bind (run row12133Orientation.signs 16 0xa072a2b172b1ba81b271b731b198b1a4ba85b580ba849184b0844081a8418031) = box12133_4_gram227_run0 :=
  box12133_4_gram227_run0_eq

def box12133_4_gram227 : Tree 12 := .close 16 0xa072a2b172b1ba81b271b731b198b1a4ba85b580ba849184b0844081a8418031
private theorem box12133_4_gram227_checked : box12133_4_gram227.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram226_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram227_run (by decide +kernel)

private def box12133_4_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram226_right.bind (run row12133Orientation.signs 15 0xba85a8b1b5a1ba4151b8ba85b1a4b580b198ba859184b084ba81a8418031))).map Grid.toRows)
private def box12133_4_gram228_run0 : Option (Grid 12) := box12133_4_gram228_run0Rows.map Grid.ofRows
private theorem box12133_4_gram228_run0_eq : (box12133_4_gram226_right.bind (run row12133Orientation.signs 15 0xba85a8b1b5a1ba4151b8ba85b1a4b580b198ba859184b084ba81a8418031)) = box12133_4_gram228_run0 := by decide +kernel

private theorem box12133_4_gram228_run : box12133_4_gram226_right.bind (run row12133Orientation.signs 15 0xba85a8b1b5a1ba4151b8ba85b1a4b580b198ba859184b084ba81a8418031) = box12133_4_gram228_run0 :=
  box12133_4_gram228_run0_eq

def box12133_4_gram228 : Tree 12 := .close 15 0xba85a8b1b5a1ba4151b8ba85b1a4b580b198ba859184b084ba81a8418031
private theorem box12133_4_gram228_checked : box12133_4_gram228.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram226_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram228_run (by decide +kernel)

def box12133_4_gram226 : Tree 12 := .split 1 0xb1a4 1 8 (136958655073413) box12133_4_gram227 box12133_4_gram228
private theorem box12133_4_gram226_checked : box12133_4_gram226.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram225_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram226_run box12133_4_gram226_left_eq box12133_4_gram226_right_eq box12133_4_gram227_checked box12133_4_gram228_checked

private def box12133_4_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram225_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841))).map Grid.toRows)
private def box12133_4_gram229_run0 : Option (Grid 12) := box12133_4_gram229_run0Rows.map Grid.ofRows
private theorem box12133_4_gram229_run0_eq : (box12133_4_gram225_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841)) = box12133_4_gram229_run0 := by decide +kernel

private theorem box12133_4_gram229_run : box12133_4_gram225_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841) = box12133_4_gram229_run0 :=
  box12133_4_gram229_run0_eq

def box12133_4_gram229 : Tree 12 := .close 9 0x108551a454b8b581b1a4ba8551a4ba84a841
private theorem box12133_4_gram229_checked : box12133_4_gram229.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram225_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram229_run (by decide +kernel)

def box12133_4_gram225 : Tree 12 := .split 4 0xb580b084b4984081 1 10 (135236266643701) box12133_4_gram226 box12133_4_gram229
private theorem box12133_4_gram225_checked : box12133_4_gram225.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram215_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram225_run box12133_4_gram225_left_eq box12133_4_gram225_right_eq box12133_4_gram226_checked box12133_4_gram229_checked

def box12133_4_gram215 : Tree 12 := .split 1 0x9381 4 8 (56947844126972) box12133_4_gram216 box12133_4_gram225
private theorem box12133_4_gram215_checked : box12133_4_gram215.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram214_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram215_run box12133_4_gram215_left_eq box12133_4_gram215_right_eq box12133_4_gram216_checked box12133_4_gram225_checked

private def box12133_4_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram214_right.bind (run row12133Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box12133_4_gram230_run0 : Option (Grid 12) := box12133_4_gram230_run0Rows.map Grid.ofRows
private theorem box12133_4_gram230_run0_eq : (box12133_4_gram214_right.bind (run row12133Orientation.signs 2 0x84318031)) = box12133_4_gram230_run0 := by decide +kernel

private theorem box12133_4_gram230_run : box12133_4_gram214_right.bind (run row12133Orientation.signs 2 0x84318031) = box12133_4_gram230_run0 :=
  box12133_4_gram230_run0_eq

private def box12133_4_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram230_run0 0 0 4 8 (61383056090922) false).map Grid.toRows)
private def box12133_4_gram230_left : Option (Grid 12) := box12133_4_gram230_leftRows.map Grid.ofRows
private theorem box12133_4_gram230_left_eq : splitChild? row12133Orientation.signs box12133_4_gram230_run0 0 0 4 8 (61383056090922) false = box12133_4_gram230_left := by decide +kernel

private def box12133_4_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram230_run0 0 0 4 8 (61383056090922) true).map Grid.toRows)
private def box12133_4_gram230_right : Option (Grid 12) := box12133_4_gram230_rightRows.map Grid.ofRows
private theorem box12133_4_gram230_right_eq : splitChild? row12133Orientation.signs box12133_4_gram230_run0 0 0 4 8 (61383056090922) true = box12133_4_gram230_right := by decide +kernel

private def box12133_4_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram230_left.bind (run row12133Orientation.signs 9 0x51a4549151a95198a194a941918481434381))).map Grid.toRows)
private def box12133_4_gram231_run0 : Option (Grid 12) := box12133_4_gram231_run0Rows.map Grid.ofRows
private theorem box12133_4_gram231_run0_eq : (box12133_4_gram230_left.bind (run row12133Orientation.signs 9 0x51a4549151a95198a194a941918481434381)) = box12133_4_gram231_run0 := by decide +kernel

private theorem box12133_4_gram231_run : box12133_4_gram230_left.bind (run row12133Orientation.signs 9 0x51a4549151a95198a194a941918481434381) = box12133_4_gram231_run0 :=
  box12133_4_gram231_run0_eq

def box12133_4_gram231 : Tree 12 := .close 9 0x51a4549151a95198a194a941918481434381
private theorem box12133_4_gram231_checked : box12133_4_gram231.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram230_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram231_run (by decide +kernel)

private def box12133_4_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram230_right.bind (run row12133Orientation.signs 8 0xb580b0844031ba8443b1b498b1989184))).map Grid.toRows)
private def box12133_4_gram232_run0 : Option (Grid 12) := box12133_4_gram232_run0Rows.map Grid.ofRows
private theorem box12133_4_gram232_run0_eq : (box12133_4_gram230_right.bind (run row12133Orientation.signs 8 0xb580b0844031ba8443b1b498b1989184)) = box12133_4_gram232_run0 := by decide +kernel

private theorem box12133_4_gram232_run : box12133_4_gram230_right.bind (run row12133Orientation.signs 8 0xb580b0844031ba8443b1b498b1989184) = box12133_4_gram232_run0 :=
  box12133_4_gram232_run0_eq

private def box12133_4_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram232_run0 0 0 1 10 (135236266643701) false).map Grid.toRows)
private def box12133_4_gram232_left : Option (Grid 12) := box12133_4_gram232_leftRows.map Grid.ofRows
private theorem box12133_4_gram232_left_eq : splitChild? row12133Orientation.signs box12133_4_gram232_run0 0 0 1 10 (135236266643701) false = box12133_4_gram232_left := by decide +kernel

private def box12133_4_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram232_run0 0 0 1 10 (135236266643701) true).map Grid.toRows)
private def box12133_4_gram232_right : Option (Grid 12) := box12133_4_gram232_rightRows.map Grid.ofRows
private theorem box12133_4_gram232_right_eq : splitChild? row12133Orientation.signs box12133_4_gram232_run0 0 0 1 10 (135236266643701) true = box12133_4_gram232_right := by decide +kernel

private theorem box12133_4_gram233_run : box12133_4_gram232_left.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram232_left :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram232_left

private def box12133_4_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram232_left 0 0 1 8 (182742926806589) false).map Grid.toRows)
private def box12133_4_gram233_left : Option (Grid 12) := box12133_4_gram233_leftRows.map Grid.ofRows
private theorem box12133_4_gram233_left_eq : splitChild? row12133Orientation.signs box12133_4_gram232_left 0 0 1 8 (182742926806589) false = box12133_4_gram233_left := by decide +kernel

private def box12133_4_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram232_left 0 0 1 8 (182742926806589) true).map Grid.toRows)
private def box12133_4_gram233_right : Option (Grid 12) := box12133_4_gram233_rightRows.map Grid.ofRows
private theorem box12133_4_gram233_right_eq : splitChild? row12133Orientation.signs box12133_4_gram232_left 0 0 1 8 (182742926806589) true = box12133_4_gram233_right := by decide +kernel

private def box12133_4_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram233_left.bind (run row12133Orientation.signs 4 0xb841b1a4ba85a841))).map Grid.toRows)
private def box12133_4_gram234_run0 : Option (Grid 12) := box12133_4_gram234_run0Rows.map Grid.ofRows
private theorem box12133_4_gram234_run0_eq : (box12133_4_gram233_left.bind (run row12133Orientation.signs 4 0xb841b1a4ba85a841)) = box12133_4_gram234_run0 := by decide +kernel

private theorem box12133_4_gram234_run : box12133_4_gram233_left.bind (run row12133Orientation.signs 4 0xb841b1a4ba85a841) = box12133_4_gram234_run0 :=
  box12133_4_gram234_run0_eq

def box12133_4_gram234 : Tree 12 := .close 4 0xb841b1a4ba85a841
private theorem box12133_4_gram234_checked : box12133_4_gram234.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram233_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram234_run (by decide +kernel)

private def box12133_4_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram233_right.bind (run row12133Orientation.signs 7 0x51a4519454b154a1b19851989184))).map Grid.toRows)
private def box12133_4_gram235_run0 : Option (Grid 12) := box12133_4_gram235_run0Rows.map Grid.ofRows
private theorem box12133_4_gram235_run0_eq : (box12133_4_gram233_right.bind (run row12133Orientation.signs 7 0x51a4519454b154a1b19851989184)) = box12133_4_gram235_run0 := by decide +kernel

private theorem box12133_4_gram235_run : box12133_4_gram233_right.bind (run row12133Orientation.signs 7 0x51a4519454b154a1b19851989184) = box12133_4_gram235_run0 :=
  box12133_4_gram235_run0_eq

def box12133_4_gram235 : Tree 12 := .close 7 0x51a4519454b154a1b19851989184
private theorem box12133_4_gram235_checked : box12133_4_gram235.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram233_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram235_run (by decide +kernel)

def box12133_4_gram233 : Tree 12 := .split 0 0x0 1 8 (182742926806589) box12133_4_gram234 box12133_4_gram235
private theorem box12133_4_gram233_checked : box12133_4_gram233.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram232_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram233_run box12133_4_gram233_left_eq box12133_4_gram233_right_eq box12133_4_gram234_checked box12133_4_gram235_checked

private def box12133_4_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram232_right.bind (run row12133Orientation.signs 7 0x915454a151a9519891a451a4a941))).map Grid.toRows)
private def box12133_4_gram236_run0 : Option (Grid 12) := box12133_4_gram236_run0Rows.map Grid.ofRows
private theorem box12133_4_gram236_run0_eq : (box12133_4_gram232_right.bind (run row12133Orientation.signs 7 0x915454a151a9519891a451a4a941)) = box12133_4_gram236_run0 := by decide +kernel

private theorem box12133_4_gram236_run : box12133_4_gram232_right.bind (run row12133Orientation.signs 7 0x915454a151a9519891a451a4a941) = box12133_4_gram236_run0 :=
  box12133_4_gram236_run0_eq

def box12133_4_gram236 : Tree 12 := .close 7 0x915454a151a9519891a451a4a941
private theorem box12133_4_gram236_checked : box12133_4_gram236.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram232_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram236_run (by decide +kernel)

def box12133_4_gram232 : Tree 12 := .split 8 0xb580b0844031ba8443b1b498b1989184 1 10 (135236266643701) box12133_4_gram233 box12133_4_gram236
private theorem box12133_4_gram232_checked : box12133_4_gram232.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram230_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram232_run box12133_4_gram232_left_eq box12133_4_gram232_right_eq box12133_4_gram233_checked box12133_4_gram236_checked

def box12133_4_gram230 : Tree 12 := .split 2 0x84318031 4 8 (61383056090922) box12133_4_gram231 box12133_4_gram232
private theorem box12133_4_gram230_checked : box12133_4_gram230.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram214_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram230_run box12133_4_gram230_left_eq box12133_4_gram230_right_eq box12133_4_gram231_checked box12133_4_gram232_checked

def box12133_4_gram214 : Tree 12 := .split 0 0x0 1 8 (159850790940001) box12133_4_gram215 box12133_4_gram230
private theorem box12133_4_gram214_checked : box12133_4_gram214.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram213_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram214_run box12133_4_gram214_left_eq box12133_4_gram214_right_eq box12133_4_gram215_checked box12133_4_gram230_checked

private def box12133_4_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram213_right.bind (run row12133Orientation.signs 5 0x91a4a94191a451a4a941))).map Grid.toRows)
private def box12133_4_gram237_run0 : Option (Grid 12) := box12133_4_gram237_run0Rows.map Grid.ofRows
private theorem box12133_4_gram237_run0_eq : (box12133_4_gram213_right.bind (run row12133Orientation.signs 5 0x91a4a94191a451a4a941)) = box12133_4_gram237_run0 := by decide +kernel

private theorem box12133_4_gram237_run : box12133_4_gram213_right.bind (run row12133Orientation.signs 5 0x91a4a94191a451a4a941) = box12133_4_gram237_run0 :=
  box12133_4_gram237_run0_eq

private def box12133_4_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram237_run0 0 0 4 8 (56947844126972) false).map Grid.toRows)
private def box12133_4_gram237_left : Option (Grid 12) := box12133_4_gram237_leftRows.map Grid.ofRows
private theorem box12133_4_gram237_left_eq : splitChild? row12133Orientation.signs box12133_4_gram237_run0 0 0 4 8 (56947844126972) false = box12133_4_gram237_left := by decide +kernel

private def box12133_4_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram237_run0 0 0 4 8 (56947844126972) true).map Grid.toRows)
private def box12133_4_gram237_right : Option (Grid 12) := box12133_4_gram237_rightRows.map Grid.ofRows
private theorem box12133_4_gram237_right_eq : splitChild? row12133Orientation.signs box12133_4_gram237_run0 0 0 4 8 (56947844126972) true = box12133_4_gram237_right := by decide +kernel

private def box12133_4_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram237_left.bind (run row12133Orientation.signs 6 0x519454a154915198a1949184))).map Grid.toRows)
private def box12133_4_gram238_run0 : Option (Grid 12) := box12133_4_gram238_run0Rows.map Grid.ofRows
private theorem box12133_4_gram238_run0_eq : (box12133_4_gram237_left.bind (run row12133Orientation.signs 6 0x519454a154915198a1949184)) = box12133_4_gram238_run0 := by decide +kernel

private theorem box12133_4_gram238_run : box12133_4_gram237_left.bind (run row12133Orientation.signs 6 0x519454a154915198a1949184) = box12133_4_gram238_run0 :=
  box12133_4_gram238_run0_eq

def box12133_4_gram238 : Tree 12 := .close 6 0x519454a154915198a1949184
private theorem box12133_4_gram238_checked : box12133_4_gram238.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram237_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram238_run (by decide +kernel)

private def box12133_4_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram237_right.bind (run row12133Orientation.signs 3 0x5198b194b498))).map Grid.toRows)
private def box12133_4_gram239_run0 : Option (Grid 12) := box12133_4_gram239_run0Rows.map Grid.ofRows
private theorem box12133_4_gram239_run0_eq : (box12133_4_gram237_right.bind (run row12133Orientation.signs 3 0x5198b194b498)) = box12133_4_gram239_run0 := by decide +kernel

private theorem box12133_4_gram239_run : box12133_4_gram237_right.bind (run row12133Orientation.signs 3 0x5198b194b498) = box12133_4_gram239_run0 :=
  box12133_4_gram239_run0_eq

private def box12133_4_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram239_run0 0 0 1 8 (151555094317441) false).map Grid.toRows)
private def box12133_4_gram239_left : Option (Grid 12) := box12133_4_gram239_leftRows.map Grid.ofRows
private theorem box12133_4_gram239_left_eq : splitChild? row12133Orientation.signs box12133_4_gram239_run0 0 0 1 8 (151555094317441) false = box12133_4_gram239_left := by decide +kernel

private def box12133_4_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram239_run0 0 0 1 8 (151555094317441) true).map Grid.toRows)
private def box12133_4_gram239_right : Option (Grid 12) := box12133_4_gram239_rightRows.map Grid.ofRows
private theorem box12133_4_gram239_right_eq : splitChild? row12133Orientation.signs box12133_4_gram239_run0 0 0 1 8 (151555094317441) true = box12133_4_gram239_right := by decide +kernel

private def box12133_4_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram239_left.bind (run row12133Orientation.signs 4 0x51a454b8b581b198))).map Grid.toRows)
private def box12133_4_gram240_run0 : Option (Grid 12) := box12133_4_gram240_run0Rows.map Grid.ofRows
private theorem box12133_4_gram240_run0_eq : (box12133_4_gram239_left.bind (run row12133Orientation.signs 4 0x51a454b8b581b198)) = box12133_4_gram240_run0 := by decide +kernel

private theorem box12133_4_gram240_run : box12133_4_gram239_left.bind (run row12133Orientation.signs 4 0x51a454b8b581b198) = box12133_4_gram240_run0 :=
  box12133_4_gram240_run0_eq

def box12133_4_gram240 : Tree 12 := .close 4 0x51a454b8b581b198
private theorem box12133_4_gram240_checked : box12133_4_gram240.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram239_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram240_run (by decide +kernel)

private def box12133_4_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram239_right.bind (run row12133Orientation.signs 4 0xa15454b85198b581))).map Grid.toRows)
private def box12133_4_gram241_run0 : Option (Grid 12) := box12133_4_gram241_run0Rows.map Grid.ofRows
private theorem box12133_4_gram241_run0_eq : (box12133_4_gram239_right.bind (run row12133Orientation.signs 4 0xa15454b85198b581)) = box12133_4_gram241_run0 := by decide +kernel

private theorem box12133_4_gram241_run : box12133_4_gram239_right.bind (run row12133Orientation.signs 4 0xa15454b85198b581) = box12133_4_gram241_run0 :=
  box12133_4_gram241_run0_eq

def box12133_4_gram241 : Tree 12 := .close 4 0xa15454b85198b581
private theorem box12133_4_gram241_checked : box12133_4_gram241.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram239_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram241_run (by decide +kernel)

def box12133_4_gram239 : Tree 12 := .split 3 0x5198b194b498 1 8 (151555094317441) box12133_4_gram240 box12133_4_gram241
private theorem box12133_4_gram239_checked : box12133_4_gram239.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram237_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram239_run box12133_4_gram239_left_eq box12133_4_gram239_right_eq box12133_4_gram240_checked box12133_4_gram241_checked

def box12133_4_gram237 : Tree 12 := .split 5 0x91a4a94191a451a4a941 4 8 (56947844126972) box12133_4_gram238 box12133_4_gram239
private theorem box12133_4_gram237_checked : box12133_4_gram237.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram213_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram237_run box12133_4_gram237_left_eq box12133_4_gram237_right_eq box12133_4_gram238_checked box12133_4_gram239_checked

def box12133_4_gram213 : Tree 12 := .split 1 0x9184 1 10 (158702531986860) box12133_4_gram214 box12133_4_gram237
private theorem box12133_4_gram213_checked : box12133_4_gram213.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram212_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram213_run box12133_4_gram213_left_eq box12133_4_gram213_right_eq box12133_4_gram214_checked box12133_4_gram237_checked

private def box12133_4_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram212_right.bind (run row12133Orientation.signs 32 0x21b4b154215442b3b24354b143b142513251539842b651a4b3849384a1545183b24343b184b964b954b8b498539864a742b6b3849384b184b593b24374b143b184b9b498539864a742b6b194b784b3849384b184918443b184b964b9b498b384b18474b143b184b9b498b784b18484b9b498b19484b9b498))).map Grid.toRows)
private def box12133_4_gram242_run0 : Option (Grid 12) := box12133_4_gram242_run0Rows.map Grid.ofRows
private theorem box12133_4_gram242_run0_eq : (box12133_4_gram212_right.bind (run row12133Orientation.signs 32 0x21b4b154215442b3b24354b143b142513251539842b651a4b3849384a1545183b24343b184b964b954b8b498539864a742b6b3849384b184b593b24374b143b184b9b498539864a742b6b194b784b3849384b184918443b184b964b9b498b384b18474b143b184b9b498b784b18484b9b498b19484b9b498)) = box12133_4_gram242_run0 := by decide +kernel

private def box12133_4_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram242_run0.bind (run row12133Orientation.signs 28 0x21b4b154215442b3b24354b143b142513251539842b651a4b3849384a1545183b24343b184b964b954b8b498539864a742b6b3849384b184))).map Grid.toRows)
private def box12133_4_gram242_run32 : Option (Grid 12) := box12133_4_gram242_run32Rows.map Grid.ofRows
private theorem box12133_4_gram242_run32_eq : (box12133_4_gram242_run0.bind (run row12133Orientation.signs 28 0x21b4b154215442b3b24354b143b142513251539842b651a4b3849384a1545183b24343b184b964b954b8b498539864a742b6b3849384b184)) = box12133_4_gram242_run32 := by decide +kernel

private theorem box12133_4_gram242_run : box12133_4_gram212_right.bind (run row12133Orientation.signs 60 0x21b4b154215442b3b24354b143b142513251539842b651a4b3849384a1545183b24343b184b964b954b8b498539864a742b6b3849384b184b593b24374b143b184b9b498539864a742b6b194b784b3849384b184918443b184b964b9b498b384b18474b143b184b9b498b784b18484b9b498b19484b9b498) = box12133_4_gram242_run32 :=
  run_from_eq row12133Orientation.signs 32 28 0x21b4b154215442b3b24354b143b142513251539842b651a4b3849384a1545183b24343b184b964b954b8b498539864a742b6b3849384b184b593b24374b143b184b9b498539864a742b6b194b784b3849384b184918443b184b964b9b498b384b18474b143b184b9b498b784b18484b9b498b19484b9b498 box12133_4_gram242_run0_eq (box12133_4_gram242_run32_eq)

def box12133_4_gram242 : Tree 12 := .close 60 0x21b4b154215442b3b24354b143b142513251539842b651a4b3849384a1545183b24343b184b964b954b8b498539864a742b6b3849384b184b593b24374b143b184b9b498539864a742b6b194b784b3849384b184918443b184b964b9b498b384b18474b143b184b9b498b784b18484b9b498b19484b9b498
private theorem box12133_4_gram242_checked : box12133_4_gram242.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram212_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram242_run (by decide +kernel)

def box12133_4_gram212 : Tree 12 := .split 0 0x0 4 8 (95990748326034) box12133_4_gram213 box12133_4_gram242
theorem box12133_4_gram212_checked : box12133_4_gram212.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram174_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram212_run box12133_4_gram212_left_eq box12133_4_gram212_right_eq box12133_4_gram213_checked box12133_4_gram242_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
