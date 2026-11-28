module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

/-! # Gram checks for row 12133 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_15_gram328_run : box12133_15_gram286_right.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram286_right :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram286_right

private def box12133_15_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram286_right 0 0 4 8 (104701788894059) false).map Grid.toRows)
private def box12133_15_gram328_left : Option (Grid 12) := box12133_15_gram328_leftRows.map Grid.ofRows
private theorem box12133_15_gram328_left_eq : splitChild? row12133Orientation.signs box12133_15_gram286_right 0 0 4 8 (104701788894059) false = box12133_15_gram328_left := by decide +kernel

private def box12133_15_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram286_right 0 0 4 8 (104701788894059) true).map Grid.toRows)
private def box12133_15_gram328_right : Option (Grid 12) := box12133_15_gram328_rightRows.map Grid.ofRows
private theorem box12133_15_gram328_right_eq : splitChild? row12133Orientation.signs box12133_15_gram286_right 0 0 4 8 (104701788894059) true = box12133_15_gram328_right := by decide +kernel

private def box12133_15_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram328_left.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_15_gram329_run0 : Option (Grid 12) := box12133_15_gram329_run0Rows.map Grid.ofRows
private theorem box12133_15_gram329_run0_eq : (box12133_15_gram328_left.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_15_gram329_run0 := by decide +kernel

private theorem box12133_15_gram329_run : box12133_15_gram328_left.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_15_gram329_run0 :=
  box12133_15_gram329_run0_eq

private def box12133_15_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram329_run0 0 0 1 10 (164743236225479) false).map Grid.toRows)
private def box12133_15_gram329_left : Option (Grid 12) := box12133_15_gram329_leftRows.map Grid.ofRows
private theorem box12133_15_gram329_left_eq : splitChild? row12133Orientation.signs box12133_15_gram329_run0 0 0 1 10 (164743236225479) false = box12133_15_gram329_left := by decide +kernel

private def box12133_15_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram329_run0 0 0 1 10 (164743236225479) true).map Grid.toRows)
private def box12133_15_gram329_right : Option (Grid 12) := box12133_15_gram329_rightRows.map Grid.ofRows
private theorem box12133_15_gram329_right_eq : splitChild? row12133Orientation.signs box12133_15_gram329_run0 0 0 1 10 (164743236225479) true = box12133_15_gram329_right := by decide +kernel

private theorem box12133_15_gram330_run : box12133_15_gram329_left.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram329_left :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram329_left

private def box12133_15_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram329_left 0 0 1 8 (165712614131302) false).map Grid.toRows)
private def box12133_15_gram330_left : Option (Grid 12) := box12133_15_gram330_leftRows.map Grid.ofRows
private theorem box12133_15_gram330_left_eq : splitChild? row12133Orientation.signs box12133_15_gram329_left 0 0 1 8 (165712614131302) false = box12133_15_gram330_left := by decide +kernel

private def box12133_15_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram329_left 0 0 1 8 (165712614131302) true).map Grid.toRows)
private def box12133_15_gram330_right : Option (Grid 12) := box12133_15_gram330_rightRows.map Grid.ofRows
private theorem box12133_15_gram330_right_eq : splitChild? row12133Orientation.signs box12133_15_gram329_left 0 0 1 8 (165712614131302) true = box12133_15_gram330_right := by decide +kernel

private def box12133_15_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram330_left.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_15_gram331_run0 : Option (Grid 12) := box12133_15_gram331_run0Rows.map Grid.ofRows
private theorem box12133_15_gram331_run0_eq : (box12133_15_gram330_left.bind (run row12133Orientation.signs 1 0x8031)) = box12133_15_gram331_run0 := by decide +kernel

private theorem box12133_15_gram331_run : box12133_15_gram330_left.bind (run row12133Orientation.signs 1 0x8031) = box12133_15_gram331_run0 :=
  box12133_15_gram331_run0_eq

private def box12133_15_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram331_run0 0 0 4 8 (67289080423830) false).map Grid.toRows)
private def box12133_15_gram331_left : Option (Grid 12) := box12133_15_gram331_leftRows.map Grid.ofRows
private theorem box12133_15_gram331_left_eq : splitChild? row12133Orientation.signs box12133_15_gram331_run0 0 0 4 8 (67289080423830) false = box12133_15_gram331_left := by decide +kernel

private def box12133_15_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram331_run0 0 0 4 8 (67289080423830) true).map Grid.toRows)
private def box12133_15_gram331_right : Option (Grid 12) := box12133_15_gram331_rightRows.map Grid.ofRows
private theorem box12133_15_gram331_right_eq : splitChild? row12133Orientation.signs box12133_15_gram331_run0 0 0 4 8 (67289080423830) true = box12133_15_gram331_right := by decide +kernel

private def box12133_15_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram331_left.bind (run row12133Orientation.signs 3 0x903193819184))).map Grid.toRows)
private def box12133_15_gram332_run0 : Option (Grid 12) := box12133_15_gram332_run0Rows.map Grid.ofRows
private theorem box12133_15_gram332_run0_eq : (box12133_15_gram331_left.bind (run row12133Orientation.signs 3 0x903193819184)) = box12133_15_gram332_run0 := by decide +kernel

private theorem box12133_15_gram332_run : box12133_15_gram331_left.bind (run row12133Orientation.signs 3 0x903193819184) = box12133_15_gram332_run0 :=
  box12133_15_gram332_run0_eq

private def box12133_15_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram332_run0 0 0 1 10 (142265425513499) false).map Grid.toRows)
private def box12133_15_gram332_left : Option (Grid 12) := box12133_15_gram332_leftRows.map Grid.ofRows
private theorem box12133_15_gram332_left_eq : splitChild? row12133Orientation.signs box12133_15_gram332_run0 0 0 1 10 (142265425513499) false = box12133_15_gram332_left := by decide +kernel

private def box12133_15_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram332_run0 0 0 1 10 (142265425513499) true).map Grid.toRows)
private def box12133_15_gram332_right : Option (Grid 12) := box12133_15_gram332_rightRows.map Grid.ofRows
private theorem box12133_15_gram332_right_eq : splitChild? row12133Orientation.signs box12133_15_gram332_run0 0 0 1 10 (142265425513499) true = box12133_15_gram332_right := by decide +kernel

private theorem box12133_15_gram333_run : box12133_15_gram332_left.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram332_left :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram332_left

private def box12133_15_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram332_left 0 0 1 8 (143719492372233) false).map Grid.toRows)
private def box12133_15_gram333_left : Option (Grid 12) := box12133_15_gram333_leftRows.map Grid.ofRows
private theorem box12133_15_gram333_left_eq : splitChild? row12133Orientation.signs box12133_15_gram332_left 0 0 1 8 (143719492372233) false = box12133_15_gram333_left := by decide +kernel

private def box12133_15_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram332_left 0 0 1 8 (143719492372233) true).map Grid.toRows)
private def box12133_15_gram333_right : Option (Grid 12) := box12133_15_gram333_rightRows.map Grid.ofRows
private theorem box12133_15_gram333_right_eq : splitChild? row12133Orientation.signs box12133_15_gram332_left 0 0 1 8 (143719492372233) true = box12133_15_gram333_right := by decide +kernel

private def box12133_15_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram333_left.bind (run row12133Orientation.signs 4 0xb580b09890818031))).map Grid.toRows)
private def box12133_15_gram334_run0 : Option (Grid 12) := box12133_15_gram334_run0Rows.map Grid.ofRows
private theorem box12133_15_gram334_run0_eq : (box12133_15_gram333_left.bind (run row12133Orientation.signs 4 0xb580b09890818031)) = box12133_15_gram334_run0 := by decide +kernel

private theorem box12133_15_gram334_run : box12133_15_gram333_left.bind (run row12133Orientation.signs 4 0xb580b09890818031) = box12133_15_gram334_run0 :=
  box12133_15_gram334_run0_eq

private def box12133_15_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram334_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram334_left : Option (Grid 12) := box12133_15_gram334_leftRows.map Grid.ofRows
private theorem box12133_15_gram334_left_eq : splitChild? row12133Orientation.signs box12133_15_gram334_run0 0 0 4 8 (48582726188716) false = box12133_15_gram334_left := by decide +kernel

private def box12133_15_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram334_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram334_right : Option (Grid 12) := box12133_15_gram334_rightRows.map Grid.ofRows
private theorem box12133_15_gram334_right_eq : splitChild? row12133Orientation.signs box12133_15_gram334_run0 0 0 4 8 (48582726188716) true = box12133_15_gram334_right := by decide +kernel

private def box12133_15_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram334_left.bind (run row12133Orientation.signs 17 0xb052b2a1b5815081a25151a95098ba8551a4ba81a94154b851b8b498b1989184a841))).map Grid.toRows)
private def box12133_15_gram335_run0 : Option (Grid 12) := box12133_15_gram335_run0Rows.map Grid.ofRows
private theorem box12133_15_gram335_run0_eq : (box12133_15_gram334_left.bind (run row12133Orientation.signs 17 0xb052b2a1b5815081a25151a95098ba8551a4ba81a94154b851b8b498b1989184a841)) = box12133_15_gram335_run0 := by decide +kernel

private theorem box12133_15_gram335_run : box12133_15_gram334_left.bind (run row12133Orientation.signs 17 0xb052b2a1b5815081a25151a95098ba8551a4ba81a94154b851b8b498b1989184a841) = box12133_15_gram335_run0 :=
  box12133_15_gram335_run0_eq

def box12133_15_gram335 : Tree 12 := .close 17 0xb052b2a1b5815081a25151a95098ba8551a4ba81a94154b851b8b498b1989184a841
private theorem box12133_15_gram335_checked : box12133_15_gram335.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram334_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram335_run (by decide +kernel)

private def box12133_15_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram334_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_15_gram336_run0 : Option (Grid 12) := box12133_15_gram336_run0Rows.map Grid.ofRows
private theorem box12133_15_gram336_run0_eq : (box12133_15_gram334_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_15_gram336_run0 := by decide +kernel

private theorem box12133_15_gram336_run : box12133_15_gram334_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_15_gram336_run0 :=
  box12133_15_gram336_run0_eq

def box12133_15_gram336 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_15_gram336_checked : box12133_15_gram336.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram334_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram336_run (by decide +kernel)

def box12133_15_gram334 : Tree 12 := .split 4 0xb580b09890818031 4 8 (48582726188716) box12133_15_gram335 box12133_15_gram336
private theorem box12133_15_gram334_checked : box12133_15_gram334.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram333_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram334_run box12133_15_gram334_left_eq box12133_15_gram334_right_eq box12133_15_gram335_checked box12133_15_gram336_checked

private def box12133_15_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram333_right.bind (run row12133Orientation.signs 12 0x5183b5805398b0989381a941903193849184438190818031))).map Grid.toRows)
private def box12133_15_gram337_run0 : Option (Grid 12) := box12133_15_gram337_run0Rows.map Grid.ofRows
private theorem box12133_15_gram337_run0_eq : (box12133_15_gram333_right.bind (run row12133Orientation.signs 12 0x5183b5805398b0989381a941903193849184438190818031)) = box12133_15_gram337_run0 := by decide +kernel

private theorem box12133_15_gram337_run : box12133_15_gram333_right.bind (run row12133Orientation.signs 12 0x5183b5805398b0989381a941903193849184438190818031) = box12133_15_gram337_run0 :=
  box12133_15_gram337_run0_eq

private def box12133_15_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram337_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram337_left : Option (Grid 12) := box12133_15_gram337_leftRows.map Grid.ofRows
private theorem box12133_15_gram337_left_eq : splitChild? row12133Orientation.signs box12133_15_gram337_run0 0 0 4 8 (48582726188716) false = box12133_15_gram337_left := by decide +kernel

private def box12133_15_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram337_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram337_right : Option (Grid 12) := box12133_15_gram337_rightRows.map Grid.ofRows
private theorem box12133_15_gram337_right_eq : splitChild? row12133Orientation.signs box12133_15_gram337_run0 0 0 4 8 (48582726188716) true = box12133_15_gram337_right := by decide +kernel

private def box12133_15_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram337_left.bind (run row12133Orientation.signs 5 0x805151a951a454834381))).map Grid.toRows)
private def box12133_15_gram338_run0 : Option (Grid 12) := box12133_15_gram338_run0Rows.map Grid.ofRows
private theorem box12133_15_gram338_run0_eq : (box12133_15_gram337_left.bind (run row12133Orientation.signs 5 0x805151a951a454834381)) = box12133_15_gram338_run0 := by decide +kernel

private theorem box12133_15_gram338_run : box12133_15_gram337_left.bind (run row12133Orientation.signs 5 0x805151a951a454834381) = box12133_15_gram338_run0 :=
  box12133_15_gram338_run0_eq

def box12133_15_gram338 : Tree 12 := .close 5 0x805151a951a454834381
private theorem box12133_15_gram338_checked : box12133_15_gram338.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram337_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram338_run (by decide +kernel)

private def box12133_15_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram337_right.bind (run row12133Orientation.signs 3 0x51a454b8b498))).map Grid.toRows)
private def box12133_15_gram339_run0 : Option (Grid 12) := box12133_15_gram339_run0Rows.map Grid.ofRows
private theorem box12133_15_gram339_run0_eq : (box12133_15_gram337_right.bind (run row12133Orientation.signs 3 0x51a454b8b498)) = box12133_15_gram339_run0 := by decide +kernel

private theorem box12133_15_gram339_run : box12133_15_gram337_right.bind (run row12133Orientation.signs 3 0x51a454b8b498) = box12133_15_gram339_run0 :=
  box12133_15_gram339_run0_eq

def box12133_15_gram339 : Tree 12 := .close 3 0x51a454b8b498
private theorem box12133_15_gram339_checked : box12133_15_gram339.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram337_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram339_run (by decide +kernel)

def box12133_15_gram337 : Tree 12 := .split 12 0x5183b5805398b0989381a941903193849184438190818031 4 8 (48582726188716) box12133_15_gram338 box12133_15_gram339
private theorem box12133_15_gram337_checked : box12133_15_gram337.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram333_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram337_run box12133_15_gram337_left_eq box12133_15_gram337_right_eq box12133_15_gram338_checked box12133_15_gram339_checked

def box12133_15_gram333 : Tree 12 := .split 0 0x0 1 8 (143719492372233) box12133_15_gram334 box12133_15_gram337
private theorem box12133_15_gram333_checked : box12133_15_gram333.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram332_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram333_run box12133_15_gram333_left_eq box12133_15_gram333_right_eq box12133_15_gram334_checked box12133_15_gram337_checked

private def box12133_15_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram332_right.bind (run row12133Orientation.signs 3 0xa94191a451a4))).map Grid.toRows)
private def box12133_15_gram340_run0 : Option (Grid 12) := box12133_15_gram340_run0Rows.map Grid.ofRows
private theorem box12133_15_gram340_run0_eq : (box12133_15_gram332_right.bind (run row12133Orientation.signs 3 0xa94191a451a4)) = box12133_15_gram340_run0 := by decide +kernel

private theorem box12133_15_gram340_run : box12133_15_gram332_right.bind (run row12133Orientation.signs 3 0xa94191a451a4) = box12133_15_gram340_run0 :=
  box12133_15_gram340_run0_eq

private def box12133_15_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram340_run0 0 0 1 8 (141834944929884) false).map Grid.toRows)
private def box12133_15_gram340_left : Option (Grid 12) := box12133_15_gram340_leftRows.map Grid.ofRows
private theorem box12133_15_gram340_left_eq : splitChild? row12133Orientation.signs box12133_15_gram340_run0 0 0 1 8 (141834944929884) false = box12133_15_gram340_left := by decide +kernel

private def box12133_15_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram340_run0 0 0 1 8 (141834944929884) true).map Grid.toRows)
private def box12133_15_gram340_right : Option (Grid 12) := box12133_15_gram340_rightRows.map Grid.ofRows
private theorem box12133_15_gram340_right_eq : splitChild? row12133Orientation.signs box12133_15_gram340_run0 0 0 1 8 (141834944929884) true = box12133_15_gram340_right := by decide +kernel

private def box12133_15_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram340_left.bind (run row12133Orientation.signs 8 0x51a45483518353a95398a39193814381))).map Grid.toRows)
private def box12133_15_gram341_run0 : Option (Grid 12) := box12133_15_gram341_run0Rows.map Grid.ofRows
private theorem box12133_15_gram341_run0_eq : (box12133_15_gram340_left.bind (run row12133Orientation.signs 8 0x51a45483518353a95398a39193814381)) = box12133_15_gram341_run0 := by decide +kernel

private theorem box12133_15_gram341_run : box12133_15_gram340_left.bind (run row12133Orientation.signs 8 0x51a45483518353a95398a39193814381) = box12133_15_gram341_run0 :=
  box12133_15_gram341_run0_eq

def box12133_15_gram341 : Tree 12 := .close 8 0x51a45483518353a95398a39193814381
private theorem box12133_15_gram341_checked : box12133_15_gram341.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram340_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram341_run (by decide +kernel)

private def box12133_15_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram340_right.bind (run row12133Orientation.signs 5 0xa951a94151a951989184))).map Grid.toRows)
private def box12133_15_gram342_run0 : Option (Grid 12) := box12133_15_gram342_run0Rows.map Grid.ofRows
private theorem box12133_15_gram342_run0_eq : (box12133_15_gram340_right.bind (run row12133Orientation.signs 5 0xa951a94151a951989184)) = box12133_15_gram342_run0 := by decide +kernel

private theorem box12133_15_gram342_run : box12133_15_gram340_right.bind (run row12133Orientation.signs 5 0xa951a94151a951989184) = box12133_15_gram342_run0 :=
  box12133_15_gram342_run0_eq

def box12133_15_gram342 : Tree 12 := .close 5 0xa951a94151a951989184
private theorem box12133_15_gram342_checked : box12133_15_gram342.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram340_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram342_run (by decide +kernel)

def box12133_15_gram340 : Tree 12 := .split 3 0xa94191a451a4 1 8 (141834944929884) box12133_15_gram341 box12133_15_gram342
private theorem box12133_15_gram340_checked : box12133_15_gram340.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram332_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram340_run box12133_15_gram340_left_eq box12133_15_gram340_right_eq box12133_15_gram341_checked box12133_15_gram342_checked

def box12133_15_gram332 : Tree 12 := .split 3 0x903193819184 1 10 (142265425513499) box12133_15_gram333 box12133_15_gram340
private theorem box12133_15_gram332_checked : box12133_15_gram332.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram331_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram332_run box12133_15_gram332_left_eq box12133_15_gram332_right_eq box12133_15_gram333_checked box12133_15_gram340_checked

private def box12133_15_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram331_right.bind (run row12133Orientation.signs 7 0xb580b084b4989384918443814081))).map Grid.toRows)
private def box12133_15_gram343_run0 : Option (Grid 12) := box12133_15_gram343_run0Rows.map Grid.ofRows
private theorem box12133_15_gram343_run0_eq : (box12133_15_gram331_right.bind (run row12133Orientation.signs 7 0xb580b084b4989384918443814081)) = box12133_15_gram343_run0 := by decide +kernel

private theorem box12133_15_gram343_run : box12133_15_gram331_right.bind (run row12133Orientation.signs 7 0xb580b084b4989384918443814081) = box12133_15_gram343_run0 :=
  box12133_15_gram343_run0_eq

private def box12133_15_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram343_run0 0 0 1 10 (142265425513499) false).map Grid.toRows)
private def box12133_15_gram343_left : Option (Grid 12) := box12133_15_gram343_leftRows.map Grid.ofRows
private theorem box12133_15_gram343_left_eq : splitChild? row12133Orientation.signs box12133_15_gram343_run0 0 0 1 10 (142265425513499) false = box12133_15_gram343_left := by decide +kernel

private def box12133_15_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram343_run0 0 0 1 10 (142265425513499) true).map Grid.toRows)
private def box12133_15_gram343_right : Option (Grid 12) := box12133_15_gram343_rightRows.map Grid.ofRows
private theorem box12133_15_gram343_right_eq : splitChild? row12133Orientation.signs box12133_15_gram343_run0 0 0 1 10 (142265425513499) true = box12133_15_gram343_right := by decide +kernel

private def box12133_15_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram343_left.bind (run row12133Orientation.signs 1 0xba84))).map Grid.toRows)
private def box12133_15_gram344_run0 : Option (Grid 12) := box12133_15_gram344_run0Rows.map Grid.ofRows
private theorem box12133_15_gram344_run0_eq : (box12133_15_gram343_left.bind (run row12133Orientation.signs 1 0xba84)) = box12133_15_gram344_run0 := by decide +kernel

private theorem box12133_15_gram344_run : box12133_15_gram343_left.bind (run row12133Orientation.signs 1 0xba84) = box12133_15_gram344_run0 :=
  box12133_15_gram344_run0_eq

private def box12133_15_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram344_run0 0 0 1 8 (143719492372233) false).map Grid.toRows)
private def box12133_15_gram344_left : Option (Grid 12) := box12133_15_gram344_leftRows.map Grid.ofRows
private theorem box12133_15_gram344_left_eq : splitChild? row12133Orientation.signs box12133_15_gram344_run0 0 0 1 8 (143719492372233) false = box12133_15_gram344_left := by decide +kernel

private def box12133_15_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram344_run0 0 0 1 8 (143719492372233) true).map Grid.toRows)
private def box12133_15_gram344_right : Option (Grid 12) := box12133_15_gram344_rightRows.map Grid.ofRows
private theorem box12133_15_gram344_right_eq : splitChild? row12133Orientation.signs box12133_15_gram344_run0 0 0 1 8 (143719492372233) true = box12133_15_gram344_right := by decide +kernel

private def box12133_15_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram344_left.bind (run row12133Orientation.signs 13 0x108551a454b8b581b1a451a454b8ba85b580b0844081a8418031))).map Grid.toRows)
private def box12133_15_gram345_run0 : Option (Grid 12) := box12133_15_gram345_run0Rows.map Grid.ofRows
private theorem box12133_15_gram345_run0_eq : (box12133_15_gram344_left.bind (run row12133Orientation.signs 13 0x108551a454b8b581b1a451a454b8ba85b580b0844081a8418031)) = box12133_15_gram345_run0 := by decide +kernel

private theorem box12133_15_gram345_run : box12133_15_gram344_left.bind (run row12133Orientation.signs 13 0x108551a454b8b581b1a451a454b8ba85b580b0844081a8418031) = box12133_15_gram345_run0 :=
  box12133_15_gram345_run0_eq

def box12133_15_gram345 : Tree 12 := .close 13 0x108551a454b8b581b1a451a454b8ba85b580b0844081a8418031
private theorem box12133_15_gram345_checked : box12133_15_gram345.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram344_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram345_run (by decide +kernel)

private def box12133_15_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram344_right.bind (run row12133Orientation.signs 15 0x81b991b89185b1a451a454b851b8ba85a8b1b581b1a4b198ba859184a841))).map Grid.toRows)
private def box12133_15_gram346_run0 : Option (Grid 12) := box12133_15_gram346_run0Rows.map Grid.ofRows
private theorem box12133_15_gram346_run0_eq : (box12133_15_gram344_right.bind (run row12133Orientation.signs 15 0x81b991b89185b1a451a454b851b8ba85a8b1b581b1a4b198ba859184a841)) = box12133_15_gram346_run0 := by decide +kernel

private theorem box12133_15_gram346_run : box12133_15_gram344_right.bind (run row12133Orientation.signs 15 0x81b991b89185b1a451a454b851b8ba85a8b1b581b1a4b198ba859184a841) = box12133_15_gram346_run0 :=
  box12133_15_gram346_run0_eq

def box12133_15_gram346 : Tree 12 := .close 15 0x81b991b89185b1a451a454b851b8ba85a8b1b581b1a4b198ba859184a841
private theorem box12133_15_gram346_checked : box12133_15_gram346.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram344_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram346_run (by decide +kernel)

def box12133_15_gram344 : Tree 12 := .split 1 0xba84 1 8 (143719492372233) box12133_15_gram345 box12133_15_gram346
private theorem box12133_15_gram344_checked : box12133_15_gram344.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram343_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram344_run box12133_15_gram344_left_eq box12133_15_gram344_right_eq box12133_15_gram345_checked box12133_15_gram346_checked

private def box12133_15_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram343_right.bind (run row12133Orientation.signs 6 0x9031b198519891a451a4a041))).map Grid.toRows)
private def box12133_15_gram347_run0 : Option (Grid 12) := box12133_15_gram347_run0Rows.map Grid.ofRows
private theorem box12133_15_gram347_run0_eq : (box12133_15_gram343_right.bind (run row12133Orientation.signs 6 0x9031b198519891a451a4a041)) = box12133_15_gram347_run0 := by decide +kernel

private theorem box12133_15_gram347_run : box12133_15_gram343_right.bind (run row12133Orientation.signs 6 0x9031b198519891a451a4a041) = box12133_15_gram347_run0 :=
  box12133_15_gram347_run0_eq

private def box12133_15_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram347_run0 0 0 1 8 (143719492372233) false).map Grid.toRows)
private def box12133_15_gram347_left : Option (Grid 12) := box12133_15_gram347_leftRows.map Grid.ofRows
private theorem box12133_15_gram347_left_eq : splitChild? row12133Orientation.signs box12133_15_gram347_run0 0 0 1 8 (143719492372233) false = box12133_15_gram347_left := by decide +kernel

private def box12133_15_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram347_run0 0 0 1 8 (143719492372233) true).map Grid.toRows)
private def box12133_15_gram347_right : Option (Grid 12) := box12133_15_gram347_rightRows.map Grid.ofRows
private theorem box12133_15_gram347_right_eq : splitChild? row12133Orientation.signs box12133_15_gram347_run0 0 0 1 8 (143719492372233) true = box12133_15_gram347_right := by decide +kernel

private def box12133_15_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram347_left.bind (run row12133Orientation.signs 22 0xb0a4a084b052a8b1a0b1ba81b581b481b031a031ba85b1a4b580b1985098ba85b084ba8190814081a8418031))).map Grid.toRows)
private def box12133_15_gram348_run0 : Option (Grid 12) := box12133_15_gram348_run0Rows.map Grid.ofRows
private theorem box12133_15_gram348_run0_eq : (box12133_15_gram347_left.bind (run row12133Orientation.signs 22 0xb0a4a084b052a8b1a0b1ba81b581b481b031a031ba85b1a4b580b1985098ba85b084ba8190814081a8418031)) = box12133_15_gram348_run0 := by decide +kernel

private theorem box12133_15_gram348_run : box12133_15_gram347_left.bind (run row12133Orientation.signs 22 0xb0a4a084b052a8b1a0b1ba81b581b481b031a031ba85b1a4b580b1985098ba85b084ba8190814081a8418031) = box12133_15_gram348_run0 :=
  box12133_15_gram348_run0_eq

def box12133_15_gram348 : Tree 12 := .close 22 0xb0a4a084b052a8b1a0b1ba81b581b481b031a031ba85b1a4b580b1985098ba85b084ba8190814081a8418031
private theorem box12133_15_gram348_checked : box12133_15_gram348.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram347_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram348_run (by decide +kernel)

private def box12133_15_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram347_right.bind (run row12133Orientation.signs 13 0x84b1b4a1ba85a1b4b1a4b581ba41b198ba859184ba81b581a841))).map Grid.toRows)
private def box12133_15_gram349_run0 : Option (Grid 12) := box12133_15_gram349_run0Rows.map Grid.ofRows
private theorem box12133_15_gram349_run0_eq : (box12133_15_gram347_right.bind (run row12133Orientation.signs 13 0x84b1b4a1ba85a1b4b1a4b581ba41b198ba859184ba81b581a841)) = box12133_15_gram349_run0 := by decide +kernel

private theorem box12133_15_gram349_run : box12133_15_gram347_right.bind (run row12133Orientation.signs 13 0x84b1b4a1ba85a1b4b1a4b581ba41b198ba859184ba81b581a841) = box12133_15_gram349_run0 :=
  box12133_15_gram349_run0_eq

def box12133_15_gram349 : Tree 12 := .close 13 0x84b1b4a1ba85a1b4b1a4b581ba41b198ba859184ba81b581a841
private theorem box12133_15_gram349_checked : box12133_15_gram349.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram347_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram349_run (by decide +kernel)

def box12133_15_gram347 : Tree 12 := .split 6 0x9031b198519891a451a4a041 1 8 (143719492372233) box12133_15_gram348 box12133_15_gram349
private theorem box12133_15_gram347_checked : box12133_15_gram347.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram343_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram347_run box12133_15_gram347_left_eq box12133_15_gram347_right_eq box12133_15_gram348_checked box12133_15_gram349_checked

def box12133_15_gram343 : Tree 12 := .split 7 0xb580b084b4989384918443814081 1 10 (142265425513499) box12133_15_gram344 box12133_15_gram347
private theorem box12133_15_gram343_checked : box12133_15_gram343.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram331_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram343_run box12133_15_gram343_left_eq box12133_15_gram343_right_eq box12133_15_gram344_checked box12133_15_gram347_checked

def box12133_15_gram331 : Tree 12 := .split 1 0x8031 4 8 (67289080423830) box12133_15_gram332 box12133_15_gram343
private theorem box12133_15_gram331_checked : box12133_15_gram331.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram330_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram331_run box12133_15_gram331_left_eq box12133_15_gram331_right_eq box12133_15_gram332_checked box12133_15_gram343_checked

private def box12133_15_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram330_right.bind (run row12133Orientation.signs 4 0xa941519891848431))).map Grid.toRows)
private def box12133_15_gram350_run0 : Option (Grid 12) := box12133_15_gram350_run0Rows.map Grid.ofRows
private theorem box12133_15_gram350_run0_eq : (box12133_15_gram330_right.bind (run row12133Orientation.signs 4 0xa941519891848431)) = box12133_15_gram350_run0 := by decide +kernel

private theorem box12133_15_gram350_run : box12133_15_gram330_right.bind (run row12133Orientation.signs 4 0xa941519891848431) = box12133_15_gram350_run0 :=
  box12133_15_gram350_run0_eq

private def box12133_15_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram350_run0 0 0 4 8 (70360214147076) false).map Grid.toRows)
private def box12133_15_gram350_left : Option (Grid 12) := box12133_15_gram350_leftRows.map Grid.ofRows
private theorem box12133_15_gram350_left_eq : splitChild? row12133Orientation.signs box12133_15_gram350_run0 0 0 4 8 (70360214147076) false = box12133_15_gram350_left := by decide +kernel

private def box12133_15_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram350_run0 0 0 4 8 (70360214147076) true).map Grid.toRows)
private def box12133_15_gram350_right : Option (Grid 12) := box12133_15_gram350_rightRows.map Grid.ofRows
private theorem box12133_15_gram350_right_eq : splitChild? row12133Orientation.signs box12133_15_gram350_run0 0 0 4 8 (70360214147076) true = box12133_15_gram350_right := by decide +kernel

private def box12133_15_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram350_left.bind (run row12133Orientation.signs 10 0x915454a151a4549151a95198a194a941a1949184))).map Grid.toRows)
private def box12133_15_gram351_run0 : Option (Grid 12) := box12133_15_gram351_run0Rows.map Grid.ofRows
private theorem box12133_15_gram351_run0_eq : (box12133_15_gram350_left.bind (run row12133Orientation.signs 10 0x915454a151a4549151a95198a194a941a1949184)) = box12133_15_gram351_run0 := by decide +kernel

private theorem box12133_15_gram351_run : box12133_15_gram350_left.bind (run row12133Orientation.signs 10 0x915454a151a4549151a95198a194a941a1949184) = box12133_15_gram351_run0 :=
  box12133_15_gram351_run0_eq

def box12133_15_gram351 : Tree 12 := .close 10 0x915454a151a4549151a95198a194a941a1949184
private theorem box12133_15_gram351_checked : box12133_15_gram351.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram350_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram351_run (by decide +kernel)

private def box12133_15_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram350_right.bind (run row12133Orientation.signs 3 0xba94b184b498))).map Grid.toRows)
private def box12133_15_gram352_run0 : Option (Grid 12) := box12133_15_gram352_run0Rows.map Grid.ofRows
private theorem box12133_15_gram352_run0_eq : (box12133_15_gram350_right.bind (run row12133Orientation.signs 3 0xba94b184b498)) = box12133_15_gram352_run0 := by decide +kernel

private theorem box12133_15_gram352_run : box12133_15_gram350_right.bind (run row12133Orientation.signs 3 0xba94b184b498) = box12133_15_gram352_run0 :=
  box12133_15_gram352_run0_eq

private def box12133_15_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram352_run0 0 0 1 10 (142265425513499) false).map Grid.toRows)
private def box12133_15_gram352_left : Option (Grid 12) := box12133_15_gram352_leftRows.map Grid.ofRows
private theorem box12133_15_gram352_left_eq : splitChild? row12133Orientation.signs box12133_15_gram352_run0 0 0 1 10 (142265425513499) false = box12133_15_gram352_left := by decide +kernel

private def box12133_15_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram352_run0 0 0 1 10 (142265425513499) true).map Grid.toRows)
private def box12133_15_gram352_right : Option (Grid 12) := box12133_15_gram352_rightRows.map Grid.ofRows
private theorem box12133_15_gram352_right_eq : splitChild? row12133Orientation.signs box12133_15_gram352_run0 0 0 1 10 (142265425513499) true = box12133_15_gram352_right := by decide +kernel

private def box12133_15_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram352_left.bind (run row12133Orientation.signs 2 0xb1a4ba71))).map Grid.toRows)
private def box12133_15_gram353_run0 : Option (Grid 12) := box12133_15_gram353_run0Rows.map Grid.ofRows
private theorem box12133_15_gram353_run0_eq : (box12133_15_gram352_left.bind (run row12133Orientation.signs 2 0xb1a4ba71)) = box12133_15_gram353_run0 := by decide +kernel

private theorem box12133_15_gram353_run : box12133_15_gram352_left.bind (run row12133Orientation.signs 2 0xb1a4ba71) = box12133_15_gram353_run0 :=
  box12133_15_gram353_run0_eq

private def box12133_15_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram353_run0 0 0 1 8 (187705735890370) false).map Grid.toRows)
private def box12133_15_gram353_left : Option (Grid 12) := box12133_15_gram353_leftRows.map Grid.ofRows
private theorem box12133_15_gram353_left_eq : splitChild? row12133Orientation.signs box12133_15_gram353_run0 0 0 1 8 (187705735890370) false = box12133_15_gram353_left := by decide +kernel

private def box12133_15_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram353_run0 0 0 1 8 (187705735890370) true).map Grid.toRows)
private def box12133_15_gram353_right : Option (Grid 12) := box12133_15_gram353_rightRows.map Grid.ofRows
private theorem box12133_15_gram353_right_eq : splitChild? row12133Orientation.signs box12133_15_gram353_run0 0 0 1 8 (187705735890370) true = box12133_15_gram353_right := by decide +kernel

private def box12133_15_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram353_left.bind (run row12133Orientation.signs 7 0x108551a454b8b581b1a4ba71b198))).map Grid.toRows)
private def box12133_15_gram354_run0 : Option (Grid 12) := box12133_15_gram354_run0Rows.map Grid.ofRows
private theorem box12133_15_gram354_run0_eq : (box12133_15_gram353_left.bind (run row12133Orientation.signs 7 0x108551a454b8b581b1a4ba71b198)) = box12133_15_gram354_run0 := by decide +kernel

private theorem box12133_15_gram354_run : box12133_15_gram353_left.bind (run row12133Orientation.signs 7 0x108551a454b8b581b1a4ba71b198) = box12133_15_gram354_run0 :=
  box12133_15_gram354_run0_eq

def box12133_15_gram354 : Tree 12 := .close 7 0x108551a454b8b581b1a4ba71b198
private theorem box12133_15_gram354_checked : box12133_15_gram354.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram353_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram354_run (by decide +kernel)

private def box12133_15_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram353_right.bind (run row12133Orientation.signs 5 0xa15454a154b85198b581))).map Grid.toRows)
private def box12133_15_gram355_run0 : Option (Grid 12) := box12133_15_gram355_run0Rows.map Grid.ofRows
private theorem box12133_15_gram355_run0_eq : (box12133_15_gram353_right.bind (run row12133Orientation.signs 5 0xa15454a154b85198b581)) = box12133_15_gram355_run0 := by decide +kernel

private theorem box12133_15_gram355_run : box12133_15_gram353_right.bind (run row12133Orientation.signs 5 0xa15454a154b85198b581) = box12133_15_gram355_run0 :=
  box12133_15_gram355_run0_eq

def box12133_15_gram355 : Tree 12 := .close 5 0xa15454a154b85198b581
private theorem box12133_15_gram355_checked : box12133_15_gram355.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram353_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram355_run (by decide +kernel)

def box12133_15_gram353 : Tree 12 := .split 2 0xb1a4ba71 1 8 (187705735890370) box12133_15_gram354 box12133_15_gram355
private theorem box12133_15_gram353_checked : box12133_15_gram353.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram352_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram353_run box12133_15_gram353_left_eq box12133_15_gram353_right_eq box12133_15_gram354_checked box12133_15_gram355_checked

private def box12133_15_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram352_right.bind (run row12133Orientation.signs 2 0xb1a4ba71))).map Grid.toRows)
private def box12133_15_gram356_run0 : Option (Grid 12) := box12133_15_gram356_run0Rows.map Grid.ofRows
private theorem box12133_15_gram356_run0_eq : (box12133_15_gram352_right.bind (run row12133Orientation.signs 2 0xb1a4ba71)) = box12133_15_gram356_run0 := by decide +kernel

private theorem box12133_15_gram356_run : box12133_15_gram352_right.bind (run row12133Orientation.signs 2 0xb1a4ba71) = box12133_15_gram356_run0 :=
  box12133_15_gram356_run0_eq

def box12133_15_gram356 : Tree 12 := .close 2 0xb1a4ba71
private theorem box12133_15_gram356_checked : box12133_15_gram356.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram352_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram356_run (by decide +kernel)

def box12133_15_gram352 : Tree 12 := .split 3 0xba94b184b498 1 10 (142265425513499) box12133_15_gram353 box12133_15_gram356
private theorem box12133_15_gram352_checked : box12133_15_gram352.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram350_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram352_run box12133_15_gram352_left_eq box12133_15_gram352_right_eq box12133_15_gram353_checked box12133_15_gram356_checked

def box12133_15_gram350 : Tree 12 := .split 4 0xa941519891848431 4 8 (70360214147076) box12133_15_gram351 box12133_15_gram352
private theorem box12133_15_gram350_checked : box12133_15_gram350.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram330_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram350_run box12133_15_gram350_left_eq box12133_15_gram350_right_eq box12133_15_gram351_checked box12133_15_gram352_checked

def box12133_15_gram330 : Tree 12 := .split 0 0x0 1 8 (165712614131302) box12133_15_gram331 box12133_15_gram350
private theorem box12133_15_gram330_checked : box12133_15_gram330.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram329_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram330_run box12133_15_gram330_left_eq box12133_15_gram330_right_eq box12133_15_gram331_checked box12133_15_gram350_checked

private def box12133_15_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram329_right.bind (run row12133Orientation.signs 19 0xb1a4b4a3b1a3ba3243a1a371a271ba3121303210b19821a791a481a371a3a183ba71a871a371))).map Grid.toRows)
private def box12133_15_gram357_run0 : Option (Grid 12) := box12133_15_gram357_run0Rows.map Grid.ofRows
private theorem box12133_15_gram357_run0_eq : (box12133_15_gram329_right.bind (run row12133Orientation.signs 19 0xb1a4b4a3b1a3ba3243a1a371a271ba3121303210b19821a791a481a371a3a183ba71a871a371)) = box12133_15_gram357_run0 := by decide +kernel

private theorem box12133_15_gram357_run : box12133_15_gram329_right.bind (run row12133Orientation.signs 19 0xb1a4b4a3b1a3ba3243a1a371a271ba3121303210b19821a791a481a371a3a183ba71a871a371) = box12133_15_gram357_run0 :=
  box12133_15_gram357_run0_eq

def box12133_15_gram357 : Tree 12 := .close 19 0xb1a4b4a3b1a3ba3243a1a371a271ba3121303210b19821a791a481a371a3a183ba71a871a371
private theorem box12133_15_gram357_checked : box12133_15_gram357.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram329_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram357_run (by decide +kernel)

def box12133_15_gram329 : Tree 12 := .split 2 0xb4989184 1 10 (164743236225479) box12133_15_gram330 box12133_15_gram357
private theorem box12133_15_gram329_checked : box12133_15_gram329.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram328_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram329_run box12133_15_gram329_left_eq box12133_15_gram329_right_eq box12133_15_gram330_checked box12133_15_gram357_checked

private def box12133_15_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram328_right.bind (run row12133Orientation.signs 8 0x84b9b49884b9b49884b9b49884b9b498))).map Grid.toRows)
private def box12133_15_gram358_run0 : Option (Grid 12) := box12133_15_gram358_run0Rows.map Grid.ofRows
private theorem box12133_15_gram358_run0_eq : (box12133_15_gram328_right.bind (run row12133Orientation.signs 8 0x84b9b49884b9b49884b9b49884b9b498)) = box12133_15_gram358_run0 := by decide +kernel

private theorem box12133_15_gram358_run : box12133_15_gram328_right.bind (run row12133Orientation.signs 8 0x84b9b49884b9b49884b9b49884b9b498) = box12133_15_gram358_run0 :=
  box12133_15_gram358_run0_eq

def box12133_15_gram358 : Tree 12 := .close 8 0x84b9b49884b9b49884b9b49884b9b498
private theorem box12133_15_gram358_checked : box12133_15_gram358.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram328_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram358_run (by decide +kernel)

def box12133_15_gram328 : Tree 12 := .split 0 0x0 4 8 (104701788894059) box12133_15_gram329 box12133_15_gram358
theorem box12133_15_gram328_checked : box12133_15_gram328.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram286_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram328_run box12133_15_gram328_left_eq box12133_15_gram328_right_eq box12133_15_gram329_checked box12133_15_gram358_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
