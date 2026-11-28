module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.Bounds

/-! # Gram checks for row 12133 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_6_gram232_run : box12133_6_gram194_right.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram194_right :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram194_right

private def box12133_6_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram194_right 0 0 4 8 (97564173193809) false).map Grid.toRows)
private def box12133_6_gram232_left : Option (Grid 12) := box12133_6_gram232_leftRows.map Grid.ofRows
private theorem box12133_6_gram232_left_eq : splitChild? row12133Orientation.signs box12133_6_gram194_right 0 0 4 8 (97564173193809) false = box12133_6_gram232_left := by decide +kernel

private def box12133_6_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram194_right 0 0 4 8 (97564173193809) true).map Grid.toRows)
private def box12133_6_gram232_right : Option (Grid 12) := box12133_6_gram232_rightRows.map Grid.ofRows
private theorem box12133_6_gram232_right_eq : splitChild? row12133Orientation.signs box12133_6_gram194_right 0 0 4 8 (97564173193809) true = box12133_6_gram232_right := by decide +kernel

private def box12133_6_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram232_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_6_gram233_run0 : Option (Grid 12) := box12133_6_gram233_run0Rows.map Grid.ofRows
private theorem box12133_6_gram233_run0_eq : (box12133_6_gram232_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_6_gram233_run0 := by decide +kernel

private theorem box12133_6_gram233_run : box12133_6_gram232_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_6_gram233_run0 :=
  box12133_6_gram233_run0_eq

private def box12133_6_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram233_run0 0 0 1 10 (159796477886776) false).map Grid.toRows)
private def box12133_6_gram233_left : Option (Grid 12) := box12133_6_gram233_leftRows.map Grid.ofRows
private theorem box12133_6_gram233_left_eq : splitChild? row12133Orientation.signs box12133_6_gram233_run0 0 0 1 10 (159796477886776) false = box12133_6_gram233_left := by decide +kernel

private def box12133_6_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram233_run0 0 0 1 10 (159796477886776) true).map Grid.toRows)
private def box12133_6_gram233_right : Option (Grid 12) := box12133_6_gram233_rightRows.map Grid.ofRows
private theorem box12133_6_gram233_right_eq : splitChild? row12133Orientation.signs box12133_6_gram233_run0 0 0 1 10 (159796477886776) true = box12133_6_gram233_right := by decide +kernel

private theorem box12133_6_gram234_run : box12133_6_gram233_left.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram233_left :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram233_left

private def box12133_6_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram233_left 0 0 1 8 (160910657686000) false).map Grid.toRows)
private def box12133_6_gram234_left : Option (Grid 12) := box12133_6_gram234_leftRows.map Grid.ofRows
private theorem box12133_6_gram234_left_eq : splitChild? row12133Orientation.signs box12133_6_gram233_left 0 0 1 8 (160910657686000) false = box12133_6_gram234_left := by decide +kernel

private def box12133_6_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram233_left 0 0 1 8 (160910657686000) true).map Grid.toRows)
private def box12133_6_gram234_right : Option (Grid 12) := box12133_6_gram234_rightRows.map Grid.ofRows
private theorem box12133_6_gram234_right_eq : splitChild? row12133Orientation.signs box12133_6_gram233_left 0 0 1 8 (160910657686000) true = box12133_6_gram234_right := by decide +kernel

private def box12133_6_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram234_left.bind (run row12133Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box12133_6_gram235_run0 : Option (Grid 12) := box12133_6_gram235_run0Rows.map Grid.ofRows
private theorem box12133_6_gram235_run0_eq : (box12133_6_gram234_left.bind (run row12133Orientation.signs 2 0x93818031)) = box12133_6_gram235_run0 := by decide +kernel

private theorem box12133_6_gram235_run : box12133_6_gram234_left.bind (run row12133Orientation.signs 2 0x93818031) = box12133_6_gram235_run0 :=
  box12133_6_gram235_run0_eq

private def box12133_6_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram235_run0 0 0 4 8 (58814140639893) false).map Grid.toRows)
private def box12133_6_gram235_left : Option (Grid 12) := box12133_6_gram235_leftRows.map Grid.ofRows
private theorem box12133_6_gram235_left_eq : splitChild? row12133Orientation.signs box12133_6_gram235_run0 0 0 4 8 (58814140639893) false = box12133_6_gram235_left := by decide +kernel

private def box12133_6_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram235_run0 0 0 4 8 (58814140639893) true).map Grid.toRows)
private def box12133_6_gram235_right : Option (Grid 12) := box12133_6_gram235_rightRows.map Grid.ofRows
private theorem box12133_6_gram235_right_eq : splitChild? row12133Orientation.signs box12133_6_gram235_run0 0 0 4 8 (58814140639893) true = box12133_6_gram235_right := by decide +kernel

private def box12133_6_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram235_left.bind (run row12133Orientation.signs 4 0x9031b49893849184))).map Grid.toRows)
private def box12133_6_gram236_run0 : Option (Grid 12) := box12133_6_gram236_run0Rows.map Grid.ofRows
private theorem box12133_6_gram236_run0_eq : (box12133_6_gram235_left.bind (run row12133Orientation.signs 4 0x9031b49893849184)) = box12133_6_gram236_run0 := by decide +kernel

private theorem box12133_6_gram236_run : box12133_6_gram235_left.bind (run row12133Orientation.signs 4 0x9031b49893849184) = box12133_6_gram236_run0 :=
  box12133_6_gram236_run0_eq

private def box12133_6_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram236_run0 0 0 1 10 (136507749586643) false).map Grid.toRows)
private def box12133_6_gram236_left : Option (Grid 12) := box12133_6_gram236_leftRows.map Grid.ofRows
private theorem box12133_6_gram236_left_eq : splitChild? row12133Orientation.signs box12133_6_gram236_run0 0 0 1 10 (136507749586643) false = box12133_6_gram236_left := by decide +kernel

private def box12133_6_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram236_run0 0 0 1 10 (136507749586643) true).map Grid.toRows)
private def box12133_6_gram236_right : Option (Grid 12) := box12133_6_gram236_rightRows.map Grid.ofRows
private theorem box12133_6_gram236_right_eq : splitChild? row12133Orientation.signs box12133_6_gram236_run0 0 0 1 10 (136507749586643) true = box12133_6_gram236_right := by decide +kernel

private theorem box12133_6_gram237_run : box12133_6_gram236_left.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram236_left :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram236_left

private def box12133_6_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram236_left 0 0 1 8 (138179019285479) false).map Grid.toRows)
private def box12133_6_gram237_left : Option (Grid 12) := box12133_6_gram237_leftRows.map Grid.ofRows
private theorem box12133_6_gram237_left_eq : splitChild? row12133Orientation.signs box12133_6_gram236_left 0 0 1 8 (138179019285479) false = box12133_6_gram237_left := by decide +kernel

private def box12133_6_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram236_left 0 0 1 8 (138179019285479) true).map Grid.toRows)
private def box12133_6_gram237_right : Option (Grid 12) := box12133_6_gram237_rightRows.map Grid.ofRows
private theorem box12133_6_gram237_right_eq : splitChild? row12133Orientation.signs box12133_6_gram236_left 0 0 1 8 (138179019285479) true = box12133_6_gram237_right := by decide +kernel

private def box12133_6_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram237_left.bind (run row12133Orientation.signs 6 0xb580b0989084908140818031))).map Grid.toRows)
private def box12133_6_gram238_run0 : Option (Grid 12) := box12133_6_gram238_run0Rows.map Grid.ofRows
private theorem box12133_6_gram238_run0_eq : (box12133_6_gram237_left.bind (run row12133Orientation.signs 6 0xb580b0989084908140818031)) = box12133_6_gram238_run0 := by decide +kernel

private theorem box12133_6_gram238_run : box12133_6_gram237_left.bind (run row12133Orientation.signs 6 0xb580b0989084908140818031) = box12133_6_gram238_run0 :=
  box12133_6_gram238_run0_eq

private def box12133_6_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram238_run0 0 0 4 8 (39439124362935) false).map Grid.toRows)
private def box12133_6_gram238_left : Option (Grid 12) := box12133_6_gram238_leftRows.map Grid.ofRows
private theorem box12133_6_gram238_left_eq : splitChild? row12133Orientation.signs box12133_6_gram238_run0 0 0 4 8 (39439124362935) false = box12133_6_gram238_left := by decide +kernel

private def box12133_6_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram238_run0 0 0 4 8 (39439124362935) true).map Grid.toRows)
private def box12133_6_gram238_right : Option (Grid 12) := box12133_6_gram238_rightRows.map Grid.ofRows
private theorem box12133_6_gram238_right_eq : splitChild? row12133Orientation.signs box12133_6_gram238_run0 0 0 4 8 (39439124362935) true = box12133_6_gram238_right := by decide +kernel

private def box12133_6_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram238_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184))).map Grid.toRows)
private def box12133_6_gram239_run0 : Option (Grid 12) := box12133_6_gram239_run0Rows.map Grid.ofRows
private theorem box12133_6_gram239_run0_eq : (box12133_6_gram238_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184)) = box12133_6_gram239_run0 := by decide +kernel

private theorem box12133_6_gram239_run : box12133_6_gram238_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184) = box12133_6_gram239_run0 :=
  box12133_6_gram239_run0_eq

def box12133_6_gram239 : Tree 12 := .close 6 0x805151a951a4a94154b89184
private theorem box12133_6_gram239_checked : box12133_6_gram239.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram238_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram239_run (by decide +kernel)

private def box12133_6_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram238_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_6_gram240_run0 : Option (Grid 12) := box12133_6_gram240_run0Rows.map Grid.ofRows
private theorem box12133_6_gram240_run0_eq : (box12133_6_gram238_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_6_gram240_run0 := by decide +kernel

private theorem box12133_6_gram240_run : box12133_6_gram238_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_6_gram240_run0 :=
  box12133_6_gram240_run0_eq

def box12133_6_gram240 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_6_gram240_checked : box12133_6_gram240.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram238_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram240_run (by decide +kernel)

def box12133_6_gram238 : Tree 12 := .split 6 0xb580b0989084908140818031 4 8 (39439124362935) box12133_6_gram239 box12133_6_gram240
private theorem box12133_6_gram238_checked : box12133_6_gram238.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram237_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram238_run box12133_6_gram238_left_eq box12133_6_gram238_right_eq box12133_6_gram239_checked box12133_6_gram240_checked

private def box12133_6_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram237_right.bind (run row12133Orientation.signs 15 0x805151a951a454b8b4939381a941b580b098918490844381908140818031))).map Grid.toRows)
private def box12133_6_gram241_run0 : Option (Grid 12) := box12133_6_gram241_run0Rows.map Grid.ofRows
private theorem box12133_6_gram241_run0_eq : (box12133_6_gram237_right.bind (run row12133Orientation.signs 15 0x805151a951a454b8b4939381a941b580b098918490844381908140818031)) = box12133_6_gram241_run0 := by decide +kernel

private theorem box12133_6_gram241_run : box12133_6_gram237_right.bind (run row12133Orientation.signs 15 0x805151a951a454b8b4939381a941b580b098918490844381908140818031) = box12133_6_gram241_run0 :=
  box12133_6_gram241_run0_eq

def box12133_6_gram241 : Tree 12 := .close 15 0x805151a951a454b8b4939381a941b580b098918490844381908140818031
private theorem box12133_6_gram241_checked : box12133_6_gram241.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram237_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram241_run (by decide +kernel)

def box12133_6_gram237 : Tree 12 := .split 0 0x0 1 8 (138179019285479) box12133_6_gram238 box12133_6_gram241
private theorem box12133_6_gram237_checked : box12133_6_gram237.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram236_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram237_run box12133_6_gram237_left_eq box12133_6_gram237_right_eq box12133_6_gram238_checked box12133_6_gram241_checked

private def box12133_6_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram236_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4))).map Grid.toRows)
private def box12133_6_gram242_run0 : Option (Grid 12) := box12133_6_gram242_run0Rows.map Grid.ofRows
private theorem box12133_6_gram242_run0_eq : (box12133_6_gram236_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4)) = box12133_6_gram242_run0 := by decide +kernel

private theorem box12133_6_gram242_run : box12133_6_gram236_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4) = box12133_6_gram242_run0 :=
  box12133_6_gram242_run0_eq

private def box12133_6_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram242_run0 0 0 1 8 (137310751706462) false).map Grid.toRows)
private def box12133_6_gram242_left : Option (Grid 12) := box12133_6_gram242_leftRows.map Grid.ofRows
private theorem box12133_6_gram242_left_eq : splitChild? row12133Orientation.signs box12133_6_gram242_run0 0 0 1 8 (137310751706462) false = box12133_6_gram242_left := by decide +kernel

private def box12133_6_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram242_run0 0 0 1 8 (137310751706462) true).map Grid.toRows)
private def box12133_6_gram242_right : Option (Grid 12) := box12133_6_gram242_rightRows.map Grid.ofRows
private theorem box12133_6_gram242_right_eq : splitChild? row12133Orientation.signs box12133_6_gram242_run0 0 0 1 8 (137310751706462) true = box12133_6_gram242_right := by decide +kernel

private def box12133_6_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram242_left.bind (run row12133Orientation.signs 10 0xa1545483518353a953a85398a39193814381a841))).map Grid.toRows)
private def box12133_6_gram243_run0 : Option (Grid 12) := box12133_6_gram243_run0Rows.map Grid.ofRows
private theorem box12133_6_gram243_run0_eq : (box12133_6_gram242_left.bind (run row12133Orientation.signs 10 0xa1545483518353a953a85398a39193814381a841)) = box12133_6_gram243_run0 := by decide +kernel

private theorem box12133_6_gram243_run : box12133_6_gram242_left.bind (run row12133Orientation.signs 10 0xa1545483518353a953a85398a39193814381a841) = box12133_6_gram243_run0 :=
  box12133_6_gram243_run0_eq

def box12133_6_gram243 : Tree 12 := .close 10 0xa1545483518353a953a85398a39193814381a841
private theorem box12133_6_gram243_checked : box12133_6_gram243.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram242_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram243_run (by decide +kernel)

private def box12133_6_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram242_right.bind (run row12133Orientation.signs 3 0xa95151a95198))).map Grid.toRows)
private def box12133_6_gram244_run0 : Option (Grid 12) := box12133_6_gram244_run0Rows.map Grid.ofRows
private theorem box12133_6_gram244_run0_eq : (box12133_6_gram242_right.bind (run row12133Orientation.signs 3 0xa95151a95198)) = box12133_6_gram244_run0 := by decide +kernel

private theorem box12133_6_gram244_run : box12133_6_gram242_right.bind (run row12133Orientation.signs 3 0xa95151a95198) = box12133_6_gram244_run0 :=
  box12133_6_gram244_run0_eq

def box12133_6_gram244 : Tree 12 := .close 3 0xa95151a95198
private theorem box12133_6_gram244_checked : box12133_6_gram244.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram242_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram244_run (by decide +kernel)

def box12133_6_gram242 : Tree 12 := .split 5 0x54a1a941519891a451a4 1 8 (137310751706462) box12133_6_gram243 box12133_6_gram244
private theorem box12133_6_gram242_checked : box12133_6_gram242.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram236_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram242_run box12133_6_gram242_left_eq box12133_6_gram242_right_eq box12133_6_gram243_checked box12133_6_gram244_checked

def box12133_6_gram236 : Tree 12 := .split 4 0x9031b49893849184 1 10 (136507749586643) box12133_6_gram237 box12133_6_gram242
private theorem box12133_6_gram236_checked : box12133_6_gram236.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram235_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram236_run box12133_6_gram236_left_eq box12133_6_gram236_right_eq box12133_6_gram237_checked box12133_6_gram242_checked

private def box12133_6_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram235_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081))).map Grid.toRows)
private def box12133_6_gram245_run0 : Option (Grid 12) := box12133_6_gram245_run0Rows.map Grid.ofRows
private theorem box12133_6_gram245_run0_eq : (box12133_6_gram235_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081)) = box12133_6_gram245_run0 := by decide +kernel

private theorem box12133_6_gram245_run : box12133_6_gram235_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081) = box12133_6_gram245_run0 :=
  box12133_6_gram245_run0_eq

private def box12133_6_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram245_run0 0 0 1 10 (136507749586643) false).map Grid.toRows)
private def box12133_6_gram245_left : Option (Grid 12) := box12133_6_gram245_leftRows.map Grid.ofRows
private theorem box12133_6_gram245_left_eq : splitChild? row12133Orientation.signs box12133_6_gram245_run0 0 0 1 10 (136507749586643) false = box12133_6_gram245_left := by decide +kernel

private def box12133_6_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram245_run0 0 0 1 10 (136507749586643) true).map Grid.toRows)
private def box12133_6_gram245_right : Option (Grid 12) := box12133_6_gram245_rightRows.map Grid.ofRows
private theorem box12133_6_gram245_right_eq : splitChild? row12133Orientation.signs box12133_6_gram245_run0 0 0 1 10 (136507749586643) true = box12133_6_gram245_right := by decide +kernel

private def box12133_6_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram245_left.bind (run row12133Orientation.signs 1 0xba84))).map Grid.toRows)
private def box12133_6_gram246_run0 : Option (Grid 12) := box12133_6_gram246_run0Rows.map Grid.ofRows
private theorem box12133_6_gram246_run0_eq : (box12133_6_gram245_left.bind (run row12133Orientation.signs 1 0xba84)) = box12133_6_gram246_run0 := by decide +kernel

private theorem box12133_6_gram246_run : box12133_6_gram245_left.bind (run row12133Orientation.signs 1 0xba84) = box12133_6_gram246_run0 :=
  box12133_6_gram246_run0_eq

private def box12133_6_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram246_run0 0 0 1 8 (138179019285479) false).map Grid.toRows)
private def box12133_6_gram246_left : Option (Grid 12) := box12133_6_gram246_leftRows.map Grid.ofRows
private theorem box12133_6_gram246_left_eq : splitChild? row12133Orientation.signs box12133_6_gram246_run0 0 0 1 8 (138179019285479) false = box12133_6_gram246_left := by decide +kernel

private def box12133_6_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram246_run0 0 0 1 8 (138179019285479) true).map Grid.toRows)
private def box12133_6_gram246_right : Option (Grid 12) := box12133_6_gram246_rightRows.map Grid.ofRows
private theorem box12133_6_gram246_right_eq : splitChild? row12133Orientation.signs box12133_6_gram246_run0 0 0 1 8 (138179019285479) true = box12133_6_gram246_right := by decide +kernel

private def box12133_6_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram246_left.bind (run row12133Orientation.signs 18 0xa072a2b172b1b2a1ba81a251b73151b8b1a451a454b8ba85b580b184b0844081a8418031))).map Grid.toRows)
private def box12133_6_gram247_run0 : Option (Grid 12) := box12133_6_gram247_run0Rows.map Grid.ofRows
private theorem box12133_6_gram247_run0_eq : (box12133_6_gram246_left.bind (run row12133Orientation.signs 18 0xa072a2b172b1b2a1ba81a251b73151b8b1a451a454b8ba85b580b184b0844081a8418031)) = box12133_6_gram247_run0 := by decide +kernel

private theorem box12133_6_gram247_run : box12133_6_gram246_left.bind (run row12133Orientation.signs 18 0xa072a2b172b1b2a1ba81a251b73151b8b1a451a454b8ba85b580b184b0844081a8418031) = box12133_6_gram247_run0 :=
  box12133_6_gram247_run0_eq

def box12133_6_gram247 : Tree 12 := .close 18 0xa072a2b172b1b2a1ba81a251b73151b8b1a451a454b8ba85b580b184b0844081a8418031
private theorem box12133_6_gram247_checked : box12133_6_gram247.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram246_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram247_run (by decide +kernel)

private def box12133_6_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram246_right.bind (run row12133Orientation.signs 10 0xba85a8b1b5a1ba4151b8b1a4b198ba859184a841))).map Grid.toRows)
private def box12133_6_gram248_run0 : Option (Grid 12) := box12133_6_gram248_run0Rows.map Grid.ofRows
private theorem box12133_6_gram248_run0_eq : (box12133_6_gram246_right.bind (run row12133Orientation.signs 10 0xba85a8b1b5a1ba4151b8b1a4b198ba859184a841)) = box12133_6_gram248_run0 := by decide +kernel

private theorem box12133_6_gram248_run : box12133_6_gram246_right.bind (run row12133Orientation.signs 10 0xba85a8b1b5a1ba4151b8b1a4b198ba859184a841) = box12133_6_gram248_run0 :=
  box12133_6_gram248_run0_eq

def box12133_6_gram248 : Tree 12 := .close 10 0xba85a8b1b5a1ba4151b8b1a4b198ba859184a841
private theorem box12133_6_gram248_checked : box12133_6_gram248.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram246_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram248_run (by decide +kernel)

def box12133_6_gram246 : Tree 12 := .split 1 0xba84 1 8 (138179019285479) box12133_6_gram247 box12133_6_gram248
private theorem box12133_6_gram246_checked : box12133_6_gram246.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram245_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram246_run box12133_6_gram246_left_eq box12133_6_gram246_right_eq box12133_6_gram247_checked box12133_6_gram248_checked

private def box12133_6_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram245_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841))).map Grid.toRows)
private def box12133_6_gram249_run0 : Option (Grid 12) := box12133_6_gram249_run0Rows.map Grid.ofRows
private theorem box12133_6_gram249_run0_eq : (box12133_6_gram245_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841)) = box12133_6_gram249_run0 := by decide +kernel

private theorem box12133_6_gram249_run : box12133_6_gram245_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841) = box12133_6_gram249_run0 :=
  box12133_6_gram249_run0_eq

def box12133_6_gram249 : Tree 12 := .close 9 0x108551a454b8b581b1a4ba8551a4ba84a841
private theorem box12133_6_gram249_checked : box12133_6_gram249.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram245_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram249_run (by decide +kernel)

def box12133_6_gram245 : Tree 12 := .split 4 0xb580b084b4984081 1 10 (136507749586643) box12133_6_gram246 box12133_6_gram249
private theorem box12133_6_gram245_checked : box12133_6_gram245.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram235_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram245_run box12133_6_gram245_left_eq box12133_6_gram245_right_eq box12133_6_gram246_checked box12133_6_gram249_checked

def box12133_6_gram235 : Tree 12 := .split 2 0x93818031 4 8 (58814140639893) box12133_6_gram236 box12133_6_gram245
private theorem box12133_6_gram235_checked : box12133_6_gram235.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram234_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram235_run box12133_6_gram235_left_eq box12133_6_gram235_right_eq box12133_6_gram236_checked box12133_6_gram245_checked

private def box12133_6_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram234_right.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_6_gram250_run0 : Option (Grid 12) := box12133_6_gram250_run0Rows.map Grid.ofRows
private theorem box12133_6_gram250_run0_eq : (box12133_6_gram234_right.bind (run row12133Orientation.signs 1 0xa941)) = box12133_6_gram250_run0 := by decide +kernel

private theorem box12133_6_gram250_run : box12133_6_gram234_right.bind (run row12133Orientation.signs 1 0xa941) = box12133_6_gram250_run0 :=
  box12133_6_gram250_run0_eq

private def box12133_6_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram250_run0 0 0 4 8 (62993160844604) false).map Grid.toRows)
private def box12133_6_gram250_left : Option (Grid 12) := box12133_6_gram250_leftRows.map Grid.ofRows
private theorem box12133_6_gram250_left_eq : splitChild? row12133Orientation.signs box12133_6_gram250_run0 0 0 4 8 (62993160844604) false = box12133_6_gram250_left := by decide +kernel

private def box12133_6_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram250_run0 0 0 4 8 (62993160844604) true).map Grid.toRows)
private def box12133_6_gram250_right : Option (Grid 12) := box12133_6_gram250_rightRows.map Grid.ofRows
private theorem box12133_6_gram250_right_eq : splitChild? row12133Orientation.signs box12133_6_gram250_run0 0 0 4 8 (62993160844604) true = box12133_6_gram250_right := by decide +kernel

private def box12133_6_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram250_left.bind (run row12133Orientation.signs 8 0x51a4549151a95198a194a941a1949184))).map Grid.toRows)
private def box12133_6_gram251_run0 : Option (Grid 12) := box12133_6_gram251_run0Rows.map Grid.ofRows
private theorem box12133_6_gram251_run0_eq : (box12133_6_gram250_left.bind (run row12133Orientation.signs 8 0x51a4549151a95198a194a941a1949184)) = box12133_6_gram251_run0 := by decide +kernel

private theorem box12133_6_gram251_run : box12133_6_gram250_left.bind (run row12133Orientation.signs 8 0x51a4549151a95198a194a941a1949184) = box12133_6_gram251_run0 :=
  box12133_6_gram251_run0_eq

def box12133_6_gram251 : Tree 12 := .close 8 0x51a4549151a95198a194a941a1949184
private theorem box12133_6_gram251_checked : box12133_6_gram251.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram250_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram251_run (by decide +kernel)

private def box12133_6_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram250_right.bind (run row12133Orientation.signs 8 0xb580ba94b0844031b498b19891844381))).map Grid.toRows)
private def box12133_6_gram252_run0 : Option (Grid 12) := box12133_6_gram252_run0Rows.map Grid.ofRows
private theorem box12133_6_gram252_run0_eq : (box12133_6_gram250_right.bind (run row12133Orientation.signs 8 0xb580ba94b0844031b498b19891844381)) = box12133_6_gram252_run0 := by decide +kernel

private theorem box12133_6_gram252_run : box12133_6_gram250_right.bind (run row12133Orientation.signs 8 0xb580ba94b0844031b498b19891844381) = box12133_6_gram252_run0 :=
  box12133_6_gram252_run0_eq

private def box12133_6_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram252_run0 0 0 1 10 (136507749586643) false).map Grid.toRows)
private def box12133_6_gram252_left : Option (Grid 12) := box12133_6_gram252_leftRows.map Grid.ofRows
private theorem box12133_6_gram252_left_eq : splitChild? row12133Orientation.signs box12133_6_gram252_run0 0 0 1 10 (136507749586643) false = box12133_6_gram252_left := by decide +kernel

private def box12133_6_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram252_run0 0 0 1 10 (136507749586643) true).map Grid.toRows)
private def box12133_6_gram252_right : Option (Grid 12) := box12133_6_gram252_rightRows.map Grid.ofRows
private theorem box12133_6_gram252_right_eq : splitChild? row12133Orientation.signs box12133_6_gram252_run0 0 0 1 10 (136507749586643) true = box12133_6_gram252_right := by decide +kernel

private def box12133_6_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram252_left.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_6_gram253_run0 : Option (Grid 12) := box12133_6_gram253_run0Rows.map Grid.ofRows
private theorem box12133_6_gram253_run0_eq : (box12133_6_gram252_left.bind (run row12133Orientation.signs 1 0xa941)) = box12133_6_gram253_run0 := by decide +kernel

private theorem box12133_6_gram253_run : box12133_6_gram252_left.bind (run row12133Orientation.signs 1 0xa941) = box12133_6_gram253_run0 :=
  box12133_6_gram253_run0_eq

private def box12133_6_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram253_run0 0 0 1 8 (183642296086521) false).map Grid.toRows)
private def box12133_6_gram253_left : Option (Grid 12) := box12133_6_gram253_leftRows.map Grid.ofRows
private theorem box12133_6_gram253_left_eq : splitChild? row12133Orientation.signs box12133_6_gram253_run0 0 0 1 8 (183642296086521) false = box12133_6_gram253_left := by decide +kernel

private def box12133_6_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram253_run0 0 0 1 8 (183642296086521) true).map Grid.toRows)
private def box12133_6_gram253_right : Option (Grid 12) := box12133_6_gram253_rightRows.map Grid.ofRows
private theorem box12133_6_gram253_right_eq : splitChild? row12133Orientation.signs box12133_6_gram253_run0 0 0 1 8 (183642296086521) true = box12133_6_gram253_right := by decide +kernel

private def box12133_6_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram253_left.bind (run row12133Orientation.signs 10 0xa951a94151a991b851b8a1b4b1a4b198ba85a841))).map Grid.toRows)
private def box12133_6_gram254_run0 : Option (Grid 12) := box12133_6_gram254_run0Rows.map Grid.ofRows
private theorem box12133_6_gram254_run0_eq : (box12133_6_gram253_left.bind (run row12133Orientation.signs 10 0xa951a94151a991b851b8a1b4b1a4b198ba85a841)) = box12133_6_gram254_run0 := by decide +kernel

private theorem box12133_6_gram254_run : box12133_6_gram253_left.bind (run row12133Orientation.signs 10 0xa951a94151a991b851b8a1b4b1a4b198ba85a841) = box12133_6_gram254_run0 :=
  box12133_6_gram254_run0_eq

def box12133_6_gram254 : Tree 12 := .close 10 0xa951a94151a991b851b8a1b4b1a4b198ba85a841
private theorem box12133_6_gram254_checked : box12133_6_gram254.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram253_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram254_run (by decide +kernel)

private def box12133_6_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram253_right.bind (run row12133Orientation.signs 7 0x51a4519454b154a1b19851989184))).map Grid.toRows)
private def box12133_6_gram255_run0 : Option (Grid 12) := box12133_6_gram255_run0Rows.map Grid.ofRows
private theorem box12133_6_gram255_run0_eq : (box12133_6_gram253_right.bind (run row12133Orientation.signs 7 0x51a4519454b154a1b19851989184)) = box12133_6_gram255_run0 := by decide +kernel

private theorem box12133_6_gram255_run : box12133_6_gram253_right.bind (run row12133Orientation.signs 7 0x51a4519454b154a1b19851989184) = box12133_6_gram255_run0 :=
  box12133_6_gram255_run0_eq

def box12133_6_gram255 : Tree 12 := .close 7 0x51a4519454b154a1b19851989184
private theorem box12133_6_gram255_checked : box12133_6_gram255.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram253_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram255_run (by decide +kernel)

def box12133_6_gram253 : Tree 12 := .split 1 0xa941 1 8 (183642296086521) box12133_6_gram254 box12133_6_gram255
private theorem box12133_6_gram253_checked : box12133_6_gram253.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram252_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram253_run box12133_6_gram253_left_eq box12133_6_gram253_right_eq box12133_6_gram254_checked box12133_6_gram255_checked

private def box12133_6_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram252_right.bind (run row12133Orientation.signs 11 0x705275b172b1b7a1ba41b198519881b4b1a491a4ba71))).map Grid.toRows)
private def box12133_6_gram256_run0 : Option (Grid 12) := box12133_6_gram256_run0Rows.map Grid.ofRows
private theorem box12133_6_gram256_run0_eq : (box12133_6_gram252_right.bind (run row12133Orientation.signs 11 0x705275b172b1b7a1ba41b198519881b4b1a491a4ba71)) = box12133_6_gram256_run0 := by decide +kernel

private theorem box12133_6_gram256_run : box12133_6_gram252_right.bind (run row12133Orientation.signs 11 0x705275b172b1b7a1ba41b198519881b4b1a491a4ba71) = box12133_6_gram256_run0 :=
  box12133_6_gram256_run0_eq

def box12133_6_gram256 : Tree 12 := .close 11 0x705275b172b1b7a1ba41b198519881b4b1a491a4ba71
private theorem box12133_6_gram256_checked : box12133_6_gram256.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram252_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram256_run (by decide +kernel)

def box12133_6_gram252 : Tree 12 := .split 8 0xb580ba94b0844031b498b19891844381 1 10 (136507749586643) box12133_6_gram253 box12133_6_gram256
private theorem box12133_6_gram252_checked : box12133_6_gram252.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram250_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram252_run box12133_6_gram252_left_eq box12133_6_gram252_right_eq box12133_6_gram253_checked box12133_6_gram256_checked

def box12133_6_gram250 : Tree 12 := .split 1 0xa941 4 8 (62993160844604) box12133_6_gram251 box12133_6_gram252
private theorem box12133_6_gram250_checked : box12133_6_gram250.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram234_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram250_run box12133_6_gram250_left_eq box12133_6_gram250_right_eq box12133_6_gram251_checked box12133_6_gram252_checked

def box12133_6_gram234 : Tree 12 := .split 0 0x0 1 8 (160910657686000) box12133_6_gram235 box12133_6_gram250
private theorem box12133_6_gram234_checked : box12133_6_gram234.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram233_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram234_run box12133_6_gram234_left_eq box12133_6_gram234_right_eq box12133_6_gram235_checked box12133_6_gram250_checked

private def box12133_6_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram233_right.bind (run row12133Orientation.signs 2 0x91a4a941))).map Grid.toRows)
private def box12133_6_gram257_run0 : Option (Grid 12) := box12133_6_gram257_run0Rows.map Grid.ofRows
private theorem box12133_6_gram257_run0_eq : (box12133_6_gram233_right.bind (run row12133Orientation.signs 2 0x91a4a941)) = box12133_6_gram257_run0 := by decide +kernel

private theorem box12133_6_gram257_run : box12133_6_gram233_right.bind (run row12133Orientation.signs 2 0x91a4a941) = box12133_6_gram257_run0 :=
  box12133_6_gram257_run0_eq

private def box12133_6_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram257_run0 0 0 4 8 (58814140639893) false).map Grid.toRows)
private def box12133_6_gram257_left : Option (Grid 12) := box12133_6_gram257_leftRows.map Grid.ofRows
private theorem box12133_6_gram257_left_eq : splitChild? row12133Orientation.signs box12133_6_gram257_run0 0 0 4 8 (58814140639893) false = box12133_6_gram257_left := by decide +kernel

private def box12133_6_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram257_run0 0 0 4 8 (58814140639893) true).map Grid.toRows)
private def box12133_6_gram257_right : Option (Grid 12) := box12133_6_gram257_rightRows.map Grid.ofRows
private theorem box12133_6_gram257_right_eq : splitChild? row12133Orientation.signs box12133_6_gram257_run0 0 0 4 8 (58814140639893) true = box12133_6_gram257_right := by decide +kernel

private def box12133_6_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram257_left.bind (run row12133Orientation.signs 11 0xa194a9b3a391ba819381ba71a941b198a19481949184))).map Grid.toRows)
private def box12133_6_gram258_run0 : Option (Grid 12) := box12133_6_gram258_run0Rows.map Grid.ofRows
private theorem box12133_6_gram258_run0_eq : (box12133_6_gram257_left.bind (run row12133Orientation.signs 11 0xa194a9b3a391ba819381ba71a941b198a19481949184)) = box12133_6_gram258_run0 := by decide +kernel

private theorem box12133_6_gram258_run : box12133_6_gram257_left.bind (run row12133Orientation.signs 11 0xa194a9b3a391ba819381ba71a941b198a19481949184) = box12133_6_gram258_run0 :=
  box12133_6_gram258_run0_eq

def box12133_6_gram258 : Tree 12 := .close 11 0xa194a9b3a391ba819381ba71a941b198a19481949184
private theorem box12133_6_gram258_checked : box12133_6_gram258.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram257_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram258_run (by decide +kernel)

private def box12133_6_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram257_right.bind (run row12133Orientation.signs 6 0x519891a451a4b194a941b498))).map Grid.toRows)
private def box12133_6_gram259_run0 : Option (Grid 12) := box12133_6_gram259_run0Rows.map Grid.ofRows
private theorem box12133_6_gram259_run0_eq : (box12133_6_gram257_right.bind (run row12133Orientation.signs 6 0x519891a451a4b194a941b498)) = box12133_6_gram259_run0 := by decide +kernel

private theorem box12133_6_gram259_run : box12133_6_gram257_right.bind (run row12133Orientation.signs 6 0x519891a451a4b194a941b498) = box12133_6_gram259_run0 :=
  box12133_6_gram259_run0_eq

private def box12133_6_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram259_run0 0 0 1 8 (152477133422247) false).map Grid.toRows)
private def box12133_6_gram259_left : Option (Grid 12) := box12133_6_gram259_leftRows.map Grid.ofRows
private theorem box12133_6_gram259_left_eq : splitChild? row12133Orientation.signs box12133_6_gram259_run0 0 0 1 8 (152477133422247) false = box12133_6_gram259_left := by decide +kernel

private def box12133_6_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram259_run0 0 0 1 8 (152477133422247) true).map Grid.toRows)
private def box12133_6_gram259_right : Option (Grid 12) := box12133_6_gram259_rightRows.map Grid.ofRows
private theorem box12133_6_gram259_right_eq : splitChild? row12133Orientation.signs box12133_6_gram259_run0 0 0 1 8 (152477133422247) true = box12133_6_gram259_right := by decide +kernel

private def box12133_6_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram259_left.bind (run row12133Orientation.signs 4 0x51a454b8b581b198))).map Grid.toRows)
private def box12133_6_gram260_run0 : Option (Grid 12) := box12133_6_gram260_run0Rows.map Grid.ofRows
private theorem box12133_6_gram260_run0_eq : (box12133_6_gram259_left.bind (run row12133Orientation.signs 4 0x51a454b8b581b198)) = box12133_6_gram260_run0 := by decide +kernel

private theorem box12133_6_gram260_run : box12133_6_gram259_left.bind (run row12133Orientation.signs 4 0x51a454b8b581b198) = box12133_6_gram260_run0 :=
  box12133_6_gram260_run0_eq

def box12133_6_gram260 : Tree 12 := .close 4 0x51a454b8b581b198
private theorem box12133_6_gram260_checked : box12133_6_gram260.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram259_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram260_run (by decide +kernel)

private def box12133_6_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram259_right.bind (run row12133Orientation.signs 4 0xa15454b85198b581))).map Grid.toRows)
private def box12133_6_gram261_run0 : Option (Grid 12) := box12133_6_gram261_run0Rows.map Grid.ofRows
private theorem box12133_6_gram261_run0_eq : (box12133_6_gram259_right.bind (run row12133Orientation.signs 4 0xa15454b85198b581)) = box12133_6_gram261_run0 := by decide +kernel

private theorem box12133_6_gram261_run : box12133_6_gram259_right.bind (run row12133Orientation.signs 4 0xa15454b85198b581) = box12133_6_gram261_run0 :=
  box12133_6_gram261_run0_eq

def box12133_6_gram261 : Tree 12 := .close 4 0xa15454b85198b581
private theorem box12133_6_gram261_checked : box12133_6_gram261.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram259_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram261_run (by decide +kernel)

def box12133_6_gram259 : Tree 12 := .split 6 0x519891a451a4b194a941b498 1 8 (152477133422247) box12133_6_gram260 box12133_6_gram261
private theorem box12133_6_gram259_checked : box12133_6_gram259.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram257_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram259_run box12133_6_gram259_left_eq box12133_6_gram259_right_eq box12133_6_gram260_checked box12133_6_gram261_checked

def box12133_6_gram257 : Tree 12 := .split 2 0x91a4a941 4 8 (58814140639893) box12133_6_gram258 box12133_6_gram259
private theorem box12133_6_gram257_checked : box12133_6_gram257.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram233_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram257_run box12133_6_gram257_left_eq box12133_6_gram257_right_eq box12133_6_gram258_checked box12133_6_gram259_checked

def box12133_6_gram233 : Tree 12 := .split 1 0x9184 1 10 (159796477886776) box12133_6_gram234 box12133_6_gram257
private theorem box12133_6_gram233_checked : box12133_6_gram233.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram232_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram233_run box12133_6_gram233_left_eq box12133_6_gram233_right_eq box12133_6_gram234_checked box12133_6_gram257_checked

private def box12133_6_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram232_right.bind (run row12133Orientation.signs 12 0x84b9b49884b9b49884b9b49884b9b49884b9b49884b9b498))).map Grid.toRows)
private def box12133_6_gram262_run0 : Option (Grid 12) := box12133_6_gram262_run0Rows.map Grid.ofRows
private theorem box12133_6_gram262_run0_eq : (box12133_6_gram232_right.bind (run row12133Orientation.signs 12 0x84b9b49884b9b49884b9b49884b9b49884b9b49884b9b498)) = box12133_6_gram262_run0 := by decide +kernel

private theorem box12133_6_gram262_run : box12133_6_gram232_right.bind (run row12133Orientation.signs 12 0x84b9b49884b9b49884b9b49884b9b49884b9b49884b9b498) = box12133_6_gram262_run0 :=
  box12133_6_gram262_run0_eq

def box12133_6_gram262 : Tree 12 := .close 12 0x84b9b49884b9b49884b9b49884b9b49884b9b49884b9b498
private theorem box12133_6_gram262_checked : box12133_6_gram262.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram232_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram262_run (by decide +kernel)

def box12133_6_gram232 : Tree 12 := .split 0 0x0 4 8 (97564173193809) box12133_6_gram233 box12133_6_gram262
theorem box12133_6_gram232_checked : box12133_6_gram232.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram194_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram232_run box12133_6_gram232_left_eq box12133_6_gram232_right_eq box12133_6_gram233_checked box12133_6_gram262_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
