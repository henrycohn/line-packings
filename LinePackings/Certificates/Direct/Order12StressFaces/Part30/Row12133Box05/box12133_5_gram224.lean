module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.Bounds

/-! # Gram checks for row 12133 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_5_gram224_run : box12133_5_gram186_right.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram186_right :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram186_right

private def box12133_5_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram186_right 0 0 4 8 (96776882242099) false).map Grid.toRows)
private def box12133_5_gram224_left : Option (Grid 12) := box12133_5_gram224_leftRows.map Grid.ofRows
private theorem box12133_5_gram224_left_eq : splitChild? row12133Orientation.signs box12133_5_gram186_right 0 0 4 8 (96776882242099) false = box12133_5_gram224_left := by decide +kernel

private def box12133_5_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram186_right 0 0 4 8 (96776882242099) true).map Grid.toRows)
private def box12133_5_gram224_right : Option (Grid 12) := box12133_5_gram224_rightRows.map Grid.ofRows
private theorem box12133_5_gram224_right_eq : splitChild? row12133Orientation.signs box12133_5_gram186_right 0 0 4 8 (96776882242099) true = box12133_5_gram224_right := by decide +kernel

private def box12133_5_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram224_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_5_gram225_run0 : Option (Grid 12) := box12133_5_gram225_run0Rows.map Grid.ofRows
private theorem box12133_5_gram225_run0_eq : (box12133_5_gram224_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_5_gram225_run0 := by decide +kernel

private theorem box12133_5_gram225_run : box12133_5_gram224_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_5_gram225_run0 :=
  box12133_5_gram225_run0_eq

private def box12133_5_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram225_run0 0 0 1 10 (159249262494504) false).map Grid.toRows)
private def box12133_5_gram225_left : Option (Grid 12) := box12133_5_gram225_leftRows.map Grid.ofRows
private theorem box12133_5_gram225_left_eq : splitChild? row12133Orientation.signs box12133_5_gram225_run0 0 0 1 10 (159249262494504) false = box12133_5_gram225_left := by decide +kernel

private def box12133_5_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram225_run0 0 0 1 10 (159249262494504) true).map Grid.toRows)
private def box12133_5_gram225_right : Option (Grid 12) := box12133_5_gram225_rightRows.map Grid.ofRows
private theorem box12133_5_gram225_right_eq : splitChild? row12133Orientation.signs box12133_5_gram225_run0 0 0 1 10 (159249262494504) true = box12133_5_gram225_right := by decide +kernel

private theorem box12133_5_gram226_run : box12133_5_gram225_left.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram225_left :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram225_left

private def box12133_5_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram225_left 0 0 1 8 (160380393783412) false).map Grid.toRows)
private def box12133_5_gram226_left : Option (Grid 12) := box12133_5_gram226_leftRows.map Grid.ofRows
private theorem box12133_5_gram226_left_eq : splitChild? row12133Orientation.signs box12133_5_gram225_left 0 0 1 8 (160380393783412) false = box12133_5_gram226_left := by decide +kernel

private def box12133_5_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram225_left 0 0 1 8 (160380393783412) true).map Grid.toRows)
private def box12133_5_gram226_right : Option (Grid 12) := box12133_5_gram226_rightRows.map Grid.ofRows
private theorem box12133_5_gram226_right_eq : splitChild? row12133Orientation.signs box12133_5_gram225_left 0 0 1 8 (160380393783412) true = box12133_5_gram226_right := by decide +kernel

private def box12133_5_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram226_left.bind (run row12133Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box12133_5_gram227_run0 : Option (Grid 12) := box12133_5_gram227_run0Rows.map Grid.ofRows
private theorem box12133_5_gram227_run0_eq : (box12133_5_gram226_left.bind (run row12133Orientation.signs 2 0x93818031)) = box12133_5_gram227_run0 := by decide +kernel

private theorem box12133_5_gram227_run : box12133_5_gram226_left.bind (run row12133Orientation.signs 2 0x93818031) = box12133_5_gram227_run0 :=
  box12133_5_gram227_run0_eq

private def box12133_5_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram227_run0 0 0 4 8 (57880218239892) false).map Grid.toRows)
private def box12133_5_gram227_left : Option (Grid 12) := box12133_5_gram227_leftRows.map Grid.ofRows
private theorem box12133_5_gram227_left_eq : splitChild? row12133Orientation.signs box12133_5_gram227_run0 0 0 4 8 (57880218239892) false = box12133_5_gram227_left := by decide +kernel

private def box12133_5_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram227_run0 0 0 4 8 (57880218239892) true).map Grid.toRows)
private def box12133_5_gram227_right : Option (Grid 12) := box12133_5_gram227_rightRows.map Grid.ofRows
private theorem box12133_5_gram227_right_eq : splitChild? row12133Orientation.signs box12133_5_gram227_run0 0 0 4 8 (57880218239892) true = box12133_5_gram227_right := by decide +kernel

private def box12133_5_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram227_left.bind (run row12133Orientation.signs 4 0x9031b49893849184))).map Grid.toRows)
private def box12133_5_gram228_run0 : Option (Grid 12) := box12133_5_gram228_run0Rows.map Grid.ofRows
private theorem box12133_5_gram228_run0_eq : (box12133_5_gram227_left.bind (run row12133Orientation.signs 4 0x9031b49893849184)) = box12133_5_gram228_run0 := by decide +kernel

private theorem box12133_5_gram228_run : box12133_5_gram227_left.bind (run row12133Orientation.signs 4 0x9031b49893849184) = box12133_5_gram228_run0 :=
  box12133_5_gram228_run0_eq

private def box12133_5_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram228_run0 0 0 1 10 (135871644451701) false).map Grid.toRows)
private def box12133_5_gram228_left : Option (Grid 12) := box12133_5_gram228_leftRows.map Grid.ofRows
private theorem box12133_5_gram228_left_eq : splitChild? row12133Orientation.signs box12133_5_gram228_run0 0 0 1 10 (135871644451701) false = box12133_5_gram228_left := by decide +kernel

private def box12133_5_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram228_run0 0 0 1 10 (135871644451701) true).map Grid.toRows)
private def box12133_5_gram228_right : Option (Grid 12) := box12133_5_gram228_rightRows.map Grid.ofRows
private theorem box12133_5_gram228_right_eq : splitChild? row12133Orientation.signs box12133_5_gram228_run0 0 0 1 10 (135871644451701) true = box12133_5_gram228_right := by decide +kernel

private theorem box12133_5_gram229_run : box12133_5_gram228_left.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram228_left :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram228_left

private def box12133_5_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram228_left 0 0 1 8 (137568341385063) false).map Grid.toRows)
private def box12133_5_gram229_left : Option (Grid 12) := box12133_5_gram229_leftRows.map Grid.ofRows
private theorem box12133_5_gram229_left_eq : splitChild? row12133Orientation.signs box12133_5_gram228_left 0 0 1 8 (137568341385063) false = box12133_5_gram229_left := by decide +kernel

private def box12133_5_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram228_left 0 0 1 8 (137568341385063) true).map Grid.toRows)
private def box12133_5_gram229_right : Option (Grid 12) := box12133_5_gram229_rightRows.map Grid.ofRows
private theorem box12133_5_gram229_right_eq : splitChild? row12133Orientation.signs box12133_5_gram228_left 0 0 1 8 (137568341385063) true = box12133_5_gram229_right := by decide +kernel

private def box12133_5_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram229_left.bind (run row12133Orientation.signs 6 0xb580b0989084908140818031))).map Grid.toRows)
private def box12133_5_gram230_run0 : Option (Grid 12) := box12133_5_gram230_run0Rows.map Grid.ofRows
private theorem box12133_5_gram230_run0_eq : (box12133_5_gram229_left.bind (run row12133Orientation.signs 6 0xb580b0989084908140818031)) = box12133_5_gram230_run0 := by decide +kernel

private theorem box12133_5_gram230_run : box12133_5_gram229_left.bind (run row12133Orientation.signs 6 0xb580b0989084908140818031) = box12133_5_gram230_run0 :=
  box12133_5_gram230_run0_eq

private def box12133_5_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram230_run0 0 0 4 8 (38431886238789) false).map Grid.toRows)
private def box12133_5_gram230_left : Option (Grid 12) := box12133_5_gram230_leftRows.map Grid.ofRows
private theorem box12133_5_gram230_left_eq : splitChild? row12133Orientation.signs box12133_5_gram230_run0 0 0 4 8 (38431886238789) false = box12133_5_gram230_left := by decide +kernel

private def box12133_5_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram230_run0 0 0 4 8 (38431886238789) true).map Grid.toRows)
private def box12133_5_gram230_right : Option (Grid 12) := box12133_5_gram230_rightRows.map Grid.ofRows
private theorem box12133_5_gram230_right_eq : splitChild? row12133Orientation.signs box12133_5_gram230_run0 0 0 4 8 (38431886238789) true = box12133_5_gram230_right := by decide +kernel

private def box12133_5_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram230_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184))).map Grid.toRows)
private def box12133_5_gram231_run0 : Option (Grid 12) := box12133_5_gram231_run0Rows.map Grid.ofRows
private theorem box12133_5_gram231_run0_eq : (box12133_5_gram230_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184)) = box12133_5_gram231_run0 := by decide +kernel

private theorem box12133_5_gram231_run : box12133_5_gram230_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184) = box12133_5_gram231_run0 :=
  box12133_5_gram231_run0_eq

def box12133_5_gram231 : Tree 12 := .close 6 0x805151a951a4a94154b89184
private theorem box12133_5_gram231_checked : box12133_5_gram231.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram230_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram231_run (by decide +kernel)

private def box12133_5_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram230_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_5_gram232_run0 : Option (Grid 12) := box12133_5_gram232_run0Rows.map Grid.ofRows
private theorem box12133_5_gram232_run0_eq : (box12133_5_gram230_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_5_gram232_run0 := by decide +kernel

private theorem box12133_5_gram232_run : box12133_5_gram230_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_5_gram232_run0 :=
  box12133_5_gram232_run0_eq

def box12133_5_gram232 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_5_gram232_checked : box12133_5_gram232.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram230_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram232_run (by decide +kernel)

def box12133_5_gram230 : Tree 12 := .split 6 0xb580b0989084908140818031 4 8 (38431886238789) box12133_5_gram231 box12133_5_gram232
private theorem box12133_5_gram230_checked : box12133_5_gram230.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram229_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram230_run box12133_5_gram230_left_eq box12133_5_gram230_right_eq box12133_5_gram231_checked box12133_5_gram232_checked

private def box12133_5_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram229_right.bind (run row12133Orientation.signs 15 0x805151a951a454b8b4939381a941b580b098918490844381908140818031))).map Grid.toRows)
private def box12133_5_gram233_run0 : Option (Grid 12) := box12133_5_gram233_run0Rows.map Grid.ofRows
private theorem box12133_5_gram233_run0_eq : (box12133_5_gram229_right.bind (run row12133Orientation.signs 15 0x805151a951a454b8b4939381a941b580b098918490844381908140818031)) = box12133_5_gram233_run0 := by decide +kernel

private theorem box12133_5_gram233_run : box12133_5_gram229_right.bind (run row12133Orientation.signs 15 0x805151a951a454b8b4939381a941b580b098918490844381908140818031) = box12133_5_gram233_run0 :=
  box12133_5_gram233_run0_eq

def box12133_5_gram233 : Tree 12 := .close 15 0x805151a951a454b8b4939381a941b580b098918490844381908140818031
private theorem box12133_5_gram233_checked : box12133_5_gram233.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram229_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram233_run (by decide +kernel)

def box12133_5_gram229 : Tree 12 := .split 0 0x0 1 8 (137568341385063) box12133_5_gram230 box12133_5_gram233
private theorem box12133_5_gram229_checked : box12133_5_gram229.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram228_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram229_run box12133_5_gram229_left_eq box12133_5_gram229_right_eq box12133_5_gram230_checked box12133_5_gram233_checked

private def box12133_5_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram228_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4))).map Grid.toRows)
private def box12133_5_gram234_run0 : Option (Grid 12) := box12133_5_gram234_run0Rows.map Grid.ofRows
private theorem box12133_5_gram234_run0_eq : (box12133_5_gram228_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4)) = box12133_5_gram234_run0 := by decide +kernel

private theorem box12133_5_gram234_run : box12133_5_gram228_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4) = box12133_5_gram234_run0 :=
  box12133_5_gram234_run0_eq

private def box12133_5_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram234_run0 0 0 1 8 (136818039479427) false).map Grid.toRows)
private def box12133_5_gram234_left : Option (Grid 12) := box12133_5_gram234_leftRows.map Grid.ofRows
private theorem box12133_5_gram234_left_eq : splitChild? row12133Orientation.signs box12133_5_gram234_run0 0 0 1 8 (136818039479427) false = box12133_5_gram234_left := by decide +kernel

private def box12133_5_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram234_run0 0 0 1 8 (136818039479427) true).map Grid.toRows)
private def box12133_5_gram234_right : Option (Grid 12) := box12133_5_gram234_rightRows.map Grid.ofRows
private theorem box12133_5_gram234_right_eq : splitChild? row12133Orientation.signs box12133_5_gram234_run0 0 0 1 8 (136818039479427) true = box12133_5_gram234_right := by decide +kernel

private def box12133_5_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram234_left.bind (run row12133Orientation.signs 10 0xa1545483518353a953a85398a39193814381a841))).map Grid.toRows)
private def box12133_5_gram235_run0 : Option (Grid 12) := box12133_5_gram235_run0Rows.map Grid.ofRows
private theorem box12133_5_gram235_run0_eq : (box12133_5_gram234_left.bind (run row12133Orientation.signs 10 0xa1545483518353a953a85398a39193814381a841)) = box12133_5_gram235_run0 := by decide +kernel

private theorem box12133_5_gram235_run : box12133_5_gram234_left.bind (run row12133Orientation.signs 10 0xa1545483518353a953a85398a39193814381a841) = box12133_5_gram235_run0 :=
  box12133_5_gram235_run0_eq

def box12133_5_gram235 : Tree 12 := .close 10 0xa1545483518353a953a85398a39193814381a841
private theorem box12133_5_gram235_checked : box12133_5_gram235.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram234_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram235_run (by decide +kernel)

private def box12133_5_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram234_right.bind (run row12133Orientation.signs 3 0xa95151a95198))).map Grid.toRows)
private def box12133_5_gram236_run0 : Option (Grid 12) := box12133_5_gram236_run0Rows.map Grid.ofRows
private theorem box12133_5_gram236_run0_eq : (box12133_5_gram234_right.bind (run row12133Orientation.signs 3 0xa95151a95198)) = box12133_5_gram236_run0 := by decide +kernel

private theorem box12133_5_gram236_run : box12133_5_gram234_right.bind (run row12133Orientation.signs 3 0xa95151a95198) = box12133_5_gram236_run0 :=
  box12133_5_gram236_run0_eq

def box12133_5_gram236 : Tree 12 := .close 3 0xa95151a95198
private theorem box12133_5_gram236_checked : box12133_5_gram236.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram234_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram236_run (by decide +kernel)

def box12133_5_gram234 : Tree 12 := .split 5 0x54a1a941519891a451a4 1 8 (136818039479427) box12133_5_gram235 box12133_5_gram236
private theorem box12133_5_gram234_checked : box12133_5_gram234.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram228_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram234_run box12133_5_gram234_left_eq box12133_5_gram234_right_eq box12133_5_gram235_checked box12133_5_gram236_checked

def box12133_5_gram228 : Tree 12 := .split 4 0x9031b49893849184 1 10 (135871644451701) box12133_5_gram229 box12133_5_gram234
private theorem box12133_5_gram228_checked : box12133_5_gram228.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram227_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram228_run box12133_5_gram228_left_eq box12133_5_gram228_right_eq box12133_5_gram229_checked box12133_5_gram234_checked

private def box12133_5_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram227_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081))).map Grid.toRows)
private def box12133_5_gram237_run0 : Option (Grid 12) := box12133_5_gram237_run0Rows.map Grid.ofRows
private theorem box12133_5_gram237_run0_eq : (box12133_5_gram227_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081)) = box12133_5_gram237_run0 := by decide +kernel

private theorem box12133_5_gram237_run : box12133_5_gram227_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081) = box12133_5_gram237_run0 :=
  box12133_5_gram237_run0_eq

private def box12133_5_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram237_run0 0 0 1 10 (135871644451701) false).map Grid.toRows)
private def box12133_5_gram237_left : Option (Grid 12) := box12133_5_gram237_leftRows.map Grid.ofRows
private theorem box12133_5_gram237_left_eq : splitChild? row12133Orientation.signs box12133_5_gram237_run0 0 0 1 10 (135871644451701) false = box12133_5_gram237_left := by decide +kernel

private def box12133_5_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram237_run0 0 0 1 10 (135871644451701) true).map Grid.toRows)
private def box12133_5_gram237_right : Option (Grid 12) := box12133_5_gram237_rightRows.map Grid.ofRows
private theorem box12133_5_gram237_right_eq : splitChild? row12133Orientation.signs box12133_5_gram237_run0 0 0 1 10 (135871644451701) true = box12133_5_gram237_right := by decide +kernel

private def box12133_5_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram237_left.bind (run row12133Orientation.signs 1 0xba84))).map Grid.toRows)
private def box12133_5_gram238_run0 : Option (Grid 12) := box12133_5_gram238_run0Rows.map Grid.ofRows
private theorem box12133_5_gram238_run0_eq : (box12133_5_gram237_left.bind (run row12133Orientation.signs 1 0xba84)) = box12133_5_gram238_run0 := by decide +kernel

private theorem box12133_5_gram238_run : box12133_5_gram237_left.bind (run row12133Orientation.signs 1 0xba84) = box12133_5_gram238_run0 :=
  box12133_5_gram238_run0_eq

private def box12133_5_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram238_run0 0 0 1 8 (137568341385063) false).map Grid.toRows)
private def box12133_5_gram238_left : Option (Grid 12) := box12133_5_gram238_leftRows.map Grid.ofRows
private theorem box12133_5_gram238_left_eq : splitChild? row12133Orientation.signs box12133_5_gram238_run0 0 0 1 8 (137568341385063) false = box12133_5_gram238_left := by decide +kernel

private def box12133_5_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram238_run0 0 0 1 8 (137568341385063) true).map Grid.toRows)
private def box12133_5_gram238_right : Option (Grid 12) := box12133_5_gram238_rightRows.map Grid.ofRows
private theorem box12133_5_gram238_right_eq : splitChild? row12133Orientation.signs box12133_5_gram238_run0 0 0 1 8 (137568341385063) true = box12133_5_gram238_right := by decide +kernel

private def box12133_5_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram238_left.bind (run row12133Orientation.signs 18 0xa072a2b172b1b2a1ba81a251b73151b8b1a451a454b8ba85b580b184b0844081a8418031))).map Grid.toRows)
private def box12133_5_gram239_run0 : Option (Grid 12) := box12133_5_gram239_run0Rows.map Grid.ofRows
private theorem box12133_5_gram239_run0_eq : (box12133_5_gram238_left.bind (run row12133Orientation.signs 18 0xa072a2b172b1b2a1ba81a251b73151b8b1a451a454b8ba85b580b184b0844081a8418031)) = box12133_5_gram239_run0 := by decide +kernel

private theorem box12133_5_gram239_run : box12133_5_gram238_left.bind (run row12133Orientation.signs 18 0xa072a2b172b1b2a1ba81a251b73151b8b1a451a454b8ba85b580b184b0844081a8418031) = box12133_5_gram239_run0 :=
  box12133_5_gram239_run0_eq

def box12133_5_gram239 : Tree 12 := .close 18 0xa072a2b172b1b2a1ba81a251b73151b8b1a451a454b8ba85b580b184b0844081a8418031
private theorem box12133_5_gram239_checked : box12133_5_gram239.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram238_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram239_run (by decide +kernel)

private def box12133_5_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram238_right.bind (run row12133Orientation.signs 9 0xba85a8b1b5a1ba41b1a4b198ba859184a841))).map Grid.toRows)
private def box12133_5_gram240_run0 : Option (Grid 12) := box12133_5_gram240_run0Rows.map Grid.ofRows
private theorem box12133_5_gram240_run0_eq : (box12133_5_gram238_right.bind (run row12133Orientation.signs 9 0xba85a8b1b5a1ba41b1a4b198ba859184a841)) = box12133_5_gram240_run0 := by decide +kernel

private theorem box12133_5_gram240_run : box12133_5_gram238_right.bind (run row12133Orientation.signs 9 0xba85a8b1b5a1ba41b1a4b198ba859184a841) = box12133_5_gram240_run0 :=
  box12133_5_gram240_run0_eq

def box12133_5_gram240 : Tree 12 := .close 9 0xba85a8b1b5a1ba41b1a4b198ba859184a841
private theorem box12133_5_gram240_checked : box12133_5_gram240.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram238_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram240_run (by decide +kernel)

def box12133_5_gram238 : Tree 12 := .split 1 0xba84 1 8 (137568341385063) box12133_5_gram239 box12133_5_gram240
private theorem box12133_5_gram238_checked : box12133_5_gram238.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram237_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram238_run box12133_5_gram238_left_eq box12133_5_gram238_right_eq box12133_5_gram239_checked box12133_5_gram240_checked

private def box12133_5_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram237_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841))).map Grid.toRows)
private def box12133_5_gram241_run0 : Option (Grid 12) := box12133_5_gram241_run0Rows.map Grid.ofRows
private theorem box12133_5_gram241_run0_eq : (box12133_5_gram237_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841)) = box12133_5_gram241_run0 := by decide +kernel

private theorem box12133_5_gram241_run : box12133_5_gram237_right.bind (run row12133Orientation.signs 9 0x108551a454b8b581b1a4ba8551a4ba84a841) = box12133_5_gram241_run0 :=
  box12133_5_gram241_run0_eq

def box12133_5_gram241 : Tree 12 := .close 9 0x108551a454b8b581b1a4ba8551a4ba84a841
private theorem box12133_5_gram241_checked : box12133_5_gram241.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram237_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram241_run (by decide +kernel)

def box12133_5_gram237 : Tree 12 := .split 4 0xb580b084b4984081 1 10 (135871644451701) box12133_5_gram238 box12133_5_gram241
private theorem box12133_5_gram237_checked : box12133_5_gram237.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram227_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram237_run box12133_5_gram237_left_eq box12133_5_gram237_right_eq box12133_5_gram238_checked box12133_5_gram241_checked

def box12133_5_gram227 : Tree 12 := .split 2 0x93818031 4 8 (57880218239892) box12133_5_gram228 box12133_5_gram237
private theorem box12133_5_gram227_checked : box12133_5_gram227.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram226_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram227_run box12133_5_gram227_left_eq box12133_5_gram227_right_eq box12133_5_gram228_checked box12133_5_gram237_checked

private def box12133_5_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram226_right.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_5_gram242_run0 : Option (Grid 12) := box12133_5_gram242_run0Rows.map Grid.ofRows
private theorem box12133_5_gram242_run0_eq : (box12133_5_gram226_right.bind (run row12133Orientation.signs 1 0xa941)) = box12133_5_gram242_run0 := by decide +kernel

private theorem box12133_5_gram242_run : box12133_5_gram226_right.bind (run row12133Orientation.signs 1 0xa941) = box12133_5_gram242_run0 :=
  box12133_5_gram242_run0_eq

private def box12133_5_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram242_run0 0 0 4 8 (62186883104299) false).map Grid.toRows)
private def box12133_5_gram242_left : Option (Grid 12) := box12133_5_gram242_leftRows.map Grid.ofRows
private theorem box12133_5_gram242_left_eq : splitChild? row12133Orientation.signs box12133_5_gram242_run0 0 0 4 8 (62186883104299) false = box12133_5_gram242_left := by decide +kernel

private def box12133_5_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram242_run0 0 0 4 8 (62186883104299) true).map Grid.toRows)
private def box12133_5_gram242_right : Option (Grid 12) := box12133_5_gram242_rightRows.map Grid.ofRows
private theorem box12133_5_gram242_right_eq : splitChild? row12133Orientation.signs box12133_5_gram242_run0 0 0 4 8 (62186883104299) true = box12133_5_gram242_right := by decide +kernel

private def box12133_5_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram242_left.bind (run row12133Orientation.signs 7 0x51a4549151a9a9415198a1949184))).map Grid.toRows)
private def box12133_5_gram243_run0 : Option (Grid 12) := box12133_5_gram243_run0Rows.map Grid.ofRows
private theorem box12133_5_gram243_run0_eq : (box12133_5_gram242_left.bind (run row12133Orientation.signs 7 0x51a4549151a9a9415198a1949184)) = box12133_5_gram243_run0 := by decide +kernel

private theorem box12133_5_gram243_run : box12133_5_gram242_left.bind (run row12133Orientation.signs 7 0x51a4549151a9a9415198a1949184) = box12133_5_gram243_run0 :=
  box12133_5_gram243_run0_eq

def box12133_5_gram243 : Tree 12 := .close 7 0x51a4549151a9a9415198a1949184
private theorem box12133_5_gram243_checked : box12133_5_gram243.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram242_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram243_run (by decide +kernel)

private def box12133_5_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram242_right.bind (run row12133Orientation.signs 8 0xb580ba94b184b0844031b49891844381))).map Grid.toRows)
private def box12133_5_gram244_run0 : Option (Grid 12) := box12133_5_gram244_run0Rows.map Grid.ofRows
private theorem box12133_5_gram244_run0_eq : (box12133_5_gram242_right.bind (run row12133Orientation.signs 8 0xb580ba94b184b0844031b49891844381)) = box12133_5_gram244_run0 := by decide +kernel

private theorem box12133_5_gram244_run : box12133_5_gram242_right.bind (run row12133Orientation.signs 8 0xb580ba94b184b0844031b49891844381) = box12133_5_gram244_run0 :=
  box12133_5_gram244_run0_eq

private def box12133_5_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram244_run0 0 0 1 10 (135871644451701) false).map Grid.toRows)
private def box12133_5_gram244_left : Option (Grid 12) := box12133_5_gram244_leftRows.map Grid.ofRows
private theorem box12133_5_gram244_left_eq : splitChild? row12133Orientation.signs box12133_5_gram244_run0 0 0 1 10 (135871644451701) false = box12133_5_gram244_left := by decide +kernel

private def box12133_5_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram244_run0 0 0 1 10 (135871644451701) true).map Grid.toRows)
private def box12133_5_gram244_right : Option (Grid 12) := box12133_5_gram244_rightRows.map Grid.ofRows
private theorem box12133_5_gram244_right_eq : splitChild? row12133Orientation.signs box12133_5_gram244_run0 0 0 1 10 (135871644451701) true = box12133_5_gram244_right := by decide +kernel

private theorem box12133_5_gram245_run : box12133_5_gram244_left.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram244_left :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram244_left

private def box12133_5_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram244_left 0 0 1 8 (183192446181761) false).map Grid.toRows)
private def box12133_5_gram245_left : Option (Grid 12) := box12133_5_gram245_leftRows.map Grid.ofRows
private theorem box12133_5_gram245_left_eq : splitChild? row12133Orientation.signs box12133_5_gram244_left 0 0 1 8 (183192446181761) false = box12133_5_gram245_left := by decide +kernel

private def box12133_5_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram244_left 0 0 1 8 (183192446181761) true).map Grid.toRows)
private def box12133_5_gram245_right : Option (Grid 12) := box12133_5_gram245_rightRows.map Grid.ofRows
private theorem box12133_5_gram245_right_eq : splitChild? row12133Orientation.signs box12133_5_gram244_left 0 0 1 8 (183192446181761) true = box12133_5_gram245_right := by decide +kernel

private def box12133_5_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram245_left.bind (run row12133Orientation.signs 9 0xa951a94191b851b8a1b4b1a4b198ba85a841))).map Grid.toRows)
private def box12133_5_gram246_run0 : Option (Grid 12) := box12133_5_gram246_run0Rows.map Grid.ofRows
private theorem box12133_5_gram246_run0_eq : (box12133_5_gram245_left.bind (run row12133Orientation.signs 9 0xa951a94191b851b8a1b4b1a4b198ba85a841)) = box12133_5_gram246_run0 := by decide +kernel

private theorem box12133_5_gram246_run : box12133_5_gram245_left.bind (run row12133Orientation.signs 9 0xa951a94191b851b8a1b4b1a4b198ba85a841) = box12133_5_gram246_run0 :=
  box12133_5_gram246_run0_eq

def box12133_5_gram246 : Tree 12 := .close 9 0xa951a94191b851b8a1b4b1a4b198ba85a841
private theorem box12133_5_gram246_checked : box12133_5_gram246.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram245_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram246_run (by decide +kernel)

private def box12133_5_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram245_right.bind (run row12133Orientation.signs 7 0x51a4519454b154a1b19851989184))).map Grid.toRows)
private def box12133_5_gram247_run0 : Option (Grid 12) := box12133_5_gram247_run0Rows.map Grid.ofRows
private theorem box12133_5_gram247_run0_eq : (box12133_5_gram245_right.bind (run row12133Orientation.signs 7 0x51a4519454b154a1b19851989184)) = box12133_5_gram247_run0 := by decide +kernel

private theorem box12133_5_gram247_run : box12133_5_gram245_right.bind (run row12133Orientation.signs 7 0x51a4519454b154a1b19851989184) = box12133_5_gram247_run0 :=
  box12133_5_gram247_run0_eq

def box12133_5_gram247 : Tree 12 := .close 7 0x51a4519454b154a1b19851989184
private theorem box12133_5_gram247_checked : box12133_5_gram247.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram245_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram247_run (by decide +kernel)

def box12133_5_gram245 : Tree 12 := .split 0 0x0 1 8 (183192446181761) box12133_5_gram246 box12133_5_gram247
private theorem box12133_5_gram245_checked : box12133_5_gram245.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram244_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram245_run box12133_5_gram245_left_eq box12133_5_gram245_right_eq box12133_5_gram246_checked box12133_5_gram247_checked

private def box12133_5_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram244_right.bind (run row12133Orientation.signs 10 0xa15454b154a151a95198b1a491a451a4ba71a941))).map Grid.toRows)
private def box12133_5_gram248_run0 : Option (Grid 12) := box12133_5_gram248_run0Rows.map Grid.ofRows
private theorem box12133_5_gram248_run0_eq : (box12133_5_gram244_right.bind (run row12133Orientation.signs 10 0xa15454b154a151a95198b1a491a451a4ba71a941)) = box12133_5_gram248_run0 := by decide +kernel

private theorem box12133_5_gram248_run : box12133_5_gram244_right.bind (run row12133Orientation.signs 10 0xa15454b154a151a95198b1a491a451a4ba71a941) = box12133_5_gram248_run0 :=
  box12133_5_gram248_run0_eq

def box12133_5_gram248 : Tree 12 := .close 10 0xa15454b154a151a95198b1a491a451a4ba71a941
private theorem box12133_5_gram248_checked : box12133_5_gram248.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram244_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram248_run (by decide +kernel)

def box12133_5_gram244 : Tree 12 := .split 8 0xb580ba94b184b0844031b49891844381 1 10 (135871644451701) box12133_5_gram245 box12133_5_gram248
private theorem box12133_5_gram244_checked : box12133_5_gram244.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram242_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram244_run box12133_5_gram244_left_eq box12133_5_gram244_right_eq box12133_5_gram245_checked box12133_5_gram248_checked

def box12133_5_gram242 : Tree 12 := .split 1 0xa941 4 8 (62186883104299) box12133_5_gram243 box12133_5_gram244
private theorem box12133_5_gram242_checked : box12133_5_gram242.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram226_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram242_run box12133_5_gram242_left_eq box12133_5_gram242_right_eq box12133_5_gram243_checked box12133_5_gram244_checked

def box12133_5_gram226 : Tree 12 := .split 0 0x0 1 8 (160380393783412) box12133_5_gram227 box12133_5_gram242
private theorem box12133_5_gram226_checked : box12133_5_gram226.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram225_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram226_run box12133_5_gram226_left_eq box12133_5_gram226_right_eq box12133_5_gram227_checked box12133_5_gram242_checked

private def box12133_5_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram225_right.bind (run row12133Orientation.signs 5 0x91a4a94191a451a4a941))).map Grid.toRows)
private def box12133_5_gram249_run0 : Option (Grid 12) := box12133_5_gram249_run0Rows.map Grid.ofRows
private theorem box12133_5_gram249_run0_eq : (box12133_5_gram225_right.bind (run row12133Orientation.signs 5 0x91a4a94191a451a4a941)) = box12133_5_gram249_run0 := by decide +kernel

private theorem box12133_5_gram249_run : box12133_5_gram225_right.bind (run row12133Orientation.signs 5 0x91a4a94191a451a4a941) = box12133_5_gram249_run0 :=
  box12133_5_gram249_run0_eq

private def box12133_5_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram249_run0 0 0 4 8 (57880218239892) false).map Grid.toRows)
private def box12133_5_gram249_left : Option (Grid 12) := box12133_5_gram249_leftRows.map Grid.ofRows
private theorem box12133_5_gram249_left_eq : splitChild? row12133Orientation.signs box12133_5_gram249_run0 0 0 4 8 (57880218239892) false = box12133_5_gram249_left := by decide +kernel

private def box12133_5_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram249_run0 0 0 4 8 (57880218239892) true).map Grid.toRows)
private def box12133_5_gram249_right : Option (Grid 12) := box12133_5_gram249_rightRows.map Grid.ofRows
private theorem box12133_5_gram249_right_eq : splitChild? row12133Orientation.signs box12133_5_gram249_run0 0 0 4 8 (57880218239892) true = box12133_5_gram249_right := by decide +kernel

private def box12133_5_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram249_left.bind (run row12133Orientation.signs 9 0x5194918454a1849154915198a19481949184))).map Grid.toRows)
private def box12133_5_gram250_run0 : Option (Grid 12) := box12133_5_gram250_run0Rows.map Grid.ofRows
private theorem box12133_5_gram250_run0_eq : (box12133_5_gram249_left.bind (run row12133Orientation.signs 9 0x5194918454a1849154915198a19481949184)) = box12133_5_gram250_run0 := by decide +kernel

private theorem box12133_5_gram250_run : box12133_5_gram249_left.bind (run row12133Orientation.signs 9 0x5194918454a1849154915198a19481949184) = box12133_5_gram250_run0 :=
  box12133_5_gram250_run0_eq

def box12133_5_gram250 : Tree 12 := .close 9 0x5194918454a1849154915198a19481949184
private theorem box12133_5_gram250_checked : box12133_5_gram250.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram249_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram250_run (by decide +kernel)

private def box12133_5_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram249_right.bind (run row12133Orientation.signs 3 0x5198b194b498))).map Grid.toRows)
private def box12133_5_gram251_run0 : Option (Grid 12) := box12133_5_gram251_run0Rows.map Grid.ofRows
private theorem box12133_5_gram251_run0_eq : (box12133_5_gram249_right.bind (run row12133Orientation.signs 3 0x5198b194b498)) = box12133_5_gram251_run0 := by decide +kernel

private theorem box12133_5_gram251_run : box12133_5_gram249_right.bind (run row12133Orientation.signs 3 0x5198b194b498) = box12133_5_gram251_run0 :=
  box12133_5_gram251_run0_eq

private def box12133_5_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram251_run0 0 0 1 8 (152015241914167) false).map Grid.toRows)
private def box12133_5_gram251_left : Option (Grid 12) := box12133_5_gram251_leftRows.map Grid.ofRows
private theorem box12133_5_gram251_left_eq : splitChild? row12133Orientation.signs box12133_5_gram251_run0 0 0 1 8 (152015241914167) false = box12133_5_gram251_left := by decide +kernel

private def box12133_5_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram251_run0 0 0 1 8 (152015241914167) true).map Grid.toRows)
private def box12133_5_gram251_right : Option (Grid 12) := box12133_5_gram251_rightRows.map Grid.ofRows
private theorem box12133_5_gram251_right_eq : splitChild? row12133Orientation.signs box12133_5_gram251_run0 0 0 1 8 (152015241914167) true = box12133_5_gram251_right := by decide +kernel

private def box12133_5_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram251_left.bind (run row12133Orientation.signs 4 0x51a454b8b581b198))).map Grid.toRows)
private def box12133_5_gram252_run0 : Option (Grid 12) := box12133_5_gram252_run0Rows.map Grid.ofRows
private theorem box12133_5_gram252_run0_eq : (box12133_5_gram251_left.bind (run row12133Orientation.signs 4 0x51a454b8b581b198)) = box12133_5_gram252_run0 := by decide +kernel

private theorem box12133_5_gram252_run : box12133_5_gram251_left.bind (run row12133Orientation.signs 4 0x51a454b8b581b198) = box12133_5_gram252_run0 :=
  box12133_5_gram252_run0_eq

def box12133_5_gram252 : Tree 12 := .close 4 0x51a454b8b581b198
private theorem box12133_5_gram252_checked : box12133_5_gram252.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram251_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram252_run (by decide +kernel)

private def box12133_5_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram251_right.bind (run row12133Orientation.signs 4 0xa15454b85198b581))).map Grid.toRows)
private def box12133_5_gram253_run0 : Option (Grid 12) := box12133_5_gram253_run0Rows.map Grid.ofRows
private theorem box12133_5_gram253_run0_eq : (box12133_5_gram251_right.bind (run row12133Orientation.signs 4 0xa15454b85198b581)) = box12133_5_gram253_run0 := by decide +kernel

private theorem box12133_5_gram253_run : box12133_5_gram251_right.bind (run row12133Orientation.signs 4 0xa15454b85198b581) = box12133_5_gram253_run0 :=
  box12133_5_gram253_run0_eq

def box12133_5_gram253 : Tree 12 := .close 4 0xa15454b85198b581
private theorem box12133_5_gram253_checked : box12133_5_gram253.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram251_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram253_run (by decide +kernel)

def box12133_5_gram251 : Tree 12 := .split 3 0x5198b194b498 1 8 (152015241914167) box12133_5_gram252 box12133_5_gram253
private theorem box12133_5_gram251_checked : box12133_5_gram251.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram249_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram251_run box12133_5_gram251_left_eq box12133_5_gram251_right_eq box12133_5_gram252_checked box12133_5_gram253_checked

def box12133_5_gram249 : Tree 12 := .split 5 0x91a4a94191a451a4a941 4 8 (57880218239892) box12133_5_gram250 box12133_5_gram251
private theorem box12133_5_gram249_checked : box12133_5_gram249.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram225_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram249_run box12133_5_gram249_left_eq box12133_5_gram249_right_eq box12133_5_gram250_checked box12133_5_gram251_checked

def box12133_5_gram225 : Tree 12 := .split 1 0x9184 1 10 (159249262494504) box12133_5_gram226 box12133_5_gram249
private theorem box12133_5_gram225_checked : box12133_5_gram225.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram224_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram225_run box12133_5_gram225_left_eq box12133_5_gram225_right_eq box12133_5_gram226_checked box12133_5_gram249_checked

private def box12133_5_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram224_right.bind (run row12133Orientation.signs 32 0xa1959185a9b4a1b491b451b4b1a451a4b184ba64a15454b1ba4164b996b8b49864a786b451a4b194518374b186b984b964b954b8b498539864a7b7a69384b1849184b59374b143b1ba4196ba84b9b4985398a6b7b7a6a6b4b194b384938443b1ba4184b9b498ba84b384b184918443b184b964b9b498b18484b9b498b19484b9b498))).map Grid.toRows)
private def box12133_5_gram254_run0 : Option (Grid 12) := box12133_5_gram254_run0Rows.map Grid.ofRows
private theorem box12133_5_gram254_run0_eq : (box12133_5_gram224_right.bind (run row12133Orientation.signs 32 0xa1959185a9b4a1b491b451b4b1a451a4b184ba64a15454b1ba4164b996b8b49864a786b451a4b194518374b186b984b964b954b8b498539864a7b7a69384b1849184b59374b143b1ba4196ba84b9b4985398a6b7b7a6a6b4b194b384938443b1ba4184b9b498ba84b384b184918443b184b964b9b498b18484b9b498b19484b9b498)) = box12133_5_gram254_run0 := by decide +kernel

private def box12133_5_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram254_run0.bind (run row12133Orientation.signs 32 0xa1959185a9b4a1b491b451b4b1a451a4b184ba64a15454b1ba4164b996b8b49864a786b451a4b194518374b186b984b964b954b8b498539864a7b7a69384b1849184))).map Grid.toRows)
private def box12133_5_gram254_run32 : Option (Grid 12) := box12133_5_gram254_run32Rows.map Grid.ofRows
private theorem box12133_5_gram254_run32_eq : (box12133_5_gram254_run0.bind (run row12133Orientation.signs 32 0xa1959185a9b4a1b491b451b4b1a451a4b184ba64a15454b1ba4164b996b8b49864a786b451a4b194518374b186b984b964b954b8b498539864a7b7a69384b1849184)) = box12133_5_gram254_run32 := by decide +kernel

private def box12133_5_gram254_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram254_run32.bind (run row12133Orientation.signs 1 0xa195))).map Grid.toRows)
private def box12133_5_gram254_run64 : Option (Grid 12) := box12133_5_gram254_run64Rows.map Grid.ofRows
private theorem box12133_5_gram254_run64_eq : (box12133_5_gram254_run32.bind (run row12133Orientation.signs 1 0xa195)) = box12133_5_gram254_run64 := by decide +kernel

private theorem box12133_5_gram254_run : box12133_5_gram224_right.bind (run row12133Orientation.signs 65 0xa1959185a9b4a1b491b451b4b1a451a4b184ba64a15454b1ba4164b996b8b49864a786b451a4b194518374b186b984b964b954b8b498539864a7b7a69384b1849184b59374b143b1ba4196ba84b9b4985398a6b7b7a6a6b4b194b384938443b1ba4184b9b498ba84b384b184918443b184b964b9b498b18484b9b498b19484b9b498) = box12133_5_gram254_run64 :=
  run_from_eq row12133Orientation.signs 32 33 0xa1959185a9b4a1b491b451b4b1a451a4b184ba64a15454b1ba4164b996b8b49864a786b451a4b194518374b186b984b964b954b8b498539864a7b7a69384b1849184b59374b143b1ba4196ba84b9b4985398a6b7b7a6a6b4b194b384938443b1ba4184b9b498ba84b384b184918443b184b964b9b498b18484b9b498b19484b9b498 box12133_5_gram254_run0_eq (run_from_eq row12133Orientation.signs 32 1 0xa1959185a9b4a1b491b451b4b1a451a4b184ba64a15454b1ba4164b996b8b49864a786b451a4b194518374b186b984b964b954b8b498539864a7b7a69384b1849184 box12133_5_gram254_run32_eq (box12133_5_gram254_run64_eq))

def box12133_5_gram254 : Tree 12 := .close 65 0xa1959185a9b4a1b491b451b4b1a451a4b184ba64a15454b1ba4164b996b8b49864a786b451a4b194518374b186b984b964b954b8b498539864a7b7a69384b1849184b59374b143b1ba4196ba84b9b4985398a6b7b7a6a6b4b194b384938443b1ba4184b9b498ba84b384b184918443b184b964b9b498b18484b9b498b19484b9b498
private theorem box12133_5_gram254_checked : box12133_5_gram254.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram224_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram254_run (by decide +kernel)

def box12133_5_gram224 : Tree 12 := .split 0 0x0 4 8 (96776882242099) box12133_5_gram225 box12133_5_gram254
theorem box12133_5_gram224_checked : box12133_5_gram224.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram186_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram224_run box12133_5_gram224_left_eq box12133_5_gram224_right_eq box12133_5_gram225_checked box12133_5_gram254_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
