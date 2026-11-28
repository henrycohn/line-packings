module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.Bounds

/-! # Gram checks for row 12133 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_10_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram178_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_10_gram216_run0 : Option (Grid 12) := box12133_10_gram216_run0Rows.map Grid.ofRows
private theorem box12133_10_gram216_run0_eq : (box12133_10_gram178_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_10_gram216_run0 := by decide +kernel

private theorem box12133_10_gram216_run : box12133_10_gram178_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_10_gram216_run0 :=
  box12133_10_gram216_run0_eq

private def box12133_10_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram216_run0 0 0 4 8 (66242812003210) false).map Grid.toRows)
private def box12133_10_gram216_left : Option (Grid 12) := box12133_10_gram216_leftRows.map Grid.ofRows
private theorem box12133_10_gram216_left_eq : splitChild? row12133Orientation.signs box12133_10_gram216_run0 0 0 4 8 (66242812003210) false = box12133_10_gram216_left := by decide +kernel

private def box12133_10_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram216_run0 0 0 4 8 (66242812003210) true).map Grid.toRows)
private def box12133_10_gram216_right : Option (Grid 12) := box12133_10_gram216_rightRows.map Grid.ofRows
private theorem box12133_10_gram216_right_eq : splitChild? row12133Orientation.signs box12133_10_gram216_run0 0 0 4 8 (66242812003210) true = box12133_10_gram216_right := by decide +kernel

private def box12133_10_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram216_left.bind (run row12133Orientation.signs 18 0x403151a4814354b843814081b580b0318031b1985198b18481434381b498918481434381))).map Grid.toRows)
private def box12133_10_gram217_run0 : Option (Grid 12) := box12133_10_gram217_run0Rows.map Grid.ofRows
private theorem box12133_10_gram217_run0_eq : (box12133_10_gram216_left.bind (run row12133Orientation.signs 18 0x403151a4814354b843814081b580b0318031b1985198b18481434381b498918481434381)) = box12133_10_gram217_run0 := by decide +kernel

private theorem box12133_10_gram217_run : box12133_10_gram216_left.bind (run row12133Orientation.signs 18 0x403151a4814354b843814081b580b0318031b1985198b18481434381b498918481434381) = box12133_10_gram217_run0 :=
  box12133_10_gram217_run0_eq

private def box12133_10_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram217_run0 0 0 1 10 (93197953583196) false).map Grid.toRows)
private def box12133_10_gram217_left : Option (Grid 12) := box12133_10_gram217_leftRows.map Grid.ofRows
private theorem box12133_10_gram217_left_eq : splitChild? row12133Orientation.signs box12133_10_gram217_run0 0 0 1 10 (93197953583196) false = box12133_10_gram217_left := by decide +kernel

private def box12133_10_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram217_run0 0 0 1 10 (93197953583196) true).map Grid.toRows)
private def box12133_10_gram217_right : Option (Grid 12) := box12133_10_gram217_rightRows.map Grid.ofRows
private theorem box12133_10_gram217_right_eq : splitChild? row12133Orientation.signs box12133_10_gram217_run0 0 0 1 10 (93197953583196) true = box12133_10_gram217_right := by decide +kernel

private def box12133_10_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram217_left.bind (run row12133Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box12133_10_gram218_run0 : Option (Grid 12) := box12133_10_gram218_run0Rows.map Grid.ofRows
private theorem box12133_10_gram218_run0_eq : (box12133_10_gram217_left.bind (run row12133Orientation.signs 1 0x54a1)) = box12133_10_gram218_run0 := by decide +kernel

private theorem box12133_10_gram218_run : box12133_10_gram217_left.bind (run row12133Orientation.signs 1 0x54a1) = box12133_10_gram218_run0 :=
  box12133_10_gram218_run0_eq

private def box12133_10_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram218_run0 0 0 4 8 (49001768552803) false).map Grid.toRows)
private def box12133_10_gram218_left : Option (Grid 12) := box12133_10_gram218_leftRows.map Grid.ofRows
private theorem box12133_10_gram218_left_eq : splitChild? row12133Orientation.signs box12133_10_gram218_run0 0 0 4 8 (49001768552803) false = box12133_10_gram218_left := by decide +kernel

private def box12133_10_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram218_run0 0 0 4 8 (49001768552803) true).map Grid.toRows)
private def box12133_10_gram218_right : Option (Grid 12) := box12133_10_gram218_rightRows.map Grid.ofRows
private theorem box12133_10_gram218_right_eq : splitChild? row12133Orientation.signs box12133_10_gram218_run0 0 0 4 8 (49001768552803) true = box12133_10_gram218_right := by decide +kernel

private def box12133_10_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram218_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184))).map Grid.toRows)
private def box12133_10_gram219_run0 : Option (Grid 12) := box12133_10_gram219_run0Rows.map Grid.ofRows
private theorem box12133_10_gram219_run0_eq : (box12133_10_gram218_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184)) = box12133_10_gram219_run0 := by decide +kernel

private theorem box12133_10_gram219_run : box12133_10_gram218_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184) = box12133_10_gram219_run0 :=
  box12133_10_gram219_run0_eq

def box12133_10_gram219 : Tree 12 := .close 6 0x805151a951a4a94154b89184
private theorem box12133_10_gram219_checked : box12133_10_gram219.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram218_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram219_run (by decide +kernel)

private def box12133_10_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram218_right.bind (run row12133Orientation.signs 32 0x105440b343b250b2b0a2b052b43243b1b4a154a15081a2514251a051a041b23140312130321021ba51a995b854b8b1985098b1a5ba85b584b38490845183b2438143b04343b1b5a154a153814081a2514251ba41a84190318031403151a954b85398b198ba8551a4b3849384b1845183814343b1a941a841b58054b8b4985398b198b3849384b1849184b0848143ba814381a841))).map Grid.toRows)
private def box12133_10_gram220_run0 : Option (Grid 12) := box12133_10_gram220_run0Rows.map Grid.ofRows
private theorem box12133_10_gram220_run0_eq : (box12133_10_gram218_right.bind (run row12133Orientation.signs 32 0x105440b343b250b2b0a2b052b43243b1b4a154a15081a2514251a051a041b23140312130321021ba51a995b854b8b1985098b1a5ba85b584b38490845183b2438143b04343b1b5a154a153814081a2514251ba41a84190318031403151a954b85398b198ba8551a4b3849384b1845183814343b1a941a841b58054b8b4985398b198b3849384b1849184b0848143ba814381a841)) = box12133_10_gram220_run0 := by decide +kernel

private def box12133_10_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram220_run0.bind (run row12133Orientation.signs 32 0x105440b343b250b2b0a2b052b43243b1b4a154a15081a2514251a051a041b23140312130321021ba51a995b854b8b1985098b1a5ba85b584b38490845183b2438143b04343b1b5a154a153814081a2514251ba41))).map Grid.toRows)
private def box12133_10_gram220_run32 : Option (Grid 12) := box12133_10_gram220_run32Rows.map Grid.ofRows
private theorem box12133_10_gram220_run32_eq : (box12133_10_gram220_run0.bind (run row12133Orientation.signs 32 0x105440b343b250b2b0a2b052b43243b1b4a154a15081a2514251a051a041b23140312130321021ba51a995b854b8b1985098b1a5ba85b584b38490845183b2438143b04343b1b5a154a153814081a2514251ba41)) = box12133_10_gram220_run32 := by decide +kernel

private def box12133_10_gram220_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram220_run32.bind (run row12133Orientation.signs 10 0x105440b343b250b2b0a2b052b43243b1b4a154a1))).map Grid.toRows)
private def box12133_10_gram220_run64 : Option (Grid 12) := box12133_10_gram220_run64Rows.map Grid.ofRows
private theorem box12133_10_gram220_run64_eq : (box12133_10_gram220_run32.bind (run row12133Orientation.signs 10 0x105440b343b250b2b0a2b052b43243b1b4a154a1)) = box12133_10_gram220_run64 := by decide +kernel

private theorem box12133_10_gram220_run : box12133_10_gram218_right.bind (run row12133Orientation.signs 74 0x105440b343b250b2b0a2b052b43243b1b4a154a15081a2514251a051a041b23140312130321021ba51a995b854b8b1985098b1a5ba85b584b38490845183b2438143b04343b1b5a154a153814081a2514251ba41a84190318031403151a954b85398b198ba8551a4b3849384b1845183814343b1a941a841b58054b8b4985398b198b3849384b1849184b0848143ba814381a841) = box12133_10_gram220_run64 :=
  run_from_eq row12133Orientation.signs 32 42 0x105440b343b250b2b0a2b052b43243b1b4a154a15081a2514251a051a041b23140312130321021ba51a995b854b8b1985098b1a5ba85b584b38490845183b2438143b04343b1b5a154a153814081a2514251ba41a84190318031403151a954b85398b198ba8551a4b3849384b1845183814343b1a941a841b58054b8b4985398b198b3849384b1849184b0848143ba814381a841 box12133_10_gram220_run0_eq (run_from_eq row12133Orientation.signs 32 10 0x105440b343b250b2b0a2b052b43243b1b4a154a15081a2514251a051a041b23140312130321021ba51a995b854b8b1985098b1a5ba85b584b38490845183b2438143b04343b1b5a154a153814081a2514251ba41 box12133_10_gram220_run32_eq (box12133_10_gram220_run64_eq))

def box12133_10_gram220 : Tree 12 := .close 74 0x105440b343b250b2b0a2b052b43243b1b4a154a15081a2514251a051a041b23140312130321021ba51a995b854b8b1985098b1a5ba85b584b38490845183b2438143b04343b1b5a154a153814081a2514251ba41a84190318031403151a954b85398b198ba8551a4b3849384b1845183814343b1a941a841b58054b8b4985398b198b3849384b1849184b0848143ba814381a841
private theorem box12133_10_gram220_checked : box12133_10_gram220.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram218_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram220_run (by decide +kernel)

def box12133_10_gram218 : Tree 12 := .split 1 0x54a1 4 8 (49001768552803) box12133_10_gram219 box12133_10_gram220
private theorem box12133_10_gram218_checked : box12133_10_gram218.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram217_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram218_run box12133_10_gram218_left_eq box12133_10_gram218_right_eq box12133_10_gram219_checked box12133_10_gram220_checked

private def box12133_10_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram217_right.bind (run row12133Orientation.signs 4 0x54a151a4ba94a941))).map Grid.toRows)
private def box12133_10_gram221_run0 : Option (Grid 12) := box12133_10_gram221_run0Rows.map Grid.ofRows
private theorem box12133_10_gram221_run0_eq : (box12133_10_gram217_right.bind (run row12133Orientation.signs 4 0x54a151a4ba94a941)) = box12133_10_gram221_run0 := by decide +kernel

private theorem box12133_10_gram221_run : box12133_10_gram217_right.bind (run row12133Orientation.signs 4 0x54a151a4ba94a941) = box12133_10_gram221_run0 :=
  box12133_10_gram221_run0_eq

private def box12133_10_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram221_run0 0 0 4 8 (49001768552803) false).map Grid.toRows)
private def box12133_10_gram221_left : Option (Grid 12) := box12133_10_gram221_leftRows.map Grid.ofRows
private theorem box12133_10_gram221_left_eq : splitChild? row12133Orientation.signs box12133_10_gram221_run0 0 0 4 8 (49001768552803) false = box12133_10_gram221_left := by decide +kernel

private def box12133_10_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram221_run0 0 0 4 8 (49001768552803) true).map Grid.toRows)
private def box12133_10_gram221_right : Option (Grid 12) := box12133_10_gram221_rightRows.map Grid.ofRows
private theorem box12133_10_gram221_right_eq : splitChild? row12133Orientation.signs box12133_10_gram221_run0 0 0 4 8 (49001768552803) true = box12133_10_gram221_right := by decide +kernel

private def box12133_10_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram221_left.bind (run row12133Orientation.signs 7 0xa194a951a94151b8b19891848143))).map Grid.toRows)
private def box12133_10_gram222_run0 : Option (Grid 12) := box12133_10_gram222_run0Rows.map Grid.ofRows
private theorem box12133_10_gram222_run0_eq : (box12133_10_gram221_left.bind (run row12133Orientation.signs 7 0xa194a951a94151b8b19891848143)) = box12133_10_gram222_run0 := by decide +kernel

private theorem box12133_10_gram222_run : box12133_10_gram221_left.bind (run row12133Orientation.signs 7 0xa194a951a94151b8b19891848143) = box12133_10_gram222_run0 :=
  box12133_10_gram222_run0_eq

def box12133_10_gram222 : Tree 12 := .close 7 0xa194a951a94151b8b19891848143
private theorem box12133_10_gram222_checked : box12133_10_gram222.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram221_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram222_run (by decide +kernel)

private def box12133_10_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram221_right.bind (run row12133Orientation.signs 15 0xa54151ba51a954b851b8b1a5ba85b1a451a4b5a1ba4154b8b498ba85a841))).map Grid.toRows)
private def box12133_10_gram223_run0 : Option (Grid 12) := box12133_10_gram223_run0Rows.map Grid.ofRows
private theorem box12133_10_gram223_run0_eq : (box12133_10_gram221_right.bind (run row12133Orientation.signs 15 0xa54151ba51a954b851b8b1a5ba85b1a451a4b5a1ba4154b8b498ba85a841)) = box12133_10_gram223_run0 := by decide +kernel

private theorem box12133_10_gram223_run : box12133_10_gram221_right.bind (run row12133Orientation.signs 15 0xa54151ba51a954b851b8b1a5ba85b1a451a4b5a1ba4154b8b498ba85a841) = box12133_10_gram223_run0 :=
  box12133_10_gram223_run0_eq

def box12133_10_gram223 : Tree 12 := .close 15 0xa54151ba51a954b851b8b1a5ba85b1a451a4b5a1ba4154b8b498ba85a841
private theorem box12133_10_gram223_checked : box12133_10_gram223.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram221_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram223_run (by decide +kernel)

def box12133_10_gram221 : Tree 12 := .split 4 0x54a151a4ba94a941 4 8 (49001768552803) box12133_10_gram222 box12133_10_gram223
private theorem box12133_10_gram221_checked : box12133_10_gram221.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram217_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram221_run box12133_10_gram221_left_eq box12133_10_gram221_right_eq box12133_10_gram222_checked box12133_10_gram223_checked

def box12133_10_gram217 : Tree 12 := .split 18 0x403151a4814354b843814081b580b0318031b1985198b18481434381b498918481434381 1 10 (93197953583196) box12133_10_gram218 box12133_10_gram221
private theorem box12133_10_gram217_checked : box12133_10_gram217.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram216_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram217_run box12133_10_gram217_left_eq box12133_10_gram217_right_eq box12133_10_gram218_checked box12133_10_gram221_checked

private def box12133_10_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram216_right.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_10_gram224_run0 : Option (Grid 12) := box12133_10_gram224_run0Rows.map Grid.ofRows
private theorem box12133_10_gram224_run0_eq : (box12133_10_gram216_right.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_10_gram224_run0 := by decide +kernel

private theorem box12133_10_gram224_run : box12133_10_gram216_right.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_10_gram224_run0 :=
  box12133_10_gram224_run0_eq

private def box12133_10_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram224_run0 0 0 1 10 (93197953583196) false).map Grid.toRows)
private def box12133_10_gram224_left : Option (Grid 12) := box12133_10_gram224_leftRows.map Grid.ofRows
private theorem box12133_10_gram224_left_eq : splitChild? row12133Orientation.signs box12133_10_gram224_run0 0 0 1 10 (93197953583196) false = box12133_10_gram224_left := by decide +kernel

private def box12133_10_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram224_run0 0 0 1 10 (93197953583196) true).map Grid.toRows)
private def box12133_10_gram224_right : Option (Grid 12) := box12133_10_gram224_rightRows.map Grid.ofRows
private theorem box12133_10_gram224_right_eq : splitChild? row12133Orientation.signs box12133_10_gram224_run0 0 0 1 10 (93197953583196) true = box12133_10_gram224_right := by decide +kernel

private theorem box12133_10_gram225_run : box12133_10_gram224_left.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram224_left :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram224_left

private def box12133_10_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram224_left 0 0 1 8 (185444990900470) false).map Grid.toRows)
private def box12133_10_gram225_left : Option (Grid 12) := box12133_10_gram225_leftRows.map Grid.ofRows
private theorem box12133_10_gram225_left_eq : splitChild? row12133Orientation.signs box12133_10_gram224_left 0 0 1 8 (185444990900470) false = box12133_10_gram225_left := by decide +kernel

private def box12133_10_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram224_left 0 0 1 8 (185444990900470) true).map Grid.toRows)
private def box12133_10_gram225_right : Option (Grid 12) := box12133_10_gram225_rightRows.map Grid.ofRows
private theorem box12133_10_gram225_right_eq : splitChild? row12133Orientation.signs box12133_10_gram224_left 0 0 1 8 (185444990900470) true = box12133_10_gram225_right := by decide +kernel

private def box12133_10_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram225_left.bind (run row12133Orientation.signs 6 0xb580b0844031ba8443818031))).map Grid.toRows)
private def box12133_10_gram226_run0 : Option (Grid 12) := box12133_10_gram226_run0Rows.map Grid.ofRows
private theorem box12133_10_gram226_run0_eq : (box12133_10_gram225_left.bind (run row12133Orientation.signs 6 0xb580b0844031ba8443818031)) = box12133_10_gram226_run0 := by decide +kernel

private theorem box12133_10_gram226_run : box12133_10_gram225_left.bind (run row12133Orientation.signs 6 0xb580b0844031ba8443818031) = box12133_10_gram226_run0 :=
  box12133_10_gram226_run0_eq

private def box12133_10_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram226_run0 0 0 4 8 (83483855453617) false).map Grid.toRows)
private def box12133_10_gram226_left : Option (Grid 12) := box12133_10_gram226_leftRows.map Grid.ofRows
private theorem box12133_10_gram226_left_eq : splitChild? row12133Orientation.signs box12133_10_gram226_run0 0 0 4 8 (83483855453617) false = box12133_10_gram226_left := by decide +kernel

private def box12133_10_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram226_run0 0 0 4 8 (83483855453617) true).map Grid.toRows)
private def box12133_10_gram226_right : Option (Grid 12) := box12133_10_gram226_rightRows.map Grid.ofRows
private theorem box12133_10_gram226_right_eq : splitChild? row12133Orientation.signs box12133_10_gram226_run0 0 0 4 8 (83483855453617) true = box12133_10_gram226_right := by decide +kernel

private def box12133_10_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram226_left.bind (run row12133Orientation.signs 20 0xb1a5a1b4b1a451a4ba51ba4154b8b1a451a45183b58054b8b4985398ba859384b184b0844081a841))).map Grid.toRows)
private def box12133_10_gram227_run0 : Option (Grid 12) := box12133_10_gram227_run0Rows.map Grid.ofRows
private theorem box12133_10_gram227_run0_eq : (box12133_10_gram226_left.bind (run row12133Orientation.signs 20 0xb1a5a1b4b1a451a4ba51ba4154b8b1a451a45183b58054b8b4985398ba859384b184b0844081a841)) = box12133_10_gram227_run0 := by decide +kernel

private theorem box12133_10_gram227_run : box12133_10_gram226_left.bind (run row12133Orientation.signs 20 0xb1a5a1b4b1a451a4ba51ba4154b8b1a451a45183b58054b8b4985398ba859384b184b0844081a841) = box12133_10_gram227_run0 :=
  box12133_10_gram227_run0_eq

def box12133_10_gram227 : Tree 12 := .close 20 0xb1a5a1b4b1a451a4ba51ba4154b8b1a451a45183b58054b8b4985398ba859384b184b0844081a841
private theorem box12133_10_gram227_checked : box12133_10_gram227.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram226_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram227_run (by decide +kernel)

private def box12133_10_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram226_right.bind (run row12133Orientation.signs 24 0x41bab198ba85a8b4a1b481b4b1a4b5a1ba41ba85a8b4b1a45183ba41b580b4985398b198ba8593849184b0844081a841))).map Grid.toRows)
private def box12133_10_gram228_run0 : Option (Grid 12) := box12133_10_gram228_run0Rows.map Grid.ofRows
private theorem box12133_10_gram228_run0_eq : (box12133_10_gram226_right.bind (run row12133Orientation.signs 24 0x41bab198ba85a8b4a1b481b4b1a4b5a1ba41ba85a8b4b1a45183ba41b580b4985398b198ba8593849184b0844081a841)) = box12133_10_gram228_run0 := by decide +kernel

private theorem box12133_10_gram228_run : box12133_10_gram226_right.bind (run row12133Orientation.signs 24 0x41bab198ba85a8b4a1b481b4b1a4b5a1ba41ba85a8b4b1a45183ba41b580b4985398b198ba8593849184b0844081a841) = box12133_10_gram228_run0 :=
  box12133_10_gram228_run0_eq

def box12133_10_gram228 : Tree 12 := .close 24 0x41bab198ba85a8b4a1b481b4b1a4b5a1ba41ba85a8b4b1a45183ba41b580b4985398b198ba8593849184b0844081a841
private theorem box12133_10_gram228_checked : box12133_10_gram228.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram226_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram228_run (by decide +kernel)

def box12133_10_gram226 : Tree 12 := .split 6 0xb580b0844031ba8443818031 4 8 (83483855453617) box12133_10_gram227 box12133_10_gram228
private theorem box12133_10_gram226_checked : box12133_10_gram226.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram225_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram226_run box12133_10_gram226_left_eq box12133_10_gram226_right_eq box12133_10_gram227_checked box12133_10_gram228_checked

private def box12133_10_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram225_right.bind (run row12133Orientation.signs 29 0x915454a154b85198918551a4b5a154b8ba85b5a1ba8551a454b8b580b04343b1ba414031ba94b38443b1a941b1985198b38491844381a8418031))).map Grid.toRows)
private def box12133_10_gram229_run0 : Option (Grid 12) := box12133_10_gram229_run0Rows.map Grid.ofRows
private theorem box12133_10_gram229_run0_eq : (box12133_10_gram225_right.bind (run row12133Orientation.signs 29 0x915454a154b85198918551a4b5a154b8ba85b5a1ba8551a454b8b580b04343b1ba414031ba94b38443b1a941b1985198b38491844381a8418031)) = box12133_10_gram229_run0 := by decide +kernel

private theorem box12133_10_gram229_run : box12133_10_gram225_right.bind (run row12133Orientation.signs 29 0x915454a154b85198918551a4b5a154b8ba85b5a1ba8551a454b8b580b04343b1ba414031ba94b38443b1a941b1985198b38491844381a8418031) = box12133_10_gram229_run0 :=
  box12133_10_gram229_run0_eq

def box12133_10_gram229 : Tree 12 := .close 29 0x915454a154b85198918551a4b5a154b8ba85b5a1ba8551a454b8b580b04343b1ba414031ba94b38443b1a941b1985198b38491844381a8418031
private theorem box12133_10_gram229_checked : box12133_10_gram229.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram225_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram229_run (by decide +kernel)

def box12133_10_gram225 : Tree 12 := .split 0 0x0 1 8 (185444990900470) box12133_10_gram226 box12133_10_gram229
private theorem box12133_10_gram225_checked : box12133_10_gram225.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram224_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram225_run box12133_10_gram225_left_eq box12133_10_gram225_right_eq box12133_10_gram226_checked box12133_10_gram229_checked

private def box12133_10_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram224_right.bind (run row12133Orientation.signs 2 0xba94a941))).map Grid.toRows)
private def box12133_10_gram230_run0 : Option (Grid 12) := box12133_10_gram230_run0Rows.map Grid.ofRows
private theorem box12133_10_gram230_run0_eq : (box12133_10_gram224_right.bind (run row12133Orientation.signs 2 0xba94a941)) = box12133_10_gram230_run0 := by decide +kernel

private theorem box12133_10_gram230_run : box12133_10_gram224_right.bind (run row12133Orientation.signs 2 0xba94a941) = box12133_10_gram230_run0 :=
  box12133_10_gram230_run0_eq

private def box12133_10_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram230_run0 0 0 1 8 (185444990900470) false).map Grid.toRows)
private def box12133_10_gram230_left : Option (Grid 12) := box12133_10_gram230_leftRows.map Grid.ofRows
private theorem box12133_10_gram230_left_eq : splitChild? row12133Orientation.signs box12133_10_gram230_run0 0 0 1 8 (185444990900470) false = box12133_10_gram230_left := by decide +kernel

private def box12133_10_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram230_run0 0 0 1 8 (185444990900470) true).map Grid.toRows)
private def box12133_10_gram230_right : Option (Grid 12) := box12133_10_gram230_rightRows.map Grid.ofRows
private theorem box12133_10_gram230_right_eq : splitChild? row12133Orientation.signs box12133_10_gram230_run0 0 0 1 8 (185444990900470) true = box12133_10_gram230_right := by decide +kernel

private def box12133_10_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram230_left.bind (run row12133Orientation.signs 26 0x108551a454b8b5a151a454b8ba41b580b031b1a4ba85b580b031b1a4ba855183b5805398b198b3849384b08443814081a8418031))).map Grid.toRows)
private def box12133_10_gram231_run0 : Option (Grid 12) := box12133_10_gram231_run0Rows.map Grid.ofRows
private theorem box12133_10_gram231_run0_eq : (box12133_10_gram230_left.bind (run row12133Orientation.signs 26 0x108551a454b8b5a151a454b8ba41b580b031b1a4ba85b580b031b1a4ba855183b5805398b198b3849384b08443814081a8418031)) = box12133_10_gram231_run0 := by decide +kernel

private theorem box12133_10_gram231_run : box12133_10_gram230_left.bind (run row12133Orientation.signs 26 0x108551a454b8b5a151a454b8ba41b580b031b1a4ba85b580b031b1a4ba855183b5805398b198b3849384b08443814081a8418031) = box12133_10_gram231_run0 :=
  box12133_10_gram231_run0_eq

def box12133_10_gram231 : Tree 12 := .close 26 0x108551a454b8b5a151a454b8ba41b580b031b1a4ba85b580b031b1a4ba855183b5805398b198b3849384b08443814081a8418031
private theorem box12133_10_gram231_checked : box12133_10_gram231.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram230_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram231_run (by decide +kernel)

private def box12133_10_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram230_right.bind (run row12133Orientation.signs 24 0x915454a1519891a451a4a95154b851a4b58054b8b04343b14031b580b384b08443b14031b19851989184408343818031))).map Grid.toRows)
private def box12133_10_gram232_run0 : Option (Grid 12) := box12133_10_gram232_run0Rows.map Grid.ofRows
private theorem box12133_10_gram232_run0_eq : (box12133_10_gram230_right.bind (run row12133Orientation.signs 24 0x915454a1519891a451a4a95154b851a4b58054b8b04343b14031b580b384b08443b14031b19851989184408343818031)) = box12133_10_gram232_run0 := by decide +kernel

private theorem box12133_10_gram232_run : box12133_10_gram230_right.bind (run row12133Orientation.signs 24 0x915454a1519891a451a4a95154b851a4b58054b8b04343b14031b580b384b08443b14031b19851989184408343818031) = box12133_10_gram232_run0 :=
  box12133_10_gram232_run0_eq

def box12133_10_gram232 : Tree 12 := .close 24 0x915454a1519891a451a4a95154b851a4b58054b8b04343b14031b580b384b08443b14031b19851989184408343818031
private theorem box12133_10_gram232_checked : box12133_10_gram232.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram230_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram232_run (by decide +kernel)

def box12133_10_gram230 : Tree 12 := .split 2 0xba94a941 1 8 (185444990900470) box12133_10_gram231 box12133_10_gram232
private theorem box12133_10_gram230_checked : box12133_10_gram230.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram224_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram230_run box12133_10_gram230_left_eq box12133_10_gram230_right_eq box12133_10_gram231_checked box12133_10_gram232_checked

def box12133_10_gram224 : Tree 12 := .split 2 0xb4989184 1 10 (93197953583196) box12133_10_gram225 box12133_10_gram230
private theorem box12133_10_gram224_checked : box12133_10_gram224.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram216_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram224_run box12133_10_gram224_left_eq box12133_10_gram224_right_eq box12133_10_gram225_checked box12133_10_gram230_checked

def box12133_10_gram216 : Tree 12 := .split 1 0x8431 4 8 (66242812003210) box12133_10_gram217 box12133_10_gram224
theorem box12133_10_gram216_checked : box12133_10_gram216.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram178_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram216_run box12133_10_gram216_left_eq box12133_10_gram216_right_eq box12133_10_gram217_checked box12133_10_gram224_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
