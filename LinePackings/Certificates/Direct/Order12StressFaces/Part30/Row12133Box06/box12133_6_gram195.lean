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
private theorem box12133_6_gram195_run : box12133_6_gram194_left.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram194_left :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram194_left

private def box12133_6_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram194_left 0 0 4 8 (97564173193809) false).map Grid.toRows)
private def box12133_6_gram195_left : Option (Grid 12) := box12133_6_gram195_leftRows.map Grid.ofRows
private theorem box12133_6_gram195_left_eq : splitChild? row12133Orientation.signs box12133_6_gram194_left 0 0 4 8 (97564173193809) false = box12133_6_gram195_left := by decide +kernel

private def box12133_6_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram194_left 0 0 4 8 (97564173193809) true).map Grid.toRows)
private def box12133_6_gram195_right : Option (Grid 12) := box12133_6_gram195_rightRows.map Grid.ofRows
private theorem box12133_6_gram195_right_eq : splitChild? row12133Orientation.signs box12133_6_gram194_left 0 0 4 8 (97564173193809) true = box12133_6_gram195_right := by decide +kernel

private theorem box12133_6_gram196_run : box12133_6_gram195_left.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram195_left :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram195_left

private def box12133_6_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram195_left 0 0 1 10 (159796477886776) false).map Grid.toRows)
private def box12133_6_gram196_left : Option (Grid 12) := box12133_6_gram196_leftRows.map Grid.ofRows
private theorem box12133_6_gram196_left_eq : splitChild? row12133Orientation.signs box12133_6_gram195_left 0 0 1 10 (159796477886776) false = box12133_6_gram196_left := by decide +kernel

private def box12133_6_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram195_left 0 0 1 10 (159796477886776) true).map Grid.toRows)
private def box12133_6_gram196_right : Option (Grid 12) := box12133_6_gram196_rightRows.map Grid.ofRows
private theorem box12133_6_gram196_right_eq : splitChild? row12133Orientation.signs box12133_6_gram195_left 0 0 1 10 (159796477886776) true = box12133_6_gram196_right := by decide +kernel

private theorem box12133_6_gram197_run : box12133_6_gram196_left.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram196_left :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram196_left

private def box12133_6_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram196_left 0 0 1 8 (69984104083915) false).map Grid.toRows)
private def box12133_6_gram197_left : Option (Grid 12) := box12133_6_gram197_leftRows.map Grid.ofRows
private theorem box12133_6_gram197_left_eq : splitChild? row12133Orientation.signs box12133_6_gram196_left 0 0 1 8 (69984104083915) false = box12133_6_gram197_left := by decide +kernel

private def box12133_6_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram196_left 0 0 1 8 (69984104083915) true).map Grid.toRows)
private def box12133_6_gram197_right : Option (Grid 12) := box12133_6_gram197_rightRows.map Grid.ofRows
private theorem box12133_6_gram197_right_eq : splitChild? row12133Orientation.signs box12133_6_gram196_left 0 0 1 8 (69984104083915) true = box12133_6_gram197_right := by decide +kernel

private def box12133_6_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram197_left.bind (run row12133Orientation.signs 4 0x96b8867161838731))).map Grid.toRows)
private def box12133_6_gram198_run0 : Option (Grid 12) := box12133_6_gram198_run0Rows.map Grid.ofRows
private theorem box12133_6_gram198_run0_eq : (box12133_6_gram197_left.bind (run row12133Orientation.signs 4 0x96b8867161838731)) = box12133_6_gram198_run0 := by decide +kernel

private theorem box12133_6_gram198_run : box12133_6_gram197_left.bind (run row12133Orientation.signs 4 0x96b8867161838731) = box12133_6_gram198_run0 :=
  box12133_6_gram198_run0_eq

private def box12133_6_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram198_run0 0 0 4 8 (58814140639893) false).map Grid.toRows)
private def box12133_6_gram198_left : Option (Grid 12) := box12133_6_gram198_leftRows.map Grid.ofRows
private theorem box12133_6_gram198_left_eq : splitChild? row12133Orientation.signs box12133_6_gram198_run0 0 0 4 8 (58814140639893) false = box12133_6_gram198_left := by decide +kernel

private def box12133_6_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram198_run0 0 0 4 8 (58814140639893) true).map Grid.toRows)
private def box12133_6_gram198_right : Option (Grid 12) := box12133_6_gram198_rightRows.map Grid.ofRows
private theorem box12133_6_gram198_right_eq : splitChild? row12133Orientation.signs box12133_6_gram198_run0 0 0 4 8 (58814140639893) true = box12133_6_gram198_right := by decide +kernel

private def box12133_6_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram198_left.bind (run row12133Orientation.signs 7 0xb580b0844310b498a9844081a841))).map Grid.toRows)
private def box12133_6_gram199_run0 : Option (Grid 12) := box12133_6_gram199_run0Rows.map Grid.ofRows
private theorem box12133_6_gram199_run0_eq : (box12133_6_gram198_left.bind (run row12133Orientation.signs 7 0xb580b0844310b498a9844081a841)) = box12133_6_gram199_run0 := by decide +kernel

private theorem box12133_6_gram199_run : box12133_6_gram198_left.bind (run row12133Orientation.signs 7 0xb580b0844310b498a9844081a841) = box12133_6_gram199_run0 :=
  box12133_6_gram199_run0_eq

private def box12133_6_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram199_run0 0 0 1 10 (136507749586643) false).map Grid.toRows)
private def box12133_6_gram199_left : Option (Grid 12) := box12133_6_gram199_leftRows.map Grid.ofRows
private theorem box12133_6_gram199_left_eq : splitChild? row12133Orientation.signs box12133_6_gram199_run0 0 0 1 10 (136507749586643) false = box12133_6_gram199_left := by decide +kernel

private def box12133_6_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram199_run0 0 0 1 10 (136507749586643) true).map Grid.toRows)
private def box12133_6_gram199_right : Option (Grid 12) := box12133_6_gram199_rightRows.map Grid.ofRows
private theorem box12133_6_gram199_right_eq : splitChild? row12133Orientation.signs box12133_6_gram199_run0 0 0 1 10 (136507749586643) true = box12133_6_gram199_right := by decide +kernel

private def box12133_6_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram199_left.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_6_gram200_run0 : Option (Grid 12) := box12133_6_gram200_run0Rows.map Grid.ofRows
private theorem box12133_6_gram200_run0_eq : (box12133_6_gram199_left.bind (run row12133Orientation.signs 1 0xa041)) = box12133_6_gram200_run0 := by decide +kernel

private theorem box12133_6_gram200_run : box12133_6_gram199_left.bind (run row12133Orientation.signs 1 0xa041) = box12133_6_gram200_run0 :=
  box12133_6_gram200_run0_eq

private def box12133_6_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram200_run0 0 0 1 8 (47252465683394) false).map Grid.toRows)
private def box12133_6_gram200_left : Option (Grid 12) := box12133_6_gram200_leftRows.map Grid.ofRows
private theorem box12133_6_gram200_left_eq : splitChild? row12133Orientation.signs box12133_6_gram200_run0 0 0 1 8 (47252465683394) false = box12133_6_gram200_left := by decide +kernel

private def box12133_6_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram200_run0 0 0 1 8 (47252465683394) true).map Grid.toRows)
private def box12133_6_gram200_right : Option (Grid 12) := box12133_6_gram200_rightRows.map Grid.ofRows
private theorem box12133_6_gram200_right_eq : splitChild? row12133Orientation.signs box12133_6_gram200_run0 0 0 1 8 (47252465683394) true = box12133_6_gram200_right := by decide +kernel

private def box12133_6_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram200_left.bind (run row12133Orientation.signs 18 0x40b3b062b2712130431032106084b7814081867121a0b18361834381a081a84180418731))).map Grid.toRows)
private def box12133_6_gram201_run0 : Option (Grid 12) := box12133_6_gram201_run0Rows.map Grid.ofRows
private theorem box12133_6_gram201_run0_eq : (box12133_6_gram200_left.bind (run row12133Orientation.signs 18 0x40b3b062b2712130431032106084b7814081867121a0b18361834381a081a84180418731)) = box12133_6_gram201_run0 := by decide +kernel

private theorem box12133_6_gram201_run : box12133_6_gram200_left.bind (run row12133Orientation.signs 18 0x40b3b062b2712130431032106084b7814081867121a0b18361834381a081a84180418731) = box12133_6_gram201_run0 :=
  box12133_6_gram201_run0_eq

def box12133_6_gram201 : Tree 12 := .close 18 0x40b3b062b2712130431032106084b7814081867121a0b18361834381a081a84180418731
private theorem box12133_6_gram201_checked : box12133_6_gram201.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram200_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram201_run (by decide +kernel)

private def box12133_6_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram200_right.bind (run row12133Orientation.signs 32 0xb02121b0b2a0b180ba40b140b43021baa295b184b084b0a2b06292a1b2a0b480ba40a94092b8a2958295a0b2b062b2a192a1ba4092b892a46084b062b2a1867142a0213064206120ba85a2856084b58082403240642050a96084867142a0ba40a940a8406420ba81a041904143104210b19882a59184b084908443814081a84187318031))).map Grid.toRows)
private def box12133_6_gram202_run0 : Option (Grid 12) := box12133_6_gram202_run0Rows.map Grid.ofRows
private theorem box12133_6_gram202_run0_eq : (box12133_6_gram200_right.bind (run row12133Orientation.signs 32 0xb02121b0b2a0b180ba40b140b43021baa295b184b084b0a2b06292a1b2a0b480ba40a94092b8a2958295a0b2b062b2a192a1ba4092b892a46084b062b2a1867142a0213064206120ba85a2856084b58082403240642050a96084867142a0ba40a940a8406420ba81a041904143104210b19882a59184b084908443814081a84187318031)) = box12133_6_gram202_run0 := by decide +kernel

private def box12133_6_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram202_run0.bind (run row12133Orientation.signs 32 0xb02121b0b2a0b180ba40b140b43021baa295b184b084b0a2b06292a1b2a0b480ba40a94092b8a2958295a0b2b062b2a192a1ba4092b892a46084b062b2a1867142a02130))).map Grid.toRows)
private def box12133_6_gram202_run32 : Option (Grid 12) := box12133_6_gram202_run32Rows.map Grid.ofRows
private theorem box12133_6_gram202_run32_eq : (box12133_6_gram202_run0.bind (run row12133Orientation.signs 32 0xb02121b0b2a0b180ba40b140b43021baa295b184b084b0a2b06292a1b2a0b480ba40a94092b8a2958295a0b2b062b2a192a1ba4092b892a46084b062b2a1867142a02130)) = box12133_6_gram202_run32 := by decide +kernel

private def box12133_6_gram202_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram202_run32.bind (run row12133Orientation.signs 2 0xb02121b0))).map Grid.toRows)
private def box12133_6_gram202_run64 : Option (Grid 12) := box12133_6_gram202_run64Rows.map Grid.ofRows
private theorem box12133_6_gram202_run64_eq : (box12133_6_gram202_run32.bind (run row12133Orientation.signs 2 0xb02121b0)) = box12133_6_gram202_run64 := by decide +kernel

private theorem box12133_6_gram202_run : box12133_6_gram200_right.bind (run row12133Orientation.signs 66 0xb02121b0b2a0b180ba40b140b43021baa295b184b084b0a2b06292a1b2a0b480ba40a94092b8a2958295a0b2b062b2a192a1ba4092b892a46084b062b2a1867142a0213064206120ba85a2856084b58082403240642050a96084867142a0ba40a940a8406420ba81a041904143104210b19882a59184b084908443814081a84187318031) = box12133_6_gram202_run64 :=
  run_from_eq row12133Orientation.signs 32 34 0xb02121b0b2a0b180ba40b140b43021baa295b184b084b0a2b06292a1b2a0b480ba40a94092b8a2958295a0b2b062b2a192a1ba4092b892a46084b062b2a1867142a0213064206120ba85a2856084b58082403240642050a96084867142a0ba40a940a8406420ba81a041904143104210b19882a59184b084908443814081a84187318031 box12133_6_gram202_run0_eq (run_from_eq row12133Orientation.signs 32 2 0xb02121b0b2a0b180ba40b140b43021baa295b184b084b0a2b06292a1b2a0b480ba40a94092b8a2958295a0b2b062b2a192a1ba4092b892a46084b062b2a1867142a02130 box12133_6_gram202_run32_eq (box12133_6_gram202_run64_eq))

def box12133_6_gram202 : Tree 12 := .close 66 0xb02121b0b2a0b180ba40b140b43021baa295b184b084b0a2b06292a1b2a0b480ba40a94092b8a2958295a0b2b062b2a192a1ba4092b892a46084b062b2a1867142a0213064206120ba85a2856084b58082403240642050a96084867142a0ba40a940a8406420ba81a041904143104210b19882a59184b084908443814081a84187318031
private theorem box12133_6_gram202_checked : box12133_6_gram202.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram200_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram202_run (by decide +kernel)

def box12133_6_gram200 : Tree 12 := .split 1 0xa041 1 8 (47252465683394) box12133_6_gram201 box12133_6_gram202
private theorem box12133_6_gram200_checked : box12133_6_gram200.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram199_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram200_run box12133_6_gram200_left_eq box12133_6_gram200_right_eq box12133_6_gram201_checked box12133_6_gram202_checked

private def box12133_6_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram199_right.bind (run row12133Orientation.signs 7 0x50989041a840b19891a4a341a041))).map Grid.toRows)
private def box12133_6_gram203_run0 : Option (Grid 12) := box12133_6_gram203_run0Rows.map Grid.ofRows
private theorem box12133_6_gram203_run0_eq : (box12133_6_gram199_right.bind (run row12133Orientation.signs 7 0x50989041a840b19891a4a341a041)) = box12133_6_gram203_run0 := by decide +kernel

private theorem box12133_6_gram203_run : box12133_6_gram199_right.bind (run row12133Orientation.signs 7 0x50989041a840b19891a4a341a041) = box12133_6_gram203_run0 :=
  box12133_6_gram203_run0_eq

private def box12133_6_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram203_run0 0 0 1 8 (47252465683394) false).map Grid.toRows)
private def box12133_6_gram203_left : Option (Grid 12) := box12133_6_gram203_leftRows.map Grid.ofRows
private theorem box12133_6_gram203_left_eq : splitChild? row12133Orientation.signs box12133_6_gram203_run0 0 0 1 8 (47252465683394) false = box12133_6_gram203_left := by decide +kernel

private def box12133_6_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram203_run0 0 0 1 8 (47252465683394) true).map Grid.toRows)
private def box12133_6_gram203_right : Option (Grid 12) := box12133_6_gram203_rightRows.map Grid.ofRows
private theorem box12133_6_gram203_right_eq : splitChild? row12133Orientation.signs box12133_6_gram203_run0 0 0 1 8 (47252465683394) true = box12133_6_gram203_right := by decide +kernel

private def box12133_6_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram203_left.bind (run row12133Orientation.signs 32 0x952090ba50a990b8509892b6a095ba8592a4b584b5a354a3b062b2a1968142818671a341904154a06180a2504250ba40a940a8404310421050a996b854b853a8b498509882a5a095ba8590846084b5a340818671a841a3419041843154a06480ba40a940431053a86487b076ba85908460847483b1836183ba81b7814381a081708140818671a84180418731))).map Grid.toRows)
private def box12133_6_gram204_run0 : Option (Grid 12) := box12133_6_gram204_run0Rows.map Grid.ofRows
private theorem box12133_6_gram204_run0_eq : (box12133_6_gram203_left.bind (run row12133Orientation.signs 32 0x952090ba50a990b8509892b6a095ba8592a4b584b5a354a3b062b2a1968142818671a341904154a06180a2504250ba40a940a8404310421050a996b854b853a8b498509882a5a095ba8590846084b5a340818671a841a3419041843154a06480ba40a940431053a86487b076ba85908460847483b1836183ba81b7814381a081708140818671a84180418731)) = box12133_6_gram204_run0 := by decide +kernel

private def box12133_6_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram204_run0.bind (run row12133Orientation.signs 32 0x952090ba50a990b8509892b6a095ba8592a4b584b5a354a3b062b2a1968142818671a341904154a06180a2504250ba40a940a8404310421050a996b854b853a8b498509882a5a095ba859084))).map Grid.toRows)
private def box12133_6_gram204_run32 : Option (Grid 12) := box12133_6_gram204_run32Rows.map Grid.ofRows
private theorem box12133_6_gram204_run32_eq : (box12133_6_gram204_run0.bind (run row12133Orientation.signs 32 0x952090ba50a990b8509892b6a095ba8592a4b584b5a354a3b062b2a1968142818671a341904154a06180a2504250ba40a940a8404310421050a996b854b853a8b498509882a5a095ba859084)) = box12133_6_gram204_run32 := by decide +kernel

private def box12133_6_gram204_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram204_run32.bind (run row12133Orientation.signs 6 0x952090ba50a990b8509892b6))).map Grid.toRows)
private def box12133_6_gram204_run64 : Option (Grid 12) := box12133_6_gram204_run64Rows.map Grid.ofRows
private theorem box12133_6_gram204_run64_eq : (box12133_6_gram204_run32.bind (run row12133Orientation.signs 6 0x952090ba50a990b8509892b6)) = box12133_6_gram204_run64 := by decide +kernel

private theorem box12133_6_gram204_run : box12133_6_gram203_left.bind (run row12133Orientation.signs 70 0x952090ba50a990b8509892b6a095ba8592a4b584b5a354a3b062b2a1968142818671a341904154a06180a2504250ba40a940a8404310421050a996b854b853a8b498509882a5a095ba8590846084b5a340818671a841a3419041843154a06480ba40a940431053a86487b076ba85908460847483b1836183ba81b7814381a081708140818671a84180418731) = box12133_6_gram204_run64 :=
  run_from_eq row12133Orientation.signs 32 38 0x952090ba50a990b8509892b6a095ba8592a4b584b5a354a3b062b2a1968142818671a341904154a06180a2504250ba40a940a8404310421050a996b854b853a8b498509882a5a095ba8590846084b5a340818671a841a3419041843154a06480ba40a940431053a86487b076ba85908460847483b1836183ba81b7814381a081708140818671a84180418731 box12133_6_gram204_run0_eq (run_from_eq row12133Orientation.signs 32 6 0x952090ba50a990b8509892b6a095ba8592a4b584b5a354a3b062b2a1968142818671a341904154a06180a2504250ba40a940a8404310421050a996b854b853a8b498509882a5a095ba859084 box12133_6_gram204_run32_eq (box12133_6_gram204_run64_eq))

def box12133_6_gram204 : Tree 12 := .close 70 0x952090ba50a990b8509892b6a095ba8592a4b584b5a354a3b062b2a1968142818671a341904154a06180a2504250ba40a940a8404310421050a996b854b853a8b498509882a5a095ba8590846084b5a340818671a841a3419041843154a06480ba40a940431053a86487b076ba85908460847483b1836183ba81b7814381a081708140818671a84180418731
private theorem box12133_6_gram204_checked : box12133_6_gram204.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram203_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram204_run (by decide +kernel)

private def box12133_6_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram203_right.bind (run row12133Orientation.signs 29 0x40b3b052b2a1b4a0b580a250ba4050a9b09890a5a095ba85b580a940a84090a5a095a94050a95098a0419041a9409084ba814381908140818031))).map Grid.toRows)
private def box12133_6_gram205_run0 : Option (Grid 12) := box12133_6_gram205_run0Rows.map Grid.ofRows
private theorem box12133_6_gram205_run0_eq : (box12133_6_gram203_right.bind (run row12133Orientation.signs 29 0x40b3b052b2a1b4a0b580a250ba4050a9b09890a5a095ba85b580a940a84090a5a095a94050a95098a0419041a9409084ba814381908140818031)) = box12133_6_gram205_run0 := by decide +kernel

private theorem box12133_6_gram205_run : box12133_6_gram203_right.bind (run row12133Orientation.signs 29 0x40b3b052b2a1b4a0b580a250ba4050a9b09890a5a095ba85b580a940a84090a5a095a94050a95098a0419041a9409084ba814381908140818031) = box12133_6_gram205_run0 :=
  box12133_6_gram205_run0_eq

def box12133_6_gram205 : Tree 12 := .close 29 0x40b3b052b2a1b4a0b580a250ba4050a9b09890a5a095ba85b580a940a84090a5a095a94050a95098a0419041a9409084ba814381908140818031
private theorem box12133_6_gram205_checked : box12133_6_gram205.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram203_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram205_run (by decide +kernel)

def box12133_6_gram203 : Tree 12 := .split 7 0x50989041a840b19891a4a341a041 1 8 (47252465683394) box12133_6_gram204 box12133_6_gram205
private theorem box12133_6_gram203_checked : box12133_6_gram203.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram199_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram203_run box12133_6_gram203_left_eq box12133_6_gram203_right_eq box12133_6_gram204_checked box12133_6_gram205_checked

def box12133_6_gram199 : Tree 12 := .split 7 0xb580b0844310b498a9844081a841 1 10 (136507749586643) box12133_6_gram200 box12133_6_gram203
private theorem box12133_6_gram199_checked : box12133_6_gram199.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram198_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram199_run box12133_6_gram199_left_eq box12133_6_gram199_right_eq box12133_6_gram200_checked box12133_6_gram203_checked

private def box12133_6_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram198_right.bind (run row12133Orientation.signs 29 0xb062b27121b0b076b084608472b18671873170314031b280431064a7b08471b361b374b18041b7314031431064b9b498b1989184438170814081))).map Grid.toRows)
private def box12133_6_gram206_run0 : Option (Grid 12) := box12133_6_gram206_run0Rows.map Grid.ofRows
private theorem box12133_6_gram206_run0_eq : (box12133_6_gram198_right.bind (run row12133Orientation.signs 29 0xb062b27121b0b076b084608472b18671873170314031b280431064a7b08471b361b374b18041b7314031431064b9b498b1989184438170814081)) = box12133_6_gram206_run0 := by decide +kernel

private theorem box12133_6_gram206_run : box12133_6_gram198_right.bind (run row12133Orientation.signs 29 0xb062b27121b0b076b084608472b18671873170314031b280431064a7b08471b361b374b18041b7314031431064b9b498b1989184438170814081) = box12133_6_gram206_run0 :=
  box12133_6_gram206_run0_eq

def box12133_6_gram206 : Tree 12 := .close 29 0xb062b27121b0b076b084608472b18671873170314031b280431064a7b08471b361b374b18041b7314031431064b9b498b1989184438170814081
private theorem box12133_6_gram206_checked : box12133_6_gram206.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram198_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram206_run (by decide +kernel)

def box12133_6_gram198 : Tree 12 := .split 4 0x96b8867161838731 4 8 (58814140639893) box12133_6_gram199 box12133_6_gram206
private theorem box12133_6_gram198_checked : box12133_6_gram198.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram197_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram198_run box12133_6_gram198_left_eq box12133_6_gram198_right_eq box12133_6_gram199_checked box12133_6_gram206_checked

private def box12133_6_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram197_right.bind (run row12133Orientation.signs 3 0x904140818031))).map Grid.toRows)
private def box12133_6_gram207_run0 : Option (Grid 12) := box12133_6_gram207_run0Rows.map Grid.ofRows
private theorem box12133_6_gram207_run0_eq : (box12133_6_gram197_right.bind (run row12133Orientation.signs 3 0x904140818031)) = box12133_6_gram207_run0 := by decide +kernel

private theorem box12133_6_gram207_run : box12133_6_gram197_right.bind (run row12133Orientation.signs 3 0x904140818031) = box12133_6_gram207_run0 :=
  box12133_6_gram207_run0_eq

private def box12133_6_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram207_run0 0 0 4 8 (58814140639893) false).map Grid.toRows)
private def box12133_6_gram207_left : Option (Grid 12) := box12133_6_gram207_leftRows.map Grid.ofRows
private theorem box12133_6_gram207_left_eq : splitChild? row12133Orientation.signs box12133_6_gram207_run0 0 0 4 8 (58814140639893) false = box12133_6_gram207_left := by decide +kernel

private def box12133_6_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram207_run0 0 0 4 8 (58814140639893) true).map Grid.toRows)
private def box12133_6_gram207_right : Option (Grid 12) := box12133_6_gram207_rightRows.map Grid.ofRows
private theorem box12133_6_gram207_right_eq : splitChild? row12133Orientation.signs box12133_6_gram207_run0 0 0 4 8 (58814140639893) true = box12133_6_gram207_right := by decide +kernel

private def box12133_6_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram207_left.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_6_gram208_run0 : Option (Grid 12) := box12133_6_gram208_run0Rows.map Grid.ofRows
private theorem box12133_6_gram208_run0_eq : (box12133_6_gram207_left.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_6_gram208_run0 := by decide +kernel

private theorem box12133_6_gram208_run : box12133_6_gram207_left.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_6_gram208_run0 :=
  box12133_6_gram208_run0_eq

private def box12133_6_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram208_run0 0 0 1 10 (136507749586643) false).map Grid.toRows)
private def box12133_6_gram208_left : Option (Grid 12) := box12133_6_gram208_leftRows.map Grid.ofRows
private theorem box12133_6_gram208_left_eq : splitChild? row12133Orientation.signs box12133_6_gram208_run0 0 0 1 10 (136507749586643) false = box12133_6_gram208_left := by decide +kernel

private def box12133_6_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram208_run0 0 0 1 10 (136507749586643) true).map Grid.toRows)
private def box12133_6_gram208_right : Option (Grid 12) := box12133_6_gram208_rightRows.map Grid.ofRows
private theorem box12133_6_gram208_right_eq : splitChild? row12133Orientation.signs box12133_6_gram208_run0 0 0 1 10 (136507749586643) true = box12133_6_gram208_right := by decide +kernel

private theorem box12133_6_gram209_run : box12133_6_gram208_left.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram208_left :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram208_left

private def box12133_6_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram208_left 0 0 1 8 (92715742484436) false).map Grid.toRows)
private def box12133_6_gram209_left : Option (Grid 12) := box12133_6_gram209_leftRows.map Grid.ofRows
private theorem box12133_6_gram209_left_eq : splitChild? row12133Orientation.signs box12133_6_gram208_left 0 0 1 8 (92715742484436) false = box12133_6_gram209_left := by decide +kernel

private def box12133_6_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram208_left 0 0 1 8 (92715742484436) true).map Grid.toRows)
private def box12133_6_gram209_right : Option (Grid 12) := box12133_6_gram209_rightRows.map Grid.ofRows
private theorem box12133_6_gram209_right_eq : splitChild? row12133Orientation.signs box12133_6_gram208_left 0 0 1 8 (92715742484436) true = box12133_6_gram209_right := by decide +kernel

private def box12133_6_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram209_left.bind (run row12133Orientation.signs 8 0xa041b5804210b198b084908140818031))).map Grid.toRows)
private def box12133_6_gram210_run0 : Option (Grid 12) := box12133_6_gram210_run0Rows.map Grid.ofRows
private theorem box12133_6_gram210_run0_eq : (box12133_6_gram209_left.bind (run row12133Orientation.signs 8 0xa041b5804210b198b084908140818031)) = box12133_6_gram210_run0 := by decide +kernel

private theorem box12133_6_gram210_run : box12133_6_gram209_left.bind (run row12133Orientation.signs 8 0xa041b5804210b198b084908140818031) = box12133_6_gram210_run0 :=
  box12133_6_gram210_run0_eq

private def box12133_6_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram210_run0 0 0 4 8 (39439124362935) false).map Grid.toRows)
private def box12133_6_gram210_left : Option (Grid 12) := box12133_6_gram210_leftRows.map Grid.ofRows
private theorem box12133_6_gram210_left_eq : splitChild? row12133Orientation.signs box12133_6_gram210_run0 0 0 4 8 (39439124362935) false = box12133_6_gram210_left := by decide +kernel

private def box12133_6_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram210_run0 0 0 4 8 (39439124362935) true).map Grid.toRows)
private def box12133_6_gram210_right : Option (Grid 12) := box12133_6_gram210_rightRows.map Grid.ofRows
private theorem box12133_6_gram210_right_eq : splitChild? row12133Orientation.signs box12133_6_gram210_run0 0 0 4 8 (39439124362935) true = box12133_6_gram210_right := by decide +kernel

private def box12133_6_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram210_left.bind (run row12133Orientation.signs 23 0x312032ba21baba85a285b580824042a550a954b8b084a341b580a94050a9b498a984b0849084ba814381a841a840))).map Grid.toRows)
private def box12133_6_gram211_run0 : Option (Grid 12) := box12133_6_gram211_run0Rows.map Grid.ofRows
private theorem box12133_6_gram211_run0_eq : (box12133_6_gram210_left.bind (run row12133Orientation.signs 23 0x312032ba21baba85a285b580824042a550a954b8b084a341b580a94050a9b498a984b0849084ba814381a841a840)) = box12133_6_gram211_run0 := by decide +kernel

private theorem box12133_6_gram211_run : box12133_6_gram210_left.bind (run row12133Orientation.signs 23 0x312032ba21baba85a285b580824042a550a954b8b084a341b580a94050a9b498a984b0849084ba814381a841a840) = box12133_6_gram211_run0 :=
  box12133_6_gram211_run0_eq

def box12133_6_gram211 : Tree 12 := .close 23 0x312032ba21baba85a285b580824042a550a954b8b084a341b580a94050a9b498a984b0849084ba814381a841a840
private theorem box12133_6_gram211_checked : box12133_6_gram211.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram210_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram211_run (by decide +kernel)

private def box12133_6_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram210_right.bind (run row12133Orientation.signs 23 0xb2a0a25050a9a095ba85b5a450a4b084b2a154a05490ba40a940b498b1985098ba85a28591849084ba814081a841))).map Grid.toRows)
private def box12133_6_gram212_run0 : Option (Grid 12) := box12133_6_gram212_run0Rows.map Grid.ofRows
private theorem box12133_6_gram212_run0_eq : (box12133_6_gram210_right.bind (run row12133Orientation.signs 23 0xb2a0a25050a9a095ba85b5a450a4b084b2a154a05490ba40a940b498b1985098ba85a28591849084ba814081a841)) = box12133_6_gram212_run0 := by decide +kernel

private theorem box12133_6_gram212_run : box12133_6_gram210_right.bind (run row12133Orientation.signs 23 0xb2a0a25050a9a095ba85b5a450a4b084b2a154a05490ba40a940b498b1985098ba85a28591849084ba814081a841) = box12133_6_gram212_run0 :=
  box12133_6_gram212_run0_eq

def box12133_6_gram212 : Tree 12 := .close 23 0xb2a0a25050a9a095ba85b5a450a4b084b2a154a05490ba40a940b498b1985098ba85a28591849084ba814081a841
private theorem box12133_6_gram212_checked : box12133_6_gram212.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram210_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram212_run (by decide +kernel)

def box12133_6_gram210 : Tree 12 := .split 8 0xa041b5804210b198b084908140818031 4 8 (39439124362935) box12133_6_gram211 box12133_6_gram212
private theorem box12133_6_gram210_checked : box12133_6_gram210.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram209_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram210_run box12133_6_gram210_left_eq box12133_6_gram210_right_eq box12133_6_gram211_checked box12133_6_gram212_checked

private def box12133_6_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram209_right.bind (run row12133Orientation.signs 8 0xa041b580b198b0989084908140818031))).map Grid.toRows)
private def box12133_6_gram213_run0 : Option (Grid 12) := box12133_6_gram213_run0Rows.map Grid.ofRows
private theorem box12133_6_gram213_run0_eq : (box12133_6_gram209_right.bind (run row12133Orientation.signs 8 0xa041b580b198b0989084908140818031)) = box12133_6_gram213_run0 := by decide +kernel

private theorem box12133_6_gram213_run : box12133_6_gram209_right.bind (run row12133Orientation.signs 8 0xa041b580b198b0989084908140818031) = box12133_6_gram213_run0 :=
  box12133_6_gram213_run0_eq

private def box12133_6_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram213_run0 0 0 4 8 (39439124362935) false).map Grid.toRows)
private def box12133_6_gram213_left : Option (Grid 12) := box12133_6_gram213_leftRows.map Grid.ofRows
private theorem box12133_6_gram213_left_eq : splitChild? row12133Orientation.signs box12133_6_gram213_run0 0 0 4 8 (39439124362935) false = box12133_6_gram213_left := by decide +kernel

private def box12133_6_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram213_run0 0 0 4 8 (39439124362935) true).map Grid.toRows)
private def box12133_6_gram213_right : Option (Grid 12) := box12133_6_gram213_rightRows.map Grid.ofRows
private theorem box12133_6_gram213_right_eq : splitChild? row12133Orientation.signs box12133_6_gram213_run0 0 0 4 8 (39439124362935) true = box12133_6_gram213_right := by decide +kernel

private def box12133_6_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram213_left.bind (run row12133Orientation.signs 10 0x108551a454b8b58151a951a4a941b49854989184))).map Grid.toRows)
private def box12133_6_gram214_run0 : Option (Grid 12) := box12133_6_gram214_run0Rows.map Grid.ofRows
private theorem box12133_6_gram214_run0_eq : (box12133_6_gram213_left.bind (run row12133Orientation.signs 10 0x108551a454b8b58151a951a4a941b49854989184)) = box12133_6_gram214_run0 := by decide +kernel

private theorem box12133_6_gram214_run : box12133_6_gram213_left.bind (run row12133Orientation.signs 10 0x108551a454b8b58151a951a4a941b49854989184) = box12133_6_gram214_run0 :=
  box12133_6_gram214_run0_eq

def box12133_6_gram214 : Tree 12 := .close 10 0x108551a454b8b58151a951a4a941b49854989184
private theorem box12133_6_gram214_checked : box12133_6_gram214.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram213_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram214_run (by decide +kernel)

private def box12133_6_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram213_right.bind (run row12133Orientation.signs 24 0xb43242a032a0a250a31050a9a095a0b4b384b084ba41a941a041b498b1985098ba8591849084ba8143814081a841a840))).map Grid.toRows)
private def box12133_6_gram215_run0 : Option (Grid 12) := box12133_6_gram215_run0Rows.map Grid.ofRows
private theorem box12133_6_gram215_run0_eq : (box12133_6_gram213_right.bind (run row12133Orientation.signs 24 0xb43242a032a0a250a31050a9a095a0b4b384b084ba41a941a041b498b1985098ba8591849084ba8143814081a841a840)) = box12133_6_gram215_run0 := by decide +kernel

private theorem box12133_6_gram215_run : box12133_6_gram213_right.bind (run row12133Orientation.signs 24 0xb43242a032a0a250a31050a9a095a0b4b384b084ba41a941a041b498b1985098ba8591849084ba8143814081a841a840) = box12133_6_gram215_run0 :=
  box12133_6_gram215_run0_eq

def box12133_6_gram215 : Tree 12 := .close 24 0xb43242a032a0a250a31050a9a095a0b4b384b084ba41a941a041b498b1985098ba8591849084ba8143814081a841a840
private theorem box12133_6_gram215_checked : box12133_6_gram215.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram213_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram215_run (by decide +kernel)

def box12133_6_gram213 : Tree 12 := .split 8 0xa041b580b198b0989084908140818031 4 8 (39439124362935) box12133_6_gram214 box12133_6_gram215
private theorem box12133_6_gram213_checked : box12133_6_gram213.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram209_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram213_run box12133_6_gram213_left_eq box12133_6_gram213_right_eq box12133_6_gram214_checked box12133_6_gram215_checked

def box12133_6_gram209 : Tree 12 := .split 0 0x0 1 8 (92715742484436) box12133_6_gram210 box12133_6_gram213
private theorem box12133_6_gram209_checked : box12133_6_gram209.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram208_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram209_run box12133_6_gram209_left_eq box12133_6_gram209_right_eq box12133_6_gram210_checked box12133_6_gram213_checked

private def box12133_6_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram208_right.bind (run row12133Orientation.signs 2 0xa94191a4))).map Grid.toRows)
private def box12133_6_gram216_run0 : Option (Grid 12) := box12133_6_gram216_run0Rows.map Grid.ofRows
private theorem box12133_6_gram216_run0_eq : (box12133_6_gram208_right.bind (run row12133Orientation.signs 2 0xa94191a4)) = box12133_6_gram216_run0 := by decide +kernel

private theorem box12133_6_gram216_run : box12133_6_gram208_right.bind (run row12133Orientation.signs 2 0xa94191a4) = box12133_6_gram216_run0 :=
  box12133_6_gram216_run0_eq

private def box12133_6_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram216_run0 0 0 1 8 (92715742484436) false).map Grid.toRows)
private def box12133_6_gram216_left : Option (Grid 12) := box12133_6_gram216_leftRows.map Grid.ofRows
private theorem box12133_6_gram216_left_eq : splitChild? row12133Orientation.signs box12133_6_gram216_run0 0 0 1 8 (92715742484436) false = box12133_6_gram216_left := by decide +kernel

private def box12133_6_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram216_run0 0 0 1 8 (92715742484436) true).map Grid.toRows)
private def box12133_6_gram216_right : Option (Grid 12) := box12133_6_gram216_rightRows.map Grid.ofRows
private theorem box12133_6_gram216_right_eq : splitChild? row12133Orientation.signs box12133_6_gram216_run0 0 0 1 8 (92715742484436) true = box12133_6_gram216_right := by decide +kernel

private def box12133_6_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram216_left.bind (run row12133Orientation.signs 32 0xba81ba2121b0b2a021a0a250a840213050a9b09890a5a095ba85b243b052b581a051324050a942a551a450a4a0415490421051b8b19850989084438190814081a8418031))).map Grid.toRows)
private def box12133_6_gram217_run0 : Option (Grid 12) := box12133_6_gram217_run0Rows.map Grid.ofRows
private theorem box12133_6_gram217_run0_eq : (box12133_6_gram216_left.bind (run row12133Orientation.signs 32 0xba81ba2121b0b2a021a0a250a840213050a9b09890a5a095ba85b243b052b581a051324050a942a551a450a4a0415490421051b8b19850989084438190814081a8418031)) = box12133_6_gram217_run0 := by decide +kernel

private def box12133_6_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram217_run0.bind (run row12133Orientation.signs 2 0xba81ba21))).map Grid.toRows)
private def box12133_6_gram217_run32 : Option (Grid 12) := box12133_6_gram217_run32Rows.map Grid.ofRows
private theorem box12133_6_gram217_run32_eq : (box12133_6_gram217_run0.bind (run row12133Orientation.signs 2 0xba81ba21)) = box12133_6_gram217_run32 := by decide +kernel

private theorem box12133_6_gram217_run : box12133_6_gram216_left.bind (run row12133Orientation.signs 34 0xba81ba2121b0b2a021a0a250a840213050a9b09890a5a095ba85b243b052b581a051324050a942a551a450a4a0415490421051b8b19850989084438190814081a8418031) = box12133_6_gram217_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xba81ba2121b0b2a021a0a250a840213050a9b09890a5a095ba85b243b052b581a051324050a942a551a450a4a0415490421051b8b19850989084438190814081a8418031 box12133_6_gram217_run0_eq (box12133_6_gram217_run32_eq)

def box12133_6_gram217 : Tree 12 := .close 34 0xba81ba2121b0b2a021a0a250a840213050a9b09890a5a095ba85b243b052b581a051324050a942a551a450a4a0415490421051b8b19850989084438190814081a8418031
private theorem box12133_6_gram217_checked : box12133_6_gram217.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram216_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram217_run (by decide +kernel)

private def box12133_6_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram216_right.bind (run row12133Orientation.signs 24 0xb052b2a1ba81b5815081a25151a951b8b19891a5ba8551a4a941b580548051b8b19850989184b08490814081a8418031))).map Grid.toRows)
private def box12133_6_gram218_run0 : Option (Grid 12) := box12133_6_gram218_run0Rows.map Grid.ofRows
private theorem box12133_6_gram218_run0_eq : (box12133_6_gram216_right.bind (run row12133Orientation.signs 24 0xb052b2a1ba81b5815081a25151a951b8b19891a5ba8551a4a941b580548051b8b19850989184b08490814081a8418031)) = box12133_6_gram218_run0 := by decide +kernel

private theorem box12133_6_gram218_run : box12133_6_gram216_right.bind (run row12133Orientation.signs 24 0xb052b2a1ba81b5815081a25151a951b8b19891a5ba8551a4a941b580548051b8b19850989184b08490814081a8418031) = box12133_6_gram218_run0 :=
  box12133_6_gram218_run0_eq

def box12133_6_gram218 : Tree 12 := .close 24 0xb052b2a1ba81b5815081a25151a951b8b19891a5ba8551a4a941b580548051b8b19850989184b08490814081a8418031
private theorem box12133_6_gram218_checked : box12133_6_gram218.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram216_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram218_run (by decide +kernel)

def box12133_6_gram216 : Tree 12 := .split 2 0xa94191a4 1 8 (92715742484436) box12133_6_gram217 box12133_6_gram218
private theorem box12133_6_gram216_checked : box12133_6_gram216.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram208_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram216_run box12133_6_gram216_left_eq box12133_6_gram216_right_eq box12133_6_gram217_checked box12133_6_gram218_checked

def box12133_6_gram208 : Tree 12 := .split 2 0xb4989184 1 10 (136507749586643) box12133_6_gram209 box12133_6_gram216
private theorem box12133_6_gram208_checked : box12133_6_gram208.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram207_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram208_run box12133_6_gram208_left_eq box12133_6_gram208_right_eq box12133_6_gram209_checked box12133_6_gram216_checked

private def box12133_6_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram207_right.bind (run row12133Orientation.signs 13 0x54b8ba85b580a8405098b084a0419041b498b19891844081a841))).map Grid.toRows)
private def box12133_6_gram219_run0 : Option (Grid 12) := box12133_6_gram219_run0Rows.map Grid.ofRows
private theorem box12133_6_gram219_run0_eq : (box12133_6_gram207_right.bind (run row12133Orientation.signs 13 0x54b8ba85b580a8405098b084a0419041b498b19891844081a841)) = box12133_6_gram219_run0 := by decide +kernel

private theorem box12133_6_gram219_run : box12133_6_gram207_right.bind (run row12133Orientation.signs 13 0x54b8ba85b580a8405098b084a0419041b498b19891844081a841) = box12133_6_gram219_run0 :=
  box12133_6_gram219_run0_eq

private def box12133_6_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram219_run0 0 0 1 10 (136507749586643) false).map Grid.toRows)
private def box12133_6_gram219_left : Option (Grid 12) := box12133_6_gram219_leftRows.map Grid.ofRows
private theorem box12133_6_gram219_left_eq : splitChild? row12133Orientation.signs box12133_6_gram219_run0 0 0 1 10 (136507749586643) false = box12133_6_gram219_left := by decide +kernel

private def box12133_6_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram219_run0 0 0 1 10 (136507749586643) true).map Grid.toRows)
private def box12133_6_gram219_right : Option (Grid 12) := box12133_6_gram219_rightRows.map Grid.ofRows
private theorem box12133_6_gram219_right_eq : splitChild? row12133Orientation.signs box12133_6_gram219_run0 0 0 1 10 (136507749586643) true = box12133_6_gram219_right := by decide +kernel

private def box12133_6_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram219_left.bind (run row12133Orientation.signs 1 0xba84))).map Grid.toRows)
private def box12133_6_gram220_run0 : Option (Grid 12) := box12133_6_gram220_run0Rows.map Grid.ofRows
private theorem box12133_6_gram220_run0_eq : (box12133_6_gram219_left.bind (run row12133Orientation.signs 1 0xba84)) = box12133_6_gram220_run0 := by decide +kernel

private theorem box12133_6_gram220_run : box12133_6_gram219_left.bind (run row12133Orientation.signs 1 0xba84) = box12133_6_gram220_run0 :=
  box12133_6_gram220_run0_eq

private def box12133_6_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram220_run0 0 0 1 8 (92715742484436) false).map Grid.toRows)
private def box12133_6_gram220_left : Option (Grid 12) := box12133_6_gram220_leftRows.map Grid.ofRows
private theorem box12133_6_gram220_left_eq : splitChild? row12133Orientation.signs box12133_6_gram220_run0 0 0 1 8 (92715742484436) false = box12133_6_gram220_left := by decide +kernel

private def box12133_6_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram220_run0 0 0 1 8 (92715742484436) true).map Grid.toRows)
private def box12133_6_gram220_right : Option (Grid 12) := box12133_6_gram220_rightRows.map Grid.ofRows
private theorem box12133_6_gram220_right_eq : splitChild? row12133Orientation.signs box12133_6_gram220_run0 0 0 1 8 (92715742484436) true = box12133_6_gram220_right := by decide +kernel

private def box12133_6_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram220_left.bind (run row12133Orientation.signs 22 0xa95454a09580a950a940a9b854b8b5985098a085905454a0b5809580a8405098b0849084a0814081a8418031))).map Grid.toRows)
private def box12133_6_gram221_run0 : Option (Grid 12) := box12133_6_gram221_run0Rows.map Grid.ofRows
private theorem box12133_6_gram221_run0_eq : (box12133_6_gram220_left.bind (run row12133Orientation.signs 22 0xa95454a09580a950a940a9b854b8b5985098a085905454a0b5809580a8405098b0849084a0814081a8418031)) = box12133_6_gram221_run0 := by decide +kernel

private theorem box12133_6_gram221_run : box12133_6_gram220_left.bind (run row12133Orientation.signs 22 0xa95454a09580a950a940a9b854b8b5985098a085905454a0b5809580a8405098b0849084a0814081a8418031) = box12133_6_gram221_run0 :=
  box12133_6_gram221_run0_eq

def box12133_6_gram221 : Tree 12 := .close 22 0xa95454a09580a950a940a9b854b8b5985098a085905454a0b5809580a8405098b0849084a0814081a8418031
private theorem box12133_6_gram221_checked : box12133_6_gram221.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram220_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram221_run (by decide +kernel)

private def box12133_6_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram220_right.bind (run row12133Orientation.signs 10 0x108551a454b8b598b5809580b084908440818031))).map Grid.toRows)
private def box12133_6_gram222_run0 : Option (Grid 12) := box12133_6_gram222_run0Rows.map Grid.ofRows
private theorem box12133_6_gram222_run0_eq : (box12133_6_gram220_right.bind (run row12133Orientation.signs 10 0x108551a454b8b598b5809580b084908440818031)) = box12133_6_gram222_run0 := by decide +kernel

private theorem box12133_6_gram222_run : box12133_6_gram220_right.bind (run row12133Orientation.signs 10 0x108551a454b8b598b5809580b084908440818031) = box12133_6_gram222_run0 :=
  box12133_6_gram222_run0_eq

def box12133_6_gram222 : Tree 12 := .close 10 0x108551a454b8b598b5809580b084908440818031
private theorem box12133_6_gram222_checked : box12133_6_gram222.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram220_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram222_run (by decide +kernel)

def box12133_6_gram220 : Tree 12 := .split 1 0xba84 1 8 (92715742484436) box12133_6_gram221 box12133_6_gram222
private theorem box12133_6_gram220_checked : box12133_6_gram220.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram219_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram220_run box12133_6_gram220_left_eq box12133_6_gram220_right_eq box12133_6_gram221_checked box12133_6_gram222_checked

private def box12133_6_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram219_right.bind (run row12133Orientation.signs 18 0xb052b2a150a1b581a25151b8b1a451a4ba4154b8ba85b581a840b1a451a4ba81a841a041))).map Grid.toRows)
private def box12133_6_gram223_run0 : Option (Grid 12) := box12133_6_gram223_run0Rows.map Grid.ofRows
private theorem box12133_6_gram223_run0_eq : (box12133_6_gram219_right.bind (run row12133Orientation.signs 18 0xb052b2a150a1b581a25151b8b1a451a4ba4154b8ba85b581a840b1a451a4ba81a841a041)) = box12133_6_gram223_run0 := by decide +kernel

private theorem box12133_6_gram223_run : box12133_6_gram219_right.bind (run row12133Orientation.signs 18 0xb052b2a150a1b581a25151b8b1a451a4ba4154b8ba85b581a840b1a451a4ba81a841a041) = box12133_6_gram223_run0 :=
  box12133_6_gram223_run0_eq

def box12133_6_gram223 : Tree 12 := .close 18 0xb052b2a150a1b581a25151b8b1a451a4ba4154b8ba85b581a840b1a451a4ba81a841a041
private theorem box12133_6_gram223_checked : box12133_6_gram223.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram219_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram223_run (by decide +kernel)

def box12133_6_gram219 : Tree 12 := .split 13 0x54b8ba85b580a8405098b084a0419041b498b19891844081a841 1 10 (136507749586643) box12133_6_gram220 box12133_6_gram223
private theorem box12133_6_gram219_checked : box12133_6_gram219.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram207_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram219_run box12133_6_gram219_left_eq box12133_6_gram219_right_eq box12133_6_gram220_checked box12133_6_gram223_checked

def box12133_6_gram207 : Tree 12 := .split 3 0x904140818031 4 8 (58814140639893) box12133_6_gram208 box12133_6_gram219
private theorem box12133_6_gram207_checked : box12133_6_gram207.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram197_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram207_run box12133_6_gram207_left_eq box12133_6_gram207_right_eq box12133_6_gram208_checked box12133_6_gram219_checked

def box12133_6_gram197 : Tree 12 := .split 0 0x0 1 8 (69984104083915) box12133_6_gram198 box12133_6_gram207
private theorem box12133_6_gram197_checked : box12133_6_gram197.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram196_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram197_run box12133_6_gram197_left_eq box12133_6_gram197_right_eq box12133_6_gram198_checked box12133_6_gram207_checked

private def box12133_6_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram196_right.bind (run row12133Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box12133_6_gram224_run0 : Option (Grid 12) := box12133_6_gram224_run0Rows.map Grid.ofRows
private theorem box12133_6_gram224_run0_eq : (box12133_6_gram196_right.bind (run row12133Orientation.signs 2 0xa041a031)) = box12133_6_gram224_run0 := by decide +kernel

private theorem box12133_6_gram224_run : box12133_6_gram196_right.bind (run row12133Orientation.signs 2 0xa041a031) = box12133_6_gram224_run0 :=
  box12133_6_gram224_run0_eq

private def box12133_6_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram224_run0 0 0 1 8 (69984104083915) false).map Grid.toRows)
private def box12133_6_gram224_left : Option (Grid 12) := box12133_6_gram224_leftRows.map Grid.ofRows
private theorem box12133_6_gram224_left_eq : splitChild? row12133Orientation.signs box12133_6_gram224_run0 0 0 1 8 (69984104083915) false = box12133_6_gram224_left := by decide +kernel

private def box12133_6_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram224_run0 0 0 1 8 (69984104083915) true).map Grid.toRows)
private def box12133_6_gram224_right : Option (Grid 12) := box12133_6_gram224_rightRows.map Grid.ofRows
private theorem box12133_6_gram224_right_eq : splitChild? row12133Orientation.signs box12133_6_gram224_run0 0 0 1 8 (69984104083915) true = box12133_6_gram224_right := by decide +kernel

private def box12133_6_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram224_left.bind (run row12133Orientation.signs 6 0x91a443104381708140818731))).map Grid.toRows)
private def box12133_6_gram225_run0 : Option (Grid 12) := box12133_6_gram225_run0Rows.map Grid.ofRows
private theorem box12133_6_gram225_run0_eq : (box12133_6_gram224_left.bind (run row12133Orientation.signs 6 0x91a443104381708140818731)) = box12133_6_gram225_run0 := by decide +kernel

private theorem box12133_6_gram225_run : box12133_6_gram224_left.bind (run row12133Orientation.signs 6 0x91a443104381708140818731) = box12133_6_gram225_run0 :=
  box12133_6_gram225_run0_eq

private def box12133_6_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram225_run0 0 0 4 8 (58814140639893) false).map Grid.toRows)
private def box12133_6_gram225_left : Option (Grid 12) := box12133_6_gram225_leftRows.map Grid.ofRows
private theorem box12133_6_gram225_left_eq : splitChild? row12133Orientation.signs box12133_6_gram225_run0 0 0 4 8 (58814140639893) false = box12133_6_gram225_left := by decide +kernel

private def box12133_6_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram225_run0 0 0 4 8 (58814140639893) true).map Grid.toRows)
private def box12133_6_gram225_right : Option (Grid 12) := box12133_6_gram225_rightRows.map Grid.ofRows
private theorem box12133_6_gram225_right_eq : splitChild? row12133Orientation.signs box12133_6_gram225_run0 0 0 4 8 (58814140639893) true = box12133_6_gram225_right := by decide +kernel

private def box12133_6_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram225_left.bind (run row12133Orientation.signs 26 0xa950a94090a5a095908550a440815490a9405098908550a48073a043a341904154904310509891a490a470a4a98490844081a841))).map Grid.toRows)
private def box12133_6_gram226_run0 : Option (Grid 12) := box12133_6_gram226_run0Rows.map Grid.ofRows
private theorem box12133_6_gram226_run0_eq : (box12133_6_gram225_left.bind (run row12133Orientation.signs 26 0xa950a94090a5a095908550a440815490a9405098908550a48073a043a341904154904310509891a490a470a4a98490844081a841)) = box12133_6_gram226_run0 := by decide +kernel

private theorem box12133_6_gram226_run : box12133_6_gram225_left.bind (run row12133Orientation.signs 26 0xa950a94090a5a095908550a440815490a9405098908550a48073a043a341904154904310509891a490a470a4a98490844081a841) = box12133_6_gram226_run0 :=
  box12133_6_gram226_run0_eq

def box12133_6_gram226 : Tree 12 := .close 26 0xa950a94090a5a095908550a440815490a9405098908550a48073a043a341904154904310509891a490a470a4a98490844081a841
private theorem box12133_6_gram226_checked : box12133_6_gram226.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram225_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram226_run (by decide +kernel)

private def box12133_6_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram225_right.bind (run row12133Orientation.signs 32 0x431043ba40bab076a095ba859085a9b450a4b0849054b7a3b5a3ba73ba43a043a341ba31403154a095805480a840b5405340431054b8b4985398b198509893849184b0849084a04343817081408190418041))).map Grid.toRows)
private def box12133_6_gram227_run0 : Option (Grid 12) := box12133_6_gram227_run0Rows.map Grid.ofRows
private theorem box12133_6_gram227_run0_eq : (box12133_6_gram225_right.bind (run row12133Orientation.signs 32 0x431043ba40bab076a095ba859085a9b450a4b0849054b7a3b5a3ba73ba43a043a341ba31403154a095805480a840b5405340431054b8b4985398b198509893849184b0849084a04343817081408190418041)) = box12133_6_gram227_run0 := by decide +kernel

private def box12133_6_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram227_run0.bind (run row12133Orientation.signs 9 0x431043ba40bab076a095ba859085a9b450a4))).map Grid.toRows)
private def box12133_6_gram227_run32 : Option (Grid 12) := box12133_6_gram227_run32Rows.map Grid.ofRows
private theorem box12133_6_gram227_run32_eq : (box12133_6_gram227_run0.bind (run row12133Orientation.signs 9 0x431043ba40bab076a095ba859085a9b450a4)) = box12133_6_gram227_run32 := by decide +kernel

private theorem box12133_6_gram227_run : box12133_6_gram225_right.bind (run row12133Orientation.signs 41 0x431043ba40bab076a095ba859085a9b450a4b0849054b7a3b5a3ba73ba43a043a341ba31403154a095805480a840b5405340431054b8b4985398b198509893849184b0849084a04343817081408190418041) = box12133_6_gram227_run32 :=
  run_from_eq row12133Orientation.signs 32 9 0x431043ba40bab076a095ba859085a9b450a4b0849054b7a3b5a3ba73ba43a043a341ba31403154a095805480a840b5405340431054b8b4985398b198509893849184b0849084a04343817081408190418041 box12133_6_gram227_run0_eq (box12133_6_gram227_run32_eq)

def box12133_6_gram227 : Tree 12 := .close 41 0x431043ba40bab076a095ba859085a9b450a4b0849054b7a3b5a3ba73ba43a043a341ba31403154a095805480a840b5405340431054b8b4985398b198509893849184b0849084a04343817081408190418041
private theorem box12133_6_gram227_checked : box12133_6_gram227.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram225_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram227_run (by decide +kernel)

def box12133_6_gram225 : Tree 12 := .split 6 0x91a443104381708140818731 4 8 (58814140639893) box12133_6_gram226 box12133_6_gram227
private theorem box12133_6_gram225_checked : box12133_6_gram225.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram224_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram225_run box12133_6_gram225_left_eq box12133_6_gram225_right_eq box12133_6_gram226_checked box12133_6_gram227_checked

private def box12133_6_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram224_right.bind (run row12133Orientation.signs 5 0x904191a4918440818031))).map Grid.toRows)
private def box12133_6_gram228_run0 : Option (Grid 12) := box12133_6_gram228_run0Rows.map Grid.ofRows
private theorem box12133_6_gram228_run0_eq : (box12133_6_gram224_right.bind (run row12133Orientation.signs 5 0x904191a4918440818031)) = box12133_6_gram228_run0 := by decide +kernel

private theorem box12133_6_gram228_run : box12133_6_gram224_right.bind (run row12133Orientation.signs 5 0x904191a4918440818031) = box12133_6_gram228_run0 :=
  box12133_6_gram228_run0_eq

private def box12133_6_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram228_run0 0 0 4 8 (58814140639893) false).map Grid.toRows)
private def box12133_6_gram228_left : Option (Grid 12) := box12133_6_gram228_leftRows.map Grid.ofRows
private theorem box12133_6_gram228_left_eq : splitChild? row12133Orientation.signs box12133_6_gram228_run0 0 0 4 8 (58814140639893) false = box12133_6_gram228_left := by decide +kernel

private def box12133_6_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram228_run0 0 0 4 8 (58814140639893) true).map Grid.toRows)
private def box12133_6_gram228_right : Option (Grid 12) := box12133_6_gram228_rightRows.map Grid.ofRows
private theorem box12133_6_gram228_right_eq : splitChild? row12133Orientation.signs box12133_6_gram228_run0 0 0 4 8 (58814140639893) true = box12133_6_gram228_right := by decide +kernel

private def box12133_6_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram228_left.bind (run row12133Orientation.signs 32 0x90b8b052b58151a450a4b24354a14251a05121303210519850a4215395b851a454a1b581a051509842a551a450a454a154b8b581908151a45490b1985198b098509891a49081a94191a4a941b49891a4918490844381a941))).map Grid.toRows)
private def box12133_6_gram229_run0 : Option (Grid 12) := box12133_6_gram229_run0Rows.map Grid.ofRows
private theorem box12133_6_gram229_run0_eq : (box12133_6_gram228_left.bind (run row12133Orientation.signs 32 0x90b8b052b58151a450a4b24354a14251a05121303210519850a4215395b851a454a1b581a051509842a551a450a454a154b8b581908151a45490b1985198b098509891a49081a94191a4a941b49891a4918490844381a941)) = box12133_6_gram229_run0 := by decide +kernel

private def box12133_6_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram229_run0.bind (run row12133Orientation.signs 12 0x90b8b052b58151a450a4b24354a14251a051213032105198))).map Grid.toRows)
private def box12133_6_gram229_run32 : Option (Grid 12) := box12133_6_gram229_run32Rows.map Grid.ofRows
private theorem box12133_6_gram229_run32_eq : (box12133_6_gram229_run0.bind (run row12133Orientation.signs 12 0x90b8b052b58151a450a4b24354a14251a051213032105198)) = box12133_6_gram229_run32 := by decide +kernel

private theorem box12133_6_gram229_run : box12133_6_gram228_left.bind (run row12133Orientation.signs 44 0x90b8b052b58151a450a4b24354a14251a05121303210519850a4215395b851a454a1b581a051509842a551a450a454a154b8b581908151a45490b1985198b098509891a49081a94191a4a941b49891a4918490844381a941) = box12133_6_gram229_run32 :=
  run_from_eq row12133Orientation.signs 32 12 0x90b8b052b58151a450a4b24354a14251a05121303210519850a4215395b851a454a1b581a051509842a551a450a454a154b8b581908151a45490b1985198b098509891a49081a94191a4a941b49891a4918490844381a941 box12133_6_gram229_run0_eq (box12133_6_gram229_run32_eq)

def box12133_6_gram229 : Tree 12 := .close 44 0x90b8b052b58151a450a4b24354a14251a05121303210519850a4215395b851a454a1b581a051509842a551a450a454a154b8b581908151a45490b1985198b098509891a49081a94191a4a941b49891a4918490844381a941
private theorem box12133_6_gram229_checked : box12133_6_gram229.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram228_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram229_run (by decide +kernel)

private def box12133_6_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram228_right.bind (run row12133Orientation.signs 32 0xb052b581b271b73121303210b1a471b3ba5321505310b1a451a450a4ba3154b8ba85b1a4b581ba31b1a451a454b8ba85ba31b580b184b084a341a840b498b198509890844081a841))).map Grid.toRows)
private def box12133_6_gram230_run0 : Option (Grid 12) := box12133_6_gram230_run0Rows.map Grid.ofRows
private theorem box12133_6_gram230_run0_eq : (box12133_6_gram228_right.bind (run row12133Orientation.signs 32 0xb052b581b271b73121303210b1a471b3ba5321505310b1a451a450a4ba3154b8ba85b1a4b581ba31b1a451a454b8ba85ba31b580b184b084a341a840b498b198509890844081a841)) = box12133_6_gram230_run0 := by decide +kernel

private def box12133_6_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram230_run0.bind (run row12133Orientation.signs 4 0xb052b581b271b731))).map Grid.toRows)
private def box12133_6_gram230_run32 : Option (Grid 12) := box12133_6_gram230_run32Rows.map Grid.ofRows
private theorem box12133_6_gram230_run32_eq : (box12133_6_gram230_run0.bind (run row12133Orientation.signs 4 0xb052b581b271b731)) = box12133_6_gram230_run32 := by decide +kernel

private theorem box12133_6_gram230_run : box12133_6_gram228_right.bind (run row12133Orientation.signs 36 0xb052b581b271b73121303210b1a471b3ba5321505310b1a451a450a4ba3154b8ba85b1a4b581ba31b1a451a454b8ba85ba31b580b184b084a341a840b498b198509890844081a841) = box12133_6_gram230_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xb052b581b271b73121303210b1a471b3ba5321505310b1a451a450a4ba3154b8ba85b1a4b581ba31b1a451a454b8ba85ba31b580b184b084a341a840b498b198509890844081a841 box12133_6_gram230_run0_eq (box12133_6_gram230_run32_eq)

def box12133_6_gram230 : Tree 12 := .close 36 0xb052b581b271b73121303210b1a471b3ba5321505310b1a451a450a4ba3154b8ba85b1a4b581ba31b1a451a454b8ba85ba31b580b184b084a341a840b498b198509890844081a841
private theorem box12133_6_gram230_checked : box12133_6_gram230.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram228_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram230_run (by decide +kernel)

def box12133_6_gram228 : Tree 12 := .split 5 0x904191a4918440818031 4 8 (58814140639893) box12133_6_gram229 box12133_6_gram230
private theorem box12133_6_gram228_checked : box12133_6_gram228.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram224_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram228_run box12133_6_gram228_left_eq box12133_6_gram228_right_eq box12133_6_gram229_checked box12133_6_gram230_checked

def box12133_6_gram224 : Tree 12 := .split 2 0xa041a031 1 8 (69984104083915) box12133_6_gram225 box12133_6_gram228
private theorem box12133_6_gram224_checked : box12133_6_gram224.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram196_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram224_run box12133_6_gram224_left_eq box12133_6_gram224_right_eq box12133_6_gram225_checked box12133_6_gram228_checked

def box12133_6_gram196 : Tree 12 := .split 0 0x0 1 10 (159796477886776) box12133_6_gram197 box12133_6_gram224
private theorem box12133_6_gram196_checked : box12133_6_gram196.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram195_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram196_run box12133_6_gram196_left_eq box12133_6_gram196_right_eq box12133_6_gram197_checked box12133_6_gram224_checked

private def box12133_6_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram195_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b18491849084408184b9b498b1989041403184b9b4984381))).map Grid.toRows)
private def box12133_6_gram231_run0 : Option (Grid 12) := box12133_6_gram231_run0Rows.map Grid.ofRows
private theorem box12133_6_gram231_run0_eq : (box12133_6_gram195_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b18491849084408184b9b498b1989041403184b9b4984381)) = box12133_6_gram231_run0 := by decide +kernel

private theorem box12133_6_gram231_run : box12133_6_gram195_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b18491849084408184b9b498b1989041403184b9b4984381) = box12133_6_gram231_run0 :=
  box12133_6_gram231_run0_eq

def box12133_6_gram231 : Tree 12 := .close 32 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b18491849084408184b9b498b1989041403184b9b4984381
private theorem box12133_6_gram231_checked : box12133_6_gram231.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram195_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram231_run (by decide +kernel)

def box12133_6_gram195 : Tree 12 := .split 0 0x0 4 8 (97564173193809) box12133_6_gram196 box12133_6_gram231
theorem box12133_6_gram195_checked : box12133_6_gram195.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram194_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram195_run box12133_6_gram195_left_eq box12133_6_gram195_right_eq box12133_6_gram196_checked box12133_6_gram231_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
