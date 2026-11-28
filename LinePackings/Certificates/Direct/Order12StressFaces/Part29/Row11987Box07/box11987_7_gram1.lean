module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box07.Bounds

/-! # Gram checks for row 11987 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11987_7_gram1_run : box11987_7_gram0_left.bind (run row11987Orientation.signs 0 0x0) = box11987_7_gram0_left :=
  run_from_zero row11987Orientation.signs 0 box11987_7_gram0_left

private def box11987_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram0_left 0 0 0 7 (116139792878994) false).map Grid.toRows)
private def box11987_7_gram1_left : Option (Grid 12) := box11987_7_gram1_leftRows.map Grid.ofRows
private theorem box11987_7_gram1_left_eq : splitChild? row11987Orientation.signs box11987_7_gram0_left 0 0 0 7 (116139792878994) false = box11987_7_gram1_left := by decide +kernel

private def box11987_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram0_left 0 0 0 7 (116139792878994) true).map Grid.toRows)
private def box11987_7_gram1_right : Option (Grid 12) := box11987_7_gram1_rightRows.map Grid.ofRows
private theorem box11987_7_gram1_right_eq : splitChild? row11987Orientation.signs box11987_7_gram0_left 0 0 0 7 (116139792878994) true = box11987_7_gram1_right := by decide +kernel

private def box11987_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram1_left.bind (run row11987Orientation.signs 1 0x4071))).map Grid.toRows)
private def box11987_7_gram2_run0 : Option (Grid 12) := box11987_7_gram2_run0Rows.map Grid.ofRows
private theorem box11987_7_gram2_run0_eq : (box11987_7_gram1_left.bind (run row11987Orientation.signs 1 0x4071)) = box11987_7_gram2_run0 := by decide +kernel

private theorem box11987_7_gram2_run : box11987_7_gram1_left.bind (run row11987Orientation.signs 1 0x4071) = box11987_7_gram2_run0 :=
  box11987_7_gram2_run0_eq

private def box11987_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram2_run0 0 0 0 5 (67167443027604) false).map Grid.toRows)
private def box11987_7_gram2_left : Option (Grid 12) := box11987_7_gram2_leftRows.map Grid.ofRows
private theorem box11987_7_gram2_left_eq : splitChild? row11987Orientation.signs box11987_7_gram2_run0 0 0 0 5 (67167443027604) false = box11987_7_gram2_left := by decide +kernel

private def box11987_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram2_run0 0 0 0 5 (67167443027604) true).map Grid.toRows)
private def box11987_7_gram2_right : Option (Grid 12) := box11987_7_gram2_rightRows.map Grid.ofRows
private theorem box11987_7_gram2_right_eq : splitChild? row11987Orientation.signs box11987_7_gram2_run0 0 0 0 5 (67167443027604) true = box11987_7_gram2_right := by decide +kernel

private def box11987_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram2_left.bind (run row11987Orientation.signs 1 0xb052))).map Grid.toRows)
private def box11987_7_gram3_run0 : Option (Grid 12) := box11987_7_gram3_run0Rows.map Grid.ofRows
private theorem box11987_7_gram3_run0_eq : (box11987_7_gram2_left.bind (run row11987Orientation.signs 1 0xb052)) = box11987_7_gram3_run0 := by decide +kernel

private theorem box11987_7_gram3_run : box11987_7_gram2_left.bind (run row11987Orientation.signs 1 0xb052) = box11987_7_gram3_run0 :=
  box11987_7_gram3_run0_eq

private def box11987_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram3_run0 0 0 0 7 (70838004121503) false).map Grid.toRows)
private def box11987_7_gram3_left : Option (Grid 12) := box11987_7_gram3_leftRows.map Grid.ofRows
private theorem box11987_7_gram3_left_eq : splitChild? row11987Orientation.signs box11987_7_gram3_run0 0 0 0 7 (70838004121503) false = box11987_7_gram3_left := by decide +kernel

private def box11987_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram3_run0 0 0 0 7 (70838004121503) true).map Grid.toRows)
private def box11987_7_gram3_right : Option (Grid 12) := box11987_7_gram3_rightRows.map Grid.ofRows
private theorem box11987_7_gram3_right_eq : splitChild? row11987Orientation.signs box11987_7_gram3_run0 0 0 0 7 (70838004121503) true = box11987_7_gram3_right := by decide +kernel

private def box11987_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750))).map Grid.toRows)
private def box11987_7_gram4_run0 : Option (Grid 12) := box11987_7_gram4_run0Rows.map Grid.ofRows
private theorem box11987_7_gram4_run0_eq : (box11987_7_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750)) = box11987_7_gram4_run0 := by decide +kernel

private theorem box11987_7_gram4_run : box11987_7_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750) = box11987_7_gram4_run0 :=
  box11987_7_gram4_run0_eq

def box11987_7_gram4 : Tree 12 := .close 4 0x5480847054708750
private theorem box11987_7_gram4_checked : box11987_7_gram4.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box11987_7_gram4_run (by decide +kernel)

private def box11987_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram3_right.bind (run row11987Orientation.signs 15 0x74104075705454a0a075a0b7b05454a0a0b7a074b0544071548084707130))).map Grid.toRows)
private def box11987_7_gram5_run0 : Option (Grid 12) := box11987_7_gram5_run0Rows.map Grid.ofRows
private theorem box11987_7_gram5_run0_eq : (box11987_7_gram3_right.bind (run row11987Orientation.signs 15 0x74104075705454a0a075a0b7b05454a0a0b7a074b0544071548084707130)) = box11987_7_gram5_run0 := by decide +kernel

private theorem box11987_7_gram5_run : box11987_7_gram3_right.bind (run row11987Orientation.signs 15 0x74104075705454a0a075a0b7b05454a0a0b7a074b0544071548084707130) = box11987_7_gram5_run0 :=
  box11987_7_gram5_run0_eq

def box11987_7_gram5 : Tree 12 := .close 15 0x74104075705454a0a075a0b7b05454a0a0b7a074b0544071548084707130
private theorem box11987_7_gram5_checked : box11987_7_gram5.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box11987_7_gram5_run (by decide +kernel)

def box11987_7_gram3 : Tree 12 := .split 1 0xb052 0 7 (70838004121503) box11987_7_gram4 box11987_7_gram5
private theorem box11987_7_gram3_checked : box11987_7_gram3.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box11987_7_gram3_run box11987_7_gram3_left_eq box11987_7_gram3_right_eq box11987_7_gram4_checked box11987_7_gram5_checked

private def box11987_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram2_right.bind (run row11987Orientation.signs 2 0xa085b075))).map Grid.toRows)
private def box11987_7_gram6_run0 : Option (Grid 12) := box11987_7_gram6_run0Rows.map Grid.ofRows
private theorem box11987_7_gram6_run0_eq : (box11987_7_gram2_right.bind (run row11987Orientation.signs 2 0xa085b075)) = box11987_7_gram6_run0 := by decide +kernel

private theorem box11987_7_gram6_run : box11987_7_gram2_right.bind (run row11987Orientation.signs 2 0xa085b075) = box11987_7_gram6_run0 :=
  box11987_7_gram6_run0_eq

private def box11987_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram6_run0 0 0 0 7 (70838004121503) false).map Grid.toRows)
private def box11987_7_gram6_left : Option (Grid 12) := box11987_7_gram6_leftRows.map Grid.ofRows
private theorem box11987_7_gram6_left_eq : splitChild? row11987Orientation.signs box11987_7_gram6_run0 0 0 0 7 (70838004121503) false = box11987_7_gram6_left := by decide +kernel

private def box11987_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram6_run0 0 0 0 7 (70838004121503) true).map Grid.toRows)
private def box11987_7_gram6_right : Option (Grid 12) := box11987_7_gram6_rightRows.map Grid.ofRows
private theorem box11987_7_gram6_right_eq : splitChild? row11987Orientation.signs box11987_7_gram6_run0 0 0 0 7 (70838004121503) true = box11987_7_gram6_right := by decide +kernel

private def box11987_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram6_left.bind (run row11987Orientation.signs 3 0x548084704071))).map Grid.toRows)
private def box11987_7_gram7_run0 : Option (Grid 12) := box11987_7_gram7_run0Rows.map Grid.ofRows
private theorem box11987_7_gram7_run0_eq : (box11987_7_gram6_left.bind (run row11987Orientation.signs 3 0x548084704071)) = box11987_7_gram7_run0 := by decide +kernel

private theorem box11987_7_gram7_run : box11987_7_gram6_left.bind (run row11987Orientation.signs 3 0x548084704071) = box11987_7_gram7_run0 :=
  box11987_7_gram7_run0_eq

private def box11987_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram7_run0 0 0 0 5 (90177863805016) false).map Grid.toRows)
private def box11987_7_gram7_left : Option (Grid 12) := box11987_7_gram7_leftRows.map Grid.ofRows
private theorem box11987_7_gram7_left_eq : splitChild? row11987Orientation.signs box11987_7_gram7_run0 0 0 0 5 (90177863805016) false = box11987_7_gram7_left := by decide +kernel

private def box11987_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram7_run0 0 0 0 5 (90177863805016) true).map Grid.toRows)
private def box11987_7_gram7_right : Option (Grid 12) := box11987_7_gram7_rightRows.map Grid.ofRows
private theorem box11987_7_gram7_right_eq : splitChild? row11987Orientation.signs box11987_7_gram7_run0 0 0 0 5 (90177863805016) true = box11987_7_gram7_right := by decide +kernel

private def box11987_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram7_left.bind (run row11987Orientation.signs 1 0x7450))).map Grid.toRows)
private def box11987_7_gram8_run0 : Option (Grid 12) := box11987_7_gram8_run0Rows.map Grid.ofRows
private theorem box11987_7_gram8_run0_eq : (box11987_7_gram7_left.bind (run row11987Orientation.signs 1 0x7450)) = box11987_7_gram8_run0 := by decide +kernel

private theorem box11987_7_gram8_run : box11987_7_gram7_left.bind (run row11987Orientation.signs 1 0x7450) = box11987_7_gram8_run0 :=
  box11987_7_gram8_run0_eq

def box11987_7_gram8 : Tree 12 := .close 1 0x7450
private theorem box11987_7_gram8_checked : box11987_7_gram8.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box11987_7_gram8_run (by decide +kernel)

private def box11987_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram7_right.bind (run row11987Orientation.signs 19 0x741070b5b0754075b054407154a0b450a0b570b5b0a540a5a075b054a0b5b4a5a085b0545480))).map Grid.toRows)
private def box11987_7_gram9_run0 : Option (Grid 12) := box11987_7_gram9_run0Rows.map Grid.ofRows
private theorem box11987_7_gram9_run0_eq : (box11987_7_gram7_right.bind (run row11987Orientation.signs 19 0x741070b5b0754075b054407154a0b450a0b570b5b0a540a5a075b054a0b5b4a5a085b0545480)) = box11987_7_gram9_run0 := by decide +kernel

private theorem box11987_7_gram9_run : box11987_7_gram7_right.bind (run row11987Orientation.signs 19 0x741070b5b0754075b054407154a0b450a0b570b5b0a540a5a075b054a0b5b4a5a085b0545480) = box11987_7_gram9_run0 :=
  box11987_7_gram9_run0_eq

def box11987_7_gram9 : Tree 12 := .close 19 0x741070b5b0754075b054407154a0b450a0b570b5b0a540a5a075b054a0b5b4a5a085b0545480
private theorem box11987_7_gram9_checked : box11987_7_gram9.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box11987_7_gram9_run (by decide +kernel)

def box11987_7_gram7 : Tree 12 := .split 3 0x548084704071 0 5 (90177863805016) box11987_7_gram8 box11987_7_gram9
private theorem box11987_7_gram7_checked : box11987_7_gram7.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box11987_7_gram7_run box11987_7_gram7_left_eq box11987_7_gram7_right_eq box11987_7_gram8_checked box11987_7_gram9_checked

private def box11987_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram6_right.bind (run row11987Orientation.signs 4 0x4210407121707130))).map Grid.toRows)
private def box11987_7_gram10_run0 : Option (Grid 12) := box11987_7_gram10_run0Rows.map Grid.ofRows
private theorem box11987_7_gram10_run0_eq : (box11987_7_gram6_right.bind (run row11987Orientation.signs 4 0x4210407121707130)) = box11987_7_gram10_run0 := by decide +kernel

private theorem box11987_7_gram10_run : box11987_7_gram6_right.bind (run row11987Orientation.signs 4 0x4210407121707130) = box11987_7_gram10_run0 :=
  box11987_7_gram10_run0_eq

private def box11987_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram10_run0 0 0 0 5 (90177863805016) false).map Grid.toRows)
private def box11987_7_gram10_left : Option (Grid 12) := box11987_7_gram10_leftRows.map Grid.ofRows
private theorem box11987_7_gram10_left_eq : splitChild? row11987Orientation.signs box11987_7_gram10_run0 0 0 0 5 (90177863805016) false = box11987_7_gram10_left := by decide +kernel

private def box11987_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram10_run0 0 0 0 5 (90177863805016) true).map Grid.toRows)
private def box11987_7_gram10_right : Option (Grid 12) := box11987_7_gram10_rightRows.map Grid.ofRows
private theorem box11987_7_gram10_right_eq : splitChild? row11987Orientation.signs box11987_7_gram10_run0 0 0 0 5 (90177863805016) true = box11987_7_gram10_right := by decide +kernel

private def box11987_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram10_left.bind (run row11987Orientation.signs 1 0x4250))).map Grid.toRows)
private def box11987_7_gram11_run0 : Option (Grid 12) := box11987_7_gram11_run0Rows.map Grid.ofRows
private theorem box11987_7_gram11_run0_eq : (box11987_7_gram10_left.bind (run row11987Orientation.signs 1 0x4250)) = box11987_7_gram11_run0 := by decide +kernel

private theorem box11987_7_gram11_run : box11987_7_gram10_left.bind (run row11987Orientation.signs 1 0x4250) = box11987_7_gram11_run0 :=
  box11987_7_gram11_run0_eq

private def box11987_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram11_run0 0 0 0 7 (93488898500248) false).map Grid.toRows)
private def box11987_7_gram11_left : Option (Grid 12) := box11987_7_gram11_leftRows.map Grid.ofRows
private theorem box11987_7_gram11_left_eq : splitChild? row11987Orientation.signs box11987_7_gram11_run0 0 0 0 7 (93488898500248) false = box11987_7_gram11_left := by decide +kernel

private def box11987_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram11_run0 0 0 0 7 (93488898500248) true).map Grid.toRows)
private def box11987_7_gram11_right : Option (Grid 12) := box11987_7_gram11_rightRows.map Grid.ofRows
private theorem box11987_7_gram11_right_eq : splitChild? row11987Orientation.signs box11987_7_gram11_run0 0 0 0 7 (93488898500248) true = box11987_7_gram11_right := by decide +kernel

private def box11987_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram11_left.bind (run row11987Orientation.signs 11 0x70547452405242715480847054702170875072507130))).map Grid.toRows)
private def box11987_7_gram12_run0 : Option (Grid 12) := box11987_7_gram12_run0Rows.map Grid.ofRows
private theorem box11987_7_gram12_run0_eq : (box11987_7_gram11_left.bind (run row11987Orientation.signs 11 0x70547452405242715480847054702170875072507130)) = box11987_7_gram12_run0 := by decide +kernel

private theorem box11987_7_gram12_run : box11987_7_gram11_left.bind (run row11987Orientation.signs 11 0x70547452405242715480847054702170875072507130) = box11987_7_gram12_run0 :=
  box11987_7_gram12_run0_eq

def box11987_7_gram12 : Tree 12 := .close 11 0x70547452405242715480847054702170875072507130
private theorem box11987_7_gram12_checked : box11987_7_gram12.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box11987_7_gram12_run (by decide +kernel)

private def box11987_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram11_right.bind (run row11987Orientation.signs 10 0x517454a021304310a07460724071327051707130))).map Grid.toRows)
private def box11987_7_gram13_run0 : Option (Grid 12) := box11987_7_gram13_run0Rows.map Grid.ofRows
private theorem box11987_7_gram13_run0_eq : (box11987_7_gram11_right.bind (run row11987Orientation.signs 10 0x517454a021304310a07460724071327051707130)) = box11987_7_gram13_run0 := by decide +kernel

private theorem box11987_7_gram13_run : box11987_7_gram11_right.bind (run row11987Orientation.signs 10 0x517454a021304310a07460724071327051707130) = box11987_7_gram13_run0 :=
  box11987_7_gram13_run0_eq

private def box11987_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram13_run0 0 0 0 5 (78672653416310) false).map Grid.toRows)
private def box11987_7_gram13_left : Option (Grid 12) := box11987_7_gram13_leftRows.map Grid.ofRows
private theorem box11987_7_gram13_left_eq : splitChild? row11987Orientation.signs box11987_7_gram13_run0 0 0 0 5 (78672653416310) false = box11987_7_gram13_left := by decide +kernel

private def box11987_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram13_run0 0 0 0 5 (78672653416310) true).map Grid.toRows)
private def box11987_7_gram13_right : Option (Grid 12) := box11987_7_gram13_rightRows.map Grid.ofRows
private theorem box11987_7_gram13_right_eq : splitChild? row11987Orientation.signs box11987_7_gram13_run0 0 0 0 5 (78672653416310) true = box11987_7_gram13_right := by decide +kernel

private def box11987_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram13_left.bind (run row11987Orientation.signs 32 0x80b6b086b875b0758694607450748073875360b2647276b142717451405186b076b084a0547053705170b85087508450b2507250b15053407230713021306120512053103210b276a0b5a875b0755174b154b054705480736172407174a054a08750b450b150215087402130321076b5a0b5b0a5a0755174b054807354a084708750b4508450425021505120))).map Grid.toRows)
private def box11987_7_gram14_run0 : Option (Grid 12) := box11987_7_gram14_run0Rows.map Grid.ofRows
private theorem box11987_7_gram14_run0_eq : (box11987_7_gram13_left.bind (run row11987Orientation.signs 32 0x80b6b086b875b0758694607450748073875360b2647276b142717451405186b076b084a0547053705170b85087508450b2507250b15053407230713021306120512053103210b276a0b5a875b0755174b154b054705480736172407174a054a08750b450b150215087402130321076b5a0b5b0a5a0755174b054807354a084708750b4508450425021505120)) = box11987_7_gram14_run0 := by decide +kernel

private def box11987_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram14_run0.bind (run row11987Orientation.signs 32 0x80b6b086b875b0758694607450748073875360b2647276b142717451405186b076b084a0547053705170b85087508450b2507250b15053407230713021306120512053103210b276a0b5a875))).map Grid.toRows)
private def box11987_7_gram14_run32 : Option (Grid 12) := box11987_7_gram14_run32Rows.map Grid.ofRows
private theorem box11987_7_gram14_run32_eq : (box11987_7_gram14_run0.bind (run row11987Orientation.signs 32 0x80b6b086b875b0758694607450748073875360b2647276b142717451405186b076b084a0547053705170b85087508450b2507250b15053407230713021306120512053103210b276a0b5a875)) = box11987_7_gram14_run32 := by decide +kernel

private def box11987_7_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram14_run32.bind (run row11987Orientation.signs 6 0x80b6b086b875b07586946074))).map Grid.toRows)
private def box11987_7_gram14_run64 : Option (Grid 12) := box11987_7_gram14_run64Rows.map Grid.ofRows
private theorem box11987_7_gram14_run64_eq : (box11987_7_gram14_run32.bind (run row11987Orientation.signs 6 0x80b6b086b875b07586946074)) = box11987_7_gram14_run64 := by decide +kernel

private theorem box11987_7_gram14_run : box11987_7_gram13_left.bind (run row11987Orientation.signs 70 0x80b6b086b875b0758694607450748073875360b2647276b142717451405186b076b084a0547053705170b85087508450b2507250b15053407230713021306120512053103210b276a0b5a875b0755174b154b054705480736172407174a054a08750b450b150215087402130321076b5a0b5b0a5a0755174b054807354a084708750b4508450425021505120) = box11987_7_gram14_run64 :=
  run_from_eq row11987Orientation.signs 32 38 0x80b6b086b875b0758694607450748073875360b2647276b142717451405186b076b084a0547053705170b85087508450b2507250b15053407230713021306120512053103210b276a0b5a875b0755174b154b054705480736172407174a054a08750b450b150215087402130321076b5a0b5b0a5a0755174b054807354a084708750b4508450425021505120 box11987_7_gram14_run0_eq (run_from_eq row11987Orientation.signs 32 6 0x80b6b086b875b0758694607450748073875360b2647276b142717451405186b076b084a0547053705170b85087508450b2507250b15053407230713021306120512053103210b276a0b5a875 box11987_7_gram14_run32_eq (box11987_7_gram14_run64_eq))

def box11987_7_gram14 : Tree 12 := .close 70 0x80b6b086b875b0758694607450748073875360b2647276b142717451405186b076b084a0547053705170b85087508450b2507250b15053407230713021306120512053103210b276a0b5a875b0755174b154b054705480736172407174a054a08750b450b150215087402130321076b5a0b5b0a5a0755174b054807354a084708750b4508450425021505120
private theorem box11987_7_gram14_checked : box11987_7_gram14.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box11987_7_gram14_run (by decide +kernel)

private def box11987_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram13_right.bind (run row11987Orientation.signs 26 0x64205120427121303210b276215021303210b2857285517454a0b850825076b5b085a085b05482a380738750b450a25042502150))).map Grid.toRows)
private def box11987_7_gram15_run0 : Option (Grid 12) := box11987_7_gram15_run0Rows.map Grid.ofRows
private theorem box11987_7_gram15_run0_eq : (box11987_7_gram13_right.bind (run row11987Orientation.signs 26 0x64205120427121303210b276215021303210b2857285517454a0b850825076b5b085a085b05482a380738750b450a25042502150)) = box11987_7_gram15_run0 := by decide +kernel

private theorem box11987_7_gram15_run : box11987_7_gram13_right.bind (run row11987Orientation.signs 26 0x64205120427121303210b276215021303210b2857285517454a0b850825076b5b085a085b05482a380738750b450a25042502150) = box11987_7_gram15_run0 :=
  box11987_7_gram15_run0_eq

private def box11987_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram15_run0 0 0 0 7 (104814345689621) false).map Grid.toRows)
private def box11987_7_gram15_left : Option (Grid 12) := box11987_7_gram15_leftRows.map Grid.ofRows
private theorem box11987_7_gram15_left_eq : splitChild? row11987Orientation.signs box11987_7_gram15_run0 0 0 0 7 (104814345689621) false = box11987_7_gram15_left := by decide +kernel

private def box11987_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram15_run0 0 0 0 7 (104814345689621) true).map Grid.toRows)
private def box11987_7_gram15_right : Option (Grid 12) := box11987_7_gram15_rightRows.map Grid.ofRows
private theorem box11987_7_gram15_right_eq : splitChild? row11987Orientation.signs box11987_7_gram15_run0 0 0 0 7 (104814345689621) true = box11987_7_gram15_right := by decide +kernel

private def box11987_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram15_left.bind (run row11987Orientation.signs 32 0x21b6b17561745174b254b15476b2647261727642643276b15471b451745176b063b05470b370b17051707450b2504250b1507430612051204310b276b175b0755174b154b05476b263726172b0726072764242714071b4703270217072507130))).map Grid.toRows)
private def box11987_7_gram16_run0 : Option (Grid 12) := box11987_7_gram16_run0Rows.map Grid.ofRows
private theorem box11987_7_gram16_run0_eq : (box11987_7_gram15_left.bind (run row11987Orientation.signs 32 0x21b6b17561745174b254b15476b2647261727642643276b15471b451745176b063b05470b370b17051707450b2504250b1507430612051204310b276b175b0755174b154b05476b263726172b0726072764242714071b4703270217072507130)) = box11987_7_gram16_run0 := by decide +kernel

private def box11987_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram16_run0.bind (run row11987Orientation.signs 16 0x21b6b17561745174b254b15476b2647261727642643276b15471b451745176b0))).map Grid.toRows)
private def box11987_7_gram16_run32 : Option (Grid 12) := box11987_7_gram16_run32Rows.map Grid.ofRows
private theorem box11987_7_gram16_run32_eq : (box11987_7_gram16_run0.bind (run row11987Orientation.signs 16 0x21b6b17561745174b254b15476b2647261727642643276b15471b451745176b0)) = box11987_7_gram16_run32 := by decide +kernel

private theorem box11987_7_gram16_run : box11987_7_gram15_left.bind (run row11987Orientation.signs 48 0x21b6b17561745174b254b15476b2647261727642643276b15471b451745176b063b05470b370b17051707450b2504250b1507430612051204310b276b175b0755174b154b05476b263726172b0726072764242714071b4703270217072507130) = box11987_7_gram16_run32 :=
  run_from_eq row11987Orientation.signs 32 16 0x21b6b17561745174b254b15476b2647261727642643276b15471b451745176b063b05470b370b17051707450b2504250b1507430612051204310b276b175b0755174b154b05476b263726172b0726072764242714071b4703270217072507130 box11987_7_gram16_run0_eq (box11987_7_gram16_run32_eq)

def box11987_7_gram16 : Tree 12 := .close 48 0x21b6b17561745174b254b15476b2647261727642643276b15471b451745176b063b05470b370b17051707450b2504250b1507430612051204310b276b175b0755174b154b05476b263726172b0726072764242714071b4703270217072507130
private theorem box11987_7_gram16_checked : box11987_7_gram16.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box11987_7_gram16_run (by decide +kernel)

private def box11987_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram15_right.bind (run row11987Orientation.signs 32 0x70a4a094a074a9839062934240314370425032407430431054baa3b7b4a742b6b285b375938453746074924376b24271403184a04370b8508450425053407430213064204310321054bab4a7b276b2859384a074b05476b24271403184a054a0b4704370845082507430213043103210b285b875a875a07480736072403143702170875072307130))).map Grid.toRows)
private def box11987_7_gram17_run0 : Option (Grid 12) := box11987_7_gram17_run0Rows.map Grid.ofRows
private theorem box11987_7_gram17_run0_eq : (box11987_7_gram15_right.bind (run row11987Orientation.signs 32 0x70a4a094a074a9839062934240314370425032407430431054baa3b7b4a742b6b285b375938453746074924376b24271403184a04370b8508450425053407430213064204310321054bab4a7b276b2859384a074b05476b24271403184a054a0b4704370845082507430213043103210b285b875a875a07480736072403143702170875072307130)) = box11987_7_gram17_run0 := by decide +kernel

private def box11987_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram17_run0.bind (run row11987Orientation.signs 32 0x70a4a094a074a9839062934240314370425032407430431054baa3b7b4a742b6b285b375938453746074924376b24271403184a04370b85084504250534074302130642043103210))).map Grid.toRows)
private def box11987_7_gram17_run32 : Option (Grid 12) := box11987_7_gram17_run32Rows.map Grid.ofRows
private theorem box11987_7_gram17_run32_eq : (box11987_7_gram17_run0.bind (run row11987Orientation.signs 32 0x70a4a094a074a9839062934240314370425032407430431054baa3b7b4a742b6b285b375938453746074924376b24271403184a04370b85084504250534074302130642043103210)) = box11987_7_gram17_run32 := by decide +kernel

private def box11987_7_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram17_run32.bind (run row11987Orientation.signs 4 0x70a4a094a074a983))).map Grid.toRows)
private def box11987_7_gram17_run64 : Option (Grid 12) := box11987_7_gram17_run64Rows.map Grid.ofRows
private theorem box11987_7_gram17_run64_eq : (box11987_7_gram17_run32.bind (run row11987Orientation.signs 4 0x70a4a094a074a983)) = box11987_7_gram17_run64 := by decide +kernel

private theorem box11987_7_gram17_run : box11987_7_gram15_right.bind (run row11987Orientation.signs 68 0x70a4a094a074a9839062934240314370425032407430431054baa3b7b4a742b6b285b375938453746074924376b24271403184a04370b8508450425053407430213064204310321054bab4a7b276b2859384a074b05476b24271403184a054a0b4704370845082507430213043103210b285b875a875a07480736072403143702170875072307130) = box11987_7_gram17_run64 :=
  run_from_eq row11987Orientation.signs 32 36 0x70a4a094a074a9839062934240314370425032407430431054baa3b7b4a742b6b285b375938453746074924376b24271403184a04370b8508450425053407430213064204310321054bab4a7b276b2859384a074b05476b24271403184a054a0b4704370845082507430213043103210b285b875a875a07480736072403143702170875072307130 box11987_7_gram17_run0_eq (run_from_eq row11987Orientation.signs 32 4 0x70a4a094a074a9839062934240314370425032407430431054baa3b7b4a742b6b285b375938453746074924376b24271403184a04370b85084504250534074302130642043103210 box11987_7_gram17_run32_eq (box11987_7_gram17_run64_eq))

def box11987_7_gram17 : Tree 12 := .close 68 0x70a4a094a074a9839062934240314370425032407430431054baa3b7b4a742b6b285b375938453746074924376b24271403184a04370b8508450425053407430213064204310321054bab4a7b276b2859384a074b05476b24271403184a054a0b4704370845082507430213043103210b285b875a875a07480736072403143702170875072307130
private theorem box11987_7_gram17_checked : box11987_7_gram17.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box11987_7_gram17_run (by decide +kernel)

def box11987_7_gram15 : Tree 12 := .split 26 0x64205120427121303210b276215021303210b2857285517454a0b850825076b5b085a085b05482a380738750b450a25042502150 0 7 (104814345689621) box11987_7_gram16 box11987_7_gram17
private theorem box11987_7_gram15_checked : box11987_7_gram15.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box11987_7_gram15_run box11987_7_gram15_left_eq box11987_7_gram15_right_eq box11987_7_gram16_checked box11987_7_gram17_checked

def box11987_7_gram13 : Tree 12 := .split 10 0x517454a021304310a07460724071327051707130 0 5 (78672653416310) box11987_7_gram14 box11987_7_gram15
private theorem box11987_7_gram13_checked : box11987_7_gram13.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box11987_7_gram13_run box11987_7_gram13_left_eq box11987_7_gram13_right_eq box11987_7_gram14_checked box11987_7_gram15_checked

def box11987_7_gram11 : Tree 12 := .split 1 0x4250 0 7 (93488898500248) box11987_7_gram12 box11987_7_gram13
private theorem box11987_7_gram11_checked : box11987_7_gram11.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box11987_7_gram11_run box11987_7_gram11_left_eq box11987_7_gram11_right_eq box11987_7_gram12_checked box11987_7_gram13_checked

private def box11987_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram10_right.bind (run row11987Orientation.signs 3 0xb085a0858750))).map Grid.toRows)
private def box11987_7_gram18_run0 : Option (Grid 12) := box11987_7_gram18_run0Rows.map Grid.ofRows
private theorem box11987_7_gram18_run0_eq : (box11987_7_gram10_right.bind (run row11987Orientation.signs 3 0xb085a0858750)) = box11987_7_gram18_run0 := by decide +kernel

private theorem box11987_7_gram18_run : box11987_7_gram10_right.bind (run row11987Orientation.signs 3 0xb085a0858750) = box11987_7_gram18_run0 :=
  box11987_7_gram18_run0_eq

private def box11987_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram18_run0 0 0 0 7 (93488898500248) false).map Grid.toRows)
private def box11987_7_gram18_left : Option (Grid 12) := box11987_7_gram18_leftRows.map Grid.ofRows
private theorem box11987_7_gram18_left_eq : splitChild? row11987Orientation.signs box11987_7_gram18_run0 0 0 0 7 (93488898500248) false = box11987_7_gram18_left := by decide +kernel

private def box11987_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram18_run0 0 0 0 7 (93488898500248) true).map Grid.toRows)
private def box11987_7_gram18_right : Option (Grid 12) := box11987_7_gram18_rightRows.map Grid.ofRows
private theorem box11987_7_gram18_right_eq : splitChild? row11987Orientation.signs box11987_7_gram18_run0 0 0 0 7 (93488898500248) true = box11987_7_gram18_right := by decide +kernel

private def box11987_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram18_left.bind (run row11987Orientation.signs 12 0x8254b05454a0b470847043704310a0744271407121707130))).map Grid.toRows)
private def box11987_7_gram19_run0 : Option (Grid 12) := box11987_7_gram19_run0Rows.map Grid.ofRows
private theorem box11987_7_gram19_run0_eq : (box11987_7_gram18_left.bind (run row11987Orientation.signs 12 0x8254b05454a0b470847043704310a0744271407121707130)) = box11987_7_gram19_run0 := by decide +kernel

private theorem box11987_7_gram19_run : box11987_7_gram18_left.bind (run row11987Orientation.signs 12 0x8254b05454a0b470847043704310a0744271407121707130) = box11987_7_gram19_run0 :=
  box11987_7_gram19_run0_eq

private def box11987_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram19_run0 0 0 0 5 (101683074193722) false).map Grid.toRows)
private def box11987_7_gram19_left : Option (Grid 12) := box11987_7_gram19_leftRows.map Grid.ofRows
private theorem box11987_7_gram19_left_eq : splitChild? row11987Orientation.signs box11987_7_gram19_run0 0 0 0 5 (101683074193722) false = box11987_7_gram19_left := by decide +kernel

private def box11987_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram19_run0 0 0 0 5 (101683074193722) true).map Grid.toRows)
private def box11987_7_gram19_right : Option (Grid 12) := box11987_7_gram19_rightRows.map Grid.ofRows
private theorem box11987_7_gram19_right_eq : splitChild? row11987Orientation.signs box11987_7_gram19_run0 0 0 0 5 (101683074193722) true = box11987_7_gram19_right := by decide +kernel

private def box11987_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram19_left.bind (run row11987Orientation.signs 14 0x7054407170415470745071304075705474a054a0a0b5a075b05454a0))).map Grid.toRows)
private def box11987_7_gram20_run0 : Option (Grid 12) := box11987_7_gram20_run0Rows.map Grid.ofRows
private theorem box11987_7_gram20_run0_eq : (box11987_7_gram19_left.bind (run row11987Orientation.signs 14 0x7054407170415470745071304075705474a054a0a0b5a075b05454a0)) = box11987_7_gram20_run0 := by decide +kernel

private theorem box11987_7_gram20_run : box11987_7_gram19_left.bind (run row11987Orientation.signs 14 0x7054407170415470745071304075705474a054a0a0b5a075b05454a0) = box11987_7_gram20_run0 :=
  box11987_7_gram20_run0_eq

def box11987_7_gram20 : Tree 12 := .close 14 0x7054407170415470745071304075705474a054a0a0b5a075b05454a0
private theorem box11987_7_gram20_checked : box11987_7_gram20.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box11987_7_gram20_run (by decide +kernel)

private def box11987_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram19_right.bind (run row11987Orientation.signs 32 0x978397429342427121703240429892b6b98597859285728595803270b8508450825095a8b2a77285a8759384908480738450a250825087b5a0b590a4b054807354a0a980b85087b5a0b5a87590a4b054807354a0b850b45087b5b085a085b0545480b850))).map Grid.toRows)
private def box11987_7_gram21_run0 : Option (Grid 12) := box11987_7_gram21_run0Rows.map Grid.ofRows
private theorem box11987_7_gram21_run0_eq : (box11987_7_gram19_right.bind (run row11987Orientation.signs 32 0x978397429342427121703240429892b6b98597859285728595803270b8508450825095a8b2a77285a8759384908480738450a250825087b5a0b590a4b054807354a0a980b85087b5a0b5a87590a4b054807354a0b850b45087b5b085a085b0545480b850)) = box11987_7_gram21_run0 := by decide +kernel

private def box11987_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram21_run0.bind (run row11987Orientation.signs 18 0x978397429342427121703240429892b6b98597859285728595803270b8508450825095a8))).map Grid.toRows)
private def box11987_7_gram21_run32 : Option (Grid 12) := box11987_7_gram21_run32Rows.map Grid.ofRows
private theorem box11987_7_gram21_run32_eq : (box11987_7_gram21_run0.bind (run row11987Orientation.signs 18 0x978397429342427121703240429892b6b98597859285728595803270b8508450825095a8)) = box11987_7_gram21_run32 := by decide +kernel

private theorem box11987_7_gram21_run : box11987_7_gram19_right.bind (run row11987Orientation.signs 50 0x978397429342427121703240429892b6b98597859285728595803270b8508450825095a8b2a77285a8759384908480738450a250825087b5a0b590a4b054807354a0a980b85087b5a0b5a87590a4b054807354a0b850b45087b5b085a085b0545480b850) = box11987_7_gram21_run32 :=
  run_from_eq row11987Orientation.signs 32 18 0x978397429342427121703240429892b6b98597859285728595803270b8508450825095a8b2a77285a8759384908480738450a250825087b5a0b590a4b054807354a0a980b85087b5a0b5a87590a4b054807354a0b850b45087b5b085a085b0545480b850 box11987_7_gram21_run0_eq (box11987_7_gram21_run32_eq)

def box11987_7_gram21 : Tree 12 := .close 50 0x978397429342427121703240429892b6b98597859285728595803270b8508450825095a8b2a77285a8759384908480738450a250825087b5a0b590a4b054807354a0a980b85087b5a0b5a87590a4b054807354a0b850b45087b5b085a085b0545480b850
private theorem box11987_7_gram21_checked : box11987_7_gram21.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box11987_7_gram21_run (by decide +kernel)

def box11987_7_gram19 : Tree 12 := .split 12 0x8254b05454a0b470847043704310a0744271407121707130 0 5 (101683074193722) box11987_7_gram20 box11987_7_gram21
private theorem box11987_7_gram19_checked : box11987_7_gram19.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box11987_7_gram19_run box11987_7_gram19_left_eq box11987_7_gram19_right_eq box11987_7_gram20_checked box11987_7_gram21_checked

private def box11987_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram18_right.bind (run row11987Orientation.signs 12 0xb2764310b87590a4a0748273807340713270517087507130))).map Grid.toRows)
private def box11987_7_gram22_run0 : Option (Grid 12) := box11987_7_gram22_run0Rows.map Grid.ofRows
private theorem box11987_7_gram22_run0_eq : (box11987_7_gram18_right.bind (run row11987Orientation.signs 12 0xb2764310b87590a4a0748273807340713270517087507130)) = box11987_7_gram22_run0 := by decide +kernel

private theorem box11987_7_gram22_run : box11987_7_gram18_right.bind (run row11987Orientation.signs 12 0xb2764310b87590a4a0748273807340713270517087507130) = box11987_7_gram22_run0 :=
  box11987_7_gram22_run0_eq

private def box11987_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram22_run0 0 0 0 5 (101683074193722) false).map Grid.toRows)
private def box11987_7_gram22_left : Option (Grid 12) := box11987_7_gram22_leftRows.map Grid.ofRows
private theorem box11987_7_gram22_left_eq : splitChild? row11987Orientation.signs box11987_7_gram22_run0 0 0 0 5 (101683074193722) false = box11987_7_gram22_left := by decide +kernel

private def box11987_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram22_run0 0 0 0 5 (101683074193722) true).map Grid.toRows)
private def box11987_7_gram22_right : Option (Grid 12) := box11987_7_gram22_rightRows.map Grid.ofRows
private theorem box11987_7_gram22_right_eq : splitChild? row11987Orientation.signs box11987_7_gram22_run0 0 0 0 5 (101683074193722) true = box11987_7_gram22_right := by decide +kernel

private def box11987_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram22_left.bind (run row11987Orientation.signs 11 0xb2766120607476b2b2857285b075a250825021505130))).map Grid.toRows)
private def box11987_7_gram23_run0 : Option (Grid 12) := box11987_7_gram23_run0Rows.map Grid.ofRows
private theorem box11987_7_gram23_run0_eq : (box11987_7_gram22_left.bind (run row11987Orientation.signs 11 0xb2766120607476b2b2857285b075a250825021505130)) = box11987_7_gram23_run0 := by decide +kernel

private theorem box11987_7_gram23_run : box11987_7_gram22_left.bind (run row11987Orientation.signs 11 0xb2766120607476b2b2857285b075a250825021505130) = box11987_7_gram23_run0 :=
  box11987_7_gram23_run0_eq

private def box11987_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram23_run0 0 0 0 7 (104814345689621) false).map Grid.toRows)
private def box11987_7_gram23_left : Option (Grid 12) := box11987_7_gram23_leftRows.map Grid.ofRows
private theorem box11987_7_gram23_left_eq : splitChild? row11987Orientation.signs box11987_7_gram23_run0 0 0 0 7 (104814345689621) false = box11987_7_gram23_left := by decide +kernel

private def box11987_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_7_gram23_run0 0 0 0 7 (104814345689621) true).map Grid.toRows)
private def box11987_7_gram23_right : Option (Grid 12) := box11987_7_gram23_rightRows.map Grid.ofRows
private theorem box11987_7_gram23_right_eq : splitChild? row11987Orientation.signs box11987_7_gram23_run0 0 0 0 7 (104814345689621) true = box11987_7_gram23_right := by decide +kernel

private def box11987_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram23_left.bind (run row11987Orientation.signs 16 0x429892b6b9859243958093849084847043708450425090a44271407121707130))).map Grid.toRows)
private def box11987_7_gram24_run0 : Option (Grid 12) := box11987_7_gram24_run0Rows.map Grid.ofRows
private theorem box11987_7_gram24_run0_eq : (box11987_7_gram23_left.bind (run row11987Orientation.signs 16 0x429892b6b9859243958093849084847043708450425090a44271407121707130)) = box11987_7_gram24_run0 := by decide +kernel

private theorem box11987_7_gram24_run : box11987_7_gram23_left.bind (run row11987Orientation.signs 16 0x429892b6b9859243958093849084847043708450425090a44271407121707130) = box11987_7_gram24_run0 :=
  box11987_7_gram24_run0_eq

def box11987_7_gram24 : Tree 12 := .close 16 0x429892b6b9859243958093849084847043708450425090a44271407121707130
private theorem box11987_7_gram24_checked : box11987_7_gram24.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box11987_7_gram24_run (by decide +kernel)

private def box11987_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram23_right.bind (run row11987Orientation.signs 32 0x321032b621b6b186b285869463949384617476b261b2647263726172427186b084a06470b3704370b1708170845082504250743021304310b285b875b075a075b1a4807376b2a1724031b470437032702170875072307130))).map Grid.toRows)
private def box11987_7_gram25_run0 : Option (Grid 12) := box11987_7_gram25_run0Rows.map Grid.ofRows
private theorem box11987_7_gram25_run0_eq : (box11987_7_gram23_right.bind (run row11987Orientation.signs 32 0x321032b621b6b186b285869463949384617476b261b2647263726172427186b084a06470b3704370b1708170845082504250743021304310b285b875b075a075b1a4807376b2a1724031b470437032702170875072307130)) = box11987_7_gram25_run0 := by decide +kernel

private def box11987_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram25_run0.bind (run row11987Orientation.signs 12 0x321032b621b6b186b285869463949384617476b261b26472))).map Grid.toRows)
private def box11987_7_gram25_run32 : Option (Grid 12) := box11987_7_gram25_run32Rows.map Grid.ofRows
private theorem box11987_7_gram25_run32_eq : (box11987_7_gram25_run0.bind (run row11987Orientation.signs 12 0x321032b621b6b186b285869463949384617476b261b26472)) = box11987_7_gram25_run32 := by decide +kernel

private theorem box11987_7_gram25_run : box11987_7_gram23_right.bind (run row11987Orientation.signs 44 0x321032b621b6b186b285869463949384617476b261b2647263726172427186b084a06470b3704370b1708170845082504250743021304310b285b875b075a075b1a4807376b2a1724031b470437032702170875072307130) = box11987_7_gram25_run32 :=
  run_from_eq row11987Orientation.signs 32 12 0x321032b621b6b186b285869463949384617476b261b2647263726172427186b084a06470b3704370b1708170845082504250743021304310b285b875b075a075b1a4807376b2a1724031b470437032702170875072307130 box11987_7_gram25_run0_eq (box11987_7_gram25_run32_eq)

def box11987_7_gram25 : Tree 12 := .close 44 0x321032b621b6b186b285869463949384617476b261b2647263726172427186b084a06470b3704370b1708170845082504250743021304310b285b875b075a075b1a4807376b2a1724031b470437032702170875072307130
private theorem box11987_7_gram25_checked : box11987_7_gram25.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box11987_7_gram25_run (by decide +kernel)

def box11987_7_gram23 : Tree 12 := .split 11 0xb2766120607476b2b2857285b075a250825021505130 0 7 (104814345689621) box11987_7_gram24 box11987_7_gram25
private theorem box11987_7_gram23_checked : box11987_7_gram23.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box11987_7_gram23_run box11987_7_gram23_left_eq box11987_7_gram23_right_eq box11987_7_gram24_checked box11987_7_gram25_checked

private def box11987_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram22_right.bind (run row11987Orientation.signs 31 0x80949062927197a09780215051b792b672b690b6b2859184908460b2607284a0b170817084508250b130b2857285b085a085b875b075a075807387508250))).map Grid.toRows)
private def box11987_7_gram26_run0 : Option (Grid 12) := box11987_7_gram26_run0Rows.map Grid.ofRows
private theorem box11987_7_gram26_run0_eq : (box11987_7_gram22_right.bind (run row11987Orientation.signs 31 0x80949062927197a09780215051b792b672b690b6b2859184908460b2607284a0b170817084508250b130b2857285b085a085b875b075a075807387508250)) = box11987_7_gram26_run0 := by decide +kernel

private theorem box11987_7_gram26_run : box11987_7_gram22_right.bind (run row11987Orientation.signs 31 0x80949062927197a09780215051b792b672b690b6b2859184908460b2607284a0b170817084508250b130b2857285b085a085b875b075a075807387508250) = box11987_7_gram26_run0 :=
  box11987_7_gram26_run0_eq

def box11987_7_gram26 : Tree 12 := .close 31 0x80949062927197a09780215051b792b672b690b6b2859184908460b2607284a0b170817084508250b130b2857285b085a085b875b075a075807387508250
private theorem box11987_7_gram26_checked : box11987_7_gram26.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box11987_7_gram26_run (by decide +kernel)

def box11987_7_gram22 : Tree 12 := .split 12 0xb2764310b87590a4a0748273807340713270517087507130 0 5 (101683074193722) box11987_7_gram23 box11987_7_gram26
private theorem box11987_7_gram22_checked : box11987_7_gram22.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box11987_7_gram22_run box11987_7_gram22_left_eq box11987_7_gram22_right_eq box11987_7_gram23_checked box11987_7_gram26_checked

def box11987_7_gram18 : Tree 12 := .split 3 0xb085a0858750 0 7 (93488898500248) box11987_7_gram19 box11987_7_gram22
private theorem box11987_7_gram18_checked : box11987_7_gram18.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box11987_7_gram18_run box11987_7_gram18_left_eq box11987_7_gram18_right_eq box11987_7_gram19_checked box11987_7_gram22_checked

def box11987_7_gram10 : Tree 12 := .split 4 0x4210407121707130 0 5 (90177863805016) box11987_7_gram11 box11987_7_gram18
private theorem box11987_7_gram10_checked : box11987_7_gram10.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box11987_7_gram10_run box11987_7_gram10_left_eq box11987_7_gram10_right_eq box11987_7_gram11_checked box11987_7_gram18_checked

def box11987_7_gram6 : Tree 12 := .split 2 0xa085b075 0 7 (70838004121503) box11987_7_gram7 box11987_7_gram10
private theorem box11987_7_gram6_checked : box11987_7_gram6.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box11987_7_gram6_run box11987_7_gram6_left_eq box11987_7_gram6_right_eq box11987_7_gram7_checked box11987_7_gram10_checked

def box11987_7_gram2 : Tree 12 := .split 1 0x4071 0 5 (67167443027604) box11987_7_gram3 box11987_7_gram6
private theorem box11987_7_gram2_checked : box11987_7_gram2.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box11987_7_gram2_run box11987_7_gram2_left_eq box11987_7_gram2_right_eq box11987_7_gram3_checked box11987_7_gram6_checked

private def box11987_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram1_right.bind (run row11987Orientation.signs 32 0x746276b1427174307130213043103210b1a4a1746174704376b26472617242714031437021707430713021306420612043103210b4a7b2a7b276a27476b2b472a17270324271403143702170743071302130431042103210b2a7b276a27476b27032427140314370217074307130213043104210321070324031b470437021707130213043103210b27676b2703240712170713021303210703232702170713021303210b2767032217071302130321070323270217071302130b072703232706072703232707230))).map Grid.toRows)
private def box11987_7_gram27_run0 : Option (Grid 12) := box11987_7_gram27_run0Rows.map Grid.ofRows
private theorem box11987_7_gram27_run0_eq : (box11987_7_gram1_right.bind (run row11987Orientation.signs 32 0x746276b1427174307130213043103210b1a4a1746174704376b26472617242714031437021707430713021306420612043103210b4a7b2a7b276a27476b2b472a17270324271403143702170743071302130431042103210b2a7b276a27476b27032427140314370217074307130213043104210321070324031b470437021707130213043103210b27676b2703240712170713021303210703232702170713021303210b2767032217071302130321070323270217071302130b072703232706072703232707230)) = box11987_7_gram27_run0 := by decide +kernel

private def box11987_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram27_run0.bind (run row11987Orientation.signs 32 0x746276b1427174307130213043103210b1a4a1746174704376b26472617242714031437021707430713021306420612043103210b4a7b2a7b276a27476b2b472a17270324271403143702170743071302130431042103210b2a7b276a27476b27032427140314370217074307130213043104210321070324031b470437021707130213043103210))).map Grid.toRows)
private def box11987_7_gram27_run32 : Option (Grid 12) := box11987_7_gram27_run32Rows.map Grid.ofRows
private theorem box11987_7_gram27_run32_eq : (box11987_7_gram27_run0.bind (run row11987Orientation.signs 32 0x746276b1427174307130213043103210b1a4a1746174704376b26472617242714031437021707430713021306420612043103210b4a7b2a7b276a27476b2b472a17270324271403143702170743071302130431042103210b2a7b276a27476b27032427140314370217074307130213043104210321070324031b470437021707130213043103210)) = box11987_7_gram27_run32 := by decide +kernel

private def box11987_7_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram27_run32.bind (run row11987Orientation.signs 32 0x746276b1427174307130213043103210b1a4a1746174704376b26472617242714031437021707430713021306420612043103210b4a7b2a7b276a27476b2b472a172703242714031))).map Grid.toRows)
private def box11987_7_gram27_run64 : Option (Grid 12) := box11987_7_gram27_run64Rows.map Grid.ofRows
private theorem box11987_7_gram27_run64_eq : (box11987_7_gram27_run32.bind (run row11987Orientation.signs 32 0x746276b1427174307130213043103210b1a4a1746174704376b26472617242714031437021707430713021306420612043103210b4a7b2a7b276a27476b2b472a172703242714031)) = box11987_7_gram27_run64 := by decide +kernel

private def box11987_7_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_7_gram27_run64.bind (run row11987Orientation.signs 4 0x746276b142717430))).map Grid.toRows)
private def box11987_7_gram27_run96 : Option (Grid 12) := box11987_7_gram27_run96Rows.map Grid.ofRows
private theorem box11987_7_gram27_run96_eq : (box11987_7_gram27_run64.bind (run row11987Orientation.signs 4 0x746276b142717430)) = box11987_7_gram27_run96 := by decide +kernel

private theorem box11987_7_gram27_run : box11987_7_gram1_right.bind (run row11987Orientation.signs 100 0x746276b1427174307130213043103210b1a4a1746174704376b26472617242714031437021707430713021306420612043103210b4a7b2a7b276a27476b2b472a17270324271403143702170743071302130431042103210b2a7b276a27476b27032427140314370217074307130213043104210321070324031b470437021707130213043103210b27676b2703240712170713021303210703232702170713021303210b2767032217071302130321070323270217071302130b072703232706072703232707230) = box11987_7_gram27_run96 :=
  run_from_eq row11987Orientation.signs 32 68 0x746276b1427174307130213043103210b1a4a1746174704376b26472617242714031437021707430713021306420612043103210b4a7b2a7b276a27476b2b472a17270324271403143702170743071302130431042103210b2a7b276a27476b27032427140314370217074307130213043104210321070324031b470437021707130213043103210b27676b2703240712170713021303210703232702170713021303210b2767032217071302130321070323270217071302130b072703232706072703232707230 box11987_7_gram27_run0_eq (run_from_eq row11987Orientation.signs 32 36 0x746276b1427174307130213043103210b1a4a1746174704376b26472617242714031437021707430713021306420612043103210b4a7b2a7b276a27476b2b472a17270324271403143702170743071302130431042103210b2a7b276a27476b27032427140314370217074307130213043104210321070324031b470437021707130213043103210 box11987_7_gram27_run32_eq (run_from_eq row11987Orientation.signs 32 4 0x746276b1427174307130213043103210b1a4a1746174704376b26472617242714031437021707430713021306420612043103210b4a7b2a7b276a27476b2b472a172703242714031 box11987_7_gram27_run64_eq (box11987_7_gram27_run96_eq)))

def box11987_7_gram27 : Tree 12 := .close 100 0x746276b1427174307130213043103210b1a4a1746174704376b26472617242714031437021707430713021306420612043103210b4a7b2a7b276a27476b2b472a17270324271403143702170743071302130431042103210b2a7b276a27476b27032427140314370217074307130213043104210321070324031b470437021707130213043103210b27676b2703240712170713021303210703232702170713021303210b2767032217071302130321070323270217071302130b072703232706072703232707230
private theorem box11987_7_gram27_checked : box11987_7_gram27.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box11987_7_gram27_run (by decide +kernel)

def box11987_7_gram1 : Tree 12 := .split 0 0x0 0 7 (116139792878994) box11987_7_gram2 box11987_7_gram27
theorem box11987_7_gram1_checked : box11987_7_gram1.checkToFrom row11987Orientation.signs (fun _ => false) box11987_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11987_7_gram1_run box11987_7_gram1_left_eq box11987_7_gram1_right_eq box11987_7_gram2_checked box11987_7_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
