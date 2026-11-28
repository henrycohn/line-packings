module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box07.Bounds

/-! # Gram checks for row 12134 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram43_left.bind (run row12134Orientation.signs 2 0xb4a997a4))).map Grid.toRows)
private def box12134_7_gram44_run0 : Option (Grid 12) := box12134_7_gram44_run0Rows.map Grid.ofRows
private theorem box12134_7_gram44_run0_eq : (box12134_7_gram43_left.bind (run row12134Orientation.signs 2 0xb4a997a4)) = box12134_7_gram44_run0 := by decide +kernel

private theorem box12134_7_gram44_run : box12134_7_gram43_left.bind (run row12134Orientation.signs 2 0xb4a997a4) = box12134_7_gram44_run0 :=
  box12134_7_gram44_run0_eq

private def box12134_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram44_run0 0 0 3 9 (67545793703079) false).map Grid.toRows)
private def box12134_7_gram44_left : Option (Grid 12) := box12134_7_gram44_leftRows.map Grid.ofRows
private theorem box12134_7_gram44_left_eq : splitChild? row12134Orientation.signs box12134_7_gram44_run0 0 0 3 9 (67545793703079) false = box12134_7_gram44_left := by decide +kernel

private def box12134_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram44_run0 0 0 3 9 (67545793703079) true).map Grid.toRows)
private def box12134_7_gram44_right : Option (Grid 12) := box12134_7_gram44_rightRows.map Grid.ofRows
private theorem box12134_7_gram44_right_eq : splitChild? row12134Orientation.signs box12134_7_gram44_run0 0 0 3 9 (67545793703079) true = box12134_7_gram44_right := by decide +kernel

private def box12134_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram44_left.bind (run row12134Orientation.signs 1 0xb398))).map Grid.toRows)
private def box12134_7_gram45_run0 : Option (Grid 12) := box12134_7_gram45_run0Rows.map Grid.ofRows
private theorem box12134_7_gram45_run0_eq : (box12134_7_gram44_left.bind (run row12134Orientation.signs 1 0xb398)) = box12134_7_gram45_run0 := by decide +kernel

private theorem box12134_7_gram45_run : box12134_7_gram44_left.bind (run row12134Orientation.signs 1 0xb398) = box12134_7_gram45_run0 :=
  box12134_7_gram45_run0_eq

private def box12134_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram45_run0 0 0 3 10 (-67545793703079) false).map Grid.toRows)
private def box12134_7_gram45_left : Option (Grid 12) := box12134_7_gram45_leftRows.map Grid.ofRows
private theorem box12134_7_gram45_left_eq : splitChild? row12134Orientation.signs box12134_7_gram45_run0 0 0 3 10 (-67545793703079) false = box12134_7_gram45_left := by decide +kernel

private def box12134_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram45_run0 0 0 3 10 (-67545793703079) true).map Grid.toRows)
private def box12134_7_gram45_right : Option (Grid 12) := box12134_7_gram45_rightRows.map Grid.ofRows
private theorem box12134_7_gram45_right_eq : splitChild? row12134Orientation.signs box12134_7_gram45_run0 0 0 3 10 (-67545793703079) true = box12134_7_gram45_right := by decide +kernel

private def box12134_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram45_left.bind (run row12134Orientation.signs 13 0xb3944031431040314310403143109783403143b9b3a787a3a893))).map Grid.toRows)
private def box12134_7_gram46_run0 : Option (Grid 12) := box12134_7_gram46_run0Rows.map Grid.ofRows
private theorem box12134_7_gram46_run0_eq : (box12134_7_gram45_left.bind (run row12134Orientation.signs 13 0xb3944031431040314310403143109783403143b9b3a787a3a893)) = box12134_7_gram46_run0 := by decide +kernel

private theorem box12134_7_gram46_run : box12134_7_gram45_left.bind (run row12134Orientation.signs 13 0xb3944031431040314310403143109783403143b9b3a787a3a893) = box12134_7_gram46_run0 :=
  box12134_7_gram46_run0_eq

private def box12134_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram46_run0 0 0 9 10 (67545793703079) false).map Grid.toRows)
private def box12134_7_gram46_left : Option (Grid 12) := box12134_7_gram46_leftRows.map Grid.ofRows
private theorem box12134_7_gram46_left_eq : splitChild? row12134Orientation.signs box12134_7_gram46_run0 0 0 9 10 (67545793703079) false = box12134_7_gram46_left := by decide +kernel

private def box12134_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram46_run0 0 0 9 10 (67545793703079) true).map Grid.toRows)
private def box12134_7_gram46_right : Option (Grid 12) := box12134_7_gram46_rightRows.map Grid.ofRows
private theorem box12134_7_gram46_right_eq : splitChild? row12134Orientation.signs box12134_7_gram46_run0 0 0 9 10 (67545793703079) true = box12134_7_gram46_right := by decide +kernel

private def box12134_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram46_left.bind (run row12134Orientation.signs 12 0xa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b497a3b4a997a4))).map Grid.toRows)
private def box12134_7_gram47_run0 : Option (Grid 12) := box12134_7_gram47_run0Rows.map Grid.ofRows
private theorem box12134_7_gram47_run0_eq : (box12134_7_gram46_left.bind (run row12134Orientation.signs 12 0xa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b497a3b4a997a4)) = box12134_7_gram47_run0 := by decide +kernel

private theorem box12134_7_gram47_run : box12134_7_gram46_left.bind (run row12134Orientation.signs 12 0xa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b497a3b4a997a4) = box12134_7_gram47_run0 :=
  box12134_7_gram47_run0_eq

def box12134_7_gram47 : Tree 12 := .close 12 0xa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b497a3b4a997a4
private theorem box12134_7_gram47_checked : box12134_7_gram47.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram46_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram47_run (by decide +kernel)

private def box12134_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram46_right.bind (run row12134Orientation.signs 19 0xb3a7b7949783874093ba84b9a3b9b4a9b3a9b894a9b3849384b9b3a9b39487a3a893b4934310))).map Grid.toRows)
private def box12134_7_gram48_run0 : Option (Grid 12) := box12134_7_gram48_run0Rows.map Grid.ofRows
private theorem box12134_7_gram48_run0_eq : (box12134_7_gram46_right.bind (run row12134Orientation.signs 19 0xb3a7b7949783874093ba84b9a3b9b4a9b3a9b894a9b3849384b9b3a9b39487a3a893b4934310)) = box12134_7_gram48_run0 := by decide +kernel

private theorem box12134_7_gram48_run : box12134_7_gram46_right.bind (run row12134Orientation.signs 19 0xb3a7b7949783874093ba84b9a3b9b4a9b3a9b894a9b3849384b9b3a9b39487a3a893b4934310) = box12134_7_gram48_run0 :=
  box12134_7_gram48_run0_eq

def box12134_7_gram48 : Tree 12 := .close 19 0xb3a7b7949783874093ba84b9a3b9b4a9b3a9b894a9b3849384b9b3a9b39487a3a893b4934310
private theorem box12134_7_gram48_checked : box12134_7_gram48.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram48_run (by decide +kernel)

def box12134_7_gram46 : Tree 12 := .split 13 0xb3944031431040314310403143109783403143b9b3a787a3a893 9 10 (67545793703079) box12134_7_gram47 box12134_7_gram48
private theorem box12134_7_gram46_checked : box12134_7_gram46.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram45_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram46_run box12134_7_gram46_left_eq box12134_7_gram46_right_eq box12134_7_gram47_checked box12134_7_gram48_checked

private def box12134_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram45_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_7_gram49_run0 : Option (Grid 12) := box12134_7_gram49_run0Rows.map Grid.ofRows
private theorem box12134_7_gram49_run0_eq : (box12134_7_gram45_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_7_gram49_run0 := by decide +kernel

private theorem box12134_7_gram49_run : box12134_7_gram45_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_7_gram49_run0 :=
  box12134_7_gram49_run0_eq

private def box12134_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram49_run0 0 0 9 10 (67545793703079) false).map Grid.toRows)
private def box12134_7_gram49_left : Option (Grid 12) := box12134_7_gram49_leftRows.map Grid.ofRows
private theorem box12134_7_gram49_left_eq : splitChild? row12134Orientation.signs box12134_7_gram49_run0 0 0 9 10 (67545793703079) false = box12134_7_gram49_left := by decide +kernel

private def box12134_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram49_run0 0 0 9 10 (67545793703079) true).map Grid.toRows)
private def box12134_7_gram49_right : Option (Grid 12) := box12134_7_gram49_rightRows.map Grid.ofRows
private theorem box12134_7_gram49_right_eq : splitChild? row12134Orientation.signs box12134_7_gram49_run0 0 0 9 10 (67545793703079) true = box12134_7_gram49_right := by decide +kernel

private def box12134_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram49_left.bind (run row12134Orientation.signs 32 0xb076b08470846074b75380437043403184b964b953a8b3985398439896b5b894a89495a384b9b8a984a995b853a8a9b4b894a894b7a3a893849384b9b4a9b3a943a94398a9b4b89484b9b4a9a9b4b89484b9b4a9a9b4b8948493b08343ba84b9b4a9b3a943a9a9b4b894b394849384b9b4a943a9))).map Grid.toRows)
private def box12134_7_gram50_run0 : Option (Grid 12) := box12134_7_gram50_run0Rows.map Grid.ofRows
private theorem box12134_7_gram50_run0_eq : (box12134_7_gram49_left.bind (run row12134Orientation.signs 32 0xb076b08470846074b75380437043403184b964b953a8b3985398439896b5b894a89495a384b9b8a984a995b853a8a9b4b894a894b7a3a893849384b9b4a9b3a943a94398a9b4b89484b9b4a9a9b4b89484b9b4a9a9b4b8948493b08343ba84b9b4a9b3a943a9a9b4b894b394849384b9b4a943a9)) = box12134_7_gram50_run0 := by decide +kernel

private def box12134_7_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram50_run0.bind (run row12134Orientation.signs 26 0xb076b08470846074b75380437043403184b964b953a8b3985398439896b5b894a89495a384b9b8a984a995b853a8a9b4b894a894))).map Grid.toRows)
private def box12134_7_gram50_run32 : Option (Grid 12) := box12134_7_gram50_run32Rows.map Grid.ofRows
private theorem box12134_7_gram50_run32_eq : (box12134_7_gram50_run0.bind (run row12134Orientation.signs 26 0xb076b08470846074b75380437043403184b964b953a8b3985398439896b5b894a89495a384b9b8a984a995b853a8a9b4b894a894)) = box12134_7_gram50_run32 := by decide +kernel

private theorem box12134_7_gram50_run : box12134_7_gram49_left.bind (run row12134Orientation.signs 58 0xb076b08470846074b75380437043403184b964b953a8b3985398439896b5b894a89495a384b9b8a984a995b853a8a9b4b894a894b7a3a893849384b9b4a9b3a943a94398a9b4b89484b9b4a9a9b4b89484b9b4a9a9b4b8948493b08343ba84b9b4a9b3a943a9a9b4b894b394849384b9b4a943a9) = box12134_7_gram50_run32 :=
  run_from_eq row12134Orientation.signs 32 26 0xb076b08470846074b75380437043403184b964b953a8b3985398439896b5b894a89495a384b9b8a984a995b853a8a9b4b894a894b7a3a893849384b9b4a9b3a943a94398a9b4b89484b9b4a9a9b4b89484b9b4a9a9b4b8948493b08343ba84b9b4a9b3a943a9a9b4b894b394849384b9b4a943a9 box12134_7_gram50_run0_eq (box12134_7_gram50_run32_eq)

def box12134_7_gram50 : Tree 12 := .close 58 0xb076b08470846074b75380437043403184b964b953a8b3985398439896b5b894a89495a384b9b8a984a995b853a8a9b4b894a894b7a3a893849384b9b4a9b3a943a94398a9b4b89484b9b4a9a9b4b89484b9b4a9a9b4b8948493b08343ba84b9b4a9b3a943a9a9b4b894b394849384b9b4a943a9
private theorem box12134_7_gram50_checked : box12134_7_gram50.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram49_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram50_run (by decide +kernel)

private def box12134_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram49_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_7_gram51_run0 : Option (Grid 12) := box12134_7_gram51_run0Rows.map Grid.ofRows
private theorem box12134_7_gram51_run0_eq : (box12134_7_gram49_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_7_gram51_run0 := by decide +kernel

private theorem box12134_7_gram51_run : box12134_7_gram49_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_7_gram51_run0 :=
  box12134_7_gram51_run0_eq

private def box12134_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram51_run0 0 0 3 9 (44346197587929) false).map Grid.toRows)
private def box12134_7_gram51_left : Option (Grid 12) := box12134_7_gram51_leftRows.map Grid.ofRows
private theorem box12134_7_gram51_left_eq : splitChild? row12134Orientation.signs box12134_7_gram51_run0 0 0 3 9 (44346197587929) false = box12134_7_gram51_left := by decide +kernel

private def box12134_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram51_run0 0 0 3 9 (44346197587929) true).map Grid.toRows)
private def box12134_7_gram51_right : Option (Grid 12) := box12134_7_gram51_rightRows.map Grid.ofRows
private theorem box12134_7_gram51_right_eq : splitChild? row12134Orientation.signs box12134_7_gram51_run0 0 0 3 9 (44346197587929) true = box12134_7_gram51_right := by decide +kernel

private def box12134_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram51_left.bind (run row12134Orientation.signs 32 0x973272b19271972132b0217097ba32b7b276b07672a5b275a2756075b7657583718397438743814370439280874097ba53ba84b953984398b1a491a4b894b394b084b7a3b4938493a183814390437043403184b995b84398b894b394b493849384b94398b894b394b493849384b94398b493431084b9b8a3b493b09340314310b3a9b394403143b9439887a3a89381939083))).map Grid.toRows)
private def box12134_7_gram52_run0 : Option (Grid 12) := box12134_7_gram52_run0Rows.map Grid.ofRows
private theorem box12134_7_gram52_run0_eq : (box12134_7_gram51_left.bind (run row12134Orientation.signs 32 0x973272b19271972132b0217097ba32b7b276b07672a5b275a2756075b7657583718397438743814370439280874097ba53ba84b953984398b1a491a4b894b394b084b7a3b4938493a183814390437043403184b995b84398b894b394b493849384b94398b894b394b493849384b94398b493431084b9b8a3b493b09340314310b3a9b394403143b9439887a3a89381939083)) = box12134_7_gram52_run0 := by decide +kernel

private def box12134_7_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram52_run0.bind (run row12134Orientation.signs 32 0x973272b19271972132b0217097ba32b7b276b07672a5b275a2756075b7657583718397438743814370439280874097ba53ba84b953984398b1a491a4b894b394b084b7a3b4938493a1838143904370434031))).map Grid.toRows)
private def box12134_7_gram52_run32 : Option (Grid 12) := box12134_7_gram52_run32Rows.map Grid.ofRows
private theorem box12134_7_gram52_run32_eq : (box12134_7_gram52_run0.bind (run row12134Orientation.signs 32 0x973272b19271972132b0217097ba32b7b276b07672a5b275a2756075b7657583718397438743814370439280874097ba53ba84b953984398b1a491a4b894b394b084b7a3b4938493a1838143904370434031)) = box12134_7_gram52_run32 := by decide +kernel

private def box12134_7_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram52_run32.bind (run row12134Orientation.signs 9 0x973272b19271972132b0217097ba32b7b276))).map Grid.toRows)
private def box12134_7_gram52_run64 : Option (Grid 12) := box12134_7_gram52_run64Rows.map Grid.ofRows
private theorem box12134_7_gram52_run64_eq : (box12134_7_gram52_run32.bind (run row12134Orientation.signs 9 0x973272b19271972132b0217097ba32b7b276)) = box12134_7_gram52_run64 := by decide +kernel

private theorem box12134_7_gram52_run : box12134_7_gram51_left.bind (run row12134Orientation.signs 73 0x973272b19271972132b0217097ba32b7b276b07672a5b275a2756075b7657583718397438743814370439280874097ba53ba84b953984398b1a491a4b894b394b084b7a3b4938493a183814390437043403184b995b84398b894b394b493849384b94398b894b394b493849384b94398b493431084b9b8a3b493b09340314310b3a9b394403143b9439887a3a89381939083) = box12134_7_gram52_run64 :=
  run_from_eq row12134Orientation.signs 32 41 0x973272b19271972132b0217097ba32b7b276b07672a5b275a2756075b7657583718397438743814370439280874097ba53ba84b953984398b1a491a4b894b394b084b7a3b4938493a183814390437043403184b995b84398b894b394b493849384b94398b894b394b493849384b94398b493431084b9b8a3b493b09340314310b3a9b394403143b9439887a3a89381939083 box12134_7_gram52_run0_eq (run_from_eq row12134Orientation.signs 32 9 0x973272b19271972132b0217097ba32b7b276b07672a5b275a2756075b7657583718397438743814370439280874097ba53ba84b953984398b1a491a4b894b394b084b7a3b4938493a1838143904370434031 box12134_7_gram52_run32_eq (box12134_7_gram52_run64_eq))

def box12134_7_gram52 : Tree 12 := .close 73 0x973272b19271972132b0217097ba32b7b276b07672a5b275a2756075b7657583718397438743814370439280874097ba53ba84b953984398b1a491a4b894b394b084b7a3b4938493a183814390437043403184b995b84398b894b394b493849384b94398b894b394b493849384b94398b493431084b9b8a3b493b09340314310b3a9b394403143b9439887a3a89381939083
private theorem box12134_7_gram52_checked : box12134_7_gram52.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram51_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram52_run (by decide +kernel)

private def box12134_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram51_right.bind (run row12134Orientation.signs 7 0x403143bab3a9b3944310403143a9))).map Grid.toRows)
private def box12134_7_gram53_run0 : Option (Grid 12) := box12134_7_gram53_run0Rows.map Grid.ofRows
private theorem box12134_7_gram53_run0_eq : (box12134_7_gram51_right.bind (run row12134Orientation.signs 7 0x403143bab3a9b3944310403143a9)) = box12134_7_gram53_run0 := by decide +kernel

private theorem box12134_7_gram53_run : box12134_7_gram51_right.bind (run row12134Orientation.signs 7 0x403143bab3a9b3944310403143a9) = box12134_7_gram53_run0 :=
  box12134_7_gram53_run0_eq

private def box12134_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram53_run0 0 0 3 10 (-44346197587930) false).map Grid.toRows)
private def box12134_7_gram53_left : Option (Grid 12) := box12134_7_gram53_leftRows.map Grid.ofRows
private theorem box12134_7_gram53_left_eq : splitChild? row12134Orientation.signs box12134_7_gram53_run0 0 0 3 10 (-44346197587930) false = box12134_7_gram53_left := by decide +kernel

private def box12134_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram53_run0 0 0 3 10 (-44346197587930) true).map Grid.toRows)
private def box12134_7_gram53_right : Option (Grid 12) := box12134_7_gram53_rightRows.map Grid.ofRows
private theorem box12134_7_gram53_right_eq : splitChild? row12134Orientation.signs box12134_7_gram53_run0 0 0 3 10 (-44346197587930) true = box12134_7_gram53_right := by decide +kernel

private def box12134_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram53_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3))).map Grid.toRows)
private def box12134_7_gram54_run0 : Option (Grid 12) := box12134_7_gram54_run0Rows.map Grid.ofRows
private theorem box12134_7_gram54_run0_eq : (box12134_7_gram53_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3)) = box12134_7_gram54_run0 := by decide +kernel

private theorem box12134_7_gram54_run : box12134_7_gram53_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3) = box12134_7_gram54_run0 :=
  box12134_7_gram54_run0_eq

def box12134_7_gram54 : Tree 12 := .close 3 0xa3b9b3a7b7a3
private theorem box12134_7_gram54_checked : box12134_7_gram54.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram53_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram54_run (by decide +kernel)

private def box12134_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram53_right.bind (run row12134Orientation.signs 32 0x7210219772b670b6b0766074b054605454a3704365b2b271403154a02170b130431053ba43ba64b953985098b3a7b276b07696b572a5b1a4b0a490a4b394a394b7a3b4a37593a1937193a073a9439743a043704340319580431097ba53ba95b8539891a490a4b894b394b7a3b4a38493a193a943a043a0414031431084b995b891a4b4a3a193978391434031431043bab3a7b8a387a340314310))).map Grid.toRows)
private def box12134_7_gram55_run0 : Option (Grid 12) := box12134_7_gram55_run0Rows.map Grid.ofRows
private theorem box12134_7_gram55_run0_eq : (box12134_7_gram53_right.bind (run row12134Orientation.signs 32 0x7210219772b670b6b0766074b054605454a3704365b2b271403154a02170b130431053ba43ba64b953985098b3a7b276b07696b572a5b1a4b0a490a4b394a394b7a3b4a37593a1937193a073a9439743a043704340319580431097ba53ba95b8539891a490a4b894b394b7a3b4a38493a193a943a043a0414031431084b995b891a4b4a3a193978391434031431043bab3a7b8a387a340314310)) = box12134_7_gram55_run0 := by decide +kernel

private def box12134_7_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram55_run0.bind (run row12134Orientation.signs 32 0x7210219772b670b6b0766074b054605454a3704365b2b271403154a02170b130431053ba43ba64b953985098b3a7b276b07696b572a5b1a4b0a490a4b394a394b7a3b4a37593a1937193a073a9439743a0437043403195804310))).map Grid.toRows)
private def box12134_7_gram55_run32 : Option (Grid 12) := box12134_7_gram55_run32Rows.map Grid.ofRows
private theorem box12134_7_gram55_run32_eq : (box12134_7_gram55_run0.bind (run row12134Orientation.signs 32 0x7210219772b670b6b0766074b054605454a3704365b2b271403154a02170b130431053ba43ba64b953985098b3a7b276b07696b572a5b1a4b0a490a4b394a394b7a3b4a37593a1937193a073a9439743a0437043403195804310)) = box12134_7_gram55_run32 := by decide +kernel

private def box12134_7_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram55_run32.bind (run row12134Orientation.signs 13 0x7210219772b670b6b0766074b054605454a3704365b2b2714031))).map Grid.toRows)
private def box12134_7_gram55_run64 : Option (Grid 12) := box12134_7_gram55_run64Rows.map Grid.ofRows
private theorem box12134_7_gram55_run64_eq : (box12134_7_gram55_run32.bind (run row12134Orientation.signs 13 0x7210219772b670b6b0766074b054605454a3704365b2b2714031)) = box12134_7_gram55_run64 := by decide +kernel

private theorem box12134_7_gram55_run : box12134_7_gram53_right.bind (run row12134Orientation.signs 77 0x7210219772b670b6b0766074b054605454a3704365b2b271403154a02170b130431053ba43ba64b953985098b3a7b276b07696b572a5b1a4b0a490a4b394a394b7a3b4a37593a1937193a073a9439743a043704340319580431097ba53ba95b8539891a490a4b894b394b7a3b4a38493a193a943a043a0414031431084b995b891a4b4a3a193978391434031431043bab3a7b8a387a340314310) = box12134_7_gram55_run64 :=
  run_from_eq row12134Orientation.signs 32 45 0x7210219772b670b6b0766074b054605454a3704365b2b271403154a02170b130431053ba43ba64b953985098b3a7b276b07696b572a5b1a4b0a490a4b394a394b7a3b4a37593a1937193a073a9439743a043704340319580431097ba53ba95b8539891a490a4b894b394b7a3b4a38493a193a943a043a0414031431084b995b891a4b4a3a193978391434031431043bab3a7b8a387a340314310 box12134_7_gram55_run0_eq (run_from_eq row12134Orientation.signs 32 13 0x7210219772b670b6b0766074b054605454a3704365b2b271403154a02170b130431053ba43ba64b953985098b3a7b276b07696b572a5b1a4b0a490a4b394a394b7a3b4a37593a1937193a073a9439743a0437043403195804310 box12134_7_gram55_run32_eq (box12134_7_gram55_run64_eq))

def box12134_7_gram55 : Tree 12 := .close 77 0x7210219772b670b6b0766074b054605454a3704365b2b271403154a02170b130431053ba43ba64b953985098b3a7b276b07696b572a5b1a4b0a490a4b394a394b7a3b4a37593a1937193a073a9439743a043704340319580431097ba53ba95b8539891a490a4b894b394b7a3b4a38493a193a943a043a0414031431084b995b891a4b4a3a193978391434031431043bab3a7b8a387a340314310
private theorem box12134_7_gram55_checked : box12134_7_gram55.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram53_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram55_run (by decide +kernel)

def box12134_7_gram53 : Tree 12 := .split 7 0x403143bab3a9b3944310403143a9 3 10 (-44346197587930) box12134_7_gram54 box12134_7_gram55
private theorem box12134_7_gram53_checked : box12134_7_gram53.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram51_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram53_run box12134_7_gram53_left_eq box12134_7_gram53_right_eq box12134_7_gram54_checked box12134_7_gram55_checked

def box12134_7_gram51 : Tree 12 := .split 2 0x84b9b4a9 3 9 (44346197587929) box12134_7_gram52 box12134_7_gram53
private theorem box12134_7_gram51_checked : box12134_7_gram51.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram49_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram51_run box12134_7_gram51_left_eq box12134_7_gram51_right_eq box12134_7_gram52_checked box12134_7_gram53_checked

def box12134_7_gram49 : Tree 12 := .split 1 0xb3a7 9 10 (67545793703079) box12134_7_gram50 box12134_7_gram51
private theorem box12134_7_gram49_checked : box12134_7_gram49.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram45_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram49_run box12134_7_gram49_left_eq box12134_7_gram49_right_eq box12134_7_gram50_checked box12134_7_gram51_checked

def box12134_7_gram45 : Tree 12 := .split 1 0xb398 3 10 (-67545793703079) box12134_7_gram46 box12134_7_gram49
private theorem box12134_7_gram45_checked : box12134_7_gram45.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram44_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram45_run box12134_7_gram45_left_eq box12134_7_gram45_right_eq box12134_7_gram46_checked box12134_7_gram49_checked

private theorem box12134_7_gram56_run : box12134_7_gram44_right.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram44_right :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram44_right

private def box12134_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram44_right 0 0 3 10 (-67545793703079) false).map Grid.toRows)
private def box12134_7_gram56_left : Option (Grid 12) := box12134_7_gram56_leftRows.map Grid.ofRows
private theorem box12134_7_gram56_left_eq : splitChild? row12134Orientation.signs box12134_7_gram44_right 0 0 3 10 (-67545793703079) false = box12134_7_gram56_left := by decide +kernel

private def box12134_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram44_right 0 0 3 10 (-67545793703079) true).map Grid.toRows)
private def box12134_7_gram56_right : Option (Grid 12) := box12134_7_gram56_rightRows.map Grid.ofRows
private theorem box12134_7_gram56_right_eq : splitChild? row12134Orientation.signs box12134_7_gram44_right 0 0 3 10 (-67545793703079) true = box12134_7_gram56_right := by decide +kernel

private def box12134_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram56_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_7_gram57_run0 : Option (Grid 12) := box12134_7_gram57_run0Rows.map Grid.ofRows
private theorem box12134_7_gram57_run0_eq : (box12134_7_gram56_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_7_gram57_run0 := by decide +kernel

private theorem box12134_7_gram57_run : box12134_7_gram56_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_7_gram57_run0 :=
  box12134_7_gram57_run0_eq

private def box12134_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram57_run0 0 0 9 10 (67545793703079) false).map Grid.toRows)
private def box12134_7_gram57_left : Option (Grid 12) := box12134_7_gram57_leftRows.map Grid.ofRows
private theorem box12134_7_gram57_left_eq : splitChild? row12134Orientation.signs box12134_7_gram57_run0 0 0 9 10 (67545793703079) false = box12134_7_gram57_left := by decide +kernel

private def box12134_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram57_run0 0 0 9 10 (67545793703079) true).map Grid.toRows)
private def box12134_7_gram57_right : Option (Grid 12) := box12134_7_gram57_rightRows.map Grid.ofRows
private theorem box12134_7_gram57_right_eq : splitChild? row12134Orientation.signs box12134_7_gram57_run0 0 0 9 10 (67545793703079) true = box12134_7_gram57_right := by decide +kernel

private def box12134_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram57_left.bind (run row12134Orientation.signs 32 0xa39797a3978393baa3b9b3a9b3a7a397b7949783874084b9b4a9a9b4b8a3403143bab4a9b3a943a9b3a7a9b4b7949783874084b9b4a9a9b4b8a3a893403143bab4a9b3a943a9a9b4b394b4a943a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_7_gram58_run0 : Option (Grid 12) := box12134_7_gram58_run0Rows.map Grid.ofRows
private theorem box12134_7_gram58_run0_eq : (box12134_7_gram57_left.bind (run row12134Orientation.signs 32 0xa39797a3978393baa3b9b3a9b3a7a397b7949783874084b9b4a9a9b4b8a3403143bab4a9b3a943a9b3a7a9b4b7949783874084b9b4a9a9b4b8a3a893403143bab4a9b3a943a9a9b4b394b4a943a9a9b4b4a997a4)) = box12134_7_gram58_run0 := by decide +kernel

private def box12134_7_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram58_run0.bind (run row12134Orientation.signs 10 0xa39797a3978393baa3b9b3a9b3a7a397b7949783))).map Grid.toRows)
private def box12134_7_gram58_run32 : Option (Grid 12) := box12134_7_gram58_run32Rows.map Grid.ofRows
private theorem box12134_7_gram58_run32_eq : (box12134_7_gram58_run0.bind (run row12134Orientation.signs 10 0xa39797a3978393baa3b9b3a9b3a7a397b7949783)) = box12134_7_gram58_run32 := by decide +kernel

private theorem box12134_7_gram58_run : box12134_7_gram57_left.bind (run row12134Orientation.signs 42 0xa39797a3978393baa3b9b3a9b3a7a397b7949783874084b9b4a9a9b4b8a3403143bab4a9b3a943a9b3a7a9b4b7949783874084b9b4a9a9b4b8a3a893403143bab4a9b3a943a9a9b4b394b4a943a9a9b4b4a997a4) = box12134_7_gram58_run32 :=
  run_from_eq row12134Orientation.signs 32 10 0xa39797a3978393baa3b9b3a9b3a7a397b7949783874084b9b4a9a9b4b8a3403143bab4a9b3a943a9b3a7a9b4b7949783874084b9b4a9a9b4b8a3a893403143bab4a9b3a943a9a9b4b394b4a943a9a9b4b4a997a4 box12134_7_gram58_run0_eq (box12134_7_gram58_run32_eq)

def box12134_7_gram58 : Tree 12 := .close 42 0xa39797a3978393baa3b9b3a9b3a7a397b7949783874084b9b4a9a9b4b8a3403143bab4a9b3a943a9b3a7a9b4b7949783874084b9b4a9a9b4b8a3a893403143bab4a9b3a943a9a9b4b394b4a943a9a9b4b4a997a4
private theorem box12134_7_gram58_checked : box12134_7_gram58.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram57_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram58_run (by decide +kernel)

private def box12134_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram57_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_7_gram59_run0 : Option (Grid 12) := box12134_7_gram59_run0Rows.map Grid.ofRows
private theorem box12134_7_gram59_run0_eq : (box12134_7_gram57_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_7_gram59_run0 := by decide +kernel

private theorem box12134_7_gram59_run : box12134_7_gram57_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_7_gram59_run0 :=
  box12134_7_gram59_run0_eq

private def box12134_7_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram59_run0 0 0 3 9 (90745389818228) false).map Grid.toRows)
private def box12134_7_gram59_left : Option (Grid 12) := box12134_7_gram59_leftRows.map Grid.ofRows
private theorem box12134_7_gram59_left_eq : splitChild? row12134Orientation.signs box12134_7_gram59_run0 0 0 3 9 (90745389818228) false = box12134_7_gram59_left := by decide +kernel

private def box12134_7_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram59_run0 0 0 3 9 (90745389818228) true).map Grid.toRows)
private def box12134_7_gram59_right : Option (Grid 12) := box12134_7_gram59_rightRows.map Grid.ofRows
private theorem box12134_7_gram59_right_eq : splitChild? row12134Orientation.signs box12134_7_gram59_run0 0 0 3 9 (90745389818228) true = box12134_7_gram59_right := by decide +kernel

private def box12134_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram59_left.bind (run row12134Orientation.signs 2 0xb39443a9))).map Grid.toRows)
private def box12134_7_gram60_run0 : Option (Grid 12) := box12134_7_gram60_run0Rows.map Grid.ofRows
private theorem box12134_7_gram60_run0_eq : (box12134_7_gram59_left.bind (run row12134Orientation.signs 2 0xb39443a9)) = box12134_7_gram60_run0 := by decide +kernel

private theorem box12134_7_gram60_run : box12134_7_gram59_left.bind (run row12134Orientation.signs 2 0xb39443a9) = box12134_7_gram60_run0 :=
  box12134_7_gram60_run0_eq

private def box12134_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram60_run0 0 0 3 10 (-90745389818229) false).map Grid.toRows)
private def box12134_7_gram60_left : Option (Grid 12) := box12134_7_gram60_leftRows.map Grid.ofRows
private theorem box12134_7_gram60_left_eq : splitChild? row12134Orientation.signs box12134_7_gram60_run0 0 0 3 10 (-90745389818229) false = box12134_7_gram60_left := by decide +kernel

private def box12134_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram60_run0 0 0 3 10 (-90745389818229) true).map Grid.toRows)
private def box12134_7_gram60_right : Option (Grid 12) := box12134_7_gram60_rightRows.map Grid.ofRows
private theorem box12134_7_gram60_right_eq : splitChild? row12134Orientation.signs box12134_7_gram60_run0 0 0 3 10 (-90745389818229) true = box12134_7_gram60_right := by decide +kernel

private def box12134_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram60_left.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893))).map Grid.toRows)
private def box12134_7_gram61_run0 : Option (Grid 12) := box12134_7_gram61_run0Rows.map Grid.ofRows
private theorem box12134_7_gram61_run0_eq : (box12134_7_gram60_left.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893)) = box12134_7_gram61_run0 := by decide +kernel

private theorem box12134_7_gram61_run : box12134_7_gram60_left.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893) = box12134_7_gram61_run0 :=
  box12134_7_gram61_run0_eq

def box12134_7_gram61 : Tree 12 := .close 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893
private theorem box12134_7_gram61_checked : box12134_7_gram61.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram60_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram61_run (by decide +kernel)

private def box12134_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram60_right.bind (run row12134Orientation.signs 10 0x93baa3b9b3a7b794b394978343b9b3a787a3a893))).map Grid.toRows)
private def box12134_7_gram62_run0 : Option (Grid 12) := box12134_7_gram62_run0Rows.map Grid.ofRows
private theorem box12134_7_gram62_run0_eq : (box12134_7_gram60_right.bind (run row12134Orientation.signs 10 0x93baa3b9b3a7b794b394978343b9b3a787a3a893)) = box12134_7_gram62_run0 := by decide +kernel

private theorem box12134_7_gram62_run : box12134_7_gram60_right.bind (run row12134Orientation.signs 10 0x93baa3b9b3a7b794b394978343b9b3a787a3a893) = box12134_7_gram62_run0 :=
  box12134_7_gram62_run0_eq

def box12134_7_gram62 : Tree 12 := .close 10 0x93baa3b9b3a7b794b394978343b9b3a787a3a893
private theorem box12134_7_gram62_checked : box12134_7_gram62.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram60_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram62_run (by decide +kernel)

def box12134_7_gram60 : Tree 12 := .split 2 0xb39443a9 3 10 (-90745389818229) box12134_7_gram61 box12134_7_gram62
private theorem box12134_7_gram60_checked : box12134_7_gram60.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram59_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram60_run box12134_7_gram60_left_eq box12134_7_gram60_right_eq box12134_7_gram61_checked box12134_7_gram62_checked

private theorem box12134_7_gram63_run : box12134_7_gram59_right.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram59_right :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram59_right

private def box12134_7_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram59_right 0 0 3 10 (-90745389818229) false).map Grid.toRows)
private def box12134_7_gram63_left : Option (Grid 12) := box12134_7_gram63_leftRows.map Grid.ofRows
private theorem box12134_7_gram63_left_eq : splitChild? row12134Orientation.signs box12134_7_gram59_right 0 0 3 10 (-90745389818229) false = box12134_7_gram63_left := by decide +kernel

private def box12134_7_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram59_right 0 0 3 10 (-90745389818229) true).map Grid.toRows)
private def box12134_7_gram63_right : Option (Grid 12) := box12134_7_gram63_rightRows.map Grid.ofRows
private theorem box12134_7_gram63_right_eq : splitChild? row12134Orientation.signs box12134_7_gram59_right 0 0 3 10 (-90745389818229) true = box12134_7_gram63_right := by decide +kernel

private def box12134_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram63_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_7_gram64_run0 : Option (Grid 12) := box12134_7_gram64_run0Rows.map Grid.ofRows
private theorem box12134_7_gram64_run0_eq : (box12134_7_gram63_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_7_gram64_run0 := by decide +kernel

private theorem box12134_7_gram64_run : box12134_7_gram63_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_7_gram64_run0 :=
  box12134_7_gram64_run0_eq

def box12134_7_gram64 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_7_gram64_checked : box12134_7_gram64.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram63_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram64_run (by decide +kernel)

private def box12134_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram63_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_7_gram65_run0 : Option (Grid 12) := box12134_7_gram65_run0Rows.map Grid.ofRows
private theorem box12134_7_gram65_run0_eq : (box12134_7_gram63_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_7_gram65_run0 := by decide +kernel

private theorem box12134_7_gram65_run : box12134_7_gram63_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_7_gram65_run0 :=
  box12134_7_gram65_run0_eq

def box12134_7_gram65 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_7_gram65_checked : box12134_7_gram65.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram63_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram65_run (by decide +kernel)

def box12134_7_gram63 : Tree 12 := .split 0 0x0 3 10 (-90745389818229) box12134_7_gram64 box12134_7_gram65
private theorem box12134_7_gram63_checked : box12134_7_gram63.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram59_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram63_run box12134_7_gram63_left_eq box12134_7_gram63_right_eq box12134_7_gram64_checked box12134_7_gram65_checked

def box12134_7_gram59 : Tree 12 := .split 1 0xb4a9 3 9 (90745389818228) box12134_7_gram60 box12134_7_gram63
private theorem box12134_7_gram59_checked : box12134_7_gram59.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram57_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram59_run box12134_7_gram59_left_eq box12134_7_gram59_right_eq box12134_7_gram60_checked box12134_7_gram63_checked

def box12134_7_gram57 : Tree 12 := .split 1 0xb3a7 9 10 (67545793703079) box12134_7_gram58 box12134_7_gram59
private theorem box12134_7_gram57_checked : box12134_7_gram57.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram56_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram57_run box12134_7_gram57_left_eq box12134_7_gram57_right_eq box12134_7_gram58_checked box12134_7_gram59_checked

private def box12134_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram56_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_7_gram66_run0 : Option (Grid 12) := box12134_7_gram66_run0Rows.map Grid.ofRows
private theorem box12134_7_gram66_run0_eq : (box12134_7_gram56_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_7_gram66_run0 := by decide +kernel

private theorem box12134_7_gram66_run : box12134_7_gram56_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_7_gram66_run0 :=
  box12134_7_gram66_run0_eq

private def box12134_7_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram66_run0 0 0 9 10 (67545793703079) false).map Grid.toRows)
private def box12134_7_gram66_left : Option (Grid 12) := box12134_7_gram66_leftRows.map Grid.ofRows
private theorem box12134_7_gram66_left_eq : splitChild? row12134Orientation.signs box12134_7_gram66_run0 0 0 9 10 (67545793703079) false = box12134_7_gram66_left := by decide +kernel

private def box12134_7_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram66_run0 0 0 9 10 (67545793703079) true).map Grid.toRows)
private def box12134_7_gram66_right : Option (Grid 12) := box12134_7_gram66_rightRows.map Grid.ofRows
private theorem box12134_7_gram66_right_eq : splitChild? row12134Orientation.signs box12134_7_gram66_run0 0 0 9 10 (67545793703079) true = box12134_7_gram66_right := by decide +kernel

private def box12134_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram66_left.bind (run row12134Orientation.signs 32 0x30b4b3a4a394b084a374807484b3748370434031b840431043ba84b9b3a7b076b0a4b894b794b394a394a09497838473a043904380437043403184708740431043ba84b9b4a9b3a790a4b794b394a394b8a3a8939783a073704340318740431084b943a9a9b4b394a394b8a340314310b4a943a9a9b4b39440314310b4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9))).map Grid.toRows)
private def box12134_7_gram67_run0 : Option (Grid 12) := box12134_7_gram67_run0Rows.map Grid.ofRows
private theorem box12134_7_gram67_run0_eq : (box12134_7_gram66_left.bind (run row12134Orientation.signs 32 0x30b4b3a4a394b084a374807484b3748370434031b840431043ba84b9b3a7b076b0a4b894b794b394a394a09497838473a043904380437043403184708740431043ba84b9b4a9b3a790a4b794b394a394b8a3a8939783a073704340318740431084b943a9a9b4b394a394b8a340314310b4a943a9a9b4b39440314310b4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9)) = box12134_7_gram67_run0 := by decide +kernel

private def box12134_7_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram67_run0.bind (run row12134Orientation.signs 32 0x30b4b3a4a394b084a374807484b3748370434031b840431043ba84b9b3a7b076b0a4b894b794b394a394a09497838473a043904380437043403184708740431043ba84b9b4a9b3a790a4b794b394a394b8a3a8939783))).map Grid.toRows)
private def box12134_7_gram67_run32 : Option (Grid 12) := box12134_7_gram67_run32Rows.map Grid.ofRows
private theorem box12134_7_gram67_run32_eq : (box12134_7_gram67_run0.bind (run row12134Orientation.signs 32 0x30b4b3a4a394b084a374807484b3748370434031b840431043ba84b9b3a7b076b0a4b894b794b394a394a09497838473a043904380437043403184708740431043ba84b9b4a9b3a790a4b794b394a394b8a3a8939783)) = box12134_7_gram67_run32 := by decide +kernel

private def box12134_7_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram67_run32.bind (run row12134Orientation.signs 11 0x30b4b3a4a394b084a374807484b3748370434031b840))).map Grid.toRows)
private def box12134_7_gram67_run64 : Option (Grid 12) := box12134_7_gram67_run64Rows.map Grid.ofRows
private theorem box12134_7_gram67_run64_eq : (box12134_7_gram67_run32.bind (run row12134Orientation.signs 11 0x30b4b3a4a394b084a374807484b3748370434031b840)) = box12134_7_gram67_run64 := by decide +kernel

private theorem box12134_7_gram67_run : box12134_7_gram66_left.bind (run row12134Orientation.signs 75 0x30b4b3a4a394b084a374807484b3748370434031b840431043ba84b9b3a7b076b0a4b894b794b394a394a09497838473a043904380437043403184708740431043ba84b9b4a9b3a790a4b794b394a394b8a3a8939783a073704340318740431084b943a9a9b4b394a394b8a340314310b4a943a9a9b4b39440314310b4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9) = box12134_7_gram67_run64 :=
  run_from_eq row12134Orientation.signs 32 43 0x30b4b3a4a394b084a374807484b3748370434031b840431043ba84b9b3a7b076b0a4b894b794b394a394a09497838473a043904380437043403184708740431043ba84b9b4a9b3a790a4b794b394a394b8a3a8939783a073704340318740431084b943a9a9b4b394a394b8a340314310b4a943a9a9b4b39440314310b4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9 box12134_7_gram67_run0_eq (run_from_eq row12134Orientation.signs 32 11 0x30b4b3a4a394b084a374807484b3748370434031b840431043ba84b9b3a7b076b0a4b894b794b394a394a09497838473a043904380437043403184708740431043ba84b9b4a9b3a790a4b794b394a394b8a3a8939783 box12134_7_gram67_run32_eq (box12134_7_gram67_run64_eq))

def box12134_7_gram67 : Tree 12 := .close 75 0x30b4b3a4a394b084a374807484b3748370434031b840431043ba84b9b3a7b076b0a4b894b794b394a394a09497838473a043904380437043403184708740431043ba84b9b4a9b3a790a4b794b394a394b8a3a8939783a073704340318740431084b943a9a9b4b394a394b8a340314310b4a943a9a9b4b39440314310b4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9
private theorem box12134_7_gram67_checked : box12134_7_gram67.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram66_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram67_run (by decide +kernel)

private def box12134_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram66_right.bind (run row12134Orientation.signs 22 0x403143104031431043bab3a9b39440314310403143bab394431043bab39440314310403143104031b4a943a9))).map Grid.toRows)
private def box12134_7_gram68_run0 : Option (Grid 12) := box12134_7_gram68_run0Rows.map Grid.ofRows
private theorem box12134_7_gram68_run0_eq : (box12134_7_gram66_right.bind (run row12134Orientation.signs 22 0x403143104031431043bab3a9b39440314310403143bab394431043bab39440314310403143104031b4a943a9)) = box12134_7_gram68_run0 := by decide +kernel

private theorem box12134_7_gram68_run : box12134_7_gram66_right.bind (run row12134Orientation.signs 22 0x403143104031431043bab3a9b39440314310403143bab394431043bab39440314310403143104031b4a943a9) = box12134_7_gram68_run0 :=
  box12134_7_gram68_run0_eq

private def box12134_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram68_run0 0 0 3 9 (90745389818228) false).map Grid.toRows)
private def box12134_7_gram68_left : Option (Grid 12) := box12134_7_gram68_leftRows.map Grid.ofRows
private theorem box12134_7_gram68_left_eq : splitChild? row12134Orientation.signs box12134_7_gram68_run0 0 0 3 9 (90745389818228) false = box12134_7_gram68_left := by decide +kernel

private def box12134_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram68_run0 0 0 3 9 (90745389818228) true).map Grid.toRows)
private def box12134_7_gram68_right : Option (Grid 12) := box12134_7_gram68_rightRows.map Grid.ofRows
private theorem box12134_7_gram68_right_eq : splitChild? row12134Orientation.signs box12134_7_gram68_run0 0 0 3 9 (90745389818228) true = box12134_7_gram68_right := by decide +kernel

private def box12134_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram68_left.bind (run row12134Orientation.signs 2 0x43bab3a9))).map Grid.toRows)
private def box12134_7_gram69_run0 : Option (Grid 12) := box12134_7_gram69_run0Rows.map Grid.ofRows
private theorem box12134_7_gram69_run0_eq : (box12134_7_gram68_left.bind (run row12134Orientation.signs 2 0x43bab3a9)) = box12134_7_gram69_run0 := by decide +kernel

private theorem box12134_7_gram69_run : box12134_7_gram68_left.bind (run row12134Orientation.signs 2 0x43bab3a9) = box12134_7_gram69_run0 :=
  box12134_7_gram69_run0_eq

private def box12134_7_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram69_run0 0 0 3 10 (-44346197587930) false).map Grid.toRows)
private def box12134_7_gram69_left : Option (Grid 12) := box12134_7_gram69_leftRows.map Grid.ofRows
private theorem box12134_7_gram69_left_eq : splitChild? row12134Orientation.signs box12134_7_gram69_run0 0 0 3 10 (-44346197587930) false = box12134_7_gram69_left := by decide +kernel

private def box12134_7_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram69_run0 0 0 3 10 (-44346197587930) true).map Grid.toRows)
private def box12134_7_gram69_right : Option (Grid 12) := box12134_7_gram69_rightRows.map Grid.ofRows
private theorem box12134_7_gram69_right_eq : splitChild? row12134Orientation.signs box12134_7_gram69_run0 0 0 3 10 (-44346197587930) true = box12134_7_gram69_right := by decide +kernel

private def box12134_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram69_left.bind (run row12134Orientation.signs 6 0xa3b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_7_gram70_run0 : Option (Grid 12) := box12134_7_gram70_run0Rows.map Grid.ofRows
private theorem box12134_7_gram70_run0_eq : (box12134_7_gram69_left.bind (run row12134Orientation.signs 6 0xa3b9b3a7b794978387a3a893)) = box12134_7_gram70_run0 := by decide +kernel

private theorem box12134_7_gram70_run : box12134_7_gram69_left.bind (run row12134Orientation.signs 6 0xa3b9b3a7b794978387a3a893) = box12134_7_gram70_run0 :=
  box12134_7_gram70_run0_eq

def box12134_7_gram70 : Tree 12 := .close 6 0xa3b9b3a7b794978387a3a893
private theorem box12134_7_gram70_checked : box12134_7_gram70.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram69_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram70_run (by decide +kernel)

private def box12134_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram69_right.bind (run row12134Orientation.signs 15 0x43baa3b9b3a793a4b794a394b4a3431097834031431043bab3a787a34031))).map Grid.toRows)
private def box12134_7_gram71_run0 : Option (Grid 12) := box12134_7_gram71_run0Rows.map Grid.ofRows
private theorem box12134_7_gram71_run0_eq : (box12134_7_gram69_right.bind (run row12134Orientation.signs 15 0x43baa3b9b3a793a4b794a394b4a3431097834031431043bab3a787a34031)) = box12134_7_gram71_run0 := by decide +kernel

private theorem box12134_7_gram71_run : box12134_7_gram69_right.bind (run row12134Orientation.signs 15 0x43baa3b9b3a793a4b794a394b4a3431097834031431043bab3a787a34031) = box12134_7_gram71_run0 :=
  box12134_7_gram71_run0_eq

def box12134_7_gram71 : Tree 12 := .close 15 0x43baa3b9b3a793a4b794a394b4a3431097834031431043bab3a787a34031
private theorem box12134_7_gram71_checked : box12134_7_gram71.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram69_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram71_run (by decide +kernel)

def box12134_7_gram69 : Tree 12 := .split 2 0x43bab3a9 3 10 (-44346197587930) box12134_7_gram70 box12134_7_gram71
private theorem box12134_7_gram69_checked : box12134_7_gram69.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram68_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram69_run box12134_7_gram69_left_eq box12134_7_gram69_right_eq box12134_7_gram70_checked box12134_7_gram71_checked

private def box12134_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram68_right.bind (run row12134Orientation.signs 32 0xa93090a4a394a094a0739073a0437043708190314031431043bab3a7b794b394a3948193978340318740431043bab3a7b794a394917484939783914340318740431043bab3a7b794a3948493978340318740431084934031431043a940314310))).map Grid.toRows)
private def box12134_7_gram72_run0 : Option (Grid 12) := box12134_7_gram72_run0Rows.map Grid.ofRows
private theorem box12134_7_gram72_run0_eq : (box12134_7_gram68_right.bind (run row12134Orientation.signs 32 0xa93090a4a394a094a0739073a0437043708190314031431043bab3a7b794b394a3948193978340318740431043bab3a7b794a394917484939783914340318740431043bab3a7b794a3948493978340318740431084934031431043a940314310)) = box12134_7_gram72_run0 := by decide +kernel

private def box12134_7_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram72_run0.bind (run row12134Orientation.signs 16 0xa93090a4a394a094a0739073a0437043708190314031431043bab3a7b794b394))).map Grid.toRows)
private def box12134_7_gram72_run32 : Option (Grid 12) := box12134_7_gram72_run32Rows.map Grid.ofRows
private theorem box12134_7_gram72_run32_eq : (box12134_7_gram72_run0.bind (run row12134Orientation.signs 16 0xa93090a4a394a094a0739073a0437043708190314031431043bab3a7b794b394)) = box12134_7_gram72_run32 := by decide +kernel

private theorem box12134_7_gram72_run : box12134_7_gram68_right.bind (run row12134Orientation.signs 48 0xa93090a4a394a094a0739073a0437043708190314031431043bab3a7b794b394a3948193978340318740431043bab3a7b794a394917484939783914340318740431043bab3a7b794a3948493978340318740431084934031431043a940314310) = box12134_7_gram72_run32 :=
  run_from_eq row12134Orientation.signs 32 16 0xa93090a4a394a094a0739073a0437043708190314031431043bab3a7b794b394a3948193978340318740431043bab3a7b794a394917484939783914340318740431043bab3a7b794a3948493978340318740431084934031431043a940314310 box12134_7_gram72_run0_eq (box12134_7_gram72_run32_eq)

def box12134_7_gram72 : Tree 12 := .close 48 0xa93090a4a394a094a0739073a0437043708190314031431043bab3a7b794b394a3948193978340318740431043bab3a7b794a394917484939783914340318740431043bab3a7b794a3948493978340318740431084934031431043a940314310
private theorem box12134_7_gram72_checked : box12134_7_gram72.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram68_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram72_run (by decide +kernel)

def box12134_7_gram68 : Tree 12 := .split 22 0x403143104031431043bab3a9b39440314310403143bab394431043bab39440314310403143104031b4a943a9 3 9 (90745389818228) box12134_7_gram69 box12134_7_gram72
private theorem box12134_7_gram68_checked : box12134_7_gram68.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram66_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram68_run box12134_7_gram68_left_eq box12134_7_gram68_right_eq box12134_7_gram69_checked box12134_7_gram72_checked

def box12134_7_gram66 : Tree 12 := .split 1 0xb3a7 9 10 (67545793703079) box12134_7_gram67 box12134_7_gram68
private theorem box12134_7_gram66_checked : box12134_7_gram66.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram56_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram66_run box12134_7_gram66_left_eq box12134_7_gram66_right_eq box12134_7_gram67_checked box12134_7_gram68_checked

def box12134_7_gram56 : Tree 12 := .split 0 0x0 3 10 (-67545793703079) box12134_7_gram57 box12134_7_gram66
private theorem box12134_7_gram56_checked : box12134_7_gram56.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram56_run box12134_7_gram56_left_eq box12134_7_gram56_right_eq box12134_7_gram57_checked box12134_7_gram66_checked

def box12134_7_gram44 : Tree 12 := .split 2 0xb4a997a4 3 9 (67545793703079) box12134_7_gram45 box12134_7_gram56
theorem box12134_7_gram44_checked : box12134_7_gram44.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram43_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram44_run box12134_7_gram44_left_eq box12134_7_gram44_right_eq box12134_7_gram45_checked box12134_7_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
