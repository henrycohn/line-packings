module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box10.Bounds

/-! # Gram checks for row 12134 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram39_left.bind (run row12134Orientation.signs 2 0xb4a997a4))).map Grid.toRows)
private def box12134_10_gram40_run0 : Option (Grid 12) := box12134_10_gram40_run0Rows.map Grid.ofRows
private theorem box12134_10_gram40_run0_eq : (box12134_10_gram39_left.bind (run row12134Orientation.signs 2 0xb4a997a4)) = box12134_10_gram40_run0 := by decide +kernel

private theorem box12134_10_gram40_run : box12134_10_gram39_left.bind (run row12134Orientation.signs 2 0xb4a997a4) = box12134_10_gram40_run0 :=
  box12134_10_gram40_run0_eq

private def box12134_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram40_run0 0 0 3 9 (70267208676881) false).map Grid.toRows)
private def box12134_10_gram40_left : Option (Grid 12) := box12134_10_gram40_leftRows.map Grid.ofRows
private theorem box12134_10_gram40_left_eq : splitChild? row12134Orientation.signs box12134_10_gram40_run0 0 0 3 9 (70267208676881) false = box12134_10_gram40_left := by decide +kernel

private def box12134_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram40_run0 0 0 3 9 (70267208676881) true).map Grid.toRows)
private def box12134_10_gram40_right : Option (Grid 12) := box12134_10_gram40_rightRows.map Grid.ofRows
private theorem box12134_10_gram40_right_eq : splitChild? row12134Orientation.signs box12134_10_gram40_run0 0 0 3 9 (70267208676881) true = box12134_10_gram40_right := by decide +kernel

private def box12134_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram40_left.bind (run row12134Orientation.signs 1 0xb398))).map Grid.toRows)
private def box12134_10_gram41_run0 : Option (Grid 12) := box12134_10_gram41_run0Rows.map Grid.ofRows
private theorem box12134_10_gram41_run0_eq : (box12134_10_gram40_left.bind (run row12134Orientation.signs 1 0xb398)) = box12134_10_gram41_run0 := by decide +kernel

private theorem box12134_10_gram41_run : box12134_10_gram40_left.bind (run row12134Orientation.signs 1 0xb398) = box12134_10_gram41_run0 :=
  box12134_10_gram41_run0_eq

private def box12134_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram41_run0 0 0 3 10 (-70267208676881) false).map Grid.toRows)
private def box12134_10_gram41_left : Option (Grid 12) := box12134_10_gram41_leftRows.map Grid.ofRows
private theorem box12134_10_gram41_left_eq : splitChild? row12134Orientation.signs box12134_10_gram41_run0 0 0 3 10 (-70267208676881) false = box12134_10_gram41_left := by decide +kernel

private def box12134_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram41_run0 0 0 3 10 (-70267208676881) true).map Grid.toRows)
private def box12134_10_gram41_right : Option (Grid 12) := box12134_10_gram41_rightRows.map Grid.ofRows
private theorem box12134_10_gram41_right_eq : splitChild? row12134Orientation.signs box12134_10_gram41_run0 0 0 3 10 (-70267208676881) true = box12134_10_gram41_right := by decide +kernel

private def box12134_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram41_left.bind (run row12134Orientation.signs 2 0x43b9b3a7))).map Grid.toRows)
private def box12134_10_gram42_run0 : Option (Grid 12) := box12134_10_gram42_run0Rows.map Grid.ofRows
private theorem box12134_10_gram42_run0_eq : (box12134_10_gram41_left.bind (run row12134Orientation.signs 2 0x43b9b3a7)) = box12134_10_gram42_run0 := by decide +kernel

private theorem box12134_10_gram42_run : box12134_10_gram41_left.bind (run row12134Orientation.signs 2 0x43b9b3a7) = box12134_10_gram42_run0 :=
  box12134_10_gram42_run0_eq

private def box12134_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram42_run0 0 0 9 10 (70267208676881) false).map Grid.toRows)
private def box12134_10_gram42_left : Option (Grid 12) := box12134_10_gram42_leftRows.map Grid.ofRows
private theorem box12134_10_gram42_left_eq : splitChild? row12134Orientation.signs box12134_10_gram42_run0 0 0 9 10 (70267208676881) false = box12134_10_gram42_left := by decide +kernel

private def box12134_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram42_run0 0 0 9 10 (70267208676881) true).map Grid.toRows)
private def box12134_10_gram42_right : Option (Grid 12) := box12134_10_gram42_rightRows.map Grid.ofRows
private theorem box12134_10_gram42_right_eq : splitChild? row12134Orientation.signs box12134_10_gram42_run0 0 0 9 10 (70267208676881) true = box12134_10_gram42_right := by decide +kernel

private def box12134_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram42_left.bind (run row12134Orientation.signs 21 0x97a39783874093ba84b9a3b9b4a9a9b4b89487a3a893403184b9b4a9a9b4b894b3948493b4a943a997a4))).map Grid.toRows)
private def box12134_10_gram43_run0 : Option (Grid 12) := box12134_10_gram43_run0Rows.map Grid.ofRows
private theorem box12134_10_gram43_run0_eq : (box12134_10_gram42_left.bind (run row12134Orientation.signs 21 0x97a39783874093ba84b9a3b9b4a9a9b4b89487a3a893403184b9b4a9a9b4b894b3948493b4a943a997a4)) = box12134_10_gram43_run0 := by decide +kernel

private theorem box12134_10_gram43_run : box12134_10_gram42_left.bind (run row12134Orientation.signs 21 0x97a39783874093ba84b9a3b9b4a9a9b4b89487a3a893403184b9b4a9a9b4b894b3948493b4a943a997a4) = box12134_10_gram43_run0 :=
  box12134_10_gram43_run0_eq

def box12134_10_gram43 : Tree 12 := .close 21 0x97a39783874093ba84b9a3b9b4a9a9b4b89487a3a893403184b9b4a9a9b4b894b3948493b4a943a997a4
private theorem box12134_10_gram43_checked : box12134_10_gram43.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram42_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram43_run (by decide +kernel)

private def box12134_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram42_right.bind (run row12134Orientation.signs 13 0xb394b4934310b39440314310403143104031431087a3a8934031))).map Grid.toRows)
private def box12134_10_gram44_run0 : Option (Grid 12) := box12134_10_gram44_run0Rows.map Grid.ofRows
private theorem box12134_10_gram44_run0_eq : (box12134_10_gram42_right.bind (run row12134Orientation.signs 13 0xb394b4934310b39440314310403143104031431087a3a8934031)) = box12134_10_gram44_run0 := by decide +kernel

private theorem box12134_10_gram44_run : box12134_10_gram42_right.bind (run row12134Orientation.signs 13 0xb394b4934310b39440314310403143104031431087a3a8934031) = box12134_10_gram44_run0 :=
  box12134_10_gram44_run0_eq

private def box12134_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram44_run0 0 0 3 9 (47336463770565) false).map Grid.toRows)
private def box12134_10_gram44_left : Option (Grid 12) := box12134_10_gram44_leftRows.map Grid.ofRows
private theorem box12134_10_gram44_left_eq : splitChild? row12134Orientation.signs box12134_10_gram44_run0 0 0 3 9 (47336463770565) false = box12134_10_gram44_left := by decide +kernel

private def box12134_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram44_run0 0 0 3 9 (47336463770565) true).map Grid.toRows)
private def box12134_10_gram44_right : Option (Grid 12) := box12134_10_gram44_rightRows.map Grid.ofRows
private theorem box12134_10_gram44_right_eq : splitChild? row12134Orientation.signs box12134_10_gram44_run0 0 0 3 9 (47336463770565) true = box12134_10_gram44_right := by decide +kernel

private def box12134_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram44_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7b794a9b3b4939783))).map Grid.toRows)
private def box12134_10_gram45_run0 : Option (Grid 12) := box12134_10_gram45_run0Rows.map Grid.ofRows
private theorem box12134_10_gram45_run0_eq : (box12134_10_gram44_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7b794a9b3b4939783)) = box12134_10_gram45_run0 := by decide +kernel

private theorem box12134_10_gram45_run : box12134_10_gram44_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7b794a9b3b4939783) = box12134_10_gram45_run0 :=
  box12134_10_gram45_run0_eq

def box12134_10_gram45 : Tree 12 := .close 6 0xb3a9b3a7b794a9b3b4939783
private theorem box12134_10_gram45_checked : box12134_10_gram45.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram45_run (by decide +kernel)

private def box12134_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram44_right.bind (run row12134Orientation.signs 5 0xa3b9b3a9b3a7b7949783))).map Grid.toRows)
private def box12134_10_gram46_run0 : Option (Grid 12) := box12134_10_gram46_run0Rows.map Grid.ofRows
private theorem box12134_10_gram46_run0_eq : (box12134_10_gram44_right.bind (run row12134Orientation.signs 5 0xa3b9b3a9b3a7b7949783)) = box12134_10_gram46_run0 := by decide +kernel

private theorem box12134_10_gram46_run : box12134_10_gram44_right.bind (run row12134Orientation.signs 5 0xa3b9b3a9b3a7b7949783) = box12134_10_gram46_run0 :=
  box12134_10_gram46_run0_eq

def box12134_10_gram46 : Tree 12 := .close 5 0xa3b9b3a9b3a7b7949783
private theorem box12134_10_gram46_checked : box12134_10_gram46.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram46_run (by decide +kernel)

def box12134_10_gram44 : Tree 12 := .split 13 0xb394b4934310b39440314310403143104031431087a3a8934031 3 9 (47336463770565) box12134_10_gram45 box12134_10_gram46
private theorem box12134_10_gram44_checked : box12134_10_gram44.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram44_run box12134_10_gram44_left_eq box12134_10_gram44_right_eq box12134_10_gram45_checked box12134_10_gram46_checked

def box12134_10_gram42 : Tree 12 := .split 2 0x43b9b3a7 9 10 (70267208676881) box12134_10_gram43 box12134_10_gram44
private theorem box12134_10_gram42_checked : box12134_10_gram42.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram41_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram42_run box12134_10_gram42_left_eq box12134_10_gram42_right_eq box12134_10_gram43_checked box12134_10_gram44_checked

private def box12134_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram41_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_10_gram47_run0 : Option (Grid 12) := box12134_10_gram47_run0Rows.map Grid.ofRows
private theorem box12134_10_gram47_run0_eq : (box12134_10_gram41_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_10_gram47_run0 := by decide +kernel

private theorem box12134_10_gram47_run : box12134_10_gram41_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_10_gram47_run0 :=
  box12134_10_gram47_run0_eq

private def box12134_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram47_run0 0 0 9 10 (70267208676881) false).map Grid.toRows)
private def box12134_10_gram47_left : Option (Grid 12) := box12134_10_gram47_leftRows.map Grid.ofRows
private theorem box12134_10_gram47_left_eq : splitChild? row12134Orientation.signs box12134_10_gram47_run0 0 0 9 10 (70267208676881) false = box12134_10_gram47_left := by decide +kernel

private def box12134_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram47_run0 0 0 9 10 (70267208676881) true).map Grid.toRows)
private def box12134_10_gram47_right : Option (Grid 12) := box12134_10_gram47_rightRows.map Grid.ofRows
private theorem box12134_10_gram47_right_eq : splitChild? row12134Orientation.signs box12134_10_gram47_run0 0 0 9 10 (70267208676881) true = box12134_10_gram47_right := by decide +kernel

private def box12134_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram47_left.bind (run row12134Orientation.signs 32 0xb076b7a4b08470846074748380437043403143a964b8439886a787a584b9b765a9b4b894a894759384b964b9b8a9b4a984a953a8539896b5a9b4b894a89495a375a3a893849384b9b4a943a995b853a853984398a9b4b894a894849384b9b4a943a995b84398a9b4b894a893849384b9b4a943a94398a9b4b894849384b9b4a943a9a9b4b89497a38493b08343ba84b9b4a9b3a943a9a9b4b894b394849384b9b4a943a997a4))).map Grid.toRows)
private def box12134_10_gram48_run0 : Option (Grid 12) := box12134_10_gram48_run0Rows.map Grid.ofRows
private theorem box12134_10_gram48_run0_eq : (box12134_10_gram47_left.bind (run row12134Orientation.signs 32 0xb076b7a4b08470846074748380437043403143a964b8439886a787a584b9b765a9b4b894a894759384b964b9b8a9b4a984a953a8539896b5a9b4b894a89495a375a3a893849384b9b4a943a995b853a853984398a9b4b894a894849384b9b4a943a995b84398a9b4b894a893849384b9b4a943a94398a9b4b894849384b9b4a943a9a9b4b89497a38493b08343ba84b9b4a9b3a943a9a9b4b894b394849384b9b4a943a997a4)) = box12134_10_gram48_run0 := by decide +kernel

private def box12134_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram48_run0.bind (run row12134Orientation.signs 32 0xb076b7a4b08470846074748380437043403143a964b8439886a787a584b9b765a9b4b894a894759384b964b9b8a9b4a984a953a8539896b5a9b4b894a89495a375a3a893849384b9b4a943a995b853a853984398a9b4b894a894849384b9b4a943a995b84398))).map Grid.toRows)
private def box12134_10_gram48_run32 : Option (Grid 12) := box12134_10_gram48_run32Rows.map Grid.ofRows
private theorem box12134_10_gram48_run32_eq : (box12134_10_gram48_run0.bind (run row12134Orientation.signs 32 0xb076b7a4b08470846074748380437043403143a964b8439886a787a584b9b765a9b4b894a894759384b964b9b8a9b4a984a953a8539896b5a9b4b894a89495a375a3a893849384b9b4a943a995b853a853984398a9b4b894a894849384b9b4a943a995b84398)) = box12134_10_gram48_run32 := by decide +kernel

private def box12134_10_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram48_run32.bind (run row12134Orientation.signs 19 0xb076b7a4b08470846074748380437043403143a964b8439886a787a584b9b765a9b4b894a894))).map Grid.toRows)
private def box12134_10_gram48_run64 : Option (Grid 12) := box12134_10_gram48_run64Rows.map Grid.ofRows
private theorem box12134_10_gram48_run64_eq : (box12134_10_gram48_run32.bind (run row12134Orientation.signs 19 0xb076b7a4b08470846074748380437043403143a964b8439886a787a584b9b765a9b4b894a894)) = box12134_10_gram48_run64 := by decide +kernel

private theorem box12134_10_gram48_run : box12134_10_gram47_left.bind (run row12134Orientation.signs 83 0xb076b7a4b08470846074748380437043403143a964b8439886a787a584b9b765a9b4b894a894759384b964b9b8a9b4a984a953a8539896b5a9b4b894a89495a375a3a893849384b9b4a943a995b853a853984398a9b4b894a894849384b9b4a943a995b84398a9b4b894a893849384b9b4a943a94398a9b4b894849384b9b4a943a9a9b4b89497a38493b08343ba84b9b4a9b3a943a9a9b4b894b394849384b9b4a943a997a4) = box12134_10_gram48_run64 :=
  run_from_eq row12134Orientation.signs 32 51 0xb076b7a4b08470846074748380437043403143a964b8439886a787a584b9b765a9b4b894a894759384b964b9b8a9b4a984a953a8539896b5a9b4b894a89495a375a3a893849384b9b4a943a995b853a853984398a9b4b894a894849384b9b4a943a995b84398a9b4b894a893849384b9b4a943a94398a9b4b894849384b9b4a943a9a9b4b89497a38493b08343ba84b9b4a9b3a943a9a9b4b894b394849384b9b4a943a997a4 box12134_10_gram48_run0_eq (run_from_eq row12134Orientation.signs 32 19 0xb076b7a4b08470846074748380437043403143a964b8439886a787a584b9b765a9b4b894a894759384b964b9b8a9b4a984a953a8539896b5a9b4b894a89495a375a3a893849384b9b4a943a995b853a853984398a9b4b894a894849384b9b4a943a995b84398 box12134_10_gram48_run32_eq (box12134_10_gram48_run64_eq))

def box12134_10_gram48 : Tree 12 := .close 83 0xb076b7a4b08470846074748380437043403143a964b8439886a787a584b9b765a9b4b894a894759384b964b9b8a9b4a984a953a8539896b5a9b4b894a89495a375a3a893849384b9b4a943a995b853a853984398a9b4b894a894849384b9b4a943a995b84398a9b4b894a893849384b9b4a943a94398a9b4b894849384b9b4a943a9a9b4b89497a38493b08343ba84b9b4a9b3a943a9a9b4b894b394849384b9b4a943a997a4
private theorem box12134_10_gram48_checked : box12134_10_gram48.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram48_run (by decide +kernel)

private def box12134_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram47_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_10_gram49_run0 : Option (Grid 12) := box12134_10_gram49_run0Rows.map Grid.ofRows
private theorem box12134_10_gram49_run0_eq : (box12134_10_gram47_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_10_gram49_run0 := by decide +kernel

private theorem box12134_10_gram49_run : box12134_10_gram47_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_10_gram49_run0 :=
  box12134_10_gram49_run0_eq

private def box12134_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram49_run0 0 0 3 9 (47336463770565) false).map Grid.toRows)
private def box12134_10_gram49_left : Option (Grid 12) := box12134_10_gram49_leftRows.map Grid.ofRows
private theorem box12134_10_gram49_left_eq : splitChild? row12134Orientation.signs box12134_10_gram49_run0 0 0 3 9 (47336463770565) false = box12134_10_gram49_left := by decide +kernel

private def box12134_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram49_run0 0 0 3 9 (47336463770565) true).map Grid.toRows)
private def box12134_10_gram49_right : Option (Grid 12) := box12134_10_gram49_rightRows.map Grid.ofRows
private theorem box12134_10_gram49_right_eq : splitChild? row12134Orientation.signs box12134_10_gram49_run0 0 0 3 9 (47336463770565) true = box12134_10_gram49_right := by decide +kernel

private def box12134_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram49_left.bind (run row12134Orientation.signs 32 0x97ba84b995b853985098b894b7a3b493849390434031b39475a395b853984398b894534084b9b493439884b995b8b894b4934031439884b9b4938493439884b9b493b09343bab3a94398b39484b94398b89497a384939083))).map Grid.toRows)
private def box12134_10_gram50_run0 : Option (Grid 12) := box12134_10_gram50_run0Rows.map Grid.ofRows
private theorem box12134_10_gram50_run0_eq : (box12134_10_gram49_left.bind (run row12134Orientation.signs 32 0x97ba84b995b853985098b894b7a3b493849390434031b39475a395b853984398b894534084b9b493439884b995b8b894b4934031439884b9b4938493439884b9b493b09343bab3a94398b39484b94398b89497a384939083)) = box12134_10_gram50_run0 := by decide +kernel

private def box12134_10_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram50_run0.bind (run row12134Orientation.signs 12 0x97ba84b995b853985098b894b7a3b493849390434031b394))).map Grid.toRows)
private def box12134_10_gram50_run32 : Option (Grid 12) := box12134_10_gram50_run32Rows.map Grid.ofRows
private theorem box12134_10_gram50_run32_eq : (box12134_10_gram50_run0.bind (run row12134Orientation.signs 12 0x97ba84b995b853985098b894b7a3b493849390434031b394)) = box12134_10_gram50_run32 := by decide +kernel

private theorem box12134_10_gram50_run : box12134_10_gram49_left.bind (run row12134Orientation.signs 44 0x97ba84b995b853985098b894b7a3b493849390434031b39475a395b853984398b894534084b9b493439884b995b8b894b4934031439884b9b4938493439884b9b493b09343bab3a94398b39484b94398b89497a384939083) = box12134_10_gram50_run32 :=
  run_from_eq row12134Orientation.signs 32 12 0x97ba84b995b853985098b894b7a3b493849390434031b39475a395b853984398b894534084b9b493439884b995b8b894b4934031439884b9b4938493439884b9b493b09343bab3a94398b39484b94398b89497a384939083 box12134_10_gram50_run0_eq (box12134_10_gram50_run32_eq)

private def box12134_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram50_run32 0 0 3 10 (-47336463770566) false).map Grid.toRows)
private def box12134_10_gram50_left : Option (Grid 12) := box12134_10_gram50_leftRows.map Grid.ofRows
private theorem box12134_10_gram50_left_eq : splitChild? row12134Orientation.signs box12134_10_gram50_run32 0 0 3 10 (-47336463770566) false = box12134_10_gram50_left := by decide +kernel

private def box12134_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram50_run32 0 0 3 10 (-47336463770566) true).map Grid.toRows)
private def box12134_10_gram50_right : Option (Grid 12) := box12134_10_gram50_rightRows.map Grid.ofRows
private theorem box12134_10_gram50_right_eq : splitChild? row12134Orientation.signs box12134_10_gram50_run32 0 0 3 10 (-47336463770566) true = box12134_10_gram50_right := by decide +kernel

private def box12134_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram50_left.bind (run row12134Orientation.signs 5 0xb3a7b765b39475935340))).map Grid.toRows)
private def box12134_10_gram51_run0 : Option (Grid 12) := box12134_10_gram51_run0Rows.map Grid.ofRows
private theorem box12134_10_gram51_run0_eq : (box12134_10_gram50_left.bind (run row12134Orientation.signs 5 0xb3a7b765b39475935340)) = box12134_10_gram51_run0 := by decide +kernel

private theorem box12134_10_gram51_run : box12134_10_gram50_left.bind (run row12134Orientation.signs 5 0xb3a7b765b39475935340) = box12134_10_gram51_run0 :=
  box12134_10_gram51_run0_eq

def box12134_10_gram51 : Tree 12 := .close 5 0xb3a7b765b39475935340
private theorem box12134_10_gram51_checked : box12134_10_gram51.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram50_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram51_run (by decide +kernel)

private def box12134_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram50_right.bind (run row12134Orientation.signs 31 0xb076b765b08460747054605454a37593b4938493549395739743804370435043403153ba43ba84b964b995b853984398b3a796b5b394b8a375a3b4a39580))).map Grid.toRows)
private def box12134_10_gram52_run0 : Option (Grid 12) := box12134_10_gram52_run0Rows.map Grid.ofRows
private theorem box12134_10_gram52_run0_eq : (box12134_10_gram50_right.bind (run row12134Orientation.signs 31 0xb076b765b08460747054605454a37593b4938493549395739743804370435043403153ba43ba84b964b995b853984398b3a796b5b394b8a375a3b4a39580)) = box12134_10_gram52_run0 := by decide +kernel

private theorem box12134_10_gram52_run : box12134_10_gram50_right.bind (run row12134Orientation.signs 31 0xb076b765b08460747054605454a37593b4938493549395739743804370435043403153ba43ba84b964b995b853984398b3a796b5b394b8a375a3b4a39580) = box12134_10_gram52_run0 :=
  box12134_10_gram52_run0_eq

def box12134_10_gram52 : Tree 12 := .close 31 0xb076b765b08460747054605454a37593b4938493549395739743804370435043403153ba43ba84b964b995b853984398b3a796b5b394b8a375a3b4a39580
private theorem box12134_10_gram52_checked : box12134_10_gram52.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram50_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram52_run (by decide +kernel)

def box12134_10_gram50 : Tree 12 := .split 44 0x97ba84b995b853985098b894b7a3b493849390434031b39475a395b853984398b894534084b9b493439884b995b8b894b4934031439884b9b4938493439884b9b493b09343bab3a94398b39484b94398b89497a384939083 3 10 (-47336463770566) box12134_10_gram51 box12134_10_gram52
private theorem box12134_10_gram50_checked : box12134_10_gram50.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram49_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram50_run box12134_10_gram50_left_eq box12134_10_gram50_right_eq box12134_10_gram51_checked box12134_10_gram52_checked

private def box12134_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram49_right.bind (run row12134Orientation.signs 6 0x5398b394431095b8403143a9))).map Grid.toRows)
private def box12134_10_gram53_run0 : Option (Grid 12) := box12134_10_gram53_run0Rows.map Grid.ofRows
private theorem box12134_10_gram53_run0_eq : (box12134_10_gram49_right.bind (run row12134Orientation.signs 6 0x5398b394431095b8403143a9)) = box12134_10_gram53_run0 := by decide +kernel

private theorem box12134_10_gram53_run : box12134_10_gram49_right.bind (run row12134Orientation.signs 6 0x5398b394431095b8403143a9) = box12134_10_gram53_run0 :=
  box12134_10_gram53_run0_eq

private def box12134_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram53_run0 0 0 3 10 (-47336463770566) false).map Grid.toRows)
private def box12134_10_gram53_left : Option (Grid 12) := box12134_10_gram53_leftRows.map Grid.ofRows
private theorem box12134_10_gram53_left_eq : splitChild? row12134Orientation.signs box12134_10_gram53_run0 0 0 3 10 (-47336463770566) false = box12134_10_gram53_left := by decide +kernel

private def box12134_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram53_run0 0 0 3 10 (-47336463770566) true).map Grid.toRows)
private def box12134_10_gram53_right : Option (Grid 12) := box12134_10_gram53_rightRows.map Grid.ofRows
private theorem box12134_10_gram53_right_eq : splitChild? row12134Orientation.signs box12134_10_gram53_run0 0 0 3 10 (-47336463770566) true = box12134_10_gram53_right := by decide +kernel

private def box12134_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram53_left.bind (run row12134Orientation.signs 5 0xa3b9b3a9b3a7b76575a3))).map Grid.toRows)
private def box12134_10_gram54_run0 : Option (Grid 12) := box12134_10_gram54_run0Rows.map Grid.ofRows
private theorem box12134_10_gram54_run0_eq : (box12134_10_gram53_left.bind (run row12134Orientation.signs 5 0xa3b9b3a9b3a7b76575a3)) = box12134_10_gram54_run0 := by decide +kernel

private theorem box12134_10_gram54_run : box12134_10_gram53_left.bind (run row12134Orientation.signs 5 0xa3b9b3a9b3a7b76575a3) = box12134_10_gram54_run0 :=
  box12134_10_gram54_run0_eq

def box12134_10_gram54 : Tree 12 := .close 5 0xa3b9b3a9b3a7b76575a3
private theorem box12134_10_gram54_checked : box12134_10_gram54.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram54_run (by decide +kernel)

private def box12134_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram53_right.bind (run row12134Orientation.signs 13 0x4031431091a440314310a19391434031431043bab3a9b3a74031))).map Grid.toRows)
private def box12134_10_gram55_run0 : Option (Grid 12) := box12134_10_gram55_run0Rows.map Grid.ofRows
private theorem box12134_10_gram55_run0_eq : (box12134_10_gram53_right.bind (run row12134Orientation.signs 13 0x4031431091a440314310a19391434031431043bab3a9b3a74031)) = box12134_10_gram55_run0 := by decide +kernel

private theorem box12134_10_gram55_run : box12134_10_gram53_right.bind (run row12134Orientation.signs 13 0x4031431091a440314310a19391434031431043bab3a9b3a74031) = box12134_10_gram55_run0 :=
  box12134_10_gram55_run0_eq

private def box12134_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram55_run0 0 0 9 10 (88300378999028) false).map Grid.toRows)
private def box12134_10_gram55_left : Option (Grid 12) := box12134_10_gram55_leftRows.map Grid.ofRows
private theorem box12134_10_gram55_left_eq : splitChild? row12134Orientation.signs box12134_10_gram55_run0 0 0 9 10 (88300378999028) false = box12134_10_gram55_left := by decide +kernel

private def box12134_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram55_run0 0 0 9 10 (88300378999028) true).map Grid.toRows)
private def box12134_10_gram55_right : Option (Grid 12) := box12134_10_gram55_rightRows.map Grid.ofRows
private theorem box12134_10_gram55_right_eq : splitChild? row12134Orientation.signs box12134_10_gram55_run0 0 0 9 10 (88300378999028) true = box12134_10_gram55_right := by decide +kernel

private def box12134_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram55_left.bind (run row12134Orientation.signs 32 0x7210219772b670b6b07691a4b0846074704374a2b27142702170421072a5b1a46084b7a39783758386738743217087408043704370314031431084b964b996b572a5b0a47593a1937193978397439143a04340319580431053ba95b8539891a4b894b39487a3a19390314031431084b995b891a4b8948493a1934031431097ba84b9b4a943a991a4b8a3b7a3a19340314310))).map Grid.toRows)
private def box12134_10_gram56_run0 : Option (Grid 12) := box12134_10_gram56_run0Rows.map Grid.ofRows
private theorem box12134_10_gram56_run0_eq : (box12134_10_gram55_left.bind (run row12134Orientation.signs 32 0x7210219772b670b6b07691a4b0846074704374a2b27142702170421072a5b1a46084b7a39783758386738743217087408043704370314031431084b964b996b572a5b0a47593a1937193978397439143a04340319580431053ba95b8539891a4b894b39487a3a19390314031431084b995b891a4b8948493a1934031431097ba84b9b4a943a991a4b8a3b7a3a19340314310)) = box12134_10_gram56_run0 := by decide +kernel

private def box12134_10_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram56_run0.bind (run row12134Orientation.signs 32 0x7210219772b670b6b07691a4b0846074704374a2b27142702170421072a5b1a46084b7a39783758386738743217087408043704370314031431084b964b996b572a5b0a47593a1937193978397439143a043))).map Grid.toRows)
private def box12134_10_gram56_run32 : Option (Grid 12) := box12134_10_gram56_run32Rows.map Grid.ofRows
private theorem box12134_10_gram56_run32_eq : (box12134_10_gram56_run0.bind (run row12134Orientation.signs 32 0x7210219772b670b6b07691a4b0846074704374a2b27142702170421072a5b1a46084b7a39783758386738743217087408043704370314031431084b964b996b572a5b0a47593a1937193978397439143a043)) = box12134_10_gram56_run32 := by decide +kernel

private def box12134_10_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram56_run32.bind (run row12134Orientation.signs 9 0x7210219772b670b6b07691a4b08460747043))).map Grid.toRows)
private def box12134_10_gram56_run64 : Option (Grid 12) := box12134_10_gram56_run64Rows.map Grid.ofRows
private theorem box12134_10_gram56_run64_eq : (box12134_10_gram56_run32.bind (run row12134Orientation.signs 9 0x7210219772b670b6b07691a4b08460747043)) = box12134_10_gram56_run64 := by decide +kernel

private theorem box12134_10_gram56_run : box12134_10_gram55_left.bind (run row12134Orientation.signs 73 0x7210219772b670b6b07691a4b0846074704374a2b27142702170421072a5b1a46084b7a39783758386738743217087408043704370314031431084b964b996b572a5b0a47593a1937193978397439143a04340319580431053ba95b8539891a4b894b39487a3a19390314031431084b995b891a4b8948493a1934031431097ba84b9b4a943a991a4b8a3b7a3a19340314310) = box12134_10_gram56_run64 :=
  run_from_eq row12134Orientation.signs 32 41 0x7210219772b670b6b07691a4b0846074704374a2b27142702170421072a5b1a46084b7a39783758386738743217087408043704370314031431084b964b996b572a5b0a47593a1937193978397439143a04340319580431053ba95b8539891a4b894b39487a3a19390314031431084b995b891a4b8948493a1934031431097ba84b9b4a943a991a4b8a3b7a3a19340314310 box12134_10_gram56_run0_eq (run_from_eq row12134Orientation.signs 32 9 0x7210219772b670b6b07691a4b0846074704374a2b27142702170421072a5b1a46084b7a39783758386738743217087408043704370314031431084b964b996b572a5b0a47593a1937193978397439143a043 box12134_10_gram56_run32_eq (box12134_10_gram56_run64_eq))

def box12134_10_gram56 : Tree 12 := .close 73 0x7210219772b670b6b07691a4b0846074704374a2b27142702170421072a5b1a46084b7a39783758386738743217087408043704370314031431084b964b996b572a5b0a47593a1937193978397439143a04340319580431053ba95b8539891a4b894b39487a3a19390314031431084b995b891a4b8948493a1934031431097ba84b9b4a943a991a4b8a3b7a3a19340314310
private theorem box12134_10_gram56_checked : box12134_10_gram56.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram55_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram56_run (by decide +kernel)

private def box12134_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram55_right.bind (run row12134Orientation.signs 5 0xb3a9b3a7a394b7a34310))).map Grid.toRows)
private def box12134_10_gram57_run0 : Option (Grid 12) := box12134_10_gram57_run0Rows.map Grid.ofRows
private theorem box12134_10_gram57_run0_eq : (box12134_10_gram55_right.bind (run row12134Orientation.signs 5 0xb3a9b3a7a394b7a34310)) = box12134_10_gram57_run0 := by decide +kernel

private theorem box12134_10_gram57_run : box12134_10_gram55_right.bind (run row12134Orientation.signs 5 0xb3a9b3a7a394b7a34310) = box12134_10_gram57_run0 :=
  box12134_10_gram57_run0_eq

def box12134_10_gram57 : Tree 12 := .close 5 0xb3a9b3a7a394b7a34310
private theorem box12134_10_gram57_checked : box12134_10_gram57.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram57_run (by decide +kernel)

def box12134_10_gram55 : Tree 12 := .split 13 0x4031431091a440314310a19391434031431043bab3a9b3a74031 9 10 (88300378999028) box12134_10_gram56 box12134_10_gram57
private theorem box12134_10_gram55_checked : box12134_10_gram55.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram55_run box12134_10_gram55_left_eq box12134_10_gram55_right_eq box12134_10_gram56_checked box12134_10_gram57_checked

def box12134_10_gram53 : Tree 12 := .split 6 0x5398b394431095b8403143a9 3 10 (-47336463770566) box12134_10_gram54 box12134_10_gram55
private theorem box12134_10_gram53_checked : box12134_10_gram53.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram49_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram53_run box12134_10_gram53_left_eq box12134_10_gram53_right_eq box12134_10_gram54_checked box12134_10_gram55_checked

def box12134_10_gram49 : Tree 12 := .split 2 0x84b9b4a9 3 9 (47336463770565) box12134_10_gram50 box12134_10_gram53
private theorem box12134_10_gram49_checked : box12134_10_gram49.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram47_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram49_run box12134_10_gram49_left_eq box12134_10_gram49_right_eq box12134_10_gram50_checked box12134_10_gram53_checked

def box12134_10_gram47 : Tree 12 := .split 1 0xb3a7 9 10 (70267208676881) box12134_10_gram48 box12134_10_gram49
private theorem box12134_10_gram47_checked : box12134_10_gram47.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram41_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram47_run box12134_10_gram47_left_eq box12134_10_gram47_right_eq box12134_10_gram48_checked box12134_10_gram49_checked

def box12134_10_gram41 : Tree 12 := .split 1 0xb398 3 10 (-70267208676881) box12134_10_gram42 box12134_10_gram47
private theorem box12134_10_gram41_checked : box12134_10_gram41.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram41_run box12134_10_gram41_left_eq box12134_10_gram41_right_eq box12134_10_gram42_checked box12134_10_gram47_checked

private theorem box12134_10_gram58_run : box12134_10_gram40_right.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram40_right :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram40_right

private def box12134_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram40_right 0 0 3 10 (-70267208676881) false).map Grid.toRows)
private def box12134_10_gram58_left : Option (Grid 12) := box12134_10_gram58_leftRows.map Grid.ofRows
private theorem box12134_10_gram58_left_eq : splitChild? row12134Orientation.signs box12134_10_gram40_right 0 0 3 10 (-70267208676881) false = box12134_10_gram58_left := by decide +kernel

private def box12134_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram40_right 0 0 3 10 (-70267208676881) true).map Grid.toRows)
private def box12134_10_gram58_right : Option (Grid 12) := box12134_10_gram58_rightRows.map Grid.ofRows
private theorem box12134_10_gram58_right_eq : splitChild? row12134Orientation.signs box12134_10_gram40_right 0 0 3 10 (-70267208676881) true = box12134_10_gram58_right := by decide +kernel

private theorem box12134_10_gram59_run : box12134_10_gram58_left.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram58_left :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram58_left

private def box12134_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram58_left 0 0 9 10 (70267208676881) false).map Grid.toRows)
private def box12134_10_gram59_left : Option (Grid 12) := box12134_10_gram59_leftRows.map Grid.ofRows
private theorem box12134_10_gram59_left_eq : splitChild? row12134Orientation.signs box12134_10_gram58_left 0 0 9 10 (70267208676881) false = box12134_10_gram59_left := by decide +kernel

private def box12134_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram58_left 0 0 9 10 (70267208676881) true).map Grid.toRows)
private def box12134_10_gram59_right : Option (Grid 12) := box12134_10_gram59_rightRows.map Grid.ofRows
private theorem box12134_10_gram59_right_eq : splitChild? row12134Orientation.signs box12134_10_gram58_left 0 0 9 10 (70267208676881) true = box12134_10_gram59_right := by decide +kernel

private def box12134_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram59_left.bind (run row12134Orientation.signs 24 0x43bab4a9b3a943a9b3a7b765a9b475a9b4a9a9b4b4a9a9b4b4a995b8a9b4b8a9b4a9a9b4b394b4a943a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_10_gram60_run0 : Option (Grid 12) := box12134_10_gram60_run0Rows.map Grid.ofRows
private theorem box12134_10_gram60_run0_eq : (box12134_10_gram59_left.bind (run row12134Orientation.signs 24 0x43bab4a9b3a943a9b3a7b765a9b475a9b4a9a9b4b4a9a9b4b4a995b8a9b4b8a9b4a9a9b4b394b4a943a9a9b4b4a997a4)) = box12134_10_gram60_run0 := by decide +kernel

private theorem box12134_10_gram60_run : box12134_10_gram59_left.bind (run row12134Orientation.signs 24 0x43bab4a9b3a943a9b3a7b765a9b475a9b4a9a9b4b4a9a9b4b4a995b8a9b4b8a9b4a9a9b4b394b4a943a9a9b4b4a997a4) = box12134_10_gram60_run0 :=
  box12134_10_gram60_run0_eq

private def box12134_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram60_run0 0 0 3 9 (93197953583196) false).map Grid.toRows)
private def box12134_10_gram60_left : Option (Grid 12) := box12134_10_gram60_leftRows.map Grid.ofRows
private theorem box12134_10_gram60_left_eq : splitChild? row12134Orientation.signs box12134_10_gram60_run0 0 0 3 9 (93197953583196) false = box12134_10_gram60_left := by decide +kernel

private def box12134_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram60_run0 0 0 3 9 (93197953583196) true).map Grid.toRows)
private def box12134_10_gram60_right : Option (Grid 12) := box12134_10_gram60_rightRows.map Grid.ofRows
private theorem box12134_10_gram60_right_eq : splitChild? row12134Orientation.signs box12134_10_gram60_run0 0 0 3 9 (93197953583196) true = box12134_10_gram60_right := by decide +kernel

private def box12134_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram60_left.bind (run row12134Orientation.signs 9 0x63baa3b9b3a9b3a763a7a697b79497a39783))).map Grid.toRows)
private def box12134_10_gram61_run0 : Option (Grid 12) := box12134_10_gram61_run0Rows.map Grid.ofRows
private theorem box12134_10_gram61_run0_eq : (box12134_10_gram60_left.bind (run row12134Orientation.signs 9 0x63baa3b9b3a9b3a763a7a697b79497a39783)) = box12134_10_gram61_run0 := by decide +kernel

private theorem box12134_10_gram61_run : box12134_10_gram60_left.bind (run row12134Orientation.signs 9 0x63baa3b9b3a9b3a763a7a697b79497a39783) = box12134_10_gram61_run0 :=
  box12134_10_gram61_run0_eq

def box12134_10_gram61 : Tree 12 := .close 9 0x63baa3b9b3a9b3a763a7a697b79497a39783
private theorem box12134_10_gram61_checked : box12134_10_gram61.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram60_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram61_run (by decide +kernel)

private def box12134_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram60_right.bind (run row12134Orientation.signs 14 0xb3a9b3a793a7a397a9b4b79497838740b4a984a9a9b487a3a8934031))).map Grid.toRows)
private def box12134_10_gram62_run0 : Option (Grid 12) := box12134_10_gram62_run0Rows.map Grid.ofRows
private theorem box12134_10_gram62_run0_eq : (box12134_10_gram60_right.bind (run row12134Orientation.signs 14 0xb3a9b3a793a7a397a9b4b79497838740b4a984a9a9b487a3a8934031)) = box12134_10_gram62_run0 := by decide +kernel

private theorem box12134_10_gram62_run : box12134_10_gram60_right.bind (run row12134Orientation.signs 14 0xb3a9b3a793a7a397a9b4b79497838740b4a984a9a9b487a3a8934031) = box12134_10_gram62_run0 :=
  box12134_10_gram62_run0_eq

def box12134_10_gram62 : Tree 12 := .close 14 0xb3a9b3a793a7a397a9b4b79497838740b4a984a9a9b487a3a8934031
private theorem box12134_10_gram62_checked : box12134_10_gram62.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram62_run (by decide +kernel)

def box12134_10_gram60 : Tree 12 := .split 24 0x43bab4a9b3a943a9b3a7b765a9b475a9b4a9a9b4b4a9a9b4b4a995b8a9b4b8a9b4a9a9b4b394b4a943a9a9b4b4a997a4 3 9 (93197953583196) box12134_10_gram61 box12134_10_gram62
private theorem box12134_10_gram60_checked : box12134_10_gram60.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram59_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram60_run box12134_10_gram60_left_eq box12134_10_gram60_right_eq box12134_10_gram61_checked box12134_10_gram62_checked

private def box12134_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram59_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_10_gram63_run0 : Option (Grid 12) := box12134_10_gram63_run0Rows.map Grid.ofRows
private theorem box12134_10_gram63_run0_eq : (box12134_10_gram59_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_10_gram63_run0 := by decide +kernel

private theorem box12134_10_gram63_run : box12134_10_gram59_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_10_gram63_run0 :=
  box12134_10_gram63_run0_eq

private def box12134_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram63_run0 0 0 3 9 (93197953583196) false).map Grid.toRows)
private def box12134_10_gram63_left : Option (Grid 12) := box12134_10_gram63_leftRows.map Grid.ofRows
private theorem box12134_10_gram63_left_eq : splitChild? row12134Orientation.signs box12134_10_gram63_run0 0 0 3 9 (93197953583196) false = box12134_10_gram63_left := by decide +kernel

private def box12134_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram63_run0 0 0 3 9 (93197953583196) true).map Grid.toRows)
private def box12134_10_gram63_right : Option (Grid 12) := box12134_10_gram63_rightRows.map Grid.ofRows
private theorem box12134_10_gram63_right_eq : splitChild? row12134Orientation.signs box12134_10_gram63_run0 0 0 3 9 (93197953583196) true = box12134_10_gram63_right := by decide +kernel

private theorem box12134_10_gram64_run : box12134_10_gram63_left.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram63_left :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram63_left

private def box12134_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram63_left 0 0 3 10 (-93197953583197) false).map Grid.toRows)
private def box12134_10_gram64_left : Option (Grid 12) := box12134_10_gram64_leftRows.map Grid.ofRows
private theorem box12134_10_gram64_left_eq : splitChild? row12134Orientation.signs box12134_10_gram63_left 0 0 3 10 (-93197953583197) false = box12134_10_gram64_left := by decide +kernel

private def box12134_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram63_left 0 0 3 10 (-93197953583197) true).map Grid.toRows)
private def box12134_10_gram64_right : Option (Grid 12) := box12134_10_gram64_rightRows.map Grid.ofRows
private theorem box12134_10_gram64_right_eq : splitChild? row12134Orientation.signs box12134_10_gram63_left 0 0 3 10 (-93197953583197) true = box12134_10_gram64_right := by decide +kernel

private def box12134_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram64_left.bind (run row12134Orientation.signs 10 0x43b9b3a943a9b3a7b794a97497a3978387a3a893))).map Grid.toRows)
private def box12134_10_gram65_run0 : Option (Grid 12) := box12134_10_gram65_run0Rows.map Grid.ofRows
private theorem box12134_10_gram65_run0_eq : (box12134_10_gram64_left.bind (run row12134Orientation.signs 10 0x43b9b3a943a9b3a7b794a97497a3978387a3a893)) = box12134_10_gram65_run0 := by decide +kernel

private theorem box12134_10_gram65_run : box12134_10_gram64_left.bind (run row12134Orientation.signs 10 0x43b9b3a943a9b3a7b794a97497a3978387a3a893) = box12134_10_gram65_run0 :=
  box12134_10_gram65_run0_eq

def box12134_10_gram65 : Tree 12 := .close 10 0x43b9b3a943a9b3a7b794a97497a3978387a3a893
private theorem box12134_10_gram65_checked : box12134_10_gram65.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram64_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram65_run (by decide +kernel)

private def box12134_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram64_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_10_gram66_run0 : Option (Grid 12) := box12134_10_gram66_run0Rows.map Grid.ofRows
private theorem box12134_10_gram66_run0_eq : (box12134_10_gram64_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_10_gram66_run0 := by decide +kernel

private theorem box12134_10_gram66_run : box12134_10_gram64_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_10_gram66_run0 :=
  box12134_10_gram66_run0_eq

def box12134_10_gram66 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_10_gram66_checked : box12134_10_gram66.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram64_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram66_run (by decide +kernel)

def box12134_10_gram64 : Tree 12 := .split 0 0x0 3 10 (-93197953583197) box12134_10_gram65 box12134_10_gram66
private theorem box12134_10_gram64_checked : box12134_10_gram64.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram63_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram64_run box12134_10_gram64_left_eq box12134_10_gram64_right_eq box12134_10_gram65_checked box12134_10_gram66_checked

private theorem box12134_10_gram67_run : box12134_10_gram63_right.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram63_right :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram63_right

private def box12134_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram63_right 0 0 3 10 (-93197953583197) false).map Grid.toRows)
private def box12134_10_gram67_left : Option (Grid 12) := box12134_10_gram67_leftRows.map Grid.ofRows
private theorem box12134_10_gram67_left_eq : splitChild? row12134Orientation.signs box12134_10_gram63_right 0 0 3 10 (-93197953583197) false = box12134_10_gram67_left := by decide +kernel

private def box12134_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram63_right 0 0 3 10 (-93197953583197) true).map Grid.toRows)
private def box12134_10_gram67_right : Option (Grid 12) := box12134_10_gram67_rightRows.map Grid.ofRows
private theorem box12134_10_gram67_right_eq : splitChild? row12134Orientation.signs box12134_10_gram63_right 0 0 3 10 (-93197953583197) true = box12134_10_gram67_right := by decide +kernel

private def box12134_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram67_left.bind (run row12134Orientation.signs 5 0xb3a7b794978387a3a893))).map Grid.toRows)
private def box12134_10_gram68_run0 : Option (Grid 12) := box12134_10_gram68_run0Rows.map Grid.ofRows
private theorem box12134_10_gram68_run0_eq : (box12134_10_gram67_left.bind (run row12134Orientation.signs 5 0xb3a7b794978387a3a893)) = box12134_10_gram68_run0 := by decide +kernel

private theorem box12134_10_gram68_run : box12134_10_gram67_left.bind (run row12134Orientation.signs 5 0xb3a7b794978387a3a893) = box12134_10_gram68_run0 :=
  box12134_10_gram68_run0_eq

private def box12134_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram68_run0 0 0 9 10 (93197953583196) false).map Grid.toRows)
private def box12134_10_gram68_left : Option (Grid 12) := box12134_10_gram68_leftRows.map Grid.ofRows
private theorem box12134_10_gram68_left_eq : splitChild? row12134Orientation.signs box12134_10_gram68_run0 0 0 9 10 (93197953583196) false = box12134_10_gram68_left := by decide +kernel

private def box12134_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram68_run0 0 0 9 10 (93197953583196) true).map Grid.toRows)
private def box12134_10_gram68_right : Option (Grid 12) := box12134_10_gram68_rightRows.map Grid.ofRows
private theorem box12134_10_gram68_right_eq : splitChild? row12134Orientation.signs box12134_10_gram68_run0 0 0 9 10 (93197953583196) true = box12134_10_gram68_right := by decide +kernel

private def box12134_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram68_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7a39797a4b79497a3))).map Grid.toRows)
private def box12134_10_gram69_run0 : Option (Grid 12) := box12134_10_gram69_run0Rows.map Grid.ofRows
private theorem box12134_10_gram69_run0_eq : (box12134_10_gram68_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7a39797a4b79497a3)) = box12134_10_gram69_run0 := by decide +kernel

private theorem box12134_10_gram69_run : box12134_10_gram68_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7a39797a4b79497a3) = box12134_10_gram69_run0 :=
  box12134_10_gram69_run0_eq

def box12134_10_gram69 : Tree 12 := .close 6 0xb3a9b3a7a39797a4b79497a3
private theorem box12134_10_gram69_checked : box12134_10_gram69.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram68_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram69_run (by decide +kernel)

private def box12134_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram68_right.bind (run row12134Orientation.signs 4 0x304143b9b4a943a9))).map Grid.toRows)
private def box12134_10_gram70_run0 : Option (Grid 12) := box12134_10_gram70_run0Rows.map Grid.ofRows
private theorem box12134_10_gram70_run0_eq : (box12134_10_gram68_right.bind (run row12134Orientation.signs 4 0x304143b9b4a943a9)) = box12134_10_gram70_run0 := by decide +kernel

private theorem box12134_10_gram70_run : box12134_10_gram68_right.bind (run row12134Orientation.signs 4 0x304143b9b4a943a9) = box12134_10_gram70_run0 :=
  box12134_10_gram70_run0_eq

def box12134_10_gram70 : Tree 12 := .close 4 0x304143b9b4a943a9
private theorem box12134_10_gram70_checked : box12134_10_gram70.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram68_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram70_run (by decide +kernel)

def box12134_10_gram68 : Tree 12 := .split 5 0xb3a7b794978387a3a893 9 10 (93197953583196) box12134_10_gram69 box12134_10_gram70
private theorem box12134_10_gram68_checked : box12134_10_gram68.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram67_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram68_run box12134_10_gram68_left_eq box12134_10_gram68_right_eq box12134_10_gram69_checked box12134_10_gram70_checked

private def box12134_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram67_right.bind (run row12134Orientation.signs 8 0x304143b9b3a7b794b394978387a3a893))).map Grid.toRows)
private def box12134_10_gram71_run0 : Option (Grid 12) := box12134_10_gram71_run0Rows.map Grid.ofRows
private theorem box12134_10_gram71_run0_eq : (box12134_10_gram67_right.bind (run row12134Orientation.signs 8 0x304143b9b3a7b794b394978387a3a893)) = box12134_10_gram71_run0 := by decide +kernel

private theorem box12134_10_gram71_run : box12134_10_gram67_right.bind (run row12134Orientation.signs 8 0x304143b9b3a7b794b394978387a3a893) = box12134_10_gram71_run0 :=
  box12134_10_gram71_run0_eq

def box12134_10_gram71 : Tree 12 := .close 8 0x304143b9b3a7b794b394978387a3a893
private theorem box12134_10_gram71_checked : box12134_10_gram71.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram67_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram71_run (by decide +kernel)

def box12134_10_gram67 : Tree 12 := .split 0 0x0 3 10 (-93197953583197) box12134_10_gram68 box12134_10_gram71
private theorem box12134_10_gram67_checked : box12134_10_gram67.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram63_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram67_run box12134_10_gram67_left_eq box12134_10_gram67_right_eq box12134_10_gram68_checked box12134_10_gram71_checked

def box12134_10_gram63 : Tree 12 := .split 1 0xb4a9 3 9 (93197953583196) box12134_10_gram64 box12134_10_gram67
private theorem box12134_10_gram63_checked : box12134_10_gram63.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram59_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram63_run box12134_10_gram63_left_eq box12134_10_gram63_right_eq box12134_10_gram64_checked box12134_10_gram67_checked

def box12134_10_gram59 : Tree 12 := .split 0 0x0 9 10 (70267208676881) box12134_10_gram60 box12134_10_gram63
private theorem box12134_10_gram59_checked : box12134_10_gram59.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram58_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram59_run box12134_10_gram59_left_eq box12134_10_gram59_right_eq box12134_10_gram60_checked box12134_10_gram63_checked

private theorem box12134_10_gram72_run : box12134_10_gram58_right.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram58_right :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram58_right

private def box12134_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram58_right 0 0 9 10 (70267208676881) false).map Grid.toRows)
private def box12134_10_gram72_left : Option (Grid 12) := box12134_10_gram72_leftRows.map Grid.ofRows
private theorem box12134_10_gram72_left_eq : splitChild? row12134Orientation.signs box12134_10_gram58_right 0 0 9 10 (70267208676881) false = box12134_10_gram72_left := by decide +kernel

private def box12134_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram58_right 0 0 9 10 (70267208676881) true).map Grid.toRows)
private def box12134_10_gram72_right : Option (Grid 12) := box12134_10_gram72_rightRows.map Grid.ofRows
private theorem box12134_10_gram72_right_eq : splitChild? row12134Orientation.signs box12134_10_gram58_right 0 0 9 10 (70267208676881) true = box12134_10_gram72_right := by decide +kernel

private def box12134_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram72_left.bind (run row12134Orientation.signs 32 0xa9b44031431084b9b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b4b8a34031b4a94310b3a943a9a9b44031b4a943a9a9b4b394b4a9a9b4b4a943a997a4))).map Grid.toRows)
private def box12134_10_gram73_run0 : Option (Grid 12) := box12134_10_gram73_run0Rows.map Grid.ofRows
private theorem box12134_10_gram73_run0_eq : (box12134_10_gram72_left.bind (run row12134Orientation.signs 32 0xa9b44031431084b9b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b4b8a34031b4a94310b3a943a9a9b44031b4a943a9a9b4b394b4a9a9b4b4a943a997a4)) = box12134_10_gram73_run0 := by decide +kernel

private def box12134_10_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram73_run0.bind (run row12134Orientation.signs 2 0xa9b44031))).map Grid.toRows)
private def box12134_10_gram73_run32 : Option (Grid 12) := box12134_10_gram73_run32Rows.map Grid.ofRows
private theorem box12134_10_gram73_run32_eq : (box12134_10_gram73_run0.bind (run row12134Orientation.signs 2 0xa9b44031)) = box12134_10_gram73_run32 := by decide +kernel

private theorem box12134_10_gram73_run : box12134_10_gram72_left.bind (run row12134Orientation.signs 34 0xa9b44031431084b9b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b4b8a34031b4a94310b3a943a9a9b44031b4a943a9a9b4b394b4a9a9b4b4a943a997a4) = box12134_10_gram73_run32 :=
  run_from_eq row12134Orientation.signs 32 2 0xa9b44031431084b9b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b4b8a34031b4a94310b3a943a9a9b44031b4a943a9a9b4b394b4a9a9b4b4a943a997a4 box12134_10_gram73_run0_eq (box12134_10_gram73_run32_eq)

private def box12134_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram73_run32 0 0 3 9 (93197953583196) false).map Grid.toRows)
private def box12134_10_gram73_left : Option (Grid 12) := box12134_10_gram73_leftRows.map Grid.ofRows
private theorem box12134_10_gram73_left_eq : splitChild? row12134Orientation.signs box12134_10_gram73_run32 0 0 3 9 (93197953583196) false = box12134_10_gram73_left := by decide +kernel

private def box12134_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram73_run32 0 0 3 9 (93197953583196) true).map Grid.toRows)
private def box12134_10_gram73_right : Option (Grid 12) := box12134_10_gram73_rightRows.map Grid.ofRows
private theorem box12134_10_gram73_right_eq : splitChild? row12134Orientation.signs box12134_10_gram73_run32 0 0 3 9 (93197953583196) true = box12134_10_gram73_right := by decide +kernel

private def box12134_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram73_left.bind (run row12134Orientation.signs 15 0x93a7a394978397438740431084b9a9b4b8948493704340314310b4a943a9))).map Grid.toRows)
private def box12134_10_gram74_run0 : Option (Grid 12) := box12134_10_gram74_run0Rows.map Grid.ofRows
private theorem box12134_10_gram74_run0_eq : (box12134_10_gram73_left.bind (run row12134Orientation.signs 15 0x93a7a394978397438740431084b9a9b4b8948493704340314310b4a943a9)) = box12134_10_gram74_run0 := by decide +kernel

private theorem box12134_10_gram74_run : box12134_10_gram73_left.bind (run row12134Orientation.signs 15 0x93a7a394978397438740431084b9a9b4b8948493704340314310b4a943a9) = box12134_10_gram74_run0 :=
  box12134_10_gram74_run0_eq

def box12134_10_gram74 : Tree 12 := .close 15 0x93a7a394978397438740431084b9a9b4b8948493704340314310b4a943a9
private theorem box12134_10_gram74_checked : box12134_10_gram74.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram73_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram74_run (by decide +kernel)

private def box12134_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram73_right.bind (run row12134Orientation.signs 9 0x304143bab3a7b794b394a394978387404310))).map Grid.toRows)
private def box12134_10_gram75_run0 : Option (Grid 12) := box12134_10_gram75_run0Rows.map Grid.ofRows
private theorem box12134_10_gram75_run0_eq : (box12134_10_gram73_right.bind (run row12134Orientation.signs 9 0x304143bab3a7b794b394a394978387404310)) = box12134_10_gram75_run0 := by decide +kernel

private theorem box12134_10_gram75_run : box12134_10_gram73_right.bind (run row12134Orientation.signs 9 0x304143bab3a7b794b394a394978387404310) = box12134_10_gram75_run0 :=
  box12134_10_gram75_run0_eq

def box12134_10_gram75 : Tree 12 := .close 9 0x304143bab3a7b794b394a394978387404310
private theorem box12134_10_gram75_checked : box12134_10_gram75.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram73_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram75_run (by decide +kernel)

def box12134_10_gram73 : Tree 12 := .split 34 0xa9b44031431084b9b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b4b8a34031b4a94310b3a943a9a9b44031b4a943a9a9b4b394b4a9a9b4b4a943a997a4 3 9 (93197953583196) box12134_10_gram74 box12134_10_gram75
private theorem box12134_10_gram73_checked : box12134_10_gram73.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram72_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram73_run box12134_10_gram73_left_eq box12134_10_gram73_right_eq box12134_10_gram74_checked box12134_10_gram75_checked

private def box12134_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram72_right.bind (run row12134Orientation.signs 2 0x403143a9))).map Grid.toRows)
private def box12134_10_gram76_run0 : Option (Grid 12) := box12134_10_gram76_run0Rows.map Grid.ofRows
private theorem box12134_10_gram76_run0_eq : (box12134_10_gram72_right.bind (run row12134Orientation.signs 2 0x403143a9)) = box12134_10_gram76_run0 := by decide +kernel

private theorem box12134_10_gram76_run : box12134_10_gram72_right.bind (run row12134Orientation.signs 2 0x403143a9) = box12134_10_gram76_run0 :=
  box12134_10_gram76_run0_eq

private def box12134_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram76_run0 0 0 3 9 (93197953583196) false).map Grid.toRows)
private def box12134_10_gram76_left : Option (Grid 12) := box12134_10_gram76_leftRows.map Grid.ofRows
private theorem box12134_10_gram76_left_eq : splitChild? row12134Orientation.signs box12134_10_gram76_run0 0 0 3 9 (93197953583196) false = box12134_10_gram76_left := by decide +kernel

private def box12134_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram76_run0 0 0 3 9 (93197953583196) true).map Grid.toRows)
private def box12134_10_gram76_right : Option (Grid 12) := box12134_10_gram76_rightRows.map Grid.ofRows
private theorem box12134_10_gram76_right_eq : splitChild? row12134Orientation.signs box12134_10_gram76_run0 0 0 3 9 (93197953583196) true = box12134_10_gram76_right := by decide +kernel

private def box12134_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram76_left.bind (run row12134Orientation.signs 8 0x40314310b3944031431043a940314310))).map Grid.toRows)
private def box12134_10_gram77_run0 : Option (Grid 12) := box12134_10_gram77_run0Rows.map Grid.ofRows
private theorem box12134_10_gram77_run0_eq : (box12134_10_gram76_left.bind (run row12134Orientation.signs 8 0x40314310b3944031431043a940314310)) = box12134_10_gram77_run0 := by decide +kernel

private theorem box12134_10_gram77_run : box12134_10_gram76_left.bind (run row12134Orientation.signs 8 0x40314310b3944031431043a940314310) = box12134_10_gram77_run0 :=
  box12134_10_gram77_run0_eq

private def box12134_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram77_run0 0 0 3 10 (-47336463770566) false).map Grid.toRows)
private def box12134_10_gram77_left : Option (Grid 12) := box12134_10_gram77_leftRows.map Grid.ofRows
private theorem box12134_10_gram77_left_eq : splitChild? row12134Orientation.signs box12134_10_gram77_run0 0 0 3 10 (-47336463770566) false = box12134_10_gram77_left := by decide +kernel

private def box12134_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram77_run0 0 0 3 10 (-47336463770566) true).map Grid.toRows)
private def box12134_10_gram77_right : Option (Grid 12) := box12134_10_gram77_rightRows.map Grid.ofRows
private theorem box12134_10_gram77_right_eq : splitChild? row12134Orientation.signs box12134_10_gram77_run0 0 0 3 10 (-47336463770566) true = box12134_10_gram77_right := by decide +kernel

private def box12134_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram77_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_10_gram78_run0 : Option (Grid 12) := box12134_10_gram78_run0Rows.map Grid.ofRows
private theorem box12134_10_gram78_run0_eq : (box12134_10_gram77_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b794978387a3a893)) = box12134_10_gram78_run0 := by decide +kernel

private theorem box12134_10_gram78_run : box12134_10_gram77_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b794978387a3a893) = box12134_10_gram78_run0 :=
  box12134_10_gram78_run0_eq

def box12134_10_gram78 : Tree 12 := .close 7 0xa3b9b3a9b3a7b794978387a3a893
private theorem box12134_10_gram78_checked : box12134_10_gram78.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram77_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram78_run (by decide +kernel)

private def box12134_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram77_right.bind (run row12134Orientation.signs 23 0x431043bab3a7a394b7a34031431043bab3a7b3a4a394b7a340314310403143104031431043bab3a9b3a740314310))).map Grid.toRows)
private def box12134_10_gram79_run0 : Option (Grid 12) := box12134_10_gram79_run0Rows.map Grid.ofRows
private theorem box12134_10_gram79_run0_eq : (box12134_10_gram77_right.bind (run row12134Orientation.signs 23 0x431043bab3a7a394b7a34031431043bab3a7b3a4a394b7a340314310403143104031431043bab3a9b3a740314310)) = box12134_10_gram79_run0 := by decide +kernel

private theorem box12134_10_gram79_run : box12134_10_gram77_right.bind (run row12134Orientation.signs 23 0x431043bab3a7a394b7a34031431043bab3a7b3a4a394b7a340314310403143104031431043bab3a9b3a740314310) = box12134_10_gram79_run0 :=
  box12134_10_gram79_run0_eq

def box12134_10_gram79 : Tree 12 := .close 23 0x431043bab3a7a394b7a34031431043bab3a7b3a4a394b7a340314310403143104031431043bab3a9b3a740314310
private theorem box12134_10_gram79_checked : box12134_10_gram79.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram77_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram79_run (by decide +kernel)

def box12134_10_gram77 : Tree 12 := .split 8 0x40314310b3944031431043a940314310 3 10 (-47336463770566) box12134_10_gram78 box12134_10_gram79
private theorem box12134_10_gram77_checked : box12134_10_gram77.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram76_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram77_run box12134_10_gram77_left_eq box12134_10_gram77_right_eq box12134_10_gram78_checked box12134_10_gram79_checked

private def box12134_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram76_right.bind (run row12134Orientation.signs 6 0x4031b39443104031431043a9))).map Grid.toRows)
private def box12134_10_gram80_run0 : Option (Grid 12) := box12134_10_gram80_run0Rows.map Grid.ofRows
private theorem box12134_10_gram80_run0_eq : (box12134_10_gram76_right.bind (run row12134Orientation.signs 6 0x4031b39443104031431043a9)) = box12134_10_gram80_run0 := by decide +kernel

private theorem box12134_10_gram80_run : box12134_10_gram76_right.bind (run row12134Orientation.signs 6 0x4031b39443104031431043a9) = box12134_10_gram80_run0 :=
  box12134_10_gram80_run0_eq

private def box12134_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram80_run0 0 0 3 10 (-47336463770566) false).map Grid.toRows)
private def box12134_10_gram80_left : Option (Grid 12) := box12134_10_gram80_leftRows.map Grid.ofRows
private theorem box12134_10_gram80_left_eq : splitChild? row12134Orientation.signs box12134_10_gram80_run0 0 0 3 10 (-47336463770566) false = box12134_10_gram80_left := by decide +kernel

private def box12134_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram80_run0 0 0 3 10 (-47336463770566) true).map Grid.toRows)
private def box12134_10_gram80_right : Option (Grid 12) := box12134_10_gram80_rightRows.map Grid.ofRows
private theorem box12134_10_gram80_right_eq : splitChild? row12134Orientation.signs box12134_10_gram80_run0 0 0 3 10 (-47336463770566) true = box12134_10_gram80_right := by decide +kernel

private def box12134_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram80_left.bind (run row12134Orientation.signs 26 0xa09490a3a073a0437043708190414031431043bab3a7b7948193978391434031431043bab3a9b3a7b76587a375a3a89340314310))).map Grid.toRows)
private def box12134_10_gram81_run0 : Option (Grid 12) := box12134_10_gram81_run0Rows.map Grid.ofRows
private theorem box12134_10_gram81_run0_eq : (box12134_10_gram80_left.bind (run row12134Orientation.signs 26 0xa09490a3a073a0437043708190414031431043bab3a7b7948193978391434031431043bab3a9b3a7b76587a375a3a89340314310)) = box12134_10_gram81_run0 := by decide +kernel

private theorem box12134_10_gram81_run : box12134_10_gram80_left.bind (run row12134Orientation.signs 26 0xa09490a3a073a0437043708190414031431043bab3a7b7948193978391434031431043bab3a9b3a7b76587a375a3a89340314310) = box12134_10_gram81_run0 :=
  box12134_10_gram81_run0_eq

def box12134_10_gram81 : Tree 12 := .close 26 0xa09490a3a073a0437043708190414031431043bab3a7b7948193978391434031431043bab3a9b3a7b76587a375a3a89340314310
private theorem box12134_10_gram81_checked : box12134_10_gram81.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram80_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram81_run (by decide +kernel)

private def box12134_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram80_right.bind (run row12134Orientation.signs 11 0x304143bab3a7a3944310b7a34031431043bab3a9b3a7))).map Grid.toRows)
private def box12134_10_gram82_run0 : Option (Grid 12) := box12134_10_gram82_run0Rows.map Grid.ofRows
private theorem box12134_10_gram82_run0_eq : (box12134_10_gram80_right.bind (run row12134Orientation.signs 11 0x304143bab3a7a3944310b7a34031431043bab3a9b3a7)) = box12134_10_gram82_run0 := by decide +kernel

private theorem box12134_10_gram82_run : box12134_10_gram80_right.bind (run row12134Orientation.signs 11 0x304143bab3a7a3944310b7a34031431043bab3a9b3a7) = box12134_10_gram82_run0 :=
  box12134_10_gram82_run0_eq

def box12134_10_gram82 : Tree 12 := .close 11 0x304143bab3a7a3944310b7a34031431043bab3a9b3a7
private theorem box12134_10_gram82_checked : box12134_10_gram82.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram80_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram82_run (by decide +kernel)

def box12134_10_gram80 : Tree 12 := .split 6 0x4031b39443104031431043a9 3 10 (-47336463770566) box12134_10_gram81 box12134_10_gram82
private theorem box12134_10_gram80_checked : box12134_10_gram80.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram76_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram80_run box12134_10_gram80_left_eq box12134_10_gram80_right_eq box12134_10_gram81_checked box12134_10_gram82_checked

def box12134_10_gram76 : Tree 12 := .split 2 0x403143a9 3 9 (93197953583196) box12134_10_gram77 box12134_10_gram80
private theorem box12134_10_gram76_checked : box12134_10_gram76.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram72_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram76_run box12134_10_gram76_left_eq box12134_10_gram76_right_eq box12134_10_gram77_checked box12134_10_gram80_checked

def box12134_10_gram72 : Tree 12 := .split 0 0x0 9 10 (70267208676881) box12134_10_gram73 box12134_10_gram76
private theorem box12134_10_gram72_checked : box12134_10_gram72.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram58_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram72_run box12134_10_gram72_left_eq box12134_10_gram72_right_eq box12134_10_gram73_checked box12134_10_gram76_checked

def box12134_10_gram58 : Tree 12 := .split 0 0x0 3 10 (-70267208676881) box12134_10_gram59 box12134_10_gram72
private theorem box12134_10_gram58_checked : box12134_10_gram58.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram40_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram58_run box12134_10_gram58_left_eq box12134_10_gram58_right_eq box12134_10_gram59_checked box12134_10_gram72_checked

def box12134_10_gram40 : Tree 12 := .split 2 0xb4a997a4 3 9 (70267208676881) box12134_10_gram41 box12134_10_gram58
theorem box12134_10_gram40_checked : box12134_10_gram40.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram40_run box12134_10_gram40_left_eq box12134_10_gram40_right_eq box12134_10_gram41_checked box12134_10_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
