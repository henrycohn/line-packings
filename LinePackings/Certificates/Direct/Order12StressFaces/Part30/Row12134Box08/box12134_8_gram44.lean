module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box08.Bounds

/-! # Gram checks for row 12134 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram43_left.bind (run row12134Orientation.signs 2 0xb4a997a4))).map Grid.toRows)
private def box12134_8_gram44_run0 : Option (Grid 12) := box12134_8_gram44_run0Rows.map Grid.ofRows
private theorem box12134_8_gram44_run0_eq : (box12134_8_gram43_left.bind (run row12134Orientation.signs 2 0xb4a997a4)) = box12134_8_gram44_run0 := by decide +kernel

private theorem box12134_8_gram44_run : box12134_8_gram43_left.bind (run row12134Orientation.signs 2 0xb4a997a4) = box12134_8_gram44_run0 :=
  box12134_8_gram44_run0_eq

private def box12134_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram44_run0 0 0 3 9 (68451477373796) false).map Grid.toRows)
private def box12134_8_gram44_left : Option (Grid 12) := box12134_8_gram44_leftRows.map Grid.ofRows
private theorem box12134_8_gram44_left_eq : splitChild? row12134Orientation.signs box12134_8_gram44_run0 0 0 3 9 (68451477373796) false = box12134_8_gram44_left := by decide +kernel

private def box12134_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram44_run0 0 0 3 9 (68451477373796) true).map Grid.toRows)
private def box12134_8_gram44_right : Option (Grid 12) := box12134_8_gram44_rightRows.map Grid.ofRows
private theorem box12134_8_gram44_right_eq : splitChild? row12134Orientation.signs box12134_8_gram44_run0 0 0 3 9 (68451477373796) true = box12134_8_gram44_right := by decide +kernel

private def box12134_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram44_left.bind (run row12134Orientation.signs 1 0xb398))).map Grid.toRows)
private def box12134_8_gram45_run0 : Option (Grid 12) := box12134_8_gram45_run0Rows.map Grid.ofRows
private theorem box12134_8_gram45_run0_eq : (box12134_8_gram44_left.bind (run row12134Orientation.signs 1 0xb398)) = box12134_8_gram45_run0 := by decide +kernel

private theorem box12134_8_gram45_run : box12134_8_gram44_left.bind (run row12134Orientation.signs 1 0xb398) = box12134_8_gram45_run0 :=
  box12134_8_gram45_run0_eq

private def box12134_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram45_run0 0 0 3 10 (-68451477373796) false).map Grid.toRows)
private def box12134_8_gram45_left : Option (Grid 12) := box12134_8_gram45_leftRows.map Grid.ofRows
private theorem box12134_8_gram45_left_eq : splitChild? row12134Orientation.signs box12134_8_gram45_run0 0 0 3 10 (-68451477373796) false = box12134_8_gram45_left := by decide +kernel

private def box12134_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram45_run0 0 0 3 10 (-68451477373796) true).map Grid.toRows)
private def box12134_8_gram45_right : Option (Grid 12) := box12134_8_gram45_rightRows.map Grid.ofRows
private theorem box12134_8_gram45_right_eq : splitChild? row12134Orientation.signs box12134_8_gram45_run0 0 0 3 10 (-68451477373796) true = box12134_8_gram45_right := by decide +kernel

private def box12134_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram45_left.bind (run row12134Orientation.signs 2 0x43b9b3a7))).map Grid.toRows)
private def box12134_8_gram46_run0 : Option (Grid 12) := box12134_8_gram46_run0Rows.map Grid.ofRows
private theorem box12134_8_gram46_run0_eq : (box12134_8_gram45_left.bind (run row12134Orientation.signs 2 0x43b9b3a7)) = box12134_8_gram46_run0 := by decide +kernel

private theorem box12134_8_gram46_run : box12134_8_gram45_left.bind (run row12134Orientation.signs 2 0x43b9b3a7) = box12134_8_gram46_run0 :=
  box12134_8_gram46_run0_eq

private def box12134_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram46_run0 0 0 9 10 (68451477373796) false).map Grid.toRows)
private def box12134_8_gram46_left : Option (Grid 12) := box12134_8_gram46_leftRows.map Grid.ofRows
private theorem box12134_8_gram46_left_eq : splitChild? row12134Orientation.signs box12134_8_gram46_run0 0 0 9 10 (68451477373796) false = box12134_8_gram46_left := by decide +kernel

private def box12134_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram46_run0 0 0 9 10 (68451477373796) true).map Grid.toRows)
private def box12134_8_gram46_right : Option (Grid 12) := box12134_8_gram46_rightRows.map Grid.ofRows
private theorem box12134_8_gram46_right_eq : splitChild? row12134Orientation.signs box12134_8_gram46_run0 0 0 9 10 (68451477373796) true = box12134_8_gram46_right := by decide +kernel

private def box12134_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram46_left.bind (run row12134Orientation.signs 22 0x97a39783874093ba84b9a3b9b3a7a9b4b894b79497a387a3a8938493403184b9b4a9a9b4b394b4a943a997a4))).map Grid.toRows)
private def box12134_8_gram47_run0 : Option (Grid 12) := box12134_8_gram47_run0Rows.map Grid.ofRows
private theorem box12134_8_gram47_run0_eq : (box12134_8_gram46_left.bind (run row12134Orientation.signs 22 0x97a39783874093ba84b9a3b9b3a7a9b4b894b79497a387a3a8938493403184b9b4a9a9b4b394b4a943a997a4)) = box12134_8_gram47_run0 := by decide +kernel

private theorem box12134_8_gram47_run : box12134_8_gram46_left.bind (run row12134Orientation.signs 22 0x97a39783874093ba84b9a3b9b3a7a9b4b894b79497a387a3a8938493403184b9b4a9a9b4b394b4a943a997a4) = box12134_8_gram47_run0 :=
  box12134_8_gram47_run0_eq

def box12134_8_gram47 : Tree 12 := .close 22 0x97a39783874093ba84b9a3b9b3a7a9b4b894b79497a387a3a8938493403184b9b4a9a9b4b394b4a943a997a4
private theorem box12134_8_gram47_checked : box12134_8_gram47.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram46_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram47_run (by decide +kernel)

private def box12134_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram46_right.bind (run row12134Orientation.signs 7 0xb394431040314310403187a3a893))).map Grid.toRows)
private def box12134_8_gram48_run0 : Option (Grid 12) := box12134_8_gram48_run0Rows.map Grid.ofRows
private theorem box12134_8_gram48_run0_eq : (box12134_8_gram46_right.bind (run row12134Orientation.signs 7 0xb394431040314310403187a3a893)) = box12134_8_gram48_run0 := by decide +kernel

private theorem box12134_8_gram48_run : box12134_8_gram46_right.bind (run row12134Orientation.signs 7 0xb394431040314310403187a3a893) = box12134_8_gram48_run0 :=
  box12134_8_gram48_run0_eq

private def box12134_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram48_run0 0 0 3 9 (45341255885944) false).map Grid.toRows)
private def box12134_8_gram48_left : Option (Grid 12) := box12134_8_gram48_leftRows.map Grid.ofRows
private theorem box12134_8_gram48_left_eq : splitChild? row12134Orientation.signs box12134_8_gram48_run0 0 0 3 9 (45341255885944) false = box12134_8_gram48_left := by decide +kernel

private def box12134_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram48_run0 0 0 3 9 (45341255885944) true).map Grid.toRows)
private def box12134_8_gram48_right : Option (Grid 12) := box12134_8_gram48_rightRows.map Grid.ofRows
private theorem box12134_8_gram48_right_eq : splitChild? row12134Orientation.signs box12134_8_gram48_run0 0 0 3 9 (45341255885944) true = box12134_8_gram48_right := by decide +kernel

private def box12134_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram48_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7b794a9b3b4939783))).map Grid.toRows)
private def box12134_8_gram49_run0 : Option (Grid 12) := box12134_8_gram49_run0Rows.map Grid.ofRows
private theorem box12134_8_gram49_run0_eq : (box12134_8_gram48_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7b794a9b3b4939783)) = box12134_8_gram49_run0 := by decide +kernel

private theorem box12134_8_gram49_run : box12134_8_gram48_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7b794a9b3b4939783) = box12134_8_gram49_run0 :=
  box12134_8_gram49_run0_eq

def box12134_8_gram49 : Tree 12 := .close 6 0xb3a9b3a7b794a9b3b4939783
private theorem box12134_8_gram49_checked : box12134_8_gram49.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram48_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram49_run (by decide +kernel)

private def box12134_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram48_right.bind (run row12134Orientation.signs 5 0xa3b9b3a9b3a7b7949783))).map Grid.toRows)
private def box12134_8_gram50_run0 : Option (Grid 12) := box12134_8_gram50_run0Rows.map Grid.ofRows
private theorem box12134_8_gram50_run0_eq : (box12134_8_gram48_right.bind (run row12134Orientation.signs 5 0xa3b9b3a9b3a7b7949783)) = box12134_8_gram50_run0 := by decide +kernel

private theorem box12134_8_gram50_run : box12134_8_gram48_right.bind (run row12134Orientation.signs 5 0xa3b9b3a9b3a7b7949783) = box12134_8_gram50_run0 :=
  box12134_8_gram50_run0_eq

def box12134_8_gram50 : Tree 12 := .close 5 0xa3b9b3a9b3a7b7949783
private theorem box12134_8_gram50_checked : box12134_8_gram50.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram50_run (by decide +kernel)

def box12134_8_gram48 : Tree 12 := .split 7 0xb394431040314310403187a3a893 3 9 (45341255885944) box12134_8_gram49 box12134_8_gram50
private theorem box12134_8_gram48_checked : box12134_8_gram48.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram46_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram48_run box12134_8_gram48_left_eq box12134_8_gram48_right_eq box12134_8_gram49_checked box12134_8_gram50_checked

def box12134_8_gram46 : Tree 12 := .split 2 0x43b9b3a7 9 10 (68451477373796) box12134_8_gram47 box12134_8_gram48
private theorem box12134_8_gram46_checked : box12134_8_gram46.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram45_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram46_run box12134_8_gram46_left_eq box12134_8_gram46_right_eq box12134_8_gram47_checked box12134_8_gram48_checked

private def box12134_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram45_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_8_gram51_run0 : Option (Grid 12) := box12134_8_gram51_run0Rows.map Grid.ofRows
private theorem box12134_8_gram51_run0_eq : (box12134_8_gram45_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_8_gram51_run0 := by decide +kernel

private theorem box12134_8_gram51_run : box12134_8_gram45_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_8_gram51_run0 :=
  box12134_8_gram51_run0_eq

private def box12134_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram51_run0 0 0 9 10 (68451477373796) false).map Grid.toRows)
private def box12134_8_gram51_left : Option (Grid 12) := box12134_8_gram51_leftRows.map Grid.ofRows
private theorem box12134_8_gram51_left_eq : splitChild? row12134Orientation.signs box12134_8_gram51_run0 0 0 9 10 (68451477373796) false = box12134_8_gram51_left := by decide +kernel

private def box12134_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram51_run0 0 0 9 10 (68451477373796) true).map Grid.toRows)
private def box12134_8_gram51_right : Option (Grid 12) := box12134_8_gram51_rightRows.map Grid.ofRows
private theorem box12134_8_gram51_right_eq : splitChild? row12134Orientation.signs box12134_8_gram51_run0 0 0 9 10 (68451477373796) true = box12134_8_gram51_right := by decide +kernel

private def box12134_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram51_left.bind (run row12134Orientation.signs 32 0xb076b7a4b0847084607474837043439884b964b9b8a9b4a984a996b587a5b765a9b4a89495a3a89375938493403184b9b8a9b4a943a995b853a853984398a9b4b894a89475a3a893849384b9b4a943a995b853984398a9b4b894849384b9b4a943a94398a9b4b89484b9b4a9a9b4b89497a38493b08343ba84b9b4a9b3a943a995b8a9b4b894b3948493b4a943a997a4))).map Grid.toRows)
private def box12134_8_gram52_run0 : Option (Grid 12) := box12134_8_gram52_run0Rows.map Grid.ofRows
private theorem box12134_8_gram52_run0_eq : (box12134_8_gram51_left.bind (run row12134Orientation.signs 32 0xb076b7a4b0847084607474837043439884b964b9b8a9b4a984a996b587a5b765a9b4a89495a3a89375938493403184b9b8a9b4a943a995b853a853984398a9b4b894a89475a3a893849384b9b4a943a995b853984398a9b4b894849384b9b4a943a94398a9b4b89484b9b4a9a9b4b89497a38493b08343ba84b9b4a9b3a943a995b8a9b4b894b3948493b4a943a997a4)) = box12134_8_gram52_run0 := by decide +kernel

private def box12134_8_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram52_run0.bind (run row12134Orientation.signs 32 0xb076b7a4b0847084607474837043439884b964b9b8a9b4a984a996b587a5b765a9b4a89495a3a89375938493403184b9b8a9b4a943a995b853a853984398a9b4b894a89475a3a893849384b9b4a943a9))).map Grid.toRows)
private def box12134_8_gram52_run32 : Option (Grid 12) := box12134_8_gram52_run32Rows.map Grid.ofRows
private theorem box12134_8_gram52_run32_eq : (box12134_8_gram52_run0.bind (run row12134Orientation.signs 32 0xb076b7a4b0847084607474837043439884b964b9b8a9b4a984a996b587a5b765a9b4a89495a3a89375938493403184b9b8a9b4a943a995b853a853984398a9b4b894a89475a3a893849384b9b4a943a9)) = box12134_8_gram52_run32 := by decide +kernel

private def box12134_8_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram52_run32.bind (run row12134Orientation.signs 8 0xb076b7a4b08470846074748370434398))).map Grid.toRows)
private def box12134_8_gram52_run64 : Option (Grid 12) := box12134_8_gram52_run64Rows.map Grid.ofRows
private theorem box12134_8_gram52_run64_eq : (box12134_8_gram52_run32.bind (run row12134Orientation.signs 8 0xb076b7a4b08470846074748370434398)) = box12134_8_gram52_run64 := by decide +kernel

private theorem box12134_8_gram52_run : box12134_8_gram51_left.bind (run row12134Orientation.signs 72 0xb076b7a4b0847084607474837043439884b964b9b8a9b4a984a996b587a5b765a9b4a89495a3a89375938493403184b9b8a9b4a943a995b853a853984398a9b4b894a89475a3a893849384b9b4a943a995b853984398a9b4b894849384b9b4a943a94398a9b4b89484b9b4a9a9b4b89497a38493b08343ba84b9b4a9b3a943a995b8a9b4b894b3948493b4a943a997a4) = box12134_8_gram52_run64 :=
  run_from_eq row12134Orientation.signs 32 40 0xb076b7a4b0847084607474837043439884b964b9b8a9b4a984a996b587a5b765a9b4a89495a3a89375938493403184b9b8a9b4a943a995b853a853984398a9b4b894a89475a3a893849384b9b4a943a995b853984398a9b4b894849384b9b4a943a94398a9b4b89484b9b4a9a9b4b89497a38493b08343ba84b9b4a9b3a943a995b8a9b4b894b3948493b4a943a997a4 box12134_8_gram52_run0_eq (run_from_eq row12134Orientation.signs 32 8 0xb076b7a4b0847084607474837043439884b964b9b8a9b4a984a996b587a5b765a9b4a89495a3a89375938493403184b9b8a9b4a943a995b853a853984398a9b4b894a89475a3a893849384b9b4a943a9 box12134_8_gram52_run32_eq (box12134_8_gram52_run64_eq))

def box12134_8_gram52 : Tree 12 := .close 72 0xb076b7a4b0847084607474837043439884b964b9b8a9b4a984a996b587a5b765a9b4a89495a3a89375938493403184b9b8a9b4a943a995b853a853984398a9b4b894a89475a3a893849384b9b4a943a995b853984398a9b4b894849384b9b4a943a94398a9b4b89484b9b4a9a9b4b89497a38493b08343ba84b9b4a9b3a943a995b8a9b4b894b3948493b4a943a997a4
private theorem box12134_8_gram52_checked : box12134_8_gram52.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram51_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram52_run (by decide +kernel)

private def box12134_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram51_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_8_gram53_run0 : Option (Grid 12) := box12134_8_gram53_run0Rows.map Grid.ofRows
private theorem box12134_8_gram53_run0_eq : (box12134_8_gram51_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_8_gram53_run0 := by decide +kernel

private theorem box12134_8_gram53_run : box12134_8_gram51_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_8_gram53_run0 :=
  box12134_8_gram53_run0_eq

private def box12134_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram53_run0 0 0 3 9 (45341255885944) false).map Grid.toRows)
private def box12134_8_gram53_left : Option (Grid 12) := box12134_8_gram53_leftRows.map Grid.ofRows
private theorem box12134_8_gram53_left_eq : splitChild? row12134Orientation.signs box12134_8_gram53_run0 0 0 3 9 (45341255885944) false = box12134_8_gram53_left := by decide +kernel

private def box12134_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram53_run0 0 0 3 9 (45341255885944) true).map Grid.toRows)
private def box12134_8_gram53_right : Option (Grid 12) := box12134_8_gram53_rightRows.map Grid.ofRows
private theorem box12134_8_gram53_right_eq : splitChild? row12134Orientation.signs box12134_8_gram53_run0 0 0 3 9 (45341255885944) true = box12134_8_gram53_right := by decide +kernel

private def box12134_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram53_left.bind (run row12134Orientation.signs 32 0x706575838743874084b953984398b894b4937043403184b995b84398b894b39484b9b894b4938493439884b9b894b493439884b9b493b3a94398b39484b943b94398b89487a3a8938493))).map Grid.toRows)
private def box12134_8_gram54_run0 : Option (Grid 12) := box12134_8_gram54_run0Rows.map Grid.ofRows
private theorem box12134_8_gram54_run0_eq : (box12134_8_gram53_left.bind (run row12134Orientation.signs 32 0x706575838743874084b953984398b894b4937043403184b995b84398b894b39484b9b894b4938493439884b9b894b493439884b9b493b3a94398b39484b943b94398b89487a3a8938493)) = box12134_8_gram54_run0 := by decide +kernel

private def box12134_8_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram54_run0.bind (run row12134Orientation.signs 5 0x706575838743874084b9))).map Grid.toRows)
private def box12134_8_gram54_run32 : Option (Grid 12) := box12134_8_gram54_run32Rows.map Grid.ofRows
private theorem box12134_8_gram54_run32_eq : (box12134_8_gram54_run0.bind (run row12134Orientation.signs 5 0x706575838743874084b9)) = box12134_8_gram54_run32 := by decide +kernel

private theorem box12134_8_gram54_run : box12134_8_gram53_left.bind (run row12134Orientation.signs 37 0x706575838743874084b953984398b894b4937043403184b995b84398b894b39484b9b894b4938493439884b9b894b493439884b9b493b3a94398b39484b943b94398b89487a3a8938493) = box12134_8_gram54_run32 :=
  run_from_eq row12134Orientation.signs 32 5 0x706575838743874084b953984398b894b4937043403184b995b84398b894b39484b9b894b4938493439884b9b894b493439884b9b493b3a94398b39484b943b94398b89487a3a8938493 box12134_8_gram54_run0_eq (box12134_8_gram54_run32_eq)

def box12134_8_gram54 : Tree 12 := .close 37 0x706575838743874084b953984398b894b4937043403184b995b84398b894b39484b9b894b4938493439884b9b894b493439884b9b493b3a94398b39484b943b94398b89487a3a8938493
private theorem box12134_8_gram54_checked : box12134_8_gram54.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram53_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram54_run (by decide +kernel)

private def box12134_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram53_right.bind (run row12134Orientation.signs 7 0x403143bab3a9b3944310403143a9))).map Grid.toRows)
private def box12134_8_gram55_run0 : Option (Grid 12) := box12134_8_gram55_run0Rows.map Grid.ofRows
private theorem box12134_8_gram55_run0_eq : (box12134_8_gram53_right.bind (run row12134Orientation.signs 7 0x403143bab3a9b3944310403143a9)) = box12134_8_gram55_run0 := by decide +kernel

private theorem box12134_8_gram55_run : box12134_8_gram53_right.bind (run row12134Orientation.signs 7 0x403143bab3a9b3944310403143a9) = box12134_8_gram55_run0 :=
  box12134_8_gram55_run0_eq

private def box12134_8_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram55_run0 0 0 3 10 (-45341255885944) false).map Grid.toRows)
private def box12134_8_gram55_left : Option (Grid 12) := box12134_8_gram55_leftRows.map Grid.ofRows
private theorem box12134_8_gram55_left_eq : splitChild? row12134Orientation.signs box12134_8_gram55_run0 0 0 3 10 (-45341255885944) false = box12134_8_gram55_left := by decide +kernel

private def box12134_8_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram55_run0 0 0 3 10 (-45341255885944) true).map Grid.toRows)
private def box12134_8_gram55_right : Option (Grid 12) := box12134_8_gram55_rightRows.map Grid.ofRows
private theorem box12134_8_gram55_right_eq : splitChild? row12134Orientation.signs box12134_8_gram55_run0 0 0 3 10 (-45341255885944) true = box12134_8_gram55_right := by decide +kernel

private def box12134_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram55_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3))).map Grid.toRows)
private def box12134_8_gram56_run0 : Option (Grid 12) := box12134_8_gram56_run0Rows.map Grid.ofRows
private theorem box12134_8_gram56_run0_eq : (box12134_8_gram55_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3)) = box12134_8_gram56_run0 := by decide +kernel

private theorem box12134_8_gram56_run : box12134_8_gram55_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3) = box12134_8_gram56_run0 :=
  box12134_8_gram56_run0_eq

def box12134_8_gram56 : Tree 12 := .close 3 0xa3b9b3a7b7a3
private theorem box12134_8_gram56_checked : box12134_8_gram56.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram55_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram56_run (by decide +kernel)

private def box12134_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram55_right.bind (run row12134Orientation.signs 32 0x92319321217032103297219772b691a4b7a3a1937193974391437043b2712170b1304310b07672a5b1a491a4b394b084b8a3a193719397837583a94397438743704340318740431097ba84b9539891a4b0a4b394b8a3b7a3b4a3a193a94370434031431095b891a4b394b8a3a193a943a0434031431091a4a19391434031431043bab3a9b3a740314310))).map Grid.toRows)
private def box12134_8_gram57_run0 : Option (Grid 12) := box12134_8_gram57_run0Rows.map Grid.ofRows
private theorem box12134_8_gram57_run0_eq : (box12134_8_gram55_right.bind (run row12134Orientation.signs 32 0x92319321217032103297219772b691a4b7a3a1937193974391437043b2712170b1304310b07672a5b1a491a4b394b084b8a3a193719397837583a94397438743704340318740431097ba84b9539891a4b0a4b394b8a3b7a3b4a3a193a94370434031431095b891a4b394b8a3a193a943a0434031431091a4a19391434031431043bab3a9b3a740314310)) = box12134_8_gram57_run0 := by decide +kernel

private def box12134_8_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram57_run0.bind (run row12134Orientation.signs 32 0x92319321217032103297219772b691a4b7a3a1937193974391437043b2712170b1304310b07672a5b1a491a4b394b084b8a3a193719397837583a94397438743704340318740431097ba))).map Grid.toRows)
private def box12134_8_gram57_run32 : Option (Grid 12) := box12134_8_gram57_run32Rows.map Grid.ofRows
private theorem box12134_8_gram57_run32_eq : (box12134_8_gram57_run0.bind (run row12134Orientation.signs 32 0x92319321217032103297219772b691a4b7a3a1937193974391437043b2712170b1304310b07672a5b1a491a4b394b084b8a3a193719397837583a94397438743704340318740431097ba)) = box12134_8_gram57_run32 := by decide +kernel

private def box12134_8_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram57_run32.bind (run row12134Orientation.signs 5 0x92319321217032103297))).map Grid.toRows)
private def box12134_8_gram57_run64 : Option (Grid 12) := box12134_8_gram57_run64Rows.map Grid.ofRows
private theorem box12134_8_gram57_run64_eq : (box12134_8_gram57_run32.bind (run row12134Orientation.signs 5 0x92319321217032103297)) = box12134_8_gram57_run64 := by decide +kernel

private theorem box12134_8_gram57_run : box12134_8_gram55_right.bind (run row12134Orientation.signs 69 0x92319321217032103297219772b691a4b7a3a1937193974391437043b2712170b1304310b07672a5b1a491a4b394b084b8a3a193719397837583a94397438743704340318740431097ba84b9539891a4b0a4b394b8a3b7a3b4a3a193a94370434031431095b891a4b394b8a3a193a943a0434031431091a4a19391434031431043bab3a9b3a740314310) = box12134_8_gram57_run64 :=
  run_from_eq row12134Orientation.signs 32 37 0x92319321217032103297219772b691a4b7a3a1937193974391437043b2712170b1304310b07672a5b1a491a4b394b084b8a3a193719397837583a94397438743704340318740431097ba84b9539891a4b0a4b394b8a3b7a3b4a3a193a94370434031431095b891a4b394b8a3a193a943a0434031431091a4a19391434031431043bab3a9b3a740314310 box12134_8_gram57_run0_eq (run_from_eq row12134Orientation.signs 32 5 0x92319321217032103297219772b691a4b7a3a1937193974391437043b2712170b1304310b07672a5b1a491a4b394b084b8a3a193719397837583a94397438743704340318740431097ba box12134_8_gram57_run32_eq (box12134_8_gram57_run64_eq))

def box12134_8_gram57 : Tree 12 := .close 69 0x92319321217032103297219772b691a4b7a3a1937193974391437043b2712170b1304310b07672a5b1a491a4b394b084b8a3a193719397837583a94397438743704340318740431097ba84b9539891a4b0a4b394b8a3b7a3b4a3a193a94370434031431095b891a4b394b8a3a193a943a0434031431091a4a19391434031431043bab3a9b3a740314310
private theorem box12134_8_gram57_checked : box12134_8_gram57.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram55_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram57_run (by decide +kernel)

def box12134_8_gram55 : Tree 12 := .split 7 0x403143bab3a9b3944310403143a9 3 10 (-45341255885944) box12134_8_gram56 box12134_8_gram57
private theorem box12134_8_gram55_checked : box12134_8_gram55.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram53_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram55_run box12134_8_gram55_left_eq box12134_8_gram55_right_eq box12134_8_gram56_checked box12134_8_gram57_checked

def box12134_8_gram53 : Tree 12 := .split 2 0x84b9b4a9 3 9 (45341255885944) box12134_8_gram54 box12134_8_gram55
private theorem box12134_8_gram53_checked : box12134_8_gram53.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram51_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram53_run box12134_8_gram53_left_eq box12134_8_gram53_right_eq box12134_8_gram54_checked box12134_8_gram55_checked

def box12134_8_gram51 : Tree 12 := .split 1 0xb3a7 9 10 (68451477373796) box12134_8_gram52 box12134_8_gram53
private theorem box12134_8_gram51_checked : box12134_8_gram51.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram45_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram51_run box12134_8_gram51_left_eq box12134_8_gram51_right_eq box12134_8_gram52_checked box12134_8_gram53_checked

def box12134_8_gram45 : Tree 12 := .split 1 0xb398 3 10 (-68451477373796) box12134_8_gram46 box12134_8_gram51
private theorem box12134_8_gram45_checked : box12134_8_gram45.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram44_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram45_run box12134_8_gram45_left_eq box12134_8_gram45_right_eq box12134_8_gram46_checked box12134_8_gram51_checked

private theorem box12134_8_gram58_run : box12134_8_gram44_right.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram44_right :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram44_right

private def box12134_8_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram44_right 0 0 3 10 (-68451477373796) false).map Grid.toRows)
private def box12134_8_gram58_left : Option (Grid 12) := box12134_8_gram58_leftRows.map Grid.ofRows
private theorem box12134_8_gram58_left_eq : splitChild? row12134Orientation.signs box12134_8_gram44_right 0 0 3 10 (-68451477373796) false = box12134_8_gram58_left := by decide +kernel

private def box12134_8_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram44_right 0 0 3 10 (-68451477373796) true).map Grid.toRows)
private def box12134_8_gram58_right : Option (Grid 12) := box12134_8_gram58_rightRows.map Grid.ofRows
private theorem box12134_8_gram58_right_eq : splitChild? row12134Orientation.signs box12134_8_gram44_right 0 0 3 10 (-68451477373796) true = box12134_8_gram58_right := by decide +kernel

private theorem box12134_8_gram59_run : box12134_8_gram58_left.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram58_left :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram58_left

private def box12134_8_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram58_left 0 0 9 10 (68451477373796) false).map Grid.toRows)
private def box12134_8_gram59_left : Option (Grid 12) := box12134_8_gram59_leftRows.map Grid.ofRows
private theorem box12134_8_gram59_left_eq : splitChild? row12134Orientation.signs box12134_8_gram58_left 0 0 9 10 (68451477373796) false = box12134_8_gram59_left := by decide +kernel

private def box12134_8_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram58_left 0 0 9 10 (68451477373796) true).map Grid.toRows)
private def box12134_8_gram59_right : Option (Grid 12) := box12134_8_gram59_rightRows.map Grid.ofRows
private theorem box12134_8_gram59_right_eq : splitChild? row12134Orientation.signs box12134_8_gram58_left 0 0 9 10 (68451477373796) true = box12134_8_gram59_right := by decide +kernel

private def box12134_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram59_left.bind (run row12134Orientation.signs 24 0x403143ba84b9b4a943a9b3a7a9b4b8a3b4a9b3a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b394b4a943a9a9b4b4a997a4a893))).map Grid.toRows)
private def box12134_8_gram60_run0 : Option (Grid 12) := box12134_8_gram60_run0Rows.map Grid.ofRows
private theorem box12134_8_gram60_run0_eq : (box12134_8_gram59_left.bind (run row12134Orientation.signs 24 0x403143ba84b9b4a943a9b3a7a9b4b8a3b4a9b3a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b394b4a943a9a9b4b4a997a4a893)) = box12134_8_gram60_run0 := by decide +kernel

private theorem box12134_8_gram60_run : box12134_8_gram59_left.bind (run row12134Orientation.signs 24 0x403143ba84b9b4a943a9b3a7a9b4b8a3b4a9b3a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b394b4a943a9a9b4b4a997a4a893) = box12134_8_gram60_run0 :=
  box12134_8_gram60_run0_eq

private def box12134_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram60_run0 0 0 3 9 (91561698861648) false).map Grid.toRows)
private def box12134_8_gram60_left : Option (Grid 12) := box12134_8_gram60_leftRows.map Grid.ofRows
private theorem box12134_8_gram60_left_eq : splitChild? row12134Orientation.signs box12134_8_gram60_run0 0 0 3 9 (91561698861648) false = box12134_8_gram60_left := by decide +kernel

private def box12134_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram60_run0 0 0 3 9 (91561698861648) true).map Grid.toRows)
private def box12134_8_gram60_right : Option (Grid 12) := box12134_8_gram60_rightRows.map Grid.ofRows
private theorem box12134_8_gram60_right_eq : splitChild? row12134Orientation.signs box12134_8_gram60_run0 0 0 3 9 (91561698861648) true = box12134_8_gram60_right := by decide +kernel

private def box12134_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram60_left.bind (run row12134Orientation.signs 4 0x93a797a397838740))).map Grid.toRows)
private def box12134_8_gram61_run0 : Option (Grid 12) := box12134_8_gram61_run0Rows.map Grid.ofRows
private theorem box12134_8_gram61_run0_eq : (box12134_8_gram60_left.bind (run row12134Orientation.signs 4 0x93a797a397838740)) = box12134_8_gram61_run0 := by decide +kernel

private theorem box12134_8_gram61_run : box12134_8_gram60_left.bind (run row12134Orientation.signs 4 0x93a797a397838740) = box12134_8_gram61_run0 :=
  box12134_8_gram61_run0_eq

def box12134_8_gram61 : Tree 12 := .close 4 0x93a797a397838740
private theorem box12134_8_gram61_checked : box12134_8_gram61.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram60_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram61_run (by decide +kernel)

private def box12134_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram60_right.bind (run row12134Orientation.signs 12 0x97a397838740a3b9b3a7a397b79487a3a893849397838740))).map Grid.toRows)
private def box12134_8_gram62_run0 : Option (Grid 12) := box12134_8_gram62_run0Rows.map Grid.ofRows
private theorem box12134_8_gram62_run0_eq : (box12134_8_gram60_right.bind (run row12134Orientation.signs 12 0x97a397838740a3b9b3a7a397b79487a3a893849397838740)) = box12134_8_gram62_run0 := by decide +kernel

private theorem box12134_8_gram62_run : box12134_8_gram60_right.bind (run row12134Orientation.signs 12 0x97a397838740a3b9b3a7a397b79487a3a893849397838740) = box12134_8_gram62_run0 :=
  box12134_8_gram62_run0_eq

def box12134_8_gram62 : Tree 12 := .close 12 0x97a397838740a3b9b3a7a397b79487a3a893849397838740
private theorem box12134_8_gram62_checked : box12134_8_gram62.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram60_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram62_run (by decide +kernel)

def box12134_8_gram60 : Tree 12 := .split 24 0x403143ba84b9b4a943a9b3a7a9b4b8a3b4a9b3a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b394b4a943a9a9b4b4a997a4a893 3 9 (91561698861648) box12134_8_gram61 box12134_8_gram62
private theorem box12134_8_gram60_checked : box12134_8_gram60.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram59_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram60_run box12134_8_gram60_left_eq box12134_8_gram60_right_eq box12134_8_gram61_checked box12134_8_gram62_checked

private def box12134_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram59_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_8_gram63_run0 : Option (Grid 12) := box12134_8_gram63_run0Rows.map Grid.ofRows
private theorem box12134_8_gram63_run0_eq : (box12134_8_gram59_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_8_gram63_run0 := by decide +kernel

private theorem box12134_8_gram63_run : box12134_8_gram59_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_8_gram63_run0 :=
  box12134_8_gram63_run0_eq

private def box12134_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram63_run0 0 0 3 9 (91561698861648) false).map Grid.toRows)
private def box12134_8_gram63_left : Option (Grid 12) := box12134_8_gram63_leftRows.map Grid.ofRows
private theorem box12134_8_gram63_left_eq : splitChild? row12134Orientation.signs box12134_8_gram63_run0 0 0 3 9 (91561698861648) false = box12134_8_gram63_left := by decide +kernel

private def box12134_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram63_run0 0 0 3 9 (91561698861648) true).map Grid.toRows)
private def box12134_8_gram63_right : Option (Grid 12) := box12134_8_gram63_rightRows.map Grid.ofRows
private theorem box12134_8_gram63_right_eq : splitChild? row12134Orientation.signs box12134_8_gram63_run0 0 0 3 9 (91561698861648) true = box12134_8_gram63_right := by decide +kernel

private def box12134_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram63_left.bind (run row12134Orientation.signs 2 0xb39443a9))).map Grid.toRows)
private def box12134_8_gram64_run0 : Option (Grid 12) := box12134_8_gram64_run0Rows.map Grid.ofRows
private theorem box12134_8_gram64_run0_eq : (box12134_8_gram63_left.bind (run row12134Orientation.signs 2 0xb39443a9)) = box12134_8_gram64_run0 := by decide +kernel

private theorem box12134_8_gram64_run : box12134_8_gram63_left.bind (run row12134Orientation.signs 2 0xb39443a9) = box12134_8_gram64_run0 :=
  box12134_8_gram64_run0_eq

private def box12134_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram64_run0 0 0 3 10 (-91561698861648) false).map Grid.toRows)
private def box12134_8_gram64_left : Option (Grid 12) := box12134_8_gram64_leftRows.map Grid.ofRows
private theorem box12134_8_gram64_left_eq : splitChild? row12134Orientation.signs box12134_8_gram64_run0 0 0 3 10 (-91561698861648) false = box12134_8_gram64_left := by decide +kernel

private def box12134_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram64_run0 0 0 3 10 (-91561698861648) true).map Grid.toRows)
private def box12134_8_gram64_right : Option (Grid 12) := box12134_8_gram64_rightRows.map Grid.ofRows
private theorem box12134_8_gram64_right_eq : splitChild? row12134Orientation.signs box12134_8_gram64_run0 0 0 3 10 (-91561698861648) true = box12134_8_gram64_right := by decide +kernel

private def box12134_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram64_left.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893))).map Grid.toRows)
private def box12134_8_gram65_run0 : Option (Grid 12) := box12134_8_gram65_run0Rows.map Grid.ofRows
private theorem box12134_8_gram65_run0_eq : (box12134_8_gram64_left.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893)) = box12134_8_gram65_run0 := by decide +kernel

private theorem box12134_8_gram65_run : box12134_8_gram64_left.bind (run row12134Orientation.signs 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893) = box12134_8_gram65_run0 :=
  box12134_8_gram65_run0_eq

def box12134_8_gram65 : Tree 12 := .close 12 0xb3a9b3a7b794b394a97497a3978343b943a9b3a787a3a893
private theorem box12134_8_gram65_checked : box12134_8_gram65.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram64_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram65_run (by decide +kernel)

private def box12134_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram64_right.bind (run row12134Orientation.signs 10 0x93baa3b9b3a7b794b394978343b9b3a787a3a893))).map Grid.toRows)
private def box12134_8_gram66_run0 : Option (Grid 12) := box12134_8_gram66_run0Rows.map Grid.ofRows
private theorem box12134_8_gram66_run0_eq : (box12134_8_gram64_right.bind (run row12134Orientation.signs 10 0x93baa3b9b3a7b794b394978343b9b3a787a3a893)) = box12134_8_gram66_run0 := by decide +kernel

private theorem box12134_8_gram66_run : box12134_8_gram64_right.bind (run row12134Orientation.signs 10 0x93baa3b9b3a7b794b394978343b9b3a787a3a893) = box12134_8_gram66_run0 :=
  box12134_8_gram66_run0_eq

def box12134_8_gram66 : Tree 12 := .close 10 0x93baa3b9b3a7b794b394978343b9b3a787a3a893
private theorem box12134_8_gram66_checked : box12134_8_gram66.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram64_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram66_run (by decide +kernel)

def box12134_8_gram64 : Tree 12 := .split 2 0xb39443a9 3 10 (-91561698861648) box12134_8_gram65 box12134_8_gram66
private theorem box12134_8_gram64_checked : box12134_8_gram64.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram63_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram64_run box12134_8_gram64_left_eq box12134_8_gram64_right_eq box12134_8_gram65_checked box12134_8_gram66_checked

private theorem box12134_8_gram67_run : box12134_8_gram63_right.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram63_right :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram63_right

private def box12134_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram63_right 0 0 3 10 (-91561698861648) false).map Grid.toRows)
private def box12134_8_gram67_left : Option (Grid 12) := box12134_8_gram67_leftRows.map Grid.ofRows
private theorem box12134_8_gram67_left_eq : splitChild? row12134Orientation.signs box12134_8_gram63_right 0 0 3 10 (-91561698861648) false = box12134_8_gram67_left := by decide +kernel

private def box12134_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram63_right 0 0 3 10 (-91561698861648) true).map Grid.toRows)
private def box12134_8_gram67_right : Option (Grid 12) := box12134_8_gram67_rightRows.map Grid.ofRows
private theorem box12134_8_gram67_right_eq : splitChild? row12134Orientation.signs box12134_8_gram63_right 0 0 3 10 (-91561698861648) true = box12134_8_gram67_right := by decide +kernel

private def box12134_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram67_left.bind (run row12134Orientation.signs 14 0xa073a043704340314310403143b9b3a7b794b394978343a987a3a893))).map Grid.toRows)
private def box12134_8_gram68_run0 : Option (Grid 12) := box12134_8_gram68_run0Rows.map Grid.ofRows
private theorem box12134_8_gram68_run0_eq : (box12134_8_gram67_left.bind (run row12134Orientation.signs 14 0xa073a043704340314310403143b9b3a7b794b394978343a987a3a893)) = box12134_8_gram68_run0 := by decide +kernel

private theorem box12134_8_gram68_run : box12134_8_gram67_left.bind (run row12134Orientation.signs 14 0xa073a043704340314310403143b9b3a7b794b394978343a987a3a893) = box12134_8_gram68_run0 :=
  box12134_8_gram68_run0_eq

def box12134_8_gram68 : Tree 12 := .close 14 0xa073a043704340314310403143b9b3a7b794b394978343a987a3a893
private theorem box12134_8_gram68_checked : box12134_8_gram68.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram67_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram68_run (by decide +kernel)

private def box12134_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram67_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_8_gram69_run0 : Option (Grid 12) := box12134_8_gram69_run0Rows.map Grid.ofRows
private theorem box12134_8_gram69_run0_eq : (box12134_8_gram67_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_8_gram69_run0 := by decide +kernel

private theorem box12134_8_gram69_run : box12134_8_gram67_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_8_gram69_run0 :=
  box12134_8_gram69_run0_eq

def box12134_8_gram69 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_8_gram69_checked : box12134_8_gram69.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram67_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram69_run (by decide +kernel)

def box12134_8_gram67 : Tree 12 := .split 0 0x0 3 10 (-91561698861648) box12134_8_gram68 box12134_8_gram69
private theorem box12134_8_gram67_checked : box12134_8_gram67.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram63_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram67_run box12134_8_gram67_left_eq box12134_8_gram67_right_eq box12134_8_gram68_checked box12134_8_gram69_checked

def box12134_8_gram63 : Tree 12 := .split 1 0xb4a9 3 9 (91561698861648) box12134_8_gram64 box12134_8_gram67
private theorem box12134_8_gram63_checked : box12134_8_gram63.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram59_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram63_run box12134_8_gram63_left_eq box12134_8_gram63_right_eq box12134_8_gram64_checked box12134_8_gram67_checked

def box12134_8_gram59 : Tree 12 := .split 0 0x0 9 10 (68451477373796) box12134_8_gram60 box12134_8_gram63
private theorem box12134_8_gram59_checked : box12134_8_gram59.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram58_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram59_run box12134_8_gram59_left_eq box12134_8_gram59_right_eq box12134_8_gram60_checked box12134_8_gram63_checked

private theorem box12134_8_gram70_run : box12134_8_gram58_right.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram58_right :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram58_right

private def box12134_8_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram58_right 0 0 9 10 (68451477373796) false).map Grid.toRows)
private def box12134_8_gram70_left : Option (Grid 12) := box12134_8_gram70_leftRows.map Grid.ofRows
private theorem box12134_8_gram70_left_eq : splitChild? row12134Orientation.signs box12134_8_gram58_right 0 0 9 10 (68451477373796) false = box12134_8_gram70_left := by decide +kernel

private def box12134_8_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram58_right 0 0 9 10 (68451477373796) true).map Grid.toRows)
private def box12134_8_gram70_right : Option (Grid 12) := box12134_8_gram70_rightRows.map Grid.ofRows
private theorem box12134_8_gram70_right_eq : splitChild? row12134Orientation.signs box12134_8_gram58_right 0 0 9 10 (68451477373796) true = box12134_8_gram70_right := by decide +kernel

private def box12134_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram70_left.bind (run row12134Orientation.signs 32 0xb076b7a47084607474837043403164b0431043ba84b964b9b3a7b07696b5b0a4b894b794b394a394a09490a397838473a0737043403195808740431043ba84b9b3a7a9b490a4b794b394a394a094b8a390a3a8939783a073a0439043704340318740431084b9b4a943a9a9b4b394a394b8a340314310b4a943a9a9b4b39440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b490314031b4a943a9a9b491749783b4a997a487a3a893))).map Grid.toRows)
private def box12134_8_gram71_run0 : Option (Grid 12) := box12134_8_gram71_run0Rows.map Grid.ofRows
private theorem box12134_8_gram71_run0_eq : (box12134_8_gram70_left.bind (run row12134Orientation.signs 32 0xb076b7a47084607474837043403164b0431043ba84b964b9b3a7b07696b5b0a4b894b794b394a394a09490a397838473a0737043403195808740431043ba84b9b3a7a9b490a4b794b394a394a094b8a390a3a8939783a073a0439043704340318740431084b9b4a943a9a9b4b394a394b8a340314310b4a943a9a9b4b39440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b490314031b4a943a9a9b491749783b4a997a487a3a893)) = box12134_8_gram71_run0 := by decide +kernel

private def box12134_8_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram71_run0.bind (run row12134Orientation.signs 32 0xb076b7a47084607474837043403164b0431043ba84b964b9b3a7b07696b5b0a4b894b794b394a394a09490a397838473a0737043403195808740431043ba84b9b3a7a9b490a4b794b394a394a094b8a390a3a8939783a073a0439043704340318740431084b9b4a943a9a9b4b394a394b8a3))).map Grid.toRows)
private def box12134_8_gram71_run32 : Option (Grid 12) := box12134_8_gram71_run32Rows.map Grid.ofRows
private theorem box12134_8_gram71_run32_eq : (box12134_8_gram71_run0.bind (run row12134Orientation.signs 32 0xb076b7a47084607474837043403164b0431043ba84b964b9b3a7b07696b5b0a4b894b794b394a394a09490a397838473a0737043403195808740431043ba84b9b3a7a9b490a4b794b394a394a094b8a390a3a8939783a073a0439043704340318740431084b9b4a943a9a9b4b394a394b8a3)) = box12134_8_gram71_run32 := by decide +kernel

private def box12134_8_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram71_run32.bind (run row12134Orientation.signs 25 0xb076b7a47084607474837043403164b0431043ba84b964b9b3a7b07696b5b0a4b894b794b394a394a09490a397838473a073))).map Grid.toRows)
private def box12134_8_gram71_run64 : Option (Grid 12) := box12134_8_gram71_run64Rows.map Grid.ofRows
private theorem box12134_8_gram71_run64_eq : (box12134_8_gram71_run32.bind (run row12134Orientation.signs 25 0xb076b7a47084607474837043403164b0431043ba84b964b9b3a7b07696b5b0a4b894b794b394a394a09490a397838473a073)) = box12134_8_gram71_run64 := by decide +kernel

private theorem box12134_8_gram71_run : box12134_8_gram70_left.bind (run row12134Orientation.signs 89 0xb076b7a47084607474837043403164b0431043ba84b964b9b3a7b07696b5b0a4b894b794b394a394a09490a397838473a0737043403195808740431043ba84b9b3a7a9b490a4b794b394a394a094b8a390a3a8939783a073a0439043704340318740431084b9b4a943a9a9b4b394a394b8a340314310b4a943a9a9b4b39440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b490314031b4a943a9a9b491749783b4a997a487a3a893) = box12134_8_gram71_run64 :=
  run_from_eq row12134Orientation.signs 32 57 0xb076b7a47084607474837043403164b0431043ba84b964b9b3a7b07696b5b0a4b894b794b394a394a09490a397838473a0737043403195808740431043ba84b9b3a7a9b490a4b794b394a394a094b8a390a3a8939783a073a0439043704340318740431084b9b4a943a9a9b4b394a394b8a340314310b4a943a9a9b4b39440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b490314031b4a943a9a9b491749783b4a997a487a3a893 box12134_8_gram71_run0_eq (run_from_eq row12134Orientation.signs 32 25 0xb076b7a47084607474837043403164b0431043ba84b964b9b3a7b07696b5b0a4b894b794b394a394a09490a397838473a0737043403195808740431043ba84b9b3a7a9b490a4b794b394a394a094b8a390a3a8939783a073a0439043704340318740431084b9b4a943a9a9b4b394a394b8a3 box12134_8_gram71_run32_eq (box12134_8_gram71_run64_eq))

def box12134_8_gram71 : Tree 12 := .close 89 0xb076b7a47084607474837043403164b0431043ba84b964b9b3a7b07696b5b0a4b894b794b394a394a09490a397838473a0737043403195808740431043ba84b9b3a7a9b490a4b794b394a394a094b8a390a3a8939783a073a0439043704340318740431084b9b4a943a9a9b4b394a394b8a340314310b4a943a9a9b4b39440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b490314031b4a943a9a9b491749783b4a997a487a3a893
private theorem box12134_8_gram71_checked : box12134_8_gram71.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram70_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram71_run (by decide +kernel)

private def box12134_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram70_right.bind (run row12134Orientation.signs 2 0x403143a9))).map Grid.toRows)
private def box12134_8_gram72_run0 : Option (Grid 12) := box12134_8_gram72_run0Rows.map Grid.ofRows
private theorem box12134_8_gram72_run0_eq : (box12134_8_gram70_right.bind (run row12134Orientation.signs 2 0x403143a9)) = box12134_8_gram72_run0 := by decide +kernel

private theorem box12134_8_gram72_run : box12134_8_gram70_right.bind (run row12134Orientation.signs 2 0x403143a9) = box12134_8_gram72_run0 :=
  box12134_8_gram72_run0_eq

private def box12134_8_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram72_run0 0 0 3 9 (91561698861648) false).map Grid.toRows)
private def box12134_8_gram72_left : Option (Grid 12) := box12134_8_gram72_leftRows.map Grid.ofRows
private theorem box12134_8_gram72_left_eq : splitChild? row12134Orientation.signs box12134_8_gram72_run0 0 0 3 9 (91561698861648) false = box12134_8_gram72_left := by decide +kernel

private def box12134_8_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram72_run0 0 0 3 9 (91561698861648) true).map Grid.toRows)
private def box12134_8_gram72_right : Option (Grid 12) := box12134_8_gram72_rightRows.map Grid.ofRows
private theorem box12134_8_gram72_right_eq : splitChild? row12134Orientation.signs box12134_8_gram72_run0 0 0 3 9 (91561698861648) true = box12134_8_gram72_right := by decide +kernel

private def box12134_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram72_left.bind (run row12134Orientation.signs 6 0x4031431043a9b39440314310))).map Grid.toRows)
private def box12134_8_gram73_run0 : Option (Grid 12) := box12134_8_gram73_run0Rows.map Grid.ofRows
private theorem box12134_8_gram73_run0_eq : (box12134_8_gram72_left.bind (run row12134Orientation.signs 6 0x4031431043a9b39440314310)) = box12134_8_gram73_run0 := by decide +kernel

private theorem box12134_8_gram73_run : box12134_8_gram72_left.bind (run row12134Orientation.signs 6 0x4031431043a9b39440314310) = box12134_8_gram73_run0 :=
  box12134_8_gram73_run0_eq

private def box12134_8_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram73_run0 0 0 3 10 (-45341255885944) false).map Grid.toRows)
private def box12134_8_gram73_left : Option (Grid 12) := box12134_8_gram73_leftRows.map Grid.ofRows
private theorem box12134_8_gram73_left_eq : splitChild? row12134Orientation.signs box12134_8_gram73_run0 0 0 3 10 (-45341255885944) false = box12134_8_gram73_left := by decide +kernel

private def box12134_8_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram73_run0 0 0 3 10 (-45341255885944) true).map Grid.toRows)
private def box12134_8_gram73_right : Option (Grid 12) := box12134_8_gram73_rightRows.map Grid.ofRows
private theorem box12134_8_gram73_right_eq : splitChild? row12134Orientation.signs box12134_8_gram73_run0 0 0 3 10 (-45341255885944) true = box12134_8_gram73_right := by decide +kernel

private def box12134_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram73_left.bind (run row12134Orientation.signs 7 0xa3b9b3a7b794b394978387a3a893))).map Grid.toRows)
private def box12134_8_gram74_run0 : Option (Grid 12) := box12134_8_gram74_run0Rows.map Grid.ofRows
private theorem box12134_8_gram74_run0_eq : (box12134_8_gram73_left.bind (run row12134Orientation.signs 7 0xa3b9b3a7b794b394978387a3a893)) = box12134_8_gram74_run0 := by decide +kernel

private theorem box12134_8_gram74_run : box12134_8_gram73_left.bind (run row12134Orientation.signs 7 0xa3b9b3a7b794b394978387a3a893) = box12134_8_gram74_run0 :=
  box12134_8_gram74_run0_eq

def box12134_8_gram74 : Tree 12 := .close 7 0xa3b9b3a7b794b394978387a3a893
private theorem box12134_8_gram74_checked : box12134_8_gram74.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram73_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram74_run (by decide +kernel)

private def box12134_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram73_right.bind (run row12134Orientation.signs 16 0x304143bab3a7b794a394b4a3431097834031431043bab3a9b3a787a340314310))).map Grid.toRows)
private def box12134_8_gram75_run0 : Option (Grid 12) := box12134_8_gram75_run0Rows.map Grid.ofRows
private theorem box12134_8_gram75_run0_eq : (box12134_8_gram73_right.bind (run row12134Orientation.signs 16 0x304143bab3a7b794a394b4a3431097834031431043bab3a9b3a787a340314310)) = box12134_8_gram75_run0 := by decide +kernel

private theorem box12134_8_gram75_run : box12134_8_gram73_right.bind (run row12134Orientation.signs 16 0x304143bab3a7b794a394b4a3431097834031431043bab3a9b3a787a340314310) = box12134_8_gram75_run0 :=
  box12134_8_gram75_run0_eq

def box12134_8_gram75 : Tree 12 := .close 16 0x304143bab3a7b794a394b4a3431097834031431043bab3a9b3a787a340314310
private theorem box12134_8_gram75_checked : box12134_8_gram75.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram73_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram75_run (by decide +kernel)

def box12134_8_gram73 : Tree 12 := .split 6 0x4031431043a9b39440314310 3 10 (-45341255885944) box12134_8_gram74 box12134_8_gram75
private theorem box12134_8_gram73_checked : box12134_8_gram73.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram72_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram73_run box12134_8_gram73_left_eq box12134_8_gram73_right_eq box12134_8_gram74_checked box12134_8_gram75_checked

private def box12134_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram72_right.bind (run row12134Orientation.signs 10 0x40314310b76575a34031431043a9b39440314310))).map Grid.toRows)
private def box12134_8_gram76_run0 : Option (Grid 12) := box12134_8_gram76_run0Rows.map Grid.ofRows
private theorem box12134_8_gram76_run0_eq : (box12134_8_gram72_right.bind (run row12134Orientation.signs 10 0x40314310b76575a34031431043a9b39440314310)) = box12134_8_gram76_run0 := by decide +kernel

private theorem box12134_8_gram76_run : box12134_8_gram72_right.bind (run row12134Orientation.signs 10 0x40314310b76575a34031431043a9b39440314310) = box12134_8_gram76_run0 :=
  box12134_8_gram76_run0_eq

private def box12134_8_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram76_run0 0 0 9 10 (91561698861648) false).map Grid.toRows)
private def box12134_8_gram76_left : Option (Grid 12) := box12134_8_gram76_leftRows.map Grid.ofRows
private theorem box12134_8_gram76_left_eq : splitChild? row12134Orientation.signs box12134_8_gram76_run0 0 0 9 10 (91561698861648) false = box12134_8_gram76_left := by decide +kernel

private def box12134_8_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram76_run0 0 0 9 10 (91561698861648) true).map Grid.toRows)
private def box12134_8_gram76_right : Option (Grid 12) := box12134_8_gram76_rightRows.map Grid.ofRows
private theorem box12134_8_gram76_right_eq : splitChild? row12134Orientation.signs box12134_8_gram76_run0 0 0 9 10 (91561698861648) true = box12134_8_gram76_right := by decide +kernel

private def box12134_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram76_left.bind (run row12134Orientation.signs 14 0x304143bab3a7b794b394a394978387404310849340314310b4a943a9))).map Grid.toRows)
private def box12134_8_gram77_run0 : Option (Grid 12) := box12134_8_gram77_run0Rows.map Grid.ofRows
private theorem box12134_8_gram77_run0_eq : (box12134_8_gram76_left.bind (run row12134Orientation.signs 14 0x304143bab3a7b794b394a394978387404310849340314310b4a943a9)) = box12134_8_gram77_run0 := by decide +kernel

private theorem box12134_8_gram77_run : box12134_8_gram76_left.bind (run row12134Orientation.signs 14 0x304143bab3a7b794b394a394978387404310849340314310b4a943a9) = box12134_8_gram77_run0 :=
  box12134_8_gram77_run0_eq

def box12134_8_gram77 : Tree 12 := .close 14 0x304143bab3a7b794b394a394978387404310849340314310b4a943a9
private theorem box12134_8_gram77_checked : box12134_8_gram77.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram76_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram77_run (by decide +kernel)

private def box12134_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram76_right.bind (run row12134Orientation.signs 7 0x304143bab4a9b3a9b3a7a3944310))).map Grid.toRows)
private def box12134_8_gram78_run0 : Option (Grid 12) := box12134_8_gram78_run0Rows.map Grid.ofRows
private theorem box12134_8_gram78_run0_eq : (box12134_8_gram76_right.bind (run row12134Orientation.signs 7 0x304143bab4a9b3a9b3a7a3944310)) = box12134_8_gram78_run0 := by decide +kernel

private theorem box12134_8_gram78_run : box12134_8_gram76_right.bind (run row12134Orientation.signs 7 0x304143bab4a9b3a9b3a7a3944310) = box12134_8_gram78_run0 :=
  box12134_8_gram78_run0_eq

def box12134_8_gram78 : Tree 12 := .close 7 0x304143bab4a9b3a9b3a7a3944310
private theorem box12134_8_gram78_checked : box12134_8_gram78.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram76_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram78_run (by decide +kernel)

def box12134_8_gram76 : Tree 12 := .split 10 0x40314310b76575a34031431043a9b39440314310 9 10 (91561698861648) box12134_8_gram77 box12134_8_gram78
private theorem box12134_8_gram76_checked : box12134_8_gram76.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram72_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram76_run box12134_8_gram76_left_eq box12134_8_gram76_right_eq box12134_8_gram77_checked box12134_8_gram78_checked

def box12134_8_gram72 : Tree 12 := .split 2 0x403143a9 3 9 (91561698861648) box12134_8_gram73 box12134_8_gram76
private theorem box12134_8_gram72_checked : box12134_8_gram72.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram70_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram72_run box12134_8_gram72_left_eq box12134_8_gram72_right_eq box12134_8_gram73_checked box12134_8_gram76_checked

def box12134_8_gram70 : Tree 12 := .split 0 0x0 9 10 (68451477373796) box12134_8_gram71 box12134_8_gram72
private theorem box12134_8_gram70_checked : box12134_8_gram70.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram58_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram70_run box12134_8_gram70_left_eq box12134_8_gram70_right_eq box12134_8_gram71_checked box12134_8_gram72_checked

def box12134_8_gram58 : Tree 12 := .split 0 0x0 3 10 (-68451477373796) box12134_8_gram59 box12134_8_gram70
private theorem box12134_8_gram58_checked : box12134_8_gram58.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram44_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram58_run box12134_8_gram58_left_eq box12134_8_gram58_right_eq box12134_8_gram59_checked box12134_8_gram70_checked

def box12134_8_gram44 : Tree 12 := .split 2 0xb4a997a4 3 9 (68451477373796) box12134_8_gram45 box12134_8_gram58
theorem box12134_8_gram44_checked : box12134_8_gram44.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram43_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram44_run box12134_8_gram44_left_eq box12134_8_gram44_right_eq box12134_8_gram45_checked box12134_8_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
