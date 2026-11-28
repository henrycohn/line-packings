module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box15.Bounds

/-! # Gram checks for row 30243 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30243_15_gram9_run : box30243_15_gram1_right.bind (run row30243Orientation.signs 0 0x0) = box30243_15_gram1_right :=
  run_from_zero row30243Orientation.signs 0 box30243_15_gram1_right

private def box30243_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram1_right 0 0 1 3 (84571231720936) false).map Grid.toRows)
private def box30243_15_gram9_left : Option (Grid 12) := box30243_15_gram9_leftRows.map Grid.ofRows
private theorem box30243_15_gram9_left_eq : splitChild? row30243Orientation.signs box30243_15_gram1_right 0 0 1 3 (84571231720936) false = box30243_15_gram9_left := by decide +kernel

private def box30243_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram1_right 0 0 1 3 (84571231720936) true).map Grid.toRows)
private def box30243_15_gram9_right : Option (Grid 12) := box30243_15_gram9_rightRows.map Grid.ofRows
private theorem box30243_15_gram9_right_eq : splitChild? row30243Orientation.signs box30243_15_gram1_right 0 0 1 3 (84571231720936) true = box30243_15_gram9_right := by decide +kernel

private def box30243_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram9_left.bind (run row30243Orientation.signs 2 0x71837153))).map Grid.toRows)
private def box30243_15_gram10_run0 : Option (Grid 12) := box30243_15_gram10_run0Rows.map Grid.ofRows
private theorem box30243_15_gram10_run0_eq : (box30243_15_gram9_left.bind (run row30243Orientation.signs 2 0x71837153)) = box30243_15_gram10_run0 := by decide +kernel

private theorem box30243_15_gram10_run : box30243_15_gram9_left.bind (run row30243Orientation.signs 2 0x71837153) = box30243_15_gram10_run0 :=
  box30243_15_gram10_run0_eq

private def box30243_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram10_run0 0 0 3 4 (41618401146609) false).map Grid.toRows)
private def box30243_15_gram10_left : Option (Grid 12) := box30243_15_gram10_leftRows.map Grid.ofRows
private theorem box30243_15_gram10_left_eq : splitChild? row30243Orientation.signs box30243_15_gram10_run0 0 0 3 4 (41618401146609) false = box30243_15_gram10_left := by decide +kernel

private def box30243_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram10_run0 0 0 3 4 (41618401146609) true).map Grid.toRows)
private def box30243_15_gram10_right : Option (Grid 12) := box30243_15_gram10_rightRows.map Grid.ofRows
private theorem box30243_15_gram10_right_eq : splitChild? row30243Orientation.signs box30243_15_gram10_run0 0 0 3 4 (41618401146609) true = box30243_15_gram10_right := by decide +kernel

private def box30243_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram10_left.bind (run row30243Orientation.signs 2 0x64304031))).map Grid.toRows)
private def box30243_15_gram11_run0 : Option (Grid 12) := box30243_15_gram11_run0Rows.map Grid.ofRows
private theorem box30243_15_gram11_run0_eq : (box30243_15_gram10_left.bind (run row30243Orientation.signs 2 0x64304031)) = box30243_15_gram11_run0 := by decide +kernel

private theorem box30243_15_gram11_run : box30243_15_gram10_left.bind (run row30243Orientation.signs 2 0x64304031) = box30243_15_gram11_run0 :=
  box30243_15_gram11_run0_eq

private def box30243_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram11_run0 0 0 1 3 (57223801837269) false).map Grid.toRows)
private def box30243_15_gram11_left : Option (Grid 12) := box30243_15_gram11_leftRows.map Grid.ofRows
private theorem box30243_15_gram11_left_eq : splitChild? row30243Orientation.signs box30243_15_gram11_run0 0 0 1 3 (57223801837269) false = box30243_15_gram11_left := by decide +kernel

private def box30243_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram11_run0 0 0 1 3 (57223801837269) true).map Grid.toRows)
private def box30243_15_gram11_right : Option (Grid 12) := box30243_15_gram11_rightRows.map Grid.ofRows
private theorem box30243_15_gram11_right_eq : splitChild? row30243Orientation.signs box30243_15_gram11_run0 0 0 1 3 (57223801837269) true = box30243_15_gram11_right := by decide +kernel

private def box30243_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram11_left.bind (run row30243Orientation.signs 3 0x217081757153))).map Grid.toRows)
private def box30243_15_gram12_run0 : Option (Grid 12) := box30243_15_gram12_run0Rows.map Grid.ofRows
private theorem box30243_15_gram12_run0_eq : (box30243_15_gram11_left.bind (run row30243Orientation.signs 3 0x217081757153)) = box30243_15_gram12_run0 := by decide +kernel

private theorem box30243_15_gram12_run : box30243_15_gram11_left.bind (run row30243Orientation.signs 3 0x217081757153) = box30243_15_gram12_run0 :=
  box30243_15_gram12_run0_eq

private def box30243_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram12_run0 0 0 3 4 (24810355496326) false).map Grid.toRows)
private def box30243_15_gram12_left : Option (Grid 12) := box30243_15_gram12_leftRows.map Grid.ofRows
private theorem box30243_15_gram12_left_eq : splitChild? row30243Orientation.signs box30243_15_gram12_run0 0 0 3 4 (24810355496326) false = box30243_15_gram12_left := by decide +kernel

private def box30243_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram12_run0 0 0 3 4 (24810355496326) true).map Grid.toRows)
private def box30243_15_gram12_right : Option (Grid 12) := box30243_15_gram12_rightRows.map Grid.ofRows
private theorem box30243_15_gram12_right_eq : splitChild? row30243Orientation.signs box30243_15_gram12_run0 0 0 3 4 (24810355496326) true = box30243_15_gram12_right := by decide +kernel

private def box30243_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram12_left.bind (run row30243Orientation.signs 31 0x64ba9143a68193819143614393816120914360439381643164ba9143a6819381612091439381a3549143b4979384a574a174845374536053504154314031))).map Grid.toRows)
private def box30243_15_gram13_run0 : Option (Grid 12) := box30243_15_gram13_run0Rows.map Grid.ofRows
private theorem box30243_15_gram13_run0_eq : (box30243_15_gram12_left.bind (run row30243Orientation.signs 31 0x64ba9143a68193819143614393816120914360439381643164ba9143a6819381612091439381a3549143b4979384a574a174845374536053504154314031)) = box30243_15_gram13_run0 := by decide +kernel

private theorem box30243_15_gram13_run : box30243_15_gram12_left.bind (run row30243Orientation.signs 31 0x64ba9143a68193819143614393816120914360439381643164ba9143a6819381612091439381a3549143b4979384a574a174845374536053504154314031) = box30243_15_gram13_run0 :=
  box30243_15_gram13_run0_eq

private def box30243_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram13_run0 0 0 1 3 (43550086895435) false).map Grid.toRows)
private def box30243_15_gram13_left : Option (Grid 12) := box30243_15_gram13_leftRows.map Grid.ofRows
private theorem box30243_15_gram13_left_eq : splitChild? row30243Orientation.signs box30243_15_gram13_run0 0 0 1 3 (43550086895435) false = box30243_15_gram13_left := by decide +kernel

private def box30243_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram13_run0 0 0 1 3 (43550086895435) true).map Grid.toRows)
private def box30243_15_gram13_right : Option (Grid 12) := box30243_15_gram13_rightRows.map Grid.ofRows
private theorem box30243_15_gram13_right_eq : splitChild? row30243Orientation.signs box30243_15_gram13_run0 0 0 1 3 (43550086895435) true = box30243_15_gram13_right := by decide +kernel

private def box30243_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram13_left.bind (run row30243Orientation.signs 32 0xa19891a7a197a9b6a186a673867376536543914361526542a98197817681938196316431423196ba64baa6b9a9b6a186a3543254a57365439143614361526542a981a681968193819631863164314231612064baa3543254a5736543914361436043a6819381863142702170612064ba61a8a35491436043a681938170418631612064ba61a8b4978175a574a174a1547453715391436043a68193814251863154314031))).map Grid.toRows)
private def box30243_15_gram14_run0 : Option (Grid 12) := box30243_15_gram14_run0Rows.map Grid.ofRows
private theorem box30243_15_gram14_run0_eq : (box30243_15_gram13_left.bind (run row30243Orientation.signs 32 0xa19891a7a197a9b6a186a673867376536543914361526542a98197817681938196316431423196ba64baa6b9a9b6a186a3543254a57365439143614361526542a981a681968193819631863164314231612064baa3543254a5736543914361436043a6819381863142702170612064ba61a8a35491436043a681938170418631612064ba61a8b4978175a574a174a1547453715391436043a68193814251863154314031)) = box30243_15_gram14_run0 := by decide +kernel

private def box30243_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram14_run0.bind (run row30243Orientation.signs 32 0xa19891a7a197a9b6a186a673867376536543914361526542a98197817681938196316431423196ba64baa6b9a9b6a186a3543254a57365439143614361526542a981a681968193819631863164314231612064baa3543254a5736543914361436043a681))).map Grid.toRows)
private def box30243_15_gram14_run32 : Option (Grid 12) := box30243_15_gram14_run32Rows.map Grid.ofRows
private theorem box30243_15_gram14_run32_eq : (box30243_15_gram14_run0.bind (run row30243Orientation.signs 32 0xa19891a7a197a9b6a186a673867376536543914361526542a98197817681938196316431423196ba64baa6b9a9b6a186a3543254a57365439143614361526542a981a681968193819631863164314231612064baa3543254a5736543914361436043a681)) = box30243_15_gram14_run32 := by decide +kernel

private def box30243_15_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram14_run32.bind (run row30243Orientation.signs 18 0xa19891a7a197a9b6a186a673867376536543914361526542a98197817681938196316431))).map Grid.toRows)
private def box30243_15_gram14_run64 : Option (Grid 12) := box30243_15_gram14_run64Rows.map Grid.ofRows
private theorem box30243_15_gram14_run64_eq : (box30243_15_gram14_run32.bind (run row30243Orientation.signs 18 0xa19891a7a197a9b6a186a673867376536543914361526542a98197817681938196316431)) = box30243_15_gram14_run64 := by decide +kernel

private theorem box30243_15_gram14_run : box30243_15_gram13_left.bind (run row30243Orientation.signs 82 0xa19891a7a197a9b6a186a673867376536543914361526542a98197817681938196316431423196ba64baa6b9a9b6a186a3543254a57365439143614361526542a981a681968193819631863164314231612064baa3543254a5736543914361436043a6819381863142702170612064ba61a8a35491436043a681938170418631612064ba61a8b4978175a574a174a1547453715391436043a68193814251863154314031) = box30243_15_gram14_run64 :=
  run_from_eq row30243Orientation.signs 32 50 0xa19891a7a197a9b6a186a673867376536543914361526542a98197817681938196316431423196ba64baa6b9a9b6a186a3543254a57365439143614361526542a981a681968193819631863164314231612064baa3543254a5736543914361436043a6819381863142702170612064ba61a8a35491436043a681938170418631612064ba61a8b4978175a574a174a1547453715391436043a68193814251863154314031 box30243_15_gram14_run0_eq (run_from_eq row30243Orientation.signs 32 18 0xa19891a7a197a9b6a186a673867376536543914361526542a98197817681938196316431423196ba64baa6b9a9b6a186a3543254a57365439143614361526542a981a681968193819631863164314231612064baa3543254a5736543914361436043a681 box30243_15_gram14_run32_eq (box30243_15_gram14_run64_eq))

def box30243_15_gram14 : Tree 12 := .close 82 0xa19891a7a197a9b6a186a673867376536543914361526542a98197817681938196316431423196ba64baa6b9a9b6a186a3543254a57365439143614361526542a981a681968193819631863164314231612064baa3543254a5736543914361436043a6819381863142702170612064ba61a8a35491436043a681938170418631612064ba61a8b4978175a574a174a1547453715391436043a68193814251863154314031
private theorem box30243_15_gram14_checked : box30243_15_gram14.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box30243_15_gram14_run (by decide +kernel)

private def box30243_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram13_right.bind (run row30243Orientation.signs 11 0x64a774a676a4a6737653745376436531643154316130))).map Grid.toRows)
private def box30243_15_gram15_run0 : Option (Grid 12) := box30243_15_gram15_run0Rows.map Grid.ofRows
private theorem box30243_15_gram15_run0_eq : (box30243_15_gram13_right.bind (run row30243Orientation.signs 11 0x64a774a676a4a6737653745376436531643154316130)) = box30243_15_gram15_run0 := by decide +kernel

private theorem box30243_15_gram15_run : box30243_15_gram13_right.bind (run row30243Orientation.signs 11 0x64a774a676a4a6737653745376436531643154316130) = box30243_15_gram15_run0 :=
  box30243_15_gram15_run0_eq

def box30243_15_gram15 : Tree 12 := .close 11 0x64a774a676a4a6737653745376436531643154316130
private theorem box30243_15_gram15_checked : box30243_15_gram15.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box30243_15_gram15_run (by decide +kernel)

def box30243_15_gram13 : Tree 12 := .split 31 0x64ba9143a68193819143614393816120914360439381643164ba9143a6819381612091439381a3549143b4979384a574a174845374536053504154314031 1 3 (43550086895435) box30243_15_gram14 box30243_15_gram15
private theorem box30243_15_gram13_checked : box30243_15_gram13.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box30243_15_gram13_run box30243_15_gram13_left_eq box30243_15_gram13_right_eq box30243_15_gram14_checked box30243_15_gram15_checked

private def box30243_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram12_right.bind (run row30243Orientation.signs 17 0x9143938191439381914393819143938191439381914393819184a574845374535431))).map Grid.toRows)
private def box30243_15_gram16_run0 : Option (Grid 12) := box30243_15_gram16_run0Rows.map Grid.ofRows
private theorem box30243_15_gram16_run0_eq : (box30243_15_gram12_right.bind (run row30243Orientation.signs 17 0x9143938191439381914393819143938191439381914393819184a574845374535431)) = box30243_15_gram16_run0 := by decide +kernel

private theorem box30243_15_gram16_run : box30243_15_gram12_right.bind (run row30243Orientation.signs 17 0x9143938191439381914393819143938191439381914393819184a574845374535431) = box30243_15_gram16_run0 :=
  box30243_15_gram16_run0_eq

private def box30243_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram16_run0 0 0 1 3 (43550086895435) false).map Grid.toRows)
private def box30243_15_gram16_left : Option (Grid 12) := box30243_15_gram16_leftRows.map Grid.ofRows
private theorem box30243_15_gram16_left_eq : splitChild? row30243Orientation.signs box30243_15_gram16_run0 0 0 1 3 (43550086895435) false = box30243_15_gram16_left := by decide +kernel

private def box30243_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram16_run0 0 0 1 3 (43550086895435) true).map Grid.toRows)
private def box30243_15_gram16_right : Option (Grid 12) := box30243_15_gram16_rightRows.map Grid.ofRows
private theorem box30243_15_gram16_right_eq : splitChild? row30243Orientation.signs box30243_15_gram16_run0 0 0 1 3 (43550086895435) true = box30243_15_gram16_right := by decide +kernel

private def box30243_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram16_left.bind (run row30243Orientation.signs 32 0xa67376537643654264314231612064baa6b9b4a961a8a9b63254a97360439781a6819381963186314231612096ba64baa6b961a8a9b6a3543254a973a5736543914360439781a6819381963186316120a6b964b961a8a9b6a354a973a573914360439781a681938196318631643142314270217064ba61a8a35432549143a6819381a3417041863161a8b4978175a574a174a1547453715360539143a6819381425150418631543140316130))).map Grid.toRows)
private def box30243_15_gram17_run0 : Option (Grid 12) := box30243_15_gram17_run0Rows.map Grid.ofRows
private theorem box30243_15_gram17_run0_eq : (box30243_15_gram16_left.bind (run row30243Orientation.signs 32 0xa67376537643654264314231612064baa6b9b4a961a8a9b63254a97360439781a6819381963186314231612096ba64baa6b961a8a9b6a3543254a973a5736543914360439781a6819381963186316120a6b964b961a8a9b6a354a973a573914360439781a681938196318631643142314270217064ba61a8a35432549143a6819381a3417041863161a8b4978175a574a174a1547453715360539143a6819381425150418631543140316130)) = box30243_15_gram17_run0 := by decide +kernel

private def box30243_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram17_run0.bind (run row30243Orientation.signs 32 0xa67376537643654264314231612064baa6b9b4a961a8a9b63254a97360439781a6819381963186314231612096ba64baa6b961a8a9b6a3543254a973a5736543914360439781a6819381963186316120a6b964b961a8a9b6a354a973a573914360439781a681938196318631))).map Grid.toRows)
private def box30243_15_gram17_run32 : Option (Grid 12) := box30243_15_gram17_run32Rows.map Grid.ofRows
private theorem box30243_15_gram17_run32_eq : (box30243_15_gram17_run0.bind (run row30243Orientation.signs 32 0xa67376537643654264314231612064baa6b9b4a961a8a9b63254a97360439781a6819381963186314231612096ba64baa6b961a8a9b6a3543254a973a5736543914360439781a6819381963186316120a6b964b961a8a9b6a354a973a573914360439781a681938196318631)) = box30243_15_gram17_run32 := by decide +kernel

private def box30243_15_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram17_run32.bind (run row30243Orientation.signs 22 0xa67376537643654264314231612064baa6b9b4a961a8a9b63254a97360439781a68193819631863142316120))).map Grid.toRows)
private def box30243_15_gram17_run64 : Option (Grid 12) := box30243_15_gram17_run64Rows.map Grid.ofRows
private theorem box30243_15_gram17_run64_eq : (box30243_15_gram17_run32.bind (run row30243Orientation.signs 22 0xa67376537643654264314231612064baa6b9b4a961a8a9b63254a97360439781a68193819631863142316120)) = box30243_15_gram17_run64 := by decide +kernel

private theorem box30243_15_gram17_run : box30243_15_gram16_left.bind (run row30243Orientation.signs 86 0xa67376537643654264314231612064baa6b9b4a961a8a9b63254a97360439781a6819381963186314231612096ba64baa6b961a8a9b6a3543254a973a5736543914360439781a6819381963186316120a6b964b961a8a9b6a354a973a573914360439781a681938196318631643142314270217064ba61a8a35432549143a6819381a3417041863161a8b4978175a574a174a1547453715360539143a6819381425150418631543140316130) = box30243_15_gram17_run64 :=
  run_from_eq row30243Orientation.signs 32 54 0xa67376537643654264314231612064baa6b9b4a961a8a9b63254a97360439781a6819381963186314231612096ba64baa6b961a8a9b6a3543254a973a5736543914360439781a6819381963186316120a6b964b961a8a9b6a354a973a573914360439781a681938196318631643142314270217064ba61a8a35432549143a6819381a3417041863161a8b4978175a574a174a1547453715360539143a6819381425150418631543140316130 box30243_15_gram17_run0_eq (run_from_eq row30243Orientation.signs 32 22 0xa67376537643654264314231612064baa6b9b4a961a8a9b63254a97360439781a6819381963186314231612096ba64baa6b961a8a9b6a3543254a973a5736543914360439781a6819381963186316120a6b964b961a8a9b6a354a973a573914360439781a681938196318631 box30243_15_gram17_run32_eq (box30243_15_gram17_run64_eq))

def box30243_15_gram17 : Tree 12 := .close 86 0xa67376537643654264314231612064baa6b9b4a961a8a9b63254a97360439781a6819381963186314231612096ba64baa6b961a8a9b6a3543254a973a5736543914360439781a6819381963186316120a6b964b961a8a9b6a354a973a573914360439781a681938196318631643142314270217064ba61a8a35432549143a6819381a3417041863161a8b4978175a574a174a1547453715360539143a6819381425150418631543140316130
private theorem box30243_15_gram17_checked : box30243_15_gram17.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box30243_15_gram17_run (by decide +kernel)

private def box30243_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram16_right.bind (run row30243Orientation.signs 32 0xa097a9b6a086a673967376539043978196819381a34165318031a8706130a186a0868175a174a074a0546083867370637653745371539143a68193816081a0417631653154318031503140316130))).map Grid.toRows)
private def box30243_15_gram18_run0 : Option (Grid 12) := box30243_15_gram18_run0Rows.map Grid.ofRows
private theorem box30243_15_gram18_run0_eq : (box30243_15_gram16_right.bind (run row30243Orientation.signs 32 0xa097a9b6a086a673967376539043978196819381a34165318031a8706130a186a0868175a174a074a0546083867370637653745371539143a68193816081a0417631653154318031503140316130)) = box30243_15_gram18_run0 := by decide +kernel

private def box30243_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram18_run0.bind (run row30243Orientation.signs 7 0xa097a9b6a086a673967376539043))).map Grid.toRows)
private def box30243_15_gram18_run32 : Option (Grid 12) := box30243_15_gram18_run32Rows.map Grid.ofRows
private theorem box30243_15_gram18_run32_eq : (box30243_15_gram18_run0.bind (run row30243Orientation.signs 7 0xa097a9b6a086a673967376539043)) = box30243_15_gram18_run32 := by decide +kernel

private theorem box30243_15_gram18_run : box30243_15_gram16_right.bind (run row30243Orientation.signs 39 0xa097a9b6a086a673967376539043978196819381a34165318031a8706130a186a0868175a174a074a0546083867370637653745371539143a68193816081a0417631653154318031503140316130) = box30243_15_gram18_run32 :=
  run_from_eq row30243Orientation.signs 32 7 0xa097a9b6a086a673967376539043978196819381a34165318031a8706130a186a0868175a174a074a0546083867370637653745371539143a68193816081a0417631653154318031503140316130 box30243_15_gram18_run0_eq (box30243_15_gram18_run32_eq)

def box30243_15_gram18 : Tree 12 := .close 39 0xa097a9b6a086a673967376539043978196819381a34165318031a8706130a186a0868175a174a074a0546083867370637653745371539143a68193816081a0417631653154318031503140316130
private theorem box30243_15_gram18_checked : box30243_15_gram18.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box30243_15_gram18_run (by decide +kernel)

def box30243_15_gram16 : Tree 12 := .split 17 0x9143938191439381914393819143938191439381914393819184a574845374535431 1 3 (43550086895435) box30243_15_gram17 box30243_15_gram18
private theorem box30243_15_gram16_checked : box30243_15_gram16.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box30243_15_gram16_run box30243_15_gram16_left_eq box30243_15_gram16_right_eq box30243_15_gram17_checked box30243_15_gram18_checked

def box30243_15_gram12 : Tree 12 := .split 3 0x217081757153 3 4 (24810355496326) box30243_15_gram13 box30243_15_gram16
private theorem box30243_15_gram12_checked : box30243_15_gram12.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box30243_15_gram12_run box30243_15_gram12_left_eq box30243_15_gram12_right_eq box30243_15_gram13_checked box30243_15_gram16_checked

private def box30243_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram11_right.bind (run row30243Orientation.signs 32 0x76a4765374535461436165316431543174a0613064ba40a7a086b4763165a084a673a081a051a541a3416531643180316031613064bab497b786a186a3768175a684a184a174608386737063765384537453645381537153615360535043a681768165315431803140316130))).map Grid.toRows)
private def box30243_15_gram19_run0 : Option (Grid 12) := box30243_15_gram19_run0Rows.map Grid.ofRows
private theorem box30243_15_gram19_run0_eq : (box30243_15_gram11_right.bind (run row30243Orientation.signs 32 0x76a4765374535461436165316431543174a0613064ba40a7a086b4763165a084a673a081a051a541a3416531643180316031613064bab497b786a186a3768175a684a184a174608386737063765384537453645381537153615360535043a681768165315431803140316130)) = box30243_15_gram19_run0 := by decide +kernel

private def box30243_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram19_run0.bind (run row30243Orientation.signs 22 0x76a4765374535461436165316431543174a0613064ba40a7a086b4763165a084a673a081a051a541a3416531))).map Grid.toRows)
private def box30243_15_gram19_run32 : Option (Grid 12) := box30243_15_gram19_run32Rows.map Grid.ofRows
private theorem box30243_15_gram19_run32_eq : (box30243_15_gram19_run0.bind (run row30243Orientation.signs 22 0x76a4765374535461436165316431543174a0613064ba40a7a086b4763165a084a673a081a051a541a3416531)) = box30243_15_gram19_run32 := by decide +kernel

private theorem box30243_15_gram19_run : box30243_15_gram11_right.bind (run row30243Orientation.signs 54 0x76a4765374535461436165316431543174a0613064ba40a7a086b4763165a084a673a081a051a541a3416531643180316031613064bab497b786a186a3768175a684a184a174608386737063765384537453645381537153615360535043a681768165315431803140316130) = box30243_15_gram19_run32 :=
  run_from_eq row30243Orientation.signs 32 22 0x76a4765374535461436165316431543174a0613064ba40a7a086b4763165a084a673a081a051a541a3416531643180316031613064bab497b786a186a3768175a684a184a174608386737063765384537453645381537153615360535043a681768165315431803140316130 box30243_15_gram19_run0_eq (box30243_15_gram19_run32_eq)

def box30243_15_gram19 : Tree 12 := .close 54 0x76a4765374535461436165316431543174a0613064ba40a7a086b4763165a084a673a081a051a541a3416531643180316031613064bab497b786a186a3768175a684a184a174608386737063765384537453645381537153615360535043a681768165315431803140316130
private theorem box30243_15_gram19_checked : box30243_15_gram19.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box30243_15_gram19_run (by decide +kernel)

def box30243_15_gram11 : Tree 12 := .split 2 0x64304031 1 3 (57223801837269) box30243_15_gram12 box30243_15_gram19
private theorem box30243_15_gram11_checked : box30243_15_gram11.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box30243_15_gram11_run box30243_15_gram11_left_eq box30243_15_gram11_right_eq box30243_15_gram12_checked box30243_15_gram19_checked

private def box30243_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram10_right.bind (run row30243Orientation.signs 3 0x643064534031))).map Grid.toRows)
private def box30243_15_gram20_run0 : Option (Grid 12) := box30243_15_gram20_run0Rows.map Grid.ofRows
private theorem box30243_15_gram20_run0_eq : (box30243_15_gram10_right.bind (run row30243Orientation.signs 3 0x643064534031)) = box30243_15_gram20_run0 := by decide +kernel

private theorem box30243_15_gram20_run : box30243_15_gram10_right.bind (run row30243Orientation.signs 3 0x643064534031) = box30243_15_gram20_run0 :=
  box30243_15_gram20_run0_eq

private def box30243_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram20_run0 0 0 1 3 (57223801837269) false).map Grid.toRows)
private def box30243_15_gram20_left : Option (Grid 12) := box30243_15_gram20_leftRows.map Grid.ofRows
private theorem box30243_15_gram20_left_eq : splitChild? row30243Orientation.signs box30243_15_gram20_run0 0 0 1 3 (57223801837269) false = box30243_15_gram20_left := by decide +kernel

private def box30243_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram20_run0 0 0 1 3 (57223801837269) true).map Grid.toRows)
private def box30243_15_gram20_right : Option (Grid 12) := box30243_15_gram20_rightRows.map Grid.ofRows
private theorem box30243_15_gram20_right_eq : splitChild? row30243Orientation.signs box30243_15_gram20_run0 0 0 1 3 (57223801837269) true = box30243_15_gram20_right := by decide +kernel

private def box30243_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram20_left.bind (run row30243Orientation.signs 6 0x643081759184845371534031))).map Grid.toRows)
private def box30243_15_gram21_run0 : Option (Grid 12) := box30243_15_gram21_run0Rows.map Grid.ofRows
private theorem box30243_15_gram21_run0_eq : (box30243_15_gram20_left.bind (run row30243Orientation.signs 6 0x643081759184845371534031)) = box30243_15_gram21_run0 := by decide +kernel

private theorem box30243_15_gram21_run : box30243_15_gram20_left.bind (run row30243Orientation.signs 6 0x643081759184845371534031) = box30243_15_gram21_run0 :=
  box30243_15_gram21_run0_eq

private def box30243_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram21_run0 0 0 3 4 (58426446796892) false).map Grid.toRows)
private def box30243_15_gram21_left : Option (Grid 12) := box30243_15_gram21_leftRows.map Grid.ofRows
private theorem box30243_15_gram21_left_eq : splitChild? row30243Orientation.signs box30243_15_gram21_run0 0 0 3 4 (58426446796892) false = box30243_15_gram21_left := by decide +kernel

private def box30243_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram21_run0 0 0 3 4 (58426446796892) true).map Grid.toRows)
private def box30243_15_gram21_right : Option (Grid 12) := box30243_15_gram21_rightRows.map Grid.ofRows
private theorem box30243_15_gram21_right_eq : splitChild? row30243Orientation.signs box30243_15_gram21_run0 0 0 3 4 (58426446796892) true = box30243_15_gram21_right := by decide +kernel

private def box30243_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram21_left.bind (run row30243Orientation.signs 24 0x914393819143938191439381914393819143938191439381217091439381a17484537453605391435043938154314031))).map Grid.toRows)
private def box30243_15_gram22_run0 : Option (Grid 12) := box30243_15_gram22_run0Rows.map Grid.ofRows
private theorem box30243_15_gram22_run0_eq : (box30243_15_gram21_left.bind (run row30243Orientation.signs 24 0x914393819143938191439381914393819143938191439381217091439381a17484537453605391435043938154314031)) = box30243_15_gram22_run0 := by decide +kernel

private theorem box30243_15_gram22_run : box30243_15_gram21_left.bind (run row30243Orientation.signs 24 0x914393819143938191439381914393819143938191439381217091439381a17484537453605391435043938154314031) = box30243_15_gram22_run0 :=
  box30243_15_gram22_run0_eq

private def box30243_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram22_run0 0 0 1 3 (43550086895435) false).map Grid.toRows)
private def box30243_15_gram22_left : Option (Grid 12) := box30243_15_gram22_leftRows.map Grid.ofRows
private theorem box30243_15_gram22_left_eq : splitChild? row30243Orientation.signs box30243_15_gram22_run0 0 0 1 3 (43550086895435) false = box30243_15_gram22_left := by decide +kernel

private def box30243_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram22_run0 0 0 1 3 (43550086895435) true).map Grid.toRows)
private def box30243_15_gram22_right : Option (Grid 12) := box30243_15_gram22_rightRows.map Grid.ofRows
private theorem box30243_15_gram22_right_eq : splitChild? row30243Orientation.signs box30243_15_gram22_run0 0 0 1 3 (43550086895435) true = box30243_15_gram22_right := by decide +kernel

private def box30243_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram22_left.bind (run row30243Orientation.signs 32 0xa197a9b6a6737653654365427681a34196318631653164314270612096ba64baa6b9b4a961a860a8a9b6a186a681a04196318631612096baa6b961a860a8a9b6a186a681a041963186316120a6b961a8a9b6a1866043a681963186316120a6b964b961a8a9b6a97491436043978193819631a6b964b9a9b6a974a97360539143978193819631914393815087a35470939143a68193819081a3418631903180314210b4a88175a574a174845374537153914393816431543140316130))).map Grid.toRows)
private def box30243_15_gram23_run0 : Option (Grid 12) := box30243_15_gram23_run0Rows.map Grid.ofRows
private theorem box30243_15_gram23_run0_eq : (box30243_15_gram22_left.bind (run row30243Orientation.signs 32 0xa197a9b6a6737653654365427681a34196318631653164314270612096ba64baa6b9b4a961a860a8a9b6a186a681a04196318631612096baa6b961a860a8a9b6a186a681a041963186316120a6b961a8a9b6a1866043a681963186316120a6b964b961a8a9b6a97491436043978193819631a6b964b9a9b6a974a97360539143978193819631914393815087a35470939143a68193819081a3418631903180314210b4a88175a574a174845374537153914393816431543140316130)) = box30243_15_gram23_run0 := by decide +kernel

private def box30243_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram23_run0.bind (run row30243Orientation.signs 32 0xa197a9b6a6737653654365427681a34196318631653164314270612096ba64baa6b9b4a961a860a8a9b6a186a681a04196318631612096baa6b961a860a8a9b6a186a681a041963186316120a6b961a8a9b6a1866043a681963186316120a6b964b961a8a9b6a97491436043978193819631a6b964b9a9b6a974a973))).map Grid.toRows)
private def box30243_15_gram23_run32 : Option (Grid 12) := box30243_15_gram23_run32Rows.map Grid.ofRows
private theorem box30243_15_gram23_run32_eq : (box30243_15_gram23_run0.bind (run row30243Orientation.signs 32 0xa197a9b6a6737653654365427681a34196318631653164314270612096ba64baa6b9b4a961a860a8a9b6a186a681a04196318631612096baa6b961a860a8a9b6a186a681a041963186316120a6b961a8a9b6a1866043a681963186316120a6b964b961a8a9b6a97491436043978193819631a6b964b9a9b6a974a973)) = box30243_15_gram23_run32 := by decide +kernel

private def box30243_15_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram23_run32.bind (run row30243Orientation.signs 30 0xa197a9b6a6737653654365427681a34196318631653164314270612096ba64baa6b9b4a961a860a8a9b6a186a681a04196318631612096baa6b961a8))).map Grid.toRows)
private def box30243_15_gram23_run64 : Option (Grid 12) := box30243_15_gram23_run64Rows.map Grid.ofRows
private theorem box30243_15_gram23_run64_eq : (box30243_15_gram23_run32.bind (run row30243Orientation.signs 30 0xa197a9b6a6737653654365427681a34196318631653164314270612096ba64baa6b9b4a961a860a8a9b6a186a681a04196318631612096baa6b961a8)) = box30243_15_gram23_run64 := by decide +kernel

private theorem box30243_15_gram23_run : box30243_15_gram22_left.bind (run row30243Orientation.signs 94 0xa197a9b6a6737653654365427681a34196318631653164314270612096ba64baa6b9b4a961a860a8a9b6a186a681a04196318631612096baa6b961a860a8a9b6a186a681a041963186316120a6b961a8a9b6a1866043a681963186316120a6b964b961a8a9b6a97491436043978193819631a6b964b9a9b6a974a97360539143978193819631914393815087a35470939143a68193819081a3418631903180314210b4a88175a574a174845374537153914393816431543140316130) = box30243_15_gram23_run64 :=
  run_from_eq row30243Orientation.signs 32 62 0xa197a9b6a6737653654365427681a34196318631653164314270612096ba64baa6b9b4a961a860a8a9b6a186a681a04196318631612096baa6b961a860a8a9b6a186a681a041963186316120a6b961a8a9b6a1866043a681963186316120a6b964b961a8a9b6a97491436043978193819631a6b964b9a9b6a974a97360539143978193819631914393815087a35470939143a68193819081a3418631903180314210b4a88175a574a174845374537153914393816431543140316130 box30243_15_gram23_run0_eq (run_from_eq row30243Orientation.signs 32 30 0xa197a9b6a6737653654365427681a34196318631653164314270612096ba64baa6b9b4a961a860a8a9b6a186a681a04196318631612096baa6b961a860a8a9b6a186a681a041963186316120a6b961a8a9b6a1866043a681963186316120a6b964b961a8a9b6a97491436043978193819631a6b964b9a9b6a974a973 box30243_15_gram23_run32_eq (box30243_15_gram23_run64_eq))

def box30243_15_gram23 : Tree 12 := .close 94 0xa197a9b6a6737653654365427681a34196318631653164314270612096ba64baa6b9b4a961a860a8a9b6a186a681a04196318631612096baa6b961a860a8a9b6a186a681a041963186316120a6b961a8a9b6a1866043a681963186316120a6b964b961a8a9b6a97491436043978193819631a6b964b9a9b6a974a97360539143978193819631914393815087a35470939143a68193819081a3418631903180314210b4a88175a574a174845374537153914393816431543140316130
private theorem box30243_15_gram23_checked : box30243_15_gram23.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box30243_15_gram23_run (by decide +kernel)

private def box30243_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram22_right.bind (run row30243Orientation.signs 32 0xa197a9b6a1869673867376539143a9819781a681968193816531a8706130a186a0868175a674a174a074608386737063765374536453715361537643914380436043a6819381a041653164315431803140316130))).map Grid.toRows)
private def box30243_15_gram24_run0 : Option (Grid 12) := box30243_15_gram24_run0Rows.map Grid.ofRows
private theorem box30243_15_gram24_run0_eq : (box30243_15_gram22_right.bind (run row30243Orientation.signs 32 0xa197a9b6a1869673867376539143a9819781a681968193816531a8706130a186a0868175a674a174a074608386737063765374536453715361537643914380436043a6819381a041653164315431803140316130)) = box30243_15_gram24_run0 := by decide +kernel

private def box30243_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram24_run0.bind (run row30243Orientation.signs 10 0xa197a9b6a1869673867376539143a9819781a681))).map Grid.toRows)
private def box30243_15_gram24_run32 : Option (Grid 12) := box30243_15_gram24_run32Rows.map Grid.ofRows
private theorem box30243_15_gram24_run32_eq : (box30243_15_gram24_run0.bind (run row30243Orientation.signs 10 0xa197a9b6a1869673867376539143a9819781a681)) = box30243_15_gram24_run32 := by decide +kernel

private theorem box30243_15_gram24_run : box30243_15_gram22_right.bind (run row30243Orientation.signs 42 0xa197a9b6a1869673867376539143a9819781a681968193816531a8706130a186a0868175a674a174a074608386737063765374536453715361537643914380436043a6819381a041653164315431803140316130) = box30243_15_gram24_run32 :=
  run_from_eq row30243Orientation.signs 32 10 0xa197a9b6a1869673867376539143a9819781a681968193816531a8706130a186a0868175a674a174a074608386737063765374536453715361537643914380436043a6819381a041653164315431803140316130 box30243_15_gram24_run0_eq (box30243_15_gram24_run32_eq)

def box30243_15_gram24 : Tree 12 := .close 42 0xa197a9b6a1869673867376539143a9819781a681968193816531a8706130a186a0868175a674a174a074608386737063765374536453715361537643914380436043a6819381a041653164315431803140316130
private theorem box30243_15_gram24_checked : box30243_15_gram24.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box30243_15_gram24_run (by decide +kernel)

def box30243_15_gram22 : Tree 12 := .split 24 0x914393819143938191439381914393819143938191439381217091439381a17484537453605391435043938154314031 1 3 (43550086895435) box30243_15_gram23 box30243_15_gram24
private theorem box30243_15_gram22_checked : box30243_15_gram22.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box30243_15_gram22_run box30243_15_gram22_left_eq box30243_15_gram22_right_eq box30243_15_gram23_checked box30243_15_gram24_checked

private def box30243_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram21_right.bind (run row30243Orientation.signs 12 0x914393819143938191439381a17474536453914393815431))).map Grid.toRows)
private def box30243_15_gram25_run0 : Option (Grid 12) := box30243_15_gram25_run0Rows.map Grid.ofRows
private theorem box30243_15_gram25_run0_eq : (box30243_15_gram21_right.bind (run row30243Orientation.signs 12 0x914393819143938191439381a17474536453914393815431)) = box30243_15_gram25_run0 := by decide +kernel

private theorem box30243_15_gram25_run : box30243_15_gram21_right.bind (run row30243Orientation.signs 12 0x914393819143938191439381a17474536453914393815431) = box30243_15_gram25_run0 :=
  box30243_15_gram25_run0_eq

private def box30243_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram25_run0 0 0 1 3 (43550086895435) false).map Grid.toRows)
private def box30243_15_gram25_left : Option (Grid 12) := box30243_15_gram25_leftRows.map Grid.ofRows
private theorem box30243_15_gram25_left_eq : splitChild? row30243Orientation.signs box30243_15_gram25_run0 0 0 1 3 (43550086895435) false = box30243_15_gram25_left := by decide +kernel

private def box30243_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram25_run0 0 0 1 3 (43550086895435) true).map Grid.toRows)
private def box30243_15_gram25_right : Option (Grid 12) := box30243_15_gram25_rightRows.map Grid.ofRows
private theorem box30243_15_gram25_right_eq : splitChild? row30243Orientation.signs box30243_15_gram25_run0 0 0 1 3 (43550086895435) true = box30243_15_gram25_right := by decide +kernel

private def box30243_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram25_left.bind (run row30243Orientation.signs 30 0x93819631217064b96053914384919781938196315087709391439381914393818031b4a88175a1748453745371539143904393816431543190316130))).map Grid.toRows)
private def box30243_15_gram26_run0 : Option (Grid 12) := box30243_15_gram26_run0Rows.map Grid.ofRows
private theorem box30243_15_gram26_run0_eq : (box30243_15_gram25_left.bind (run row30243Orientation.signs 30 0x93819631217064b96053914384919781938196315087709391439381914393818031b4a88175a1748453745371539143904393816431543190316130)) = box30243_15_gram26_run0 := by decide +kernel

private theorem box30243_15_gram26_run : box30243_15_gram25_left.bind (run row30243Orientation.signs 30 0x93819631217064b96053914384919781938196315087709391439381914393818031b4a88175a1748453745371539143904393816431543190316130) = box30243_15_gram26_run0 :=
  box30243_15_gram26_run0_eq

private def box30243_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram26_run0 0 0 3 4 (66830469622033) false).map Grid.toRows)
private def box30243_15_gram26_left : Option (Grid 12) := box30243_15_gram26_leftRows.map Grid.ofRows
private theorem box30243_15_gram26_left_eq : splitChild? row30243Orientation.signs box30243_15_gram26_run0 0 0 3 4 (66830469622033) false = box30243_15_gram26_left := by decide +kernel

private def box30243_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram26_run0 0 0 3 4 (66830469622033) true).map Grid.toRows)
private def box30243_15_gram26_right : Option (Grid 12) := box30243_15_gram26_rightRows.map Grid.ofRows
private theorem box30243_15_gram26_right_eq : splitChild? row30243Orientation.signs box30243_15_gram26_run0 0 0 3 4 (66830469622033) true = box30243_15_gram26_right := by decide +kernel

private def box30243_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram26_left.bind (run row30243Orientation.signs 32 0x76a46493a6737653645376436542938196ba64baa6b9b4a9a9b6a97491439781a6819381963186316431427061204210a6b9a984a974a174a97384537453654391436043a34154314031))).map Grid.toRows)
private def box30243_15_gram27_run0 : Option (Grid 12) := box30243_15_gram27_run0Rows.map Grid.ofRows
private theorem box30243_15_gram27_run0_eq : (box30243_15_gram26_left.bind (run row30243Orientation.signs 32 0x76a46493a6737653645376436542938196ba64baa6b9b4a9a9b6a97491439781a6819381963186316431427061204210a6b9a984a974a174a97384537453654391436043a34154314031)) = box30243_15_gram27_run0 := by decide +kernel

private def box30243_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram27_run0.bind (run row30243Orientation.signs 5 0x76a46493a67376536453))).map Grid.toRows)
private def box30243_15_gram27_run32 : Option (Grid 12) := box30243_15_gram27_run32Rows.map Grid.ofRows
private theorem box30243_15_gram27_run32_eq : (box30243_15_gram27_run0.bind (run row30243Orientation.signs 5 0x76a46493a67376536453)) = box30243_15_gram27_run32 := by decide +kernel

private theorem box30243_15_gram27_run : box30243_15_gram26_left.bind (run row30243Orientation.signs 37 0x76a46493a6737653645376436542938196ba64baa6b9b4a9a9b6a97491439781a6819381963186316431427061204210a6b9a984a974a174a97384537453654391436043a34154314031) = box30243_15_gram27_run32 :=
  run_from_eq row30243Orientation.signs 32 5 0x76a46493a6737653645376436542938196ba64baa6b9b4a9a9b6a97491439781a6819381963186316431427061204210a6b9a984a974a174a97384537453654391436043a34154314031 box30243_15_gram27_run0_eq (box30243_15_gram27_run32_eq)

def box30243_15_gram27 : Tree 12 := .close 37 0x76a46493a6737653645376436542938196ba64baa6b9b4a9a9b6a97491439781a6819381963186316431427061204210a6b9a984a974a174a97384537453654391436043a34154314031
private theorem box30243_15_gram27_checked : box30243_15_gram27.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box30243_15_gram27_run (by decide +kernel)

private def box30243_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram26_right.bind (run row30243Orientation.signs 32 0xb16361526542b391b36165314270612064baa6b961b9b4a9b1a960a8a9b6b3a6b186a974a17461a37483a8739143b89184919781a6819381a04196318631612096baa6b9b1a4a394a984a974a1747483a973a8739143604384919781a6819381a34196314210b4a8a374a17474838453745364539143a34154314031))).map Grid.toRows)
private def box30243_15_gram28_run0 : Option (Grid 12) := box30243_15_gram28_run0Rows.map Grid.ofRows
private theorem box30243_15_gram28_run0_eq : (box30243_15_gram26_right.bind (run row30243Orientation.signs 32 0xb16361526542b391b36165314270612064baa6b961b9b4a9b1a960a8a9b6b3a6b186a974a17461a37483a8739143b89184919781a6819381a04196318631612096baa6b9b1a4a394a984a974a1747483a973a8739143604384919781a6819381a34196314210b4a8a374a17474838453745364539143a34154314031)) = box30243_15_gram28_run0 := by decide +kernel

private def box30243_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram28_run0.bind (run row30243Orientation.signs 30 0xb16361526542b391b36165314270612064baa6b961b9b4a9b1a960a8a9b6b3a6b186a974a17461a37483a8739143b89184919781a6819381a0419631))).map Grid.toRows)
private def box30243_15_gram28_run32 : Option (Grid 12) := box30243_15_gram28_run32Rows.map Grid.ofRows
private theorem box30243_15_gram28_run32_eq : (box30243_15_gram28_run0.bind (run row30243Orientation.signs 30 0xb16361526542b391b36165314270612064baa6b961b9b4a9b1a960a8a9b6b3a6b186a974a17461a37483a8739143b89184919781a6819381a0419631)) = box30243_15_gram28_run32 := by decide +kernel

private theorem box30243_15_gram28_run : box30243_15_gram26_right.bind (run row30243Orientation.signs 62 0xb16361526542b391b36165314270612064baa6b961b9b4a9b1a960a8a9b6b3a6b186a974a17461a37483a8739143b89184919781a6819381a04196318631612096baa6b9b1a4a394a984a974a1747483a973a8739143604384919781a6819381a34196314210b4a8a374a17474838453745364539143a34154314031) = box30243_15_gram28_run32 :=
  run_from_eq row30243Orientation.signs 32 30 0xb16361526542b391b36165314270612064baa6b961b9b4a9b1a960a8a9b6b3a6b186a974a17461a37483a8739143b89184919781a6819381a04196318631612096baa6b9b1a4a394a984a974a1747483a973a8739143604384919781a6819381a34196314210b4a8a374a17474838453745364539143a34154314031 box30243_15_gram28_run0_eq (box30243_15_gram28_run32_eq)

def box30243_15_gram28 : Tree 12 := .close 62 0xb16361526542b391b36165314270612064baa6b961b9b4a9b1a960a8a9b6b3a6b186a974a17461a37483a8739143b89184919781a6819381a04196318631612096baa6b9b1a4a394a984a974a1747483a973a8739143604384919781a6819381a34196314210b4a8a374a17474838453745364539143a34154314031
private theorem box30243_15_gram28_checked : box30243_15_gram28.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box30243_15_gram28_run (by decide +kernel)

def box30243_15_gram26 : Tree 12 := .split 30 0x93819631217064b96053914384919781938196315087709391439381914393818031b4a88175a1748453745371539143904393816431543190316130 3 4 (66830469622033) box30243_15_gram27 box30243_15_gram28
private theorem box30243_15_gram26_checked : box30243_15_gram26.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box30243_15_gram26_run box30243_15_gram26_left_eq box30243_15_gram26_right_eq box30243_15_gram27_checked box30243_15_gram28_checked

private def box30243_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram25_right.bind (run row30243Orientation.signs 32 0x76a4765364baa6b9b4a9a9b696739781a6819681938165316431a9706130a0868175a174a074867370637653745371536153914390436043a681768193816081a041653154319031803140316130))).map Grid.toRows)
private def box30243_15_gram29_run0 : Option (Grid 12) := box30243_15_gram29_run0Rows.map Grid.ofRows
private theorem box30243_15_gram29_run0_eq : (box30243_15_gram25_right.bind (run row30243Orientation.signs 32 0x76a4765364baa6b9b4a9a9b696739781a6819681938165316431a9706130a0868175a174a074867370637653745371536153914390436043a681768193816081a041653154319031803140316130)) = box30243_15_gram29_run0 := by decide +kernel

private def box30243_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram29_run0.bind (run row30243Orientation.signs 7 0x76a4765364baa6b9b4a9a9b69673))).map Grid.toRows)
private def box30243_15_gram29_run32 : Option (Grid 12) := box30243_15_gram29_run32Rows.map Grid.ofRows
private theorem box30243_15_gram29_run32_eq : (box30243_15_gram29_run0.bind (run row30243Orientation.signs 7 0x76a4765364baa6b9b4a9a9b69673)) = box30243_15_gram29_run32 := by decide +kernel

private theorem box30243_15_gram29_run : box30243_15_gram25_right.bind (run row30243Orientation.signs 39 0x76a4765364baa6b9b4a9a9b696739781a6819681938165316431a9706130a0868175a174a074867370637653745371536153914390436043a681768193816081a041653154319031803140316130) = box30243_15_gram29_run32 :=
  run_from_eq row30243Orientation.signs 32 7 0x76a4765364baa6b9b4a9a9b696739781a6819681938165316431a9706130a0868175a174a074867370637653745371536153914390436043a681768193816081a041653154319031803140316130 box30243_15_gram29_run0_eq (box30243_15_gram29_run32_eq)

def box30243_15_gram29 : Tree 12 := .close 39 0x76a4765364baa6b9b4a9a9b696739781a6819681938165316431a9706130a0868175a174a074867370637653745371536153914390436043a681768193816081a041653154319031803140316130
private theorem box30243_15_gram29_checked : box30243_15_gram29.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box30243_15_gram29_run (by decide +kernel)

def box30243_15_gram25 : Tree 12 := .split 12 0x914393819143938191439381a17474536453914393815431 1 3 (43550086895435) box30243_15_gram26 box30243_15_gram29
private theorem box30243_15_gram25_checked : box30243_15_gram25.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box30243_15_gram25_run box30243_15_gram25_left_eq box30243_15_gram25_right_eq box30243_15_gram26_checked box30243_15_gram29_checked

def box30243_15_gram21 : Tree 12 := .split 6 0x643081759184845371534031 3 4 (58426446796892) box30243_15_gram22 box30243_15_gram25
private theorem box30243_15_gram21_checked : box30243_15_gram21.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box30243_15_gram21_run box30243_15_gram21_left_eq box30243_15_gram21_right_eq box30243_15_gram22_checked box30243_15_gram25_checked

private def box30243_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram20_right.bind (run row30243Orientation.signs 23 0xa186b47681753165765374537153653164316130b497b78686537653615360535043a68176816531543140316130))).map Grid.toRows)
private def box30243_15_gram30_run0 : Option (Grid 12) := box30243_15_gram30_run0Rows.map Grid.ofRows
private theorem box30243_15_gram30_run0_eq : (box30243_15_gram20_right.bind (run row30243Orientation.signs 23 0xa186b47681753165765374537153653164316130b497b78686537653615360535043a68176816531543140316130)) = box30243_15_gram30_run0 := by decide +kernel

private theorem box30243_15_gram30_run : box30243_15_gram20_right.bind (run row30243Orientation.signs 23 0xa186b47681753165765374537153653164316130b497b78686537653615360535043a68176816531543140316130) = box30243_15_gram30_run0 :=
  box30243_15_gram30_run0_eq

private def box30243_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram30_run0 0 0 3 4 (58426446796892) false).map Grid.toRows)
private def box30243_15_gram30_left : Option (Grid 12) := box30243_15_gram30_leftRows.map Grid.ofRows
private theorem box30243_15_gram30_left_eq : splitChild? row30243Orientation.signs box30243_15_gram30_run0 0 0 3 4 (58426446796892) false = box30243_15_gram30_left := by decide +kernel

private def box30243_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram30_run0 0 0 3 4 (58426446796892) true).map Grid.toRows)
private def box30243_15_gram30_right : Option (Grid 12) := box30243_15_gram30_rightRows.map Grid.ofRows
private theorem box30243_15_gram30_right_eq : splitChild? row30243Orientation.signs box30243_15_gram30_run0 0 0 3 4 (58426446796892) true = box30243_15_gram30_right := by decide +kernel

private def box30243_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram30_left.bind (run row30243Orientation.signs 21 0x86b9867376539681b8616531613081753165b1a49184a174867371637653845374537153653154316130))).map Grid.toRows)
private def box30243_15_gram31_run0 : Option (Grid 12) := box30243_15_gram31_run0Rows.map Grid.ofRows
private theorem box30243_15_gram31_run0_eq : (box30243_15_gram30_left.bind (run row30243Orientation.signs 21 0x86b9867376539681b8616531613081753165b1a49184a174867371637653845374537153653154316130)) = box30243_15_gram31_run0 := by decide +kernel

private theorem box30243_15_gram31_run : box30243_15_gram30_left.bind (run row30243Orientation.signs 21 0x86b9867376539681b8616531613081753165b1a49184a174867371637653845374537153653154316130) = box30243_15_gram31_run0 :=
  box30243_15_gram31_run0_eq

def box30243_15_gram31 : Tree 12 := .close 21 0x86b9867376539681b8616531613081753165b1a49184a174867371637653845374537153653154316130
private theorem box30243_15_gram31_checked : box30243_15_gram31.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box30243_15_gram31_run (by decide +kernel)

private def box30243_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram30_right.bind (run row30243Orientation.signs 25 0x86b9867376539681b86165316130b1a4a174867391439381b476817531659184716376538453745364537153653164315431))).map Grid.toRows)
private def box30243_15_gram32_run0 : Option (Grid 12) := box30243_15_gram32_run0Rows.map Grid.ofRows
private theorem box30243_15_gram32_run0_eq : (box30243_15_gram30_right.bind (run row30243Orientation.signs 25 0x86b9867376539681b86165316130b1a4a174867391439381b476817531659184716376538453745364537153653164315431)) = box30243_15_gram32_run0 := by decide +kernel

private theorem box30243_15_gram32_run : box30243_15_gram30_right.bind (run row30243Orientation.signs 25 0x86b9867376539681b86165316130b1a4a174867391439381b476817531659184716376538453745364537153653164315431) = box30243_15_gram32_run0 :=
  box30243_15_gram32_run0_eq

def box30243_15_gram32 : Tree 12 := .close 25 0x86b9867376539681b86165316130b1a4a174867391439381b476817531659184716376538453745364537153653164315431
private theorem box30243_15_gram32_checked : box30243_15_gram32.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box30243_15_gram32_run (by decide +kernel)

def box30243_15_gram30 : Tree 12 := .split 23 0xa186b47681753165765374537153653164316130b497b78686537653615360535043a68176816531543140316130 3 4 (58426446796892) box30243_15_gram31 box30243_15_gram32
private theorem box30243_15_gram30_checked : box30243_15_gram30.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box30243_15_gram30_run box30243_15_gram30_left_eq box30243_15_gram30_right_eq box30243_15_gram31_checked box30243_15_gram32_checked

def box30243_15_gram20 : Tree 12 := .split 3 0x643064534031 1 3 (57223801837269) box30243_15_gram21 box30243_15_gram30
private theorem box30243_15_gram20_checked : box30243_15_gram20.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box30243_15_gram20_run box30243_15_gram20_left_eq box30243_15_gram20_right_eq box30243_15_gram21_checked box30243_15_gram30_checked

def box30243_15_gram10 : Tree 12 := .split 2 0x71837153 3 4 (41618401146609) box30243_15_gram11 box30243_15_gram20
private theorem box30243_15_gram10_checked : box30243_15_gram10.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box30243_15_gram10_run box30243_15_gram10_left_eq box30243_15_gram10_right_eq box30243_15_gram11_checked box30243_15_gram20_checked

private def box30243_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram9_right.bind (run row30243Orientation.signs 2 0x61536130))).map Grid.toRows)
private def box30243_15_gram33_run0 : Option (Grid 12) := box30243_15_gram33_run0Rows.map Grid.ofRows
private theorem box30243_15_gram33_run0_eq : (box30243_15_gram9_right.bind (run row30243Orientation.signs 2 0x61536130)) = box30243_15_gram33_run0 := by decide +kernel

private theorem box30243_15_gram33_run : box30243_15_gram9_right.bind (run row30243Orientation.signs 2 0x61536130) = box30243_15_gram33_run0 :=
  box30243_15_gram33_run0_eq

def box30243_15_gram33 : Tree 12 := .close 2 0x61536130
private theorem box30243_15_gram33_checked : box30243_15_gram33.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box30243_15_gram33_run (by decide +kernel)

def box30243_15_gram9 : Tree 12 := .split 0 0x0 1 3 (84571231720936) box30243_15_gram10 box30243_15_gram33
theorem box30243_15_gram9_checked : box30243_15_gram9.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box30243_15_gram9_run box30243_15_gram9_left_eq box30243_15_gram9_right_eq box30243_15_gram10_checked box30243_15_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
