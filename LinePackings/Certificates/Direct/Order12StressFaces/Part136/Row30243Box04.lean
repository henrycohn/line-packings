module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30243 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30243_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30243Pattern row30243Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box30243_4_start : Option (Grid 12) := box30243_4_startRows.map Grid.ofRows
private theorem box30243_4_start_eq : (some (angleStart row30243Pattern row30243Cuts (205265626766245, 205635062673177))) = box30243_4_start := by decide +kernel

private def box30243_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_start.bind (run row30243Orientation.signs 11 0x32878265215365823287826531806153805360534381))).map Grid.toRows)
private def box30243_4_gram0_run0 : Option (Grid 12) := box30243_4_gram0_run0Rows.map Grid.ofRows
private theorem box30243_4_gram0_run0_eq : (box30243_4_start.bind (run row30243Orientation.signs 11 0x32878265215365823287826531806153805360534381)) = box30243_4_gram0_run0 := by decide +kernel

private theorem box30243_4_gram0_run : box30243_4_start.bind (run row30243Orientation.signs 11 0x32878265215365823287826531806153805360534381) = box30243_4_gram0_run0 :=
  box30243_4_gram0_run0_eq

private def box30243_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram0_run0 0 0 3 4 (53740016632864) false).map Grid.toRows)
private def box30243_4_gram0_left : Option (Grid 12) := box30243_4_gram0_leftRows.map Grid.ofRows
private theorem box30243_4_gram0_left_eq : splitChild? row30243Orientation.signs box30243_4_gram0_run0 0 0 3 4 (53740016632864) false = box30243_4_gram0_left := by decide +kernel

private def box30243_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram0_run0 0 0 3 4 (53740016632864) true).map Grid.toRows)
private def box30243_4_gram0_right : Option (Grid 12) := box30243_4_gram0_rightRows.map Grid.ofRows
private theorem box30243_4_gram0_right_eq : splitChild? row30243Orientation.signs box30243_4_gram0_run0 0 0 3 4 (53740016632864) true = box30243_4_gram0_right := by decide +kernel

private theorem box30243_4_gram1_run : box30243_4_gram0_left.bind (run row30243Orientation.signs 0 0x0) = box30243_4_gram0_left :=
  run_from_zero row30243Orientation.signs 0 box30243_4_gram0_left

private def box30243_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram0_left 0 0 3 4 (-22207506387293) false).map Grid.toRows)
private def box30243_4_gram1_left : Option (Grid 12) := box30243_4_gram1_leftRows.map Grid.ofRows
private theorem box30243_4_gram1_left_eq : splitChild? row30243Orientation.signs box30243_4_gram0_left 0 0 3 4 (-22207506387293) false = box30243_4_gram1_left := by decide +kernel

private def box30243_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram0_left 0 0 3 4 (-22207506387293) true).map Grid.toRows)
private def box30243_4_gram1_right : Option (Grid 12) := box30243_4_gram1_rightRows.map Grid.ofRows
private theorem box30243_4_gram1_right_eq : splitChild? row30243Orientation.signs box30243_4_gram0_left 0 0 3 4 (-22207506387293) true = box30243_4_gram1_right := by decide +kernel

private def box30243_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram1_left.bind (run row30243Orientation.signs 9 0x64816430613061a8a1843184548384534031))).map Grid.toRows)
private def box30243_4_gram2_run0 : Option (Grid 12) := box30243_4_gram2_run0Rows.map Grid.ofRows
private theorem box30243_4_gram2_run0_eq : (box30243_4_gram1_left.bind (run row30243Orientation.signs 9 0x64816430613061a8a1843184548384534031)) = box30243_4_gram2_run0 := by decide +kernel

private theorem box30243_4_gram2_run : box30243_4_gram1_left.bind (run row30243Orientation.signs 9 0x64816430613061a8a1843184548384534031) = box30243_4_gram2_run0 :=
  box30243_4_gram2_run0_eq

private def box30243_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram2_run0 0 0 1 3 (58614808191213) false).map Grid.toRows)
private def box30243_4_gram2_left : Option (Grid 12) := box30243_4_gram2_leftRows.map Grid.ofRows
private theorem box30243_4_gram2_left_eq : splitChild? row30243Orientation.signs box30243_4_gram2_run0 0 0 1 3 (58614808191213) false = box30243_4_gram2_left := by decide +kernel

private def box30243_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram2_run0 0 0 1 3 (58614808191213) true).map Grid.toRows)
private def box30243_4_gram2_right : Option (Grid 12) := box30243_4_gram2_rightRows.map Grid.ofRows
private theorem box30243_4_gram2_right_eq : splitChild? row30243Orientation.signs box30243_4_gram2_run0 0 0 1 3 (58614808191213) true = box30243_4_gram2_right := by decide +kernel

private def box30243_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram2_left.bind (run row30243Orientation.signs 28 0x316461526481438186316531217064a861a88175a18471536152a68164818631653161a8a18621858175a184718384538153715354316130))).map Grid.toRows)
private def box30243_4_gram3_run0 : Option (Grid 12) := box30243_4_gram3_run0Rows.map Grid.ofRows
private theorem box30243_4_gram3_run0_eq : (box30243_4_gram2_left.bind (run row30243Orientation.signs 28 0x316461526481438186316531217064a861a88175a18471536152a68164818631653161a8a18621858175a184718384538153715354316130)) = box30243_4_gram3_run0 := by decide +kernel

private theorem box30243_4_gram3_run : box30243_4_gram2_left.bind (run row30243Orientation.signs 28 0x316461526481438186316531217064a861a88175a18471536152a68164818631653161a8a18621858175a184718384538153715354316130) = box30243_4_gram3_run0 :=
  box30243_4_gram3_run0_eq

def box30243_4_gram3 : Tree 12 := .close 28 0x316461526481438186316531217064a861a88175a18471536152a68164818631653161a8a18621858175a184718384538153715354316130
private theorem box30243_4_gram3_checked : box30243_4_gram3.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box30243_4_gram3_run (by decide +kernel)

private def box30243_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram2_right.bind (run row30243Orientation.signs 7 0x86a46453a6814381653184316130))).map Grid.toRows)
private def box30243_4_gram4_run0 : Option (Grid 12) := box30243_4_gram4_run0Rows.map Grid.ofRows
private theorem box30243_4_gram4_run0_eq : (box30243_4_gram2_right.bind (run row30243Orientation.signs 7 0x86a46453a6814381653184316130)) = box30243_4_gram4_run0 := by decide +kernel

private theorem box30243_4_gram4_run : box30243_4_gram2_right.bind (run row30243Orientation.signs 7 0x86a46453a6814381653184316130) = box30243_4_gram4_run0 :=
  box30243_4_gram4_run0_eq

def box30243_4_gram4 : Tree 12 := .close 7 0x86a46453a6814381653184316130
private theorem box30243_4_gram4_checked : box30243_4_gram4.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box30243_4_gram4_run (by decide +kernel)

def box30243_4_gram2 : Tree 12 := .split 9 0x64816430613061a8a1843184548384534031 1 3 (58614808191213) box30243_4_gram3 box30243_4_gram4
private theorem box30243_4_gram2_checked : box30243_4_gram2.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box30243_4_gram2_run box30243_4_gram2_left_eq box30243_4_gram2_right_eq box30243_4_gram3_checked box30243_4_gram4_checked

private theorem box30243_4_gram5_run : box30243_4_gram1_right.bind (run row30243Orientation.signs 0 0x0) = box30243_4_gram1_right :=
  run_from_zero row30243Orientation.signs 0 box30243_4_gram1_right

private def box30243_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram1_right 0 0 1 3 (79503074679603) false).map Grid.toRows)
private def box30243_4_gram5_left : Option (Grid 12) := box30243_4_gram5_leftRows.map Grid.ofRows
private theorem box30243_4_gram5_left_eq : splitChild? row30243Orientation.signs box30243_4_gram1_right 0 0 1 3 (79503074679603) false = box30243_4_gram5_left := by decide +kernel

private def box30243_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram1_right 0 0 1 3 (79503074679603) true).map Grid.toRows)
private def box30243_4_gram5_right : Option (Grid 12) := box30243_4_gram5_rightRows.map Grid.ofRows
private theorem box30243_4_gram5_right_eq : splitChild? row30243Orientation.signs box30243_4_gram1_right 0 0 1 3 (79503074679603) true = box30243_4_gram5_right := by decide +kernel

private def box30243_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram5_left.bind (run row30243Orientation.signs 1 0x7183))).map Grid.toRows)
private def box30243_4_gram6_run0 : Option (Grid 12) := box30243_4_gram6_run0Rows.map Grid.ofRows
private theorem box30243_4_gram6_run0_eq : (box30243_4_gram5_left.bind (run row30243Orientation.signs 1 0x7183)) = box30243_4_gram6_run0 := by decide +kernel

private theorem box30243_4_gram6_run : box30243_4_gram5_left.bind (run row30243Orientation.signs 1 0x7183) = box30243_4_gram6_run0 :=
  box30243_4_gram6_run0_eq

private def box30243_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram6_run0 0 0 3 4 (15766255122785) false).map Grid.toRows)
private def box30243_4_gram6_left : Option (Grid 12) := box30243_4_gram6_leftRows.map Grid.ofRows
private theorem box30243_4_gram6_left_eq : splitChild? row30243Orientation.signs box30243_4_gram6_run0 0 0 3 4 (15766255122785) false = box30243_4_gram6_left := by decide +kernel

private def box30243_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram6_run0 0 0 3 4 (15766255122785) true).map Grid.toRows)
private def box30243_4_gram6_right : Option (Grid 12) := box30243_4_gram6_rightRows.map Grid.ofRows
private theorem box30243_4_gram6_right_eq : splitChild? row30243Orientation.signs box30243_4_gram6_run0 0 0 3 4 (15766255122785) true = box30243_4_gram6_right := by decide +kernel

private def box30243_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram6_left.bind (run row30243Orientation.signs 2 0x64304031))).map Grid.toRows)
private def box30243_4_gram7_run0 : Option (Grid 12) := box30243_4_gram7_run0Rows.map Grid.ofRows
private theorem box30243_4_gram7_run0_eq : (box30243_4_gram6_left.bind (run row30243Orientation.signs 2 0x64304031)) = box30243_4_gram7_run0 := by decide +kernel

private theorem box30243_4_gram7_run : box30243_4_gram6_left.bind (run row30243Orientation.signs 2 0x64304031) = box30243_4_gram7_run0 :=
  box30243_4_gram7_run0_eq

private def box30243_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram7_run0 0 0 1 3 (48704007303756) false).map Grid.toRows)
private def box30243_4_gram7_left : Option (Grid 12) := box30243_4_gram7_leftRows.map Grid.ofRows
private theorem box30243_4_gram7_left_eq : splitChild? row30243Orientation.signs box30243_4_gram7_run0 0 0 1 3 (48704007303756) false = box30243_4_gram7_left := by decide +kernel

private def box30243_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram7_run0 0 0 1 3 (48704007303756) true).map Grid.toRows)
private def box30243_4_gram7_right : Option (Grid 12) := box30243_4_gram7_rightRows.map Grid.ofRows
private theorem box30243_4_gram7_right_eq : splitChild? row30243Orientation.signs box30243_4_gram7_run0 0 0 1 3 (48704007303756) true = box30243_4_gram7_right := by decide +kernel

private def box30243_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram7_left.bind (run row30243Orientation.signs 32 0x8053506260528061863160a8a0868076a054a573a063406376536053654361435062615260526081863164a861a8a354a5736543a681863164ba61a8a184a354a68180312170b497a1868175a184a574a17484537453815371535041543140316130))).map Grid.toRows)
private def box30243_4_gram8_run0 : Option (Grid 12) := box30243_4_gram8_run0Rows.map Grid.ofRows
private theorem box30243_4_gram8_run0_eq : (box30243_4_gram7_left.bind (run row30243Orientation.signs 32 0x8053506260528061863160a8a0868076a054a573a063406376536053654361435062615260526081863164a861a8a354a5736543a681863164ba61a8a184a354a68180312170b497a1868175a184a574a17484537453815371535041543140316130)) = box30243_4_gram8_run0 := by decide +kernel

private def box30243_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram8_run0.bind (run row30243Orientation.signs 17 0x8053506260528061863160a8a0868076a054a573a063406376536053654361435062))).map Grid.toRows)
private def box30243_4_gram8_run32 : Option (Grid 12) := box30243_4_gram8_run32Rows.map Grid.ofRows
private theorem box30243_4_gram8_run32_eq : (box30243_4_gram8_run0.bind (run row30243Orientation.signs 17 0x8053506260528061863160a8a0868076a054a573a063406376536053654361435062)) = box30243_4_gram8_run32 := by decide +kernel

private theorem box30243_4_gram8_run : box30243_4_gram7_left.bind (run row30243Orientation.signs 49 0x8053506260528061863160a8a0868076a054a573a063406376536053654361435062615260526081863164a861a8a354a5736543a681863164ba61a8a184a354a68180312170b497a1868175a184a574a17484537453815371535041543140316130) = box30243_4_gram8_run32 :=
  run_from_eq row30243Orientation.signs 32 17 0x8053506260528061863160a8a0868076a054a573a063406376536053654361435062615260526081863164a861a8a354a5736543a681863164ba61a8a184a354a68180312170b497a1868175a184a574a17484537453815371535041543140316130 box30243_4_gram8_run0_eq (box30243_4_gram8_run32_eq)

def box30243_4_gram8 : Tree 12 := .close 49 0x8053506260528061863160a8a0868076a054a573a063406376536053654361435062615260526081863164a861a8a354a5736543a681863164ba61a8a184a354a68180312170b497a1868175a184a574a17484537453815371535041543140316130
private theorem box30243_4_gram8_checked : box30243_4_gram8.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box30243_4_gram8_run (by decide +kernel)

private def box30243_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram7_right.bind (run row30243Orientation.signs 16 0xa861a8416130a1868175a184845381537153615360535043a681543140316130))).map Grid.toRows)
private def box30243_4_gram9_run0 : Option (Grid 12) := box30243_4_gram9_run0Rows.map Grid.ofRows
private theorem box30243_4_gram9_run0_eq : (box30243_4_gram7_right.bind (run row30243Orientation.signs 16 0xa861a8416130a1868175a184845381537153615360535043a681543140316130)) = box30243_4_gram9_run0 := by decide +kernel

private theorem box30243_4_gram9_run : box30243_4_gram7_right.bind (run row30243Orientation.signs 16 0xa861a8416130a1868175a184845381537153615360535043a681543140316130) = box30243_4_gram9_run0 :=
  box30243_4_gram9_run0_eq

def box30243_4_gram9 : Tree 12 := .close 16 0xa861a8416130a1868175a184845381537153615360535043a681543140316130
private theorem box30243_4_gram9_checked : box30243_4_gram9.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box30243_4_gram9_run (by decide +kernel)

def box30243_4_gram7 : Tree 12 := .split 2 0x64304031 1 3 (48704007303756) box30243_4_gram8 box30243_4_gram9
private theorem box30243_4_gram7_checked : box30243_4_gram7.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box30243_4_gram7_run box30243_4_gram7_left_eq box30243_4_gram7_right_eq box30243_4_gram8_checked box30243_4_gram9_checked

private theorem box30243_4_gram10_run : box30243_4_gram6_right.bind (run row30243Orientation.signs 0 0x0) = box30243_4_gram6_right :=
  run_from_zero row30243Orientation.signs 0 box30243_4_gram6_right

private def box30243_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram6_right 0 0 1 3 (48704007303756) false).map Grid.toRows)
private def box30243_4_gram10_left : Option (Grid 12) := box30243_4_gram10_leftRows.map Grid.ofRows
private theorem box30243_4_gram10_left_eq : splitChild? row30243Orientation.signs box30243_4_gram6_right 0 0 1 3 (48704007303756) false = box30243_4_gram10_left := by decide +kernel

private def box30243_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram6_right 0 0 1 3 (48704007303756) true).map Grid.toRows)
private def box30243_4_gram10_right : Option (Grid 12) := box30243_4_gram10_rightRows.map Grid.ofRows
private theorem box30243_4_gram10_right_eq : splitChild? row30243Orientation.signs box30243_4_gram6_right 0 0 1 3 (48704007303756) true = box30243_4_gram10_right := by decide +kernel

private def box30243_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram10_left.bind (run row30243Orientation.signs 32 0xa354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a5739143a35461a881759384a574a154845374537153a681543140316130))).map Grid.toRows)
private def box30243_4_gram11_run0 : Option (Grid 12) := box30243_4_gram11_run0Rows.map Grid.ofRows
private theorem box30243_4_gram11_run0_eq : (box30243_4_gram10_left.bind (run row30243Orientation.signs 32 0xa354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a5739143a35461a881759384a574a154845374537153a681543140316130)) = box30243_4_gram11_run0 := by decide +kernel

private theorem box30243_4_gram11_run : box30243_4_gram10_left.bind (run row30243Orientation.signs 32 0xa354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a5739143a35461a881759384a574a154845374537153a681543140316130) = box30243_4_gram11_run0 :=
  box30243_4_gram11_run0_eq

private def box30243_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram11_run0 0 0 3 4 (34753135877824) false).map Grid.toRows)
private def box30243_4_gram11_left : Option (Grid 12) := box30243_4_gram11_leftRows.map Grid.ofRows
private theorem box30243_4_gram11_left_eq : splitChild? row30243Orientation.signs box30243_4_gram11_run0 0 0 3 4 (34753135877824) false = box30243_4_gram11_left := by decide +kernel

private def box30243_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram11_run0 0 0 3 4 (34753135877824) true).map Grid.toRows)
private def box30243_4_gram11_right : Option (Grid 12) := box30243_4_gram11_rightRows.map Grid.ofRows
private theorem box30243_4_gram11_right_eq : splitChild? row30243Orientation.signs box30243_4_gram11_run0 0 0 3 4 (34753135877824) true = box30243_4_gram11_right := by decide +kernel

private def box30243_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram11_left.bind (run row30243Orientation.signs 32 0x207676a464937093978376536043605260919381936196ba64baa6b9b4a9a9b67643654391439043a981a68196819381963186316431903164b961a8b497a174a15474539143504393819631543140316430))).map Grid.toRows)
private def box30243_4_gram12_run0 : Option (Grid 12) := box30243_4_gram12_run0Rows.map Grid.ofRows
private theorem box30243_4_gram12_run0_eq : (box30243_4_gram11_left.bind (run row30243Orientation.signs 32 0x207676a464937093978376536043605260919381936196ba64baa6b9b4a9a9b67643654391439043a981a68196819381963186316431903164b961a8b497a174a15474539143504393819631543140316430)) = box30243_4_gram12_run0 := by decide +kernel

private def box30243_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram12_run0.bind (run row30243Orientation.signs 9 0x207676a46493709397837653604360526091))).map Grid.toRows)
private def box30243_4_gram12_run32 : Option (Grid 12) := box30243_4_gram12_run32Rows.map Grid.ofRows
private theorem box30243_4_gram12_run32_eq : (box30243_4_gram12_run0.bind (run row30243Orientation.signs 9 0x207676a46493709397837653604360526091)) = box30243_4_gram12_run32 := by decide +kernel

private theorem box30243_4_gram12_run : box30243_4_gram11_left.bind (run row30243Orientation.signs 41 0x207676a464937093978376536043605260919381936196ba64baa6b9b4a9a9b67643654391439043a981a68196819381963186316431903164b961a8b497a174a15474539143504393819631543140316430) = box30243_4_gram12_run32 :=
  run_from_eq row30243Orientation.signs 32 9 0x207676a464937093978376536043605260919381936196ba64baa6b9b4a9a9b67643654391439043a981a68196819381963186316431903164b961a8b497a174a15474539143504393819631543140316430 box30243_4_gram12_run0_eq (box30243_4_gram12_run32_eq)

def box30243_4_gram12 : Tree 12 := .close 41 0x207676a464937093978376536043605260919381936196ba64baa6b9b4a9a9b67643654391439043a981a68196819381963186316431903164b961a8b497a174a15474539143504393819631543140316430
private theorem box30243_4_gram12_checked : box30243_4_gram12.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box30243_4_gram12_run (by decide +kernel)

private def box30243_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram11_right.bind (run row30243Orientation.signs 28 0x91a7a197a9b6a18691439381963196baa6b961a8a9b6a9749143a981a68193819631a6b961a8a174a154a973745391439381a34196315431))).map Grid.toRows)
private def box30243_4_gram13_run0 : Option (Grid 12) := box30243_4_gram13_run0Rows.map Grid.ofRows
private theorem box30243_4_gram13_run0_eq : (box30243_4_gram11_right.bind (run row30243Orientation.signs 28 0x91a7a197a9b6a18691439381963196baa6b961a8a9b6a9749143a981a68193819631a6b961a8a174a154a973745391439381a34196315431)) = box30243_4_gram13_run0 := by decide +kernel

private theorem box30243_4_gram13_run : box30243_4_gram11_right.bind (run row30243Orientation.signs 28 0x91a7a197a9b6a18691439381963196baa6b961a8a9b6a9749143a981a68193819631a6b961a8a174a154a973745391439381a34196315431) = box30243_4_gram13_run0 :=
  box30243_4_gram13_run0_eq

def box30243_4_gram13 : Tree 12 := .close 28 0x91a7a197a9b6a18691439381963196baa6b961a8a9b6a9749143a981a68193819631a6b961a8a174a154a973745391439381a34196315431
private theorem box30243_4_gram13_checked : box30243_4_gram13.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box30243_4_gram13_run (by decide +kernel)

def box30243_4_gram11 : Tree 12 := .split 32 0xa354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a5739143a35461a881759384a574a154845374537153a681543140316130 3 4 (34753135877824) box30243_4_gram12 box30243_4_gram13
private theorem box30243_4_gram11_checked : box30243_4_gram11.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box30243_4_gram11_run box30243_4_gram11_left_eq box30243_4_gram11_right_eq box30243_4_gram12_checked box30243_4_gram13_checked

private def box30243_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram10_right.bind (run row30243Orientation.signs 32 0x70a4745354313140431040a7a086a054a6738673a5737063765360527681a381a0816081a051a3416531803150316130a1868175a574a17474537153615360535043543140316130))).map Grid.toRows)
private def box30243_4_gram14_run0 : Option (Grid 12) := box30243_4_gram14_run0Rows.map Grid.ofRows
private theorem box30243_4_gram14_run0_eq : (box30243_4_gram10_right.bind (run row30243Orientation.signs 32 0x70a4745354313140431040a7a086a054a6738673a5737063765360527681a381a0816081a051a3416531803150316130a1868175a574a17474537153615360535043543140316130)) = box30243_4_gram14_run0 := by decide +kernel

private def box30243_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram14_run0.bind (run row30243Orientation.signs 4 0x70a4745354313140))).map Grid.toRows)
private def box30243_4_gram14_run32 : Option (Grid 12) := box30243_4_gram14_run32Rows.map Grid.ofRows
private theorem box30243_4_gram14_run32_eq : (box30243_4_gram14_run0.bind (run row30243Orientation.signs 4 0x70a4745354313140)) = box30243_4_gram14_run32 := by decide +kernel

private theorem box30243_4_gram14_run : box30243_4_gram10_right.bind (run row30243Orientation.signs 36 0x70a4745354313140431040a7a086a054a6738673a5737063765360527681a381a0816081a051a3416531803150316130a1868175a574a17474537153615360535043543140316130) = box30243_4_gram14_run32 :=
  run_from_eq row30243Orientation.signs 32 4 0x70a4745354313140431040a7a086a054a6738673a5737063765360527681a381a0816081a051a3416531803150316130a1868175a574a17474537153615360535043543140316130 box30243_4_gram14_run0_eq (box30243_4_gram14_run32_eq)

def box30243_4_gram14 : Tree 12 := .close 36 0x70a4745354313140431040a7a086a054a6738673a5737063765360527681a381a0816081a051a3416531803150316130a1868175a574a17474537153615360535043543140316130
private theorem box30243_4_gram14_checked : box30243_4_gram14.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box30243_4_gram14_run (by decide +kernel)

def box30243_4_gram10 : Tree 12 := .split 0 0x0 1 3 (48704007303756) box30243_4_gram11 box30243_4_gram14
private theorem box30243_4_gram10_checked : box30243_4_gram10.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box30243_4_gram10_run box30243_4_gram10_left_eq box30243_4_gram10_right_eq box30243_4_gram11_checked box30243_4_gram14_checked

def box30243_4_gram6 : Tree 12 := .split 1 0x7183 3 4 (15766255122785) box30243_4_gram7 box30243_4_gram10
private theorem box30243_4_gram6_checked : box30243_4_gram6.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box30243_4_gram6_run box30243_4_gram6_left_eq box30243_4_gram6_right_eq box30243_4_gram7_checked box30243_4_gram10_checked

private def box30243_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram5_right.bind (run row30243Orientation.signs 18 0x206360535062603265315021613021303210328782653165215360326531613021303210))).map Grid.toRows)
private def box30243_4_gram15_run0 : Option (Grid 12) := box30243_4_gram15_run0Rows.map Grid.ofRows
private theorem box30243_4_gram15_run0_eq : (box30243_4_gram5_right.bind (run row30243Orientation.signs 18 0x206360535062603265315021613021303210328782653165215360326531613021303210)) = box30243_4_gram15_run0 := by decide +kernel

private theorem box30243_4_gram15_run : box30243_4_gram5_right.bind (run row30243Orientation.signs 18 0x206360535062603265315021613021303210328782653165215360326531613021303210) = box30243_4_gram15_run0 :=
  box30243_4_gram15_run0_eq

def box30243_4_gram15 : Tree 12 := .close 18 0x206360535062603265315021613021303210328782653165215360326531613021303210
private theorem box30243_4_gram15_checked : box30243_4_gram15.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box30243_4_gram15_run (by decide +kernel)

def box30243_4_gram5 : Tree 12 := .split 0 0x0 1 3 (79503074679603) box30243_4_gram6 box30243_4_gram15
private theorem box30243_4_gram5_checked : box30243_4_gram5.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box30243_4_gram5_run box30243_4_gram5_left_eq box30243_4_gram5_right_eq box30243_4_gram6_checked box30243_4_gram15_checked

def box30243_4_gram1 : Tree 12 := .split 0 0x0 3 4 (-22207506387293) box30243_4_gram2 box30243_4_gram5
private theorem box30243_4_gram1_checked : box30243_4_gram1.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30243_4_gram1_run box30243_4_gram1_left_eq box30243_4_gram1_right_eq box30243_4_gram2_checked box30243_4_gram5_checked

private theorem box30243_4_gram16_run : box30243_4_gram0_right.bind (run row30243Orientation.signs 0 0x0) = box30243_4_gram0_right :=
  run_from_zero row30243Orientation.signs 0 box30243_4_gram0_right

private def box30243_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram0_right 0 0 3 4 (129687539653020) false).map Grid.toRows)
private def box30243_4_gram16_left : Option (Grid 12) := box30243_4_gram16_leftRows.map Grid.ofRows
private theorem box30243_4_gram16_left_eq : splitChild? row30243Orientation.signs box30243_4_gram0_right 0 0 3 4 (129687539653020) false = box30243_4_gram16_left := by decide +kernel

private def box30243_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram0_right 0 0 3 4 (129687539653020) true).map Grid.toRows)
private def box30243_4_gram16_right : Option (Grid 12) := box30243_4_gram16_rightRows.map Grid.ofRows
private theorem box30243_4_gram16_right_eq : splitChild? row30243Orientation.signs box30243_4_gram0_right 0 0 3 4 (129687539653020) true = box30243_4_gram16_right := by decide +kernel

private theorem box30243_4_gram17_run : box30243_4_gram16_left.bind (run row30243Orientation.signs 0 0x0) = box30243_4_gram16_left :=
  run_from_zero row30243Orientation.signs 0 box30243_4_gram16_left

private def box30243_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram16_left 0 0 1 3 (79503074679603) false).map Grid.toRows)
private def box30243_4_gram17_left : Option (Grid 12) := box30243_4_gram17_leftRows.map Grid.ofRows
private theorem box30243_4_gram17_left_eq : splitChild? row30243Orientation.signs box30243_4_gram16_left 0 0 1 3 (79503074679603) false = box30243_4_gram17_left := by decide +kernel

private def box30243_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram16_left 0 0 1 3 (79503074679603) true).map Grid.toRows)
private def box30243_4_gram17_right : Option (Grid 12) := box30243_4_gram17_rightRows.map Grid.ofRows
private theorem box30243_4_gram17_right_eq : splitChild? row30243Orientation.signs box30243_4_gram16_left 0 0 1 3 (79503074679603) true = box30243_4_gram17_right := by decide +kernel

private def box30243_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram17_left.bind (run row30243Orientation.signs 5 0x54718175715374837183))).map Grid.toRows)
private def box30243_4_gram18_run0 : Option (Grid 12) := box30243_4_gram18_run0Rows.map Grid.ofRows
private theorem box30243_4_gram18_run0_eq : (box30243_4_gram17_left.bind (run row30243Orientation.signs 5 0x54718175715374837183)) = box30243_4_gram18_run0 := by decide +kernel

private theorem box30243_4_gram18_run : box30243_4_gram17_left.bind (run row30243Orientation.signs 5 0x54718175715374837183) = box30243_4_gram18_run0 :=
  box30243_4_gram18_run0_eq

private def box30243_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram18_run0 0 0 3 4 (91713778142942) false).map Grid.toRows)
private def box30243_4_gram18_left : Option (Grid 12) := box30243_4_gram18_leftRows.map Grid.ofRows
private theorem box30243_4_gram18_left_eq : splitChild? row30243Orientation.signs box30243_4_gram18_run0 0 0 3 4 (91713778142942) false = box30243_4_gram18_left := by decide +kernel

private def box30243_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram18_run0 0 0 3 4 (91713778142942) true).map Grid.toRows)
private def box30243_4_gram18_right : Option (Grid 12) := box30243_4_gram18_rightRows.map Grid.ofRows
private theorem box30243_4_gram18_right_eq : splitChild? row30243Orientation.signs box30243_4_gram18_run0 0 0 3 4 (91713778142942) true = box30243_4_gram18_right := by decide +kernel

private def box30243_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram18_left.bind (run row30243Orientation.signs 17 0x91439381914393819143938191439381914393819143938191439381938484535431))).map Grid.toRows)
private def box30243_4_gram19_run0 : Option (Grid 12) := box30243_4_gram19_run0Rows.map Grid.ofRows
private theorem box30243_4_gram19_run0_eq : (box30243_4_gram18_left.bind (run row30243Orientation.signs 17 0x91439381914393819143938191439381914393819143938191439381938484535431)) = box30243_4_gram19_run0 := by decide +kernel

private theorem box30243_4_gram19_run : box30243_4_gram18_left.bind (run row30243Orientation.signs 17 0x91439381914393819143938191439381914393819143938191439381938484535431) = box30243_4_gram19_run0 :=
  box30243_4_gram19_run0_eq

private def box30243_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram19_run0 0 0 1 3 (48704007303756) false).map Grid.toRows)
private def box30243_4_gram19_left : Option (Grid 12) := box30243_4_gram19_leftRows.map Grid.ofRows
private theorem box30243_4_gram19_left_eq : splitChild? row30243Orientation.signs box30243_4_gram19_run0 0 0 1 3 (48704007303756) false = box30243_4_gram19_left := by decide +kernel

private def box30243_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram19_run0 0 0 1 3 (48704007303756) true).map Grid.toRows)
private def box30243_4_gram19_right : Option (Grid 12) := box30243_4_gram19_rightRows.map Grid.ofRows
private theorem box30243_4_gram19_right_eq : splitChild? row30243Orientation.signs box30243_4_gram19_run0 0 0 1 3 (48704007303756) true = box30243_4_gram19_right := by decide +kernel

private def box30243_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram19_left.bind (run row30243Orientation.signs 11 0x93819143938191439381803181757153914393816130))).map Grid.toRows)
private def box30243_4_gram20_run0 : Option (Grid 12) := box30243_4_gram20_run0Rows.map Grid.ofRows
private theorem box30243_4_gram20_run0_eq : (box30243_4_gram19_left.bind (run row30243Orientation.signs 11 0x93819143938191439381803181757153914393816130)) = box30243_4_gram20_run0 := by decide +kernel

private theorem box30243_4_gram20_run : box30243_4_gram19_left.bind (run row30243Orientation.signs 11 0x93819143938191439381803181757153914393816130) = box30243_4_gram20_run0 :=
  box30243_4_gram20_run0_eq

private def box30243_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram20_run0 0 0 3 4 (72726897387903) false).map Grid.toRows)
private def box30243_4_gram20_left : Option (Grid 12) := box30243_4_gram20_leftRows.map Grid.ofRows
private theorem box30243_4_gram20_left_eq : splitChild? row30243Orientation.signs box30243_4_gram20_run0 0 0 3 4 (72726897387903) false = box30243_4_gram20_left := by decide +kernel

private def box30243_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram20_run0 0 0 3 4 (72726897387903) true).map Grid.toRows)
private def box30243_4_gram20_right : Option (Grid 12) := box30243_4_gram20_rightRows.map Grid.ofRows
private theorem box30243_4_gram20_right_eq : splitChild? row30243Orientation.signs box30243_4_gram20_run0 0 0 3 4 (72726897387903) true = box30243_4_gram20_right := by decide +kernel

private def box30243_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram20_left.bind (run row30243Orientation.signs 32 0x319431646493916361526542936165316431612096ba64baa6b9b4a961a860a8a9b6a186a981a681a041963186316120421096baa6b961a860a8a9b6a186a6819681a041963186316120a6b961a860a8a9b6a186a6819681a04196318631a6b961a8a9b6a186a681968196318631a6b961a8a9b69631a6b961a8a9b6a97393819631a6b961a8a9b6a394a97391439381963142702170a6b9a394a984a973914384919381963161a8a394a3549143a981a6819381a574a17484537453914354314031))).map Grid.toRows)
private def box30243_4_gram21_run0 : Option (Grid 12) := box30243_4_gram21_run0Rows.map Grid.ofRows
private theorem box30243_4_gram21_run0_eq : (box30243_4_gram20_left.bind (run row30243Orientation.signs 32 0x319431646493916361526542936165316431612096ba64baa6b9b4a961a860a8a9b6a186a981a681a041963186316120421096baa6b961a860a8a9b6a186a6819681a041963186316120a6b961a860a8a9b6a186a6819681a04196318631a6b961a8a9b6a186a681968196318631a6b961a8a9b69631a6b961a8a9b6a97393819631a6b961a8a9b6a394a97391439381963142702170a6b9a394a984a973914384919381963161a8a394a3549143a981a6819381a574a17484537453914354314031)) = box30243_4_gram21_run0 := by decide +kernel

private def box30243_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram21_run0.bind (run row30243Orientation.signs 32 0x319431646493916361526542936165316431612096ba64baa6b9b4a961a860a8a9b6a186a981a681a041963186316120421096baa6b961a860a8a9b6a186a6819681a041963186316120a6b961a860a8a9b6a186a6819681a04196318631a6b961a8a9b6a186a681968196318631a6b961a8a9b69631a6b961a8a9b6a97393819631))).map Grid.toRows)
private def box30243_4_gram21_run32 : Option (Grid 12) := box30243_4_gram21_run32Rows.map Grid.ofRows
private theorem box30243_4_gram21_run32_eq : (box30243_4_gram21_run0.bind (run row30243Orientation.signs 32 0x319431646493916361526542936165316431612096ba64baa6b9b4a961a860a8a9b6a186a981a681a041963186316120421096baa6b961a860a8a9b6a186a6819681a041963186316120a6b961a860a8a9b6a186a6819681a04196318631a6b961a8a9b6a186a681968196318631a6b961a8a9b69631a6b961a8a9b6a97393819631)) = box30243_4_gram21_run32 := by decide +kernel

private def box30243_4_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram21_run32.bind (run row30243Orientation.signs 32 0x319431646493916361526542936165316431612096ba64baa6b9b4a961a860a8a9b6a186a981a681a041963186316120421096baa6b961a860a8a9b6a186a6819681))).map Grid.toRows)
private def box30243_4_gram21_run64 : Option (Grid 12) := box30243_4_gram21_run64Rows.map Grid.ofRows
private theorem box30243_4_gram21_run64_eq : (box30243_4_gram21_run32.bind (run row30243Orientation.signs 32 0x319431646493916361526542936165316431612096ba64baa6b9b4a961a860a8a9b6a186a981a681a041963186316120421096baa6b961a860a8a9b6a186a6819681)) = box30243_4_gram21_run64 := by decide +kernel

private def box30243_4_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram21_run64.bind (run row30243Orientation.signs 1 0x3194))).map Grid.toRows)
private def box30243_4_gram21_run96 : Option (Grid 12) := box30243_4_gram21_run96Rows.map Grid.ofRows
private theorem box30243_4_gram21_run96_eq : (box30243_4_gram21_run64.bind (run row30243Orientation.signs 1 0x3194)) = box30243_4_gram21_run96 := by decide +kernel

private theorem box30243_4_gram21_run : box30243_4_gram20_left.bind (run row30243Orientation.signs 97 0x319431646493916361526542936165316431612096ba64baa6b9b4a961a860a8a9b6a186a981a681a041963186316120421096baa6b961a860a8a9b6a186a6819681a041963186316120a6b961a860a8a9b6a186a6819681a04196318631a6b961a8a9b6a186a681968196318631a6b961a8a9b69631a6b961a8a9b6a97393819631a6b961a8a9b6a394a97391439381963142702170a6b9a394a984a973914384919381963161a8a394a3549143a981a6819381a574a17484537453914354314031) = box30243_4_gram21_run96 :=
  run_from_eq row30243Orientation.signs 32 65 0x319431646493916361526542936165316431612096ba64baa6b9b4a961a860a8a9b6a186a981a681a041963186316120421096baa6b961a860a8a9b6a186a6819681a041963186316120a6b961a860a8a9b6a186a6819681a04196318631a6b961a8a9b6a186a681968196318631a6b961a8a9b69631a6b961a8a9b6a97393819631a6b961a8a9b6a394a97391439381963142702170a6b9a394a984a973914384919381963161a8a394a3549143a981a6819381a574a17484537453914354314031 box30243_4_gram21_run0_eq (run_from_eq row30243Orientation.signs 32 33 0x319431646493916361526542936165316431612096ba64baa6b9b4a961a860a8a9b6a186a981a681a041963186316120421096baa6b961a860a8a9b6a186a6819681a041963186316120a6b961a860a8a9b6a186a6819681a04196318631a6b961a8a9b6a186a681968196318631a6b961a8a9b69631a6b961a8a9b6a97393819631 box30243_4_gram21_run32_eq (run_from_eq row30243Orientation.signs 32 1 0x319431646493916361526542936165316431612096ba64baa6b9b4a961a860a8a9b6a186a981a681a041963186316120421096baa6b961a860a8a9b6a186a6819681 box30243_4_gram21_run64_eq (box30243_4_gram21_run96_eq)))

def box30243_4_gram21 : Tree 12 := .close 97 0x319431646493916361526542936165316431612096ba64baa6b9b4a961a860a8a9b6a186a981a681a041963186316120421096baa6b961a860a8a9b6a186a6819681a041963186316120a6b961a860a8a9b6a186a6819681a04196318631a6b961a8a9b6a186a681968196318631a6b961a8a9b69631a6b961a8a9b6a97393819631a6b961a8a9b6a394a97391439381963142702170a6b9a394a984a973914384919381963161a8a394a3549143a981a6819381a574a17484537453914354314031
private theorem box30243_4_gram21_checked : box30243_4_gram21.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box30243_4_gram21_run (by decide +kernel)

private def box30243_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram20_right.bind (run row30243Orientation.signs 10 0x3194915393419385319495839543914393415431))).map Grid.toRows)
private def box30243_4_gram22_run0 : Option (Grid 12) := box30243_4_gram22_run0Rows.map Grid.ofRows
private theorem box30243_4_gram22_run0_eq : (box30243_4_gram20_right.bind (run row30243Orientation.signs 10 0x3194915393419385319495839543914393415431)) = box30243_4_gram22_run0 := by decide +kernel

private theorem box30243_4_gram22_run : box30243_4_gram20_right.bind (run row30243Orientation.signs 10 0x3194915393419385319495839543914393415431) = box30243_4_gram22_run0 :=
  box30243_4_gram22_run0_eq

def box30243_4_gram22 : Tree 12 := .close 10 0x3194915393419385319495839543914393415431
private theorem box30243_4_gram22_checked : box30243_4_gram22.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box30243_4_gram22_run (by decide +kernel)

def box30243_4_gram20 : Tree 12 := .split 11 0x93819143938191439381803181757153914393816130 3 4 (72726897387903) box30243_4_gram21 box30243_4_gram22
private theorem box30243_4_gram20_checked : box30243_4_gram20.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box30243_4_gram20_run box30243_4_gram20_left_eq box30243_4_gram20_right_eq box30243_4_gram21_checked box30243_4_gram22_checked

private def box30243_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram19_right.bind (run row30243Orientation.signs 32 0xb8968673765396b19681b8616531613096bab1a8b198a9b6a1868673765391436052a981a6819681768193816081b861653150316130b1a8a1868175b194608371536153914350439381803140316130))).map Grid.toRows)
private def box30243_4_gram23_run0 : Option (Grid 12) := box30243_4_gram23_run0Rows.map Grid.ofRows
private theorem box30243_4_gram23_run0_eq : (box30243_4_gram19_right.bind (run row30243Orientation.signs 32 0xb8968673765396b19681b8616531613096bab1a8b198a9b6a1868673765391436052a981a6819681768193816081b861653150316130b1a8a1868175b194608371536153914350439381803140316130)) = box30243_4_gram23_run0 := by decide +kernel

private def box30243_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram23_run0.bind (run row30243Orientation.signs 8 0xb8968673765396b19681b86165316130))).map Grid.toRows)
private def box30243_4_gram23_run32 : Option (Grid 12) := box30243_4_gram23_run32Rows.map Grid.ofRows
private theorem box30243_4_gram23_run32_eq : (box30243_4_gram23_run0.bind (run row30243Orientation.signs 8 0xb8968673765396b19681b86165316130)) = box30243_4_gram23_run32 := by decide +kernel

private theorem box30243_4_gram23_run : box30243_4_gram19_right.bind (run row30243Orientation.signs 40 0xb8968673765396b19681b8616531613096bab1a8b198a9b6a1868673765391436052a981a6819681768193816081b861653150316130b1a8a1868175b194608371536153914350439381803140316130) = box30243_4_gram23_run32 :=
  run_from_eq row30243Orientation.signs 32 8 0xb8968673765396b19681b8616531613096bab1a8b198a9b6a1868673765391436052a981a6819681768193816081b861653150316130b1a8a1868175b194608371536153914350439381803140316130 box30243_4_gram23_run0_eq (box30243_4_gram23_run32_eq)

def box30243_4_gram23 : Tree 12 := .close 40 0xb8968673765396b19681b8616531613096bab1a8b198a9b6a1868673765391436052a981a6819681768193816081b861653150316130b1a8a1868175b194608371536153914350439381803140316130
private theorem box30243_4_gram23_checked : box30243_4_gram23.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box30243_4_gram23_run (by decide +kernel)

def box30243_4_gram19 : Tree 12 := .split 17 0x91439381914393819143938191439381914393819143938191439381938484535431 1 3 (48704007303756) box30243_4_gram20 box30243_4_gram23
private theorem box30243_4_gram19_checked : box30243_4_gram19.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box30243_4_gram19_run box30243_4_gram19_left_eq box30243_4_gram19_right_eq box30243_4_gram20_checked box30243_4_gram23_checked

private def box30243_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram18_right.bind (run row30243Orientation.signs 5 0x91848453543154838431))).map Grid.toRows)
private def box30243_4_gram24_run0 : Option (Grid 12) := box30243_4_gram24_run0Rows.map Grid.ofRows
private theorem box30243_4_gram24_run0_eq : (box30243_4_gram18_right.bind (run row30243Orientation.signs 5 0x91848453543154838431)) = box30243_4_gram24_run0 := by decide +kernel

private theorem box30243_4_gram24_run : box30243_4_gram18_right.bind (run row30243Orientation.signs 5 0x91848453543154838431) = box30243_4_gram24_run0 :=
  box30243_4_gram24_run0_eq

private def box30243_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram24_run0 0 0 1 3 (48704007303756) false).map Grid.toRows)
private def box30243_4_gram24_left : Option (Grid 12) := box30243_4_gram24_leftRows.map Grid.ofRows
private theorem box30243_4_gram24_left_eq : splitChild? row30243Orientation.signs box30243_4_gram24_run0 0 0 1 3 (48704007303756) false = box30243_4_gram24_left := by decide +kernel

private def box30243_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram24_run0 0 0 1 3 (48704007303756) true).map Grid.toRows)
private def box30243_4_gram24_right : Option (Grid 12) := box30243_4_gram24_rightRows.map Grid.ofRows
private theorem box30243_4_gram24_right_eq : splitChild? row30243Orientation.signs box30243_4_gram24_run0 0 0 1 3 (48704007303756) true = box30243_4_gram24_right := by decide +kernel

private def box30243_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram24_left.bind (run row30243Orientation.signs 9 0x319491839381934181757153914393819341))).map Grid.toRows)
private def box30243_4_gram25_run0 : Option (Grid 12) := box30243_4_gram25_run0Rows.map Grid.ofRows
private theorem box30243_4_gram25_run0_eq : (box30243_4_gram24_left.bind (run row30243Orientation.signs 9 0x319491839381934181757153914393819341)) = box30243_4_gram25_run0 := by decide +kernel

private theorem box30243_4_gram25_run : box30243_4_gram24_left.bind (run row30243Orientation.signs 9 0x319491839381934181757153914393819341) = box30243_4_gram25_run0 :=
  box30243_4_gram25_run0_eq

def box30243_4_gram25 : Tree 12 := .close 9 0x319491839381934181757153914393819341
private theorem box30243_4_gram25_checked : box30243_4_gram25.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box30243_4_gram25_run (by decide +kernel)

private def box30243_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram24_right.bind (run row30243Orientation.signs 32 0xb1a8b19891a7a197a9b6a6819681b861613096bab1a8a9b6a186b19496738673765391436052a981a681968176819381608193416531503161305087a186817591746083745371536153543180316130))).map Grid.toRows)
private def box30243_4_gram26_run0 : Option (Grid 12) := box30243_4_gram26_run0Rows.map Grid.ofRows
private theorem box30243_4_gram26_run0_eq : (box30243_4_gram24_right.bind (run row30243Orientation.signs 32 0xb1a8b19891a7a197a9b6a6819681b861613096bab1a8a9b6a186b19496738673765391436052a981a681968176819381608193416531503161305087a186817591746083745371536153543180316130)) = box30243_4_gram26_run0 := by decide +kernel

private def box30243_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram26_run0.bind (run row30243Orientation.signs 8 0xb1a8b19891a7a197a9b6a6819681b861))).map Grid.toRows)
private def box30243_4_gram26_run32 : Option (Grid 12) := box30243_4_gram26_run32Rows.map Grid.ofRows
private theorem box30243_4_gram26_run32_eq : (box30243_4_gram26_run0.bind (run row30243Orientation.signs 8 0xb1a8b19891a7a197a9b6a6819681b861)) = box30243_4_gram26_run32 := by decide +kernel

private theorem box30243_4_gram26_run : box30243_4_gram24_right.bind (run row30243Orientation.signs 40 0xb1a8b19891a7a197a9b6a6819681b861613096bab1a8a9b6a186b19496738673765391436052a981a681968176819381608193416531503161305087a186817591746083745371536153543180316130) = box30243_4_gram26_run32 :=
  run_from_eq row30243Orientation.signs 32 8 0xb1a8b19891a7a197a9b6a6819681b861613096bab1a8a9b6a186b19496738673765391436052a981a681968176819381608193416531503161305087a186817591746083745371536153543180316130 box30243_4_gram26_run0_eq (box30243_4_gram26_run32_eq)

def box30243_4_gram26 : Tree 12 := .close 40 0xb1a8b19891a7a197a9b6a6819681b861613096bab1a8a9b6a186b19496738673765391436052a981a681968176819381608193416531503161305087a186817591746083745371536153543180316130
private theorem box30243_4_gram26_checked : box30243_4_gram26.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box30243_4_gram26_run (by decide +kernel)

def box30243_4_gram24 : Tree 12 := .split 5 0x91848453543154838431 1 3 (48704007303756) box30243_4_gram25 box30243_4_gram26
private theorem box30243_4_gram24_checked : box30243_4_gram24.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box30243_4_gram24_run box30243_4_gram24_left_eq box30243_4_gram24_right_eq box30243_4_gram25_checked box30243_4_gram26_checked

def box30243_4_gram18 : Tree 12 := .split 5 0x54718175715374837183 3 4 (91713778142942) box30243_4_gram19 box30243_4_gram24
private theorem box30243_4_gram18_checked : box30243_4_gram18.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram17_left = true :=
  Tree.checkToFrom_split_eq box30243_4_gram18_run box30243_4_gram18_left_eq box30243_4_gram18_right_eq box30243_4_gram19_checked box30243_4_gram24_checked

private def box30243_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram17_right.bind (run row30243Orientation.signs 18 0x206360535062603265315021613021303210328782653165215360326531613021303210))).map Grid.toRows)
private def box30243_4_gram27_run0 : Option (Grid 12) := box30243_4_gram27_run0Rows.map Grid.ofRows
private theorem box30243_4_gram27_run0_eq : (box30243_4_gram17_right.bind (run row30243Orientation.signs 18 0x206360535062603265315021613021303210328782653165215360326531613021303210)) = box30243_4_gram27_run0 := by decide +kernel

private theorem box30243_4_gram27_run : box30243_4_gram17_right.bind (run row30243Orientation.signs 18 0x206360535062603265315021613021303210328782653165215360326531613021303210) = box30243_4_gram27_run0 :=
  box30243_4_gram27_run0_eq

def box30243_4_gram27 : Tree 12 := .close 18 0x206360535062603265315021613021303210328782653165215360326531613021303210
private theorem box30243_4_gram27_checked : box30243_4_gram27.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box30243_4_gram27_run (by decide +kernel)

def box30243_4_gram17 : Tree 12 := .split 0 0x0 1 3 (79503074679603) box30243_4_gram18 box30243_4_gram27
private theorem box30243_4_gram17_checked : box30243_4_gram17.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box30243_4_gram17_run box30243_4_gram17_left_eq box30243_4_gram17_right_eq box30243_4_gram18_checked box30243_4_gram27_checked

private theorem box30243_4_gram28_run : box30243_4_gram16_right.bind (run row30243Orientation.signs 0 0x0) = box30243_4_gram16_right :=
  run_from_zero row30243Orientation.signs 0 box30243_4_gram16_right

private def box30243_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram16_right 0 0 1 3 (79503074679603) false).map Grid.toRows)
private def box30243_4_gram28_left : Option (Grid 12) := box30243_4_gram28_leftRows.map Grid.ofRows
private theorem box30243_4_gram28_left_eq : splitChild? row30243Orientation.signs box30243_4_gram16_right 0 0 1 3 (79503074679603) false = box30243_4_gram28_left := by decide +kernel

private def box30243_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram16_right 0 0 1 3 (79503074679603) true).map Grid.toRows)
private def box30243_4_gram28_right : Option (Grid 12) := box30243_4_gram28_rightRows.map Grid.ofRows
private theorem box30243_4_gram28_right_eq : splitChild? row30243Orientation.signs box30243_4_gram16_right 0 0 1 3 (79503074679603) true = box30243_4_gram28_right := by decide +kernel

private def box30243_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram28_left.bind (run row30243Orientation.signs 3 0x918471537183))).map Grid.toRows)
private def box30243_4_gram29_run0 : Option (Grid 12) := box30243_4_gram29_run0Rows.map Grid.ofRows
private theorem box30243_4_gram29_run0_eq : (box30243_4_gram28_left.bind (run row30243Orientation.signs 3 0x918471537183)) = box30243_4_gram29_run0 := by decide +kernel

private theorem box30243_4_gram29_run : box30243_4_gram28_left.bind (run row30243Orientation.signs 3 0x918471537183) = box30243_4_gram29_run0 :=
  box30243_4_gram29_run0_eq

private def box30243_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram29_run0 0 0 3 4 (167661301163098) false).map Grid.toRows)
private def box30243_4_gram29_left : Option (Grid 12) := box30243_4_gram29_leftRows.map Grid.ofRows
private theorem box30243_4_gram29_left_eq : splitChild? row30243Orientation.signs box30243_4_gram29_run0 0 0 3 4 (167661301163098) false = box30243_4_gram29_left := by decide +kernel

private def box30243_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram29_run0 0 0 3 4 (167661301163098) true).map Grid.toRows)
private def box30243_4_gram29_right : Option (Grid 12) := box30243_4_gram29_rightRows.map Grid.ofRows
private theorem box30243_4_gram29_right_eq : splitChild? row30243Orientation.signs box30243_4_gram29_run0 0 0 3 4 (167661301163098) true = box30243_4_gram29_right := by decide +kernel

private def box30243_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram29_left.bind (run row30243Orientation.signs 5 0x54719184748384538431))).map Grid.toRows)
private def box30243_4_gram30_run0 : Option (Grid 12) := box30243_4_gram30_run0Rows.map Grid.ofRows
private theorem box30243_4_gram30_run0_eq : (box30243_4_gram29_left.bind (run row30243Orientation.signs 5 0x54719184748384538431)) = box30243_4_gram30_run0 := by decide +kernel

private theorem box30243_4_gram30_run : box30243_4_gram29_left.bind (run row30243Orientation.signs 5 0x54719184748384538431) = box30243_4_gram30_run0 :=
  box30243_4_gram30_run0_eq

private def box30243_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram30_run0 0 0 1 3 (48704007303756) false).map Grid.toRows)
private def box30243_4_gram30_left : Option (Grid 12) := box30243_4_gram30_leftRows.map Grid.ofRows
private theorem box30243_4_gram30_left_eq : splitChild? row30243Orientation.signs box30243_4_gram30_run0 0 0 1 3 (48704007303756) false = box30243_4_gram30_left := by decide +kernel

private def box30243_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_4_gram30_run0 0 0 1 3 (48704007303756) true).map Grid.toRows)
private def box30243_4_gram30_right : Option (Grid 12) := box30243_4_gram30_rightRows.map Grid.ofRows
private theorem box30243_4_gram30_right_eq : splitChild? row30243Orientation.signs box30243_4_gram30_run0 0 0 1 3 (48704007303756) true = box30243_4_gram30_right := by decide +kernel

private def box30243_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram30_left.bind (run row30243Orientation.signs 4 0x3194918381539341))).map Grid.toRows)
private def box30243_4_gram31_run0 : Option (Grid 12) := box30243_4_gram31_run0Rows.map Grid.ofRows
private theorem box30243_4_gram31_run0_eq : (box30243_4_gram30_left.bind (run row30243Orientation.signs 4 0x3194918381539341)) = box30243_4_gram31_run0 := by decide +kernel

private theorem box30243_4_gram31_run : box30243_4_gram30_left.bind (run row30243Orientation.signs 4 0x3194918381539341) = box30243_4_gram31_run0 :=
  box30243_4_gram31_run0_eq

def box30243_4_gram31 : Tree 12 := .close 4 0x3194918381539341
private theorem box30243_4_gram31_checked : box30243_4_gram31.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box30243_4_gram31_run (by decide +kernel)

private def box30243_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram30_right.bind (run row30243Orientation.signs 7 0x3194938181759174745371535431))).map Grid.toRows)
private def box30243_4_gram32_run0 : Option (Grid 12) := box30243_4_gram32_run0Rows.map Grid.ofRows
private theorem box30243_4_gram32_run0_eq : (box30243_4_gram30_right.bind (run row30243Orientation.signs 7 0x3194938181759174745371535431)) = box30243_4_gram32_run0 := by decide +kernel

private theorem box30243_4_gram32_run : box30243_4_gram30_right.bind (run row30243Orientation.signs 7 0x3194938181759174745371535431) = box30243_4_gram32_run0 :=
  box30243_4_gram32_run0_eq

def box30243_4_gram32 : Tree 12 := .close 7 0x3194938181759174745371535431
private theorem box30243_4_gram32_checked : box30243_4_gram32.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box30243_4_gram32_run (by decide +kernel)

def box30243_4_gram30 : Tree 12 := .split 5 0x54719184748384538431 1 3 (48704007303756) box30243_4_gram31 box30243_4_gram32
private theorem box30243_4_gram30_checked : box30243_4_gram30.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box30243_4_gram30_run box30243_4_gram30_left_eq box30243_4_gram30_right_eq box30243_4_gram31_checked box30243_4_gram32_checked

private def box30243_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram29_right.bind (run row30243Orientation.signs 9 0x319881759374917471545473745354717430))).map Grid.toRows)
private def box30243_4_gram33_run0 : Option (Grid 12) := box30243_4_gram33_run0Rows.map Grid.ofRows
private theorem box30243_4_gram33_run0_eq : (box30243_4_gram29_right.bind (run row30243Orientation.signs 9 0x319881759374917471545473745354717430)) = box30243_4_gram33_run0 := by decide +kernel

private theorem box30243_4_gram33_run : box30243_4_gram29_right.bind (run row30243Orientation.signs 9 0x319881759374917471545473745354717430) = box30243_4_gram33_run0 :=
  box30243_4_gram33_run0_eq

def box30243_4_gram33 : Tree 12 := .close 9 0x319881759374917471545473745354717430
private theorem box30243_4_gram33_checked : box30243_4_gram33.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box30243_4_gram33_run (by decide +kernel)

def box30243_4_gram29 : Tree 12 := .split 3 0x918471537183 3 4 (167661301163098) box30243_4_gram30 box30243_4_gram33
private theorem box30243_4_gram29_checked : box30243_4_gram29.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box30243_4_gram29_run box30243_4_gram29_left_eq box30243_4_gram29_right_eq box30243_4_gram30_checked box30243_4_gram33_checked

private def box30243_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_4_gram28_right.bind (run row30243Orientation.signs 18 0x206360535062603265315021613021303210328782653165215360326531613021303210))).map Grid.toRows)
private def box30243_4_gram34_run0 : Option (Grid 12) := box30243_4_gram34_run0Rows.map Grid.ofRows
private theorem box30243_4_gram34_run0_eq : (box30243_4_gram28_right.bind (run row30243Orientation.signs 18 0x206360535062603265315021613021303210328782653165215360326531613021303210)) = box30243_4_gram34_run0 := by decide +kernel

private theorem box30243_4_gram34_run : box30243_4_gram28_right.bind (run row30243Orientation.signs 18 0x206360535062603265315021613021303210328782653165215360326531613021303210) = box30243_4_gram34_run0 :=
  box30243_4_gram34_run0_eq

def box30243_4_gram34 : Tree 12 := .close 18 0x206360535062603265315021613021303210328782653165215360326531613021303210
private theorem box30243_4_gram34_checked : box30243_4_gram34.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box30243_4_gram34_run (by decide +kernel)

def box30243_4_gram28 : Tree 12 := .split 0 0x0 1 3 (79503074679603) box30243_4_gram29 box30243_4_gram34
private theorem box30243_4_gram28_checked : box30243_4_gram28.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box30243_4_gram28_run box30243_4_gram28_left_eq box30243_4_gram28_right_eq box30243_4_gram29_checked box30243_4_gram34_checked

def box30243_4_gram16 : Tree 12 := .split 0 0x0 3 4 (129687539653020) box30243_4_gram17 box30243_4_gram28
private theorem box30243_4_gram16_checked : box30243_4_gram16.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30243_4_gram16_run box30243_4_gram16_left_eq box30243_4_gram16_right_eq box30243_4_gram17_checked box30243_4_gram28_checked

def box30243_4_gram0 : Tree 12 := .split 11 0x32878265215365823287826531806153805360534381 3 4 (53740016632864) box30243_4_gram1 box30243_4_gram16
private theorem box30243_4_gram0_checked : box30243_4_gram0.checkToFrom row30243Orientation.signs (fun _ => false) box30243_4_start = true :=
  Tree.checkToFrom_split_eq box30243_4_gram0_run box30243_4_gram0_left_eq box30243_4_gram0_right_eq box30243_4_gram1_checked box30243_4_gram16_checked

def box30243_4 : CoherenceTree 12 := .box box30243_4_gram0

theorem box30243_4_checked : box30243_4.withAngles row30243Pattern row30243Orientation.signs row30243Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30243Pattern) (s := row30243Orientation.signs) (cuts := row30243Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30243_4_gram0)
    box30243_4_start_eq box30243_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
