module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30243 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30243_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30243Pattern row30243Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box30243_1_start : Option (Grid 12) := box30243_1_startRows.map Grid.ofRows
private theorem box30243_1_start_eq : (some (angleStart row30243Pattern row30243Cuts (204157319045446, 204526754952379))) = box30243_1_start := by decide +kernel

private def box30243_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_start.bind (run row30243Orientation.signs 7 0x6582218582653180615360534381))).map Grid.toRows)
private def box30243_1_gram0_run0 : Option (Grid 12) := box30243_1_gram0_run0Rows.map Grid.ofRows
private theorem box30243_1_gram0_run0_eq : (box30243_1_start.bind (run row30243Orientation.signs 7 0x6582218582653180615360534381)) = box30243_1_gram0_run0 := by decide +kernel

private theorem box30243_1_gram0_run : box30243_1_start.bind (run row30243Orientation.signs 7 0x6582218582653180615360534381) = box30243_1_gram0_run0 :=
  box30243_1_gram0_run0_eq

private def box30243_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram0_run0 0 0 3 4 (48486874265651) false).map Grid.toRows)
private def box30243_1_gram0_left : Option (Grid 12) := box30243_1_gram0_leftRows.map Grid.ofRows
private theorem box30243_1_gram0_left_eq : splitChild? row30243Orientation.signs box30243_1_gram0_run0 0 0 3 4 (48486874265651) false = box30243_1_gram0_left := by decide +kernel

private def box30243_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram0_run0 0 0 3 4 (48486874265651) true).map Grid.toRows)
private def box30243_1_gram0_right : Option (Grid 12) := box30243_1_gram0_rightRows.map Grid.ofRows
private theorem box30243_1_gram0_right_eq : splitChild? row30243Orientation.signs box30243_1_gram0_run0 0 0 3 4 (48486874265651) true = box30243_1_gram0_right := by decide +kernel

private theorem box30243_1_gram1_run : box30243_1_gram0_left.bind (run row30243Orientation.signs 0 0x0) = box30243_1_gram0_left :=
  run_from_zero row30243Orientation.signs 0 box30243_1_gram0_left

private def box30243_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram0_left 0 0 3 4 (-29533066077713) false).map Grid.toRows)
private def box30243_1_gram1_left : Option (Grid 12) := box30243_1_gram1_leftRows.map Grid.ofRows
private theorem box30243_1_gram1_left_eq : splitChild? row30243Orientation.signs box30243_1_gram0_left 0 0 3 4 (-29533066077713) false = box30243_1_gram1_left := by decide +kernel

private def box30243_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram0_left 0 0 3 4 (-29533066077713) true).map Grid.toRows)
private def box30243_1_gram1_right : Option (Grid 12) := box30243_1_gram1_rightRows.map Grid.ofRows
private theorem box30243_1_gram1_right_eq : splitChild? row30243Orientation.signs box30243_1_gram0_left 0 0 3 4 (-29533066077713) true = box30243_1_gram1_right := by decide +kernel

private def box30243_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram1_left.bind (run row30243Orientation.signs 12 0x64ba61a8a1848453a68154316130a1843184b49384536430))).map Grid.toRows)
private def box30243_1_gram2_run0 : Option (Grid 12) := box30243_1_gram2_run0Rows.map Grid.ofRows
private theorem box30243_1_gram2_run0_eq : (box30243_1_gram1_left.bind (run row30243Orientation.signs 12 0x64ba61a8a1848453a68154316130a1843184b49384536430)) = box30243_1_gram2_run0 := by decide +kernel

private theorem box30243_1_gram2_run : box30243_1_gram1_left.bind (run row30243Orientation.signs 12 0x64ba61a8a1848453a68154316130a1843184b49384536430) = box30243_1_gram2_run0 :=
  box30243_1_gram2_run0_eq

private def box30243_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram2_run0 0 0 1 3 (57439152432649) false).map Grid.toRows)
private def box30243_1_gram2_left : Option (Grid 12) := box30243_1_gram2_leftRows.map Grid.ofRows
private theorem box30243_1_gram2_left_eq : splitChild? row30243Orientation.signs box30243_1_gram2_run0 0 0 1 3 (57439152432649) false = box30243_1_gram2_left := by decide +kernel

private def box30243_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram2_run0 0 0 1 3 (57439152432649) true).map Grid.toRows)
private def box30243_1_gram2_right : Option (Grid 12) := box30243_1_gram2_rightRows.map Grid.ofRows
private theorem box30243_1_gram2_right_eq : splitChild? row30243Orientation.signs box30243_1_gram2_run0 0 0 1 3 (57439152432649) true = box30243_1_gram2_right := by decide +kernel

private def box30243_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram2_left.bind (run row30243Orientation.signs 24 0x61436152648143818461436164518631653164a861a8218581758265a1847183845371536152a6816481653154316130))).map Grid.toRows)
private def box30243_1_gram3_run0 : Option (Grid 12) := box30243_1_gram3_run0Rows.map Grid.ofRows
private theorem box30243_1_gram3_run0_eq : (box30243_1_gram2_left.bind (run row30243Orientation.signs 24 0x61436152648143818461436164518631653164a861a8218581758265a1847183845371536152a6816481653154316130)) = box30243_1_gram3_run0 := by decide +kernel

private theorem box30243_1_gram3_run : box30243_1_gram2_left.bind (run row30243Orientation.signs 24 0x61436152648143818461436164518631653164a861a8218581758265a1847183845371536152a6816481653154316130) = box30243_1_gram3_run0 :=
  box30243_1_gram3_run0_eq

def box30243_1_gram3 : Tree 12 := .close 24 0x61436152648143818461436164518631653164a861a8218581758265a1847183845371536152a6816481653154316130
private theorem box30243_1_gram3_checked : box30243_1_gram3.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box30243_1_gram3_run (by decide +kernel)

private def box30243_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram2_right.bind (run row30243Orientation.signs 4 0x86a4648184316130))).map Grid.toRows)
private def box30243_1_gram4_run0 : Option (Grid 12) := box30243_1_gram4_run0Rows.map Grid.ofRows
private theorem box30243_1_gram4_run0_eq : (box30243_1_gram2_right.bind (run row30243Orientation.signs 4 0x86a4648184316130)) = box30243_1_gram4_run0 := by decide +kernel

private theorem box30243_1_gram4_run : box30243_1_gram2_right.bind (run row30243Orientation.signs 4 0x86a4648184316130) = box30243_1_gram4_run0 :=
  box30243_1_gram4_run0_eq

def box30243_1_gram4 : Tree 12 := .close 4 0x86a4648184316130
private theorem box30243_1_gram4_checked : box30243_1_gram4.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box30243_1_gram4_run (by decide +kernel)

def box30243_1_gram2 : Tree 12 := .split 12 0x64ba61a8a1848453a68154316130a1843184b49384536430 1 3 (57439152432649) box30243_1_gram3 box30243_1_gram4
private theorem box30243_1_gram2_checked : box30243_1_gram2.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box30243_1_gram2_run box30243_1_gram2_left_eq box30243_1_gram2_right_eq box30243_1_gram3_checked box30243_1_gram4_checked

private theorem box30243_1_gram5_run : box30243_1_gram1_right.bind (run row30243Orientation.signs 0 0x0) = box30243_1_gram1_right :=
  run_from_zero row30243Orientation.signs 0 box30243_1_gram1_right

private def box30243_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram1_right 0 0 1 3 (77965334045587) false).map Grid.toRows)
private def box30243_1_gram5_left : Option (Grid 12) := box30243_1_gram5_leftRows.map Grid.ofRows
private theorem box30243_1_gram5_left_eq : splitChild? row30243Orientation.signs box30243_1_gram1_right 0 0 1 3 (77965334045587) false = box30243_1_gram5_left := by decide +kernel

private def box30243_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram1_right 0 0 1 3 (77965334045587) true).map Grid.toRows)
private def box30243_1_gram5_right : Option (Grid 12) := box30243_1_gram5_rightRows.map Grid.ofRows
private theorem box30243_1_gram5_right_eq : splitChild? row30243Orientation.signs box30243_1_gram1_right 0 0 1 3 (77965334045587) true = box30243_1_gram5_right := by decide +kernel

private def box30243_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram5_left.bind (run row30243Orientation.signs 4 0x61a8817571537183))).map Grid.toRows)
private def box30243_1_gram6_run0 : Option (Grid 12) := box30243_1_gram6_run0Rows.map Grid.ofRows
private theorem box30243_1_gram6_run0_eq : (box30243_1_gram5_left.bind (run row30243Orientation.signs 4 0x61a8817571537183)) = box30243_1_gram6_run0 := by decide +kernel

private theorem box30243_1_gram6_run : box30243_1_gram5_left.bind (run row30243Orientation.signs 4 0x61a8817571537183) = box30243_1_gram6_run0 :=
  box30243_1_gram6_run0_eq

private def box30243_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram6_run0 0 0 3 4 (9476904093969) false).map Grid.toRows)
private def box30243_1_gram6_left : Option (Grid 12) := box30243_1_gram6_leftRows.map Grid.ofRows
private theorem box30243_1_gram6_left_eq : splitChild? row30243Orientation.signs box30243_1_gram6_run0 0 0 3 4 (9476904093969) false = box30243_1_gram6_left := by decide +kernel

private def box30243_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram6_run0 0 0 3 4 (9476904093969) true).map Grid.toRows)
private def box30243_1_gram6_right : Option (Grid 12) := box30243_1_gram6_rightRows.map Grid.ofRows
private theorem box30243_1_gram6_right_eq : splitChild? row30243Orientation.signs box30243_1_gram6_run0 0 0 3 4 (9476904093969) true = box30243_1_gram6_right := by decide +kernel

private def box30243_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram6_left.bind (run row30243Orientation.signs 2 0x64304031))).map Grid.toRows)
private def box30243_1_gram7_run0 : Option (Grid 12) := box30243_1_gram7_run0Rows.map Grid.ofRows
private theorem box30243_1_gram7_run0_eq : (box30243_1_gram6_left.bind (run row30243Orientation.signs 2 0x64304031)) = box30243_1_gram7_run0 := by decide +kernel

private theorem box30243_1_gram7_run : box30243_1_gram6_left.bind (run row30243Orientation.signs 2 0x64304031) = box30243_1_gram7_run0 :=
  box30243_1_gram7_run0_eq

private def box30243_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram7_run0 0 0 1 3 (46323034137613) false).map Grid.toRows)
private def box30243_1_gram7_left : Option (Grid 12) := box30243_1_gram7_leftRows.map Grid.ofRows
private theorem box30243_1_gram7_left_eq : splitChild? row30243Orientation.signs box30243_1_gram7_run0 0 0 1 3 (46323034137613) false = box30243_1_gram7_left := by decide +kernel

private def box30243_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram7_run0 0 0 1 3 (46323034137613) true).map Grid.toRows)
private def box30243_1_gram7_right : Option (Grid 12) := box30243_1_gram7_rightRows.map Grid.ofRows
private theorem box30243_1_gram7_right_eq : splitChild? row30243Orientation.signs box30243_1_gram7_run0 0 0 1 3 (46323034137613) true = box30243_1_gram7_right := by decide +kernel

private def box30243_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram7_left.bind (run row30243Orientation.signs 32 0x74a040a7a086a054a5737053604350626052a68186316531643164ba61a860a8a186a086a184a354a054a573a063506261526052a6816081a571a341a0418631653180316031217061a8b497a1868175a184845374537153a6815041543140316130))).map Grid.toRows)
private def box30243_1_gram8_run0 : Option (Grid 12) := box30243_1_gram8_run0Rows.map Grid.ofRows
private theorem box30243_1_gram8_run0_eq : (box30243_1_gram7_left.bind (run row30243Orientation.signs 32 0x74a040a7a086a054a5737053604350626052a68186316531643164ba61a860a8a186a086a184a354a054a573a063506261526052a6816081a571a341a0418631653180316031217061a8b497a1868175a184845374537153a6815041543140316130)) = box30243_1_gram8_run0 := by decide +kernel

private def box30243_1_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram8_run0.bind (run row30243Orientation.signs 17 0x74a040a7a086a054a5737053604350626052a68186316531643164ba61a860a8a186))).map Grid.toRows)
private def box30243_1_gram8_run32 : Option (Grid 12) := box30243_1_gram8_run32Rows.map Grid.ofRows
private theorem box30243_1_gram8_run32_eq : (box30243_1_gram8_run0.bind (run row30243Orientation.signs 17 0x74a040a7a086a054a5737053604350626052a68186316531643164ba61a860a8a186)) = box30243_1_gram8_run32 := by decide +kernel

private theorem box30243_1_gram8_run : box30243_1_gram7_left.bind (run row30243Orientation.signs 49 0x74a040a7a086a054a5737053604350626052a68186316531643164ba61a860a8a186a086a184a354a054a573a063506261526052a6816081a571a341a0418631653180316031217061a8b497a1868175a184845374537153a6815041543140316130) = box30243_1_gram8_run32 :=
  run_from_eq row30243Orientation.signs 32 17 0x74a040a7a086a054a5737053604350626052a68186316531643164ba61a860a8a186a086a184a354a054a573a063506261526052a6816081a571a341a0418631653180316031217061a8b497a1868175a184845374537153a6815041543140316130 box30243_1_gram8_run0_eq (box30243_1_gram8_run32_eq)

def box30243_1_gram8 : Tree 12 := .close 49 0x74a040a7a086a054a5737053604350626052a68186316531643164ba61a860a8a186a086a184a354a054a573a063506261526052a6816081a571a341a0418631653180316031217061a8b497a1868175a184845374537153a6815041543140316130
private theorem box30243_1_gram8_checked : box30243_1_gram8.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box30243_1_gram8_run (by decide +kernel)

private def box30243_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram7_right.bind (run row30243Orientation.signs 12 0x613061a88175a184845381537153a6816081543180316130))).map Grid.toRows)
private def box30243_1_gram9_run0 : Option (Grid 12) := box30243_1_gram9_run0Rows.map Grid.ofRows
private theorem box30243_1_gram9_run0_eq : (box30243_1_gram7_right.bind (run row30243Orientation.signs 12 0x613061a88175a184845381537153a6816081543180316130)) = box30243_1_gram9_run0 := by decide +kernel

private theorem box30243_1_gram9_run : box30243_1_gram7_right.bind (run row30243Orientation.signs 12 0x613061a88175a184845381537153a6816081543180316130) = box30243_1_gram9_run0 :=
  box30243_1_gram9_run0_eq

def box30243_1_gram9 : Tree 12 := .close 12 0x613061a88175a184845381537153a6816081543180316130
private theorem box30243_1_gram9_checked : box30243_1_gram9.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box30243_1_gram9_run (by decide +kernel)

def box30243_1_gram7 : Tree 12 := .split 2 0x64304031 1 3 (46323034137613) box30243_1_gram8 box30243_1_gram9
private theorem box30243_1_gram7_checked : box30243_1_gram7.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box30243_1_gram7_run box30243_1_gram7_left_eq box30243_1_gram7_right_eq box30243_1_gram8_checked box30243_1_gram9_checked

private def box30243_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram6_right.bind (run row30243Orientation.signs 3 0x918484535431))).map Grid.toRows)
private def box30243_1_gram10_run0 : Option (Grid 12) := box30243_1_gram10_run0Rows.map Grid.ofRows
private theorem box30243_1_gram10_run0_eq : (box30243_1_gram6_right.bind (run row30243Orientation.signs 3 0x918484535431)) = box30243_1_gram10_run0 := by decide +kernel

private theorem box30243_1_gram10_run : box30243_1_gram6_right.bind (run row30243Orientation.signs 3 0x918484535431) = box30243_1_gram10_run0 :=
  box30243_1_gram10_run0_eq

private def box30243_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram10_run0 0 0 1 3 (46323034137613) false).map Grid.toRows)
private def box30243_1_gram10_left : Option (Grid 12) := box30243_1_gram10_leftRows.map Grid.ofRows
private theorem box30243_1_gram10_left_eq : splitChild? row30243Orientation.signs box30243_1_gram10_run0 0 0 1 3 (46323034137613) false = box30243_1_gram10_left := by decide +kernel

private def box30243_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram10_run0 0 0 1 3 (46323034137613) true).map Grid.toRows)
private def box30243_1_gram10_right : Option (Grid 12) := box30243_1_gram10_rightRows.map Grid.ofRows
private theorem box30243_1_gram10_right_eq : splitChild? row30243Orientation.signs box30243_1_gram10_run0 0 0 1 3 (46323034137613) true = box30243_1_gram10_right := by decide +kernel

private def box30243_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram10_left.bind (run row30243Orientation.signs 32 0xa194a164a97391636152936165316431612096ba64baa6b9b4a961a860a8a9b6a186a086a973a063a6819381a04196318631217096baa6b961a860a8a9b6a186a354a083a973a573a063914393819631a6b9a9b6a354a973a573914393819631a354a57391439381643061a8a3549143a681938180318175a574a174a1547453715391439381543140316130))).map Grid.toRows)
private def box30243_1_gram11_run0 : Option (Grid 12) := box30243_1_gram11_run0Rows.map Grid.ofRows
private theorem box30243_1_gram11_run0_eq : (box30243_1_gram10_left.bind (run row30243Orientation.signs 32 0xa194a164a97391636152936165316431612096ba64baa6b9b4a961a860a8a9b6a186a086a973a063a6819381a04196318631217096baa6b961a860a8a9b6a186a354a083a973a573a063914393819631a6b9a9b6a354a973a573914393819631a354a57391439381643061a8a3549143a681938180318175a574a174a1547453715391439381543140316130)) = box30243_1_gram11_run0 := by decide +kernel

private def box30243_1_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram11_run0.bind (run row30243Orientation.signs 32 0xa194a164a97391636152936165316431612096ba64baa6b9b4a961a860a8a9b6a186a086a973a063a6819381a04196318631217096baa6b961a860a8a9b6a186a354a083a973a573a0639143))).map Grid.toRows)
private def box30243_1_gram11_run32 : Option (Grid 12) := box30243_1_gram11_run32Rows.map Grid.ofRows
private theorem box30243_1_gram11_run32_eq : (box30243_1_gram11_run0.bind (run row30243Orientation.signs 32 0xa194a164a97391636152936165316431612096ba64baa6b9b4a961a860a8a9b6a186a086a973a063a6819381a04196318631217096baa6b961a860a8a9b6a186a354a083a973a573a0639143)) = box30243_1_gram11_run32 := by decide +kernel

private def box30243_1_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram11_run32.bind (run row30243Orientation.signs 6 0xa194a164a973916361529361))).map Grid.toRows)
private def box30243_1_gram11_run64 : Option (Grid 12) := box30243_1_gram11_run64Rows.map Grid.ofRows
private theorem box30243_1_gram11_run64_eq : (box30243_1_gram11_run32.bind (run row30243Orientation.signs 6 0xa194a164a973916361529361)) = box30243_1_gram11_run64 := by decide +kernel

private theorem box30243_1_gram11_run : box30243_1_gram10_left.bind (run row30243Orientation.signs 70 0xa194a164a97391636152936165316431612096ba64baa6b9b4a961a860a8a9b6a186a086a973a063a6819381a04196318631217096baa6b961a860a8a9b6a186a354a083a973a573a063914393819631a6b9a9b6a354a973a573914393819631a354a57391439381643061a8a3549143a681938180318175a574a174a1547453715391439381543140316130) = box30243_1_gram11_run64 :=
  run_from_eq row30243Orientation.signs 32 38 0xa194a164a97391636152936165316431612096ba64baa6b9b4a961a860a8a9b6a186a086a973a063a6819381a04196318631217096baa6b961a860a8a9b6a186a354a083a973a573a063914393819631a6b9a9b6a354a973a573914393819631a354a57391439381643061a8a3549143a681938180318175a574a174a1547453715391439381543140316130 box30243_1_gram11_run0_eq (run_from_eq row30243Orientation.signs 32 6 0xa194a164a97391636152936165316431612096ba64baa6b9b4a961a860a8a9b6a186a086a973a063a6819381a04196318631217096baa6b961a860a8a9b6a186a354a083a973a573a0639143 box30243_1_gram11_run32_eq (box30243_1_gram11_run64_eq))

def box30243_1_gram11 : Tree 12 := .close 70 0xa194a164a97391636152936165316431612096ba64baa6b9b4a961a860a8a9b6a186a086a973a063a6819381a04196318631217096baa6b961a860a8a9b6a186a354a083a973a573a063914393819631a6b9a9b6a354a973a573914393819631a354a57391439381643061a8a3549143a681938180318175a574a174a1547453715391439381543140316130
private theorem box30243_1_gram11_checked : box30243_1_gram11.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box30243_1_gram11_run (by decide +kernel)

private def box30243_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram10_right.bind (run row30243Orientation.signs 28 0x40a7a086a054a6738673a57370637653605276816081a341a0416531803150316130a1868175a574a1747453715360535043543140316130))).map Grid.toRows)
private def box30243_1_gram12_run0 : Option (Grid 12) := box30243_1_gram12_run0Rows.map Grid.ofRows
private theorem box30243_1_gram12_run0_eq : (box30243_1_gram10_right.bind (run row30243Orientation.signs 28 0x40a7a086a054a6738673a57370637653605276816081a341a0416531803150316130a1868175a574a1747453715360535043543140316130)) = box30243_1_gram12_run0 := by decide +kernel

private theorem box30243_1_gram12_run : box30243_1_gram10_right.bind (run row30243Orientation.signs 28 0x40a7a086a054a6738673a57370637653605276816081a341a0416531803150316130a1868175a574a1747453715360535043543140316130) = box30243_1_gram12_run0 :=
  box30243_1_gram12_run0_eq

def box30243_1_gram12 : Tree 12 := .close 28 0x40a7a086a054a6738673a57370637653605276816081a341a0416531803150316130a1868175a574a1747453715360535043543140316130
private theorem box30243_1_gram12_checked : box30243_1_gram12.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box30243_1_gram12_run (by decide +kernel)

def box30243_1_gram10 : Tree 12 := .split 3 0x918484535431 1 3 (46323034137613) box30243_1_gram11 box30243_1_gram12
private theorem box30243_1_gram10_checked : box30243_1_gram10.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box30243_1_gram10_run box30243_1_gram10_left_eq box30243_1_gram10_right_eq box30243_1_gram11_checked box30243_1_gram12_checked

def box30243_1_gram6 : Tree 12 := .split 4 0x61a8817571537183 3 4 (9476904093969) box30243_1_gram7 box30243_1_gram10
private theorem box30243_1_gram6_checked : box30243_1_gram6.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box30243_1_gram6_run box30243_1_gram6_left_eq box30243_1_gram6_right_eq box30243_1_gram7_checked box30243_1_gram10_checked

private def box30243_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram5_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210))).map Grid.toRows)
private def box30243_1_gram13_run0 : Option (Grid 12) := box30243_1_gram13_run0Rows.map Grid.ofRows
private theorem box30243_1_gram13_run0_eq : (box30243_1_gram5_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210)) = box30243_1_gram13_run0 := by decide +kernel

private theorem box30243_1_gram13_run : box30243_1_gram5_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210) = box30243_1_gram13_run0 :=
  box30243_1_gram13_run0_eq

def box30243_1_gram13 : Tree 12 := .close 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210
private theorem box30243_1_gram13_checked : box30243_1_gram13.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box30243_1_gram13_run (by decide +kernel)

def box30243_1_gram5 : Tree 12 := .split 0 0x0 1 3 (77965334045587) box30243_1_gram6 box30243_1_gram13
private theorem box30243_1_gram5_checked : box30243_1_gram5.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box30243_1_gram5_run box30243_1_gram5_left_eq box30243_1_gram5_right_eq box30243_1_gram6_checked box30243_1_gram13_checked

def box30243_1_gram1 : Tree 12 := .split 0 0x0 3 4 (-29533066077713) box30243_1_gram2 box30243_1_gram5
private theorem box30243_1_gram1_checked : box30243_1_gram1.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30243_1_gram1_run box30243_1_gram1_left_eq box30243_1_gram1_right_eq box30243_1_gram2_checked box30243_1_gram5_checked

private theorem box30243_1_gram14_run : box30243_1_gram0_right.bind (run row30243Orientation.signs 0 0x0) = box30243_1_gram0_right :=
  run_from_zero row30243Orientation.signs 0 box30243_1_gram0_right

private def box30243_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram0_right 0 0 3 4 (126506814609015) false).map Grid.toRows)
private def box30243_1_gram14_left : Option (Grid 12) := box30243_1_gram14_leftRows.map Grid.ofRows
private theorem box30243_1_gram14_left_eq : splitChild? row30243Orientation.signs box30243_1_gram0_right 0 0 3 4 (126506814609015) false = box30243_1_gram14_left := by decide +kernel

private def box30243_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram0_right 0 0 3 4 (126506814609015) true).map Grid.toRows)
private def box30243_1_gram14_right : Option (Grid 12) := box30243_1_gram14_rightRows.map Grid.ofRows
private theorem box30243_1_gram14_right_eq : splitChild? row30243Orientation.signs box30243_1_gram0_right 0 0 3 4 (126506814609015) true = box30243_1_gram14_right := by decide +kernel

private theorem box30243_1_gram15_run : box30243_1_gram14_left.bind (run row30243Orientation.signs 0 0x0) = box30243_1_gram14_left :=
  run_from_zero row30243Orientation.signs 0 box30243_1_gram14_left

private def box30243_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram14_left 0 0 1 3 (77965334045587) false).map Grid.toRows)
private def box30243_1_gram15_left : Option (Grid 12) := box30243_1_gram15_leftRows.map Grid.ofRows
private theorem box30243_1_gram15_left_eq : splitChild? row30243Orientation.signs box30243_1_gram14_left 0 0 1 3 (77965334045587) false = box30243_1_gram15_left := by decide +kernel

private def box30243_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram14_left 0 0 1 3 (77965334045587) true).map Grid.toRows)
private def box30243_1_gram15_right : Option (Grid 12) := box30243_1_gram15_rightRows.map Grid.ofRows
private theorem box30243_1_gram15_right_eq : splitChild? row30243Orientation.signs box30243_1_gram14_left 0 0 1 3 (77965334045587) true = box30243_1_gram15_right := by decide +kernel

private def box30243_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram15_left.bind (run row30243Orientation.signs 3 0x817571537183))).map Grid.toRows)
private def box30243_1_gram16_run0 : Option (Grid 12) := box30243_1_gram16_run0Rows.map Grid.ofRows
private theorem box30243_1_gram16_run0_eq : (box30243_1_gram15_left.bind (run row30243Orientation.signs 3 0x817571537183)) = box30243_1_gram16_run0 := by decide +kernel

private theorem box30243_1_gram16_run : box30243_1_gram15_left.bind (run row30243Orientation.signs 3 0x817571537183) = box30243_1_gram16_run0 :=
  box30243_1_gram16_run0_eq

private def box30243_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram16_run0 0 0 3 4 (87496844437333) false).map Grid.toRows)
private def box30243_1_gram16_left : Option (Grid 12) := box30243_1_gram16_leftRows.map Grid.ofRows
private theorem box30243_1_gram16_left_eq : splitChild? row30243Orientation.signs box30243_1_gram16_run0 0 0 3 4 (87496844437333) false = box30243_1_gram16_left := by decide +kernel

private def box30243_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram16_run0 0 0 3 4 (87496844437333) true).map Grid.toRows)
private def box30243_1_gram16_right : Option (Grid 12) := box30243_1_gram16_rightRows.map Grid.ofRows
private theorem box30243_1_gram16_right_eq : splitChild? row30243Orientation.signs box30243_1_gram16_run0 0 0 3 4 (87496844437333) true = box30243_1_gram16_right := by decide +kernel

private def box30243_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram16_left.bind (run row30243Orientation.signs 23 0x91439381914393819143938191439381914393819143938191439381914393819143938191439381918484538431))).map Grid.toRows)
private def box30243_1_gram17_run0 : Option (Grid 12) := box30243_1_gram17_run0Rows.map Grid.ofRows
private theorem box30243_1_gram17_run0_eq : (box30243_1_gram16_left.bind (run row30243Orientation.signs 23 0x91439381914393819143938191439381914393819143938191439381914393819143938191439381918484538431)) = box30243_1_gram17_run0 := by decide +kernel

private theorem box30243_1_gram17_run : box30243_1_gram16_left.bind (run row30243Orientation.signs 23 0x91439381914393819143938191439381914393819143938191439381914393819143938191439381918484538431) = box30243_1_gram17_run0 :=
  box30243_1_gram17_run0_eq

private def box30243_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram17_run0 0 0 1 3 (46323034137613) false).map Grid.toRows)
private def box30243_1_gram17_left : Option (Grid 12) := box30243_1_gram17_leftRows.map Grid.ofRows
private theorem box30243_1_gram17_left_eq : splitChild? row30243Orientation.signs box30243_1_gram17_run0 0 0 1 3 (46323034137613) false = box30243_1_gram17_left := by decide +kernel

private def box30243_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram17_run0 0 0 1 3 (46323034137613) true).map Grid.toRows)
private def box30243_1_gram17_right : Option (Grid 12) := box30243_1_gram17_rightRows.map Grid.ofRows
private theorem box30243_1_gram17_right_eq : splitChild? row30243Orientation.signs box30243_1_gram17_run0 0 0 1 3 (46323034137613) true = box30243_1_gram17_right := by decide +kernel

private def box30243_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram17_left.bind (run row30243Orientation.signs 32 0x613061b9b1a931a9b19891a7a397a197a9b6a186a394a981a68196318631612096baa6b961a860a8a9b6a1866152a981a681a04196318631653196baa6b961a8a9b6a186a981a681968196318631a6b961a8a9b6a186a981a681968196318631a6b961a8a9b6a1869631a6b961a8a9b6a98193819631a6b961a8a9b69143a98193819631a6b9a9b69143a9819381963161a89143a6819381803121708175a1747453715391439381543140316130))).map Grid.toRows)
private def box30243_1_gram18_run0 : Option (Grid 12) := box30243_1_gram18_run0Rows.map Grid.ofRows
private theorem box30243_1_gram18_run0_eq : (box30243_1_gram17_left.bind (run row30243Orientation.signs 32 0x613061b9b1a931a9b19891a7a397a197a9b6a186a394a981a68196318631612096baa6b961a860a8a9b6a1866152a981a681a04196318631653196baa6b961a8a9b6a186a981a681968196318631a6b961a8a9b6a186a981a681968196318631a6b961a8a9b6a1869631a6b961a8a9b6a98193819631a6b961a8a9b69143a98193819631a6b9a9b69143a9819381963161a89143a6819381803121708175a1747453715391439381543140316130)) = box30243_1_gram18_run0 := by decide +kernel

private def box30243_1_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram18_run0.bind (run row30243Orientation.signs 32 0x613061b9b1a931a9b19891a7a397a197a9b6a186a394a981a68196318631612096baa6b961a860a8a9b6a1866152a981a681a04196318631653196baa6b961a8a9b6a186a981a681968196318631a6b961a8a9b6a186a981a681968196318631a6b961a8a9b6a1869631a6b961a8))).map Grid.toRows)
private def box30243_1_gram18_run32 : Option (Grid 12) := box30243_1_gram18_run32Rows.map Grid.ofRows
private theorem box30243_1_gram18_run32_eq : (box30243_1_gram18_run0.bind (run row30243Orientation.signs 32 0x613061b9b1a931a9b19891a7a397a197a9b6a186a394a981a68196318631612096baa6b961a860a8a9b6a1866152a981a681a04196318631653196baa6b961a8a9b6a186a981a681968196318631a6b961a8a9b6a186a981a681968196318631a6b961a8a9b6a1869631a6b961a8)) = box30243_1_gram18_run32 := by decide +kernel

private def box30243_1_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram18_run32.bind (run row30243Orientation.signs 23 0x613061b9b1a931a9b19891a7a397a197a9b6a186a394a981a68196318631612096baa6b961a860a8a9b6a1866152))).map Grid.toRows)
private def box30243_1_gram18_run64 : Option (Grid 12) := box30243_1_gram18_run64Rows.map Grid.ofRows
private theorem box30243_1_gram18_run64_eq : (box30243_1_gram18_run32.bind (run row30243Orientation.signs 23 0x613061b9b1a931a9b19891a7a397a197a9b6a186a394a981a68196318631612096baa6b961a860a8a9b6a1866152)) = box30243_1_gram18_run64 := by decide +kernel

private theorem box30243_1_gram18_run : box30243_1_gram17_left.bind (run row30243Orientation.signs 87 0x613061b9b1a931a9b19891a7a397a197a9b6a186a394a981a68196318631612096baa6b961a860a8a9b6a1866152a981a681a04196318631653196baa6b961a8a9b6a186a981a681968196318631a6b961a8a9b6a186a981a681968196318631a6b961a8a9b6a1869631a6b961a8a9b6a98193819631a6b961a8a9b69143a98193819631a6b9a9b69143a9819381963161a89143a6819381803121708175a1747453715391439381543140316130) = box30243_1_gram18_run64 :=
  run_from_eq row30243Orientation.signs 32 55 0x613061b9b1a931a9b19891a7a397a197a9b6a186a394a981a68196318631612096baa6b961a860a8a9b6a1866152a981a681a04196318631653196baa6b961a8a9b6a186a981a681968196318631a6b961a8a9b6a186a981a681968196318631a6b961a8a9b6a1869631a6b961a8a9b6a98193819631a6b961a8a9b69143a98193819631a6b9a9b69143a9819381963161a89143a6819381803121708175a1747453715391439381543140316130 box30243_1_gram18_run0_eq (run_from_eq row30243Orientation.signs 32 23 0x613061b9b1a931a9b19891a7a397a197a9b6a186a394a981a68196318631612096baa6b961a860a8a9b6a1866152a981a681a04196318631653196baa6b961a8a9b6a186a981a681968196318631a6b961a8a9b6a186a981a681968196318631a6b961a8a9b6a1869631a6b961a8 box30243_1_gram18_run32_eq (box30243_1_gram18_run64_eq))

def box30243_1_gram18 : Tree 12 := .close 87 0x613061b9b1a931a9b19891a7a397a197a9b6a186a394a981a68196318631612096baa6b961a860a8a9b6a1866152a981a681a04196318631653196baa6b961a8a9b6a186a981a681968196318631a6b961a8a9b6a186a981a681968196318631a6b961a8a9b6a1869631a6b961a8a9b6a98193819631a6b961a8a9b69143a98193819631a6b9a9b69143a9819381963161a89143a6819381803121708175a1747453715391439381543140316130
private theorem box30243_1_gram18_checked : box30243_1_gram18.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box30243_1_gram18_run (by decide +kernel)

private def box30243_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram17_right.bind (run row30243Orientation.signs 13 0x86b99681b8616130b1a8a1868175b19471536153608180316130))).map Grid.toRows)
private def box30243_1_gram19_run0 : Option (Grid 12) := box30243_1_gram19_run0Rows.map Grid.ofRows
private theorem box30243_1_gram19_run0_eq : (box30243_1_gram17_right.bind (run row30243Orientation.signs 13 0x86b99681b8616130b1a8a1868175b19471536153608180316130)) = box30243_1_gram19_run0 := by decide +kernel

private theorem box30243_1_gram19_run : box30243_1_gram17_right.bind (run row30243Orientation.signs 13 0x86b99681b8616130b1a8a1868175b19471536153608180316130) = box30243_1_gram19_run0 :=
  box30243_1_gram19_run0_eq

def box30243_1_gram19 : Tree 12 := .close 13 0x86b99681b8616130b1a8a1868175b19471536153608180316130
private theorem box30243_1_gram19_checked : box30243_1_gram19.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box30243_1_gram19_run (by decide +kernel)

def box30243_1_gram17 : Tree 12 := .split 23 0x91439381914393819143938191439381914393819143938191439381914393819143938191439381918484538431 1 3 (46323034137613) box30243_1_gram18 box30243_1_gram19
private theorem box30243_1_gram17_checked : box30243_1_gram17.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box30243_1_gram17_run box30243_1_gram17_left_eq box30243_1_gram17_right_eq box30243_1_gram18_checked box30243_1_gram19_checked

private def box30243_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram16_right.bind (run row30243Orientation.signs 8 0x61a86053504354319184548384314031))).map Grid.toRows)
private def box30243_1_gram20_run0 : Option (Grid 12) := box30243_1_gram20_run0Rows.map Grid.ofRows
private theorem box30243_1_gram20_run0_eq : (box30243_1_gram16_right.bind (run row30243Orientation.signs 8 0x61a86053504354319184548384314031)) = box30243_1_gram20_run0 := by decide +kernel

private theorem box30243_1_gram20_run : box30243_1_gram16_right.bind (run row30243Orientation.signs 8 0x61a86053504354319184548384314031) = box30243_1_gram20_run0 :=
  box30243_1_gram20_run0_eq

private def box30243_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram20_run0 0 0 1 3 (46323034137613) false).map Grid.toRows)
private def box30243_1_gram20_left : Option (Grid 12) := box30243_1_gram20_leftRows.map Grid.ofRows
private theorem box30243_1_gram20_left_eq : splitChild? row30243Orientation.signs box30243_1_gram20_run0 0 0 1 3 (46323034137613) false = box30243_1_gram20_left := by decide +kernel

private def box30243_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram20_run0 0 0 1 3 (46323034137613) true).map Grid.toRows)
private def box30243_1_gram20_right : Option (Grid 12) := box30243_1_gram20_rightRows.map Grid.ofRows
private theorem box30243_1_gram20_right_eq : splitChild? row30243Orientation.signs box30243_1_gram20_run0 0 0 1 3 (46323034137613) true = box30243_1_gram20_right := by decide +kernel

private def box30243_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram20_left.bind (run row30243Orientation.signs 9 0x319491839381934181757153914393819341))).map Grid.toRows)
private def box30243_1_gram21_run0 : Option (Grid 12) := box30243_1_gram21_run0Rows.map Grid.ofRows
private theorem box30243_1_gram21_run0_eq : (box30243_1_gram20_left.bind (run row30243Orientation.signs 9 0x319491839381934181757153914393819341)) = box30243_1_gram21_run0 := by decide +kernel

private theorem box30243_1_gram21_run : box30243_1_gram20_left.bind (run row30243Orientation.signs 9 0x319491839381934181757153914393819341) = box30243_1_gram21_run0 :=
  box30243_1_gram21_run0_eq

def box30243_1_gram21 : Tree 12 := .close 9 0x319491839381934181757153914393819341
private theorem box30243_1_gram21_checked : box30243_1_gram21.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box30243_1_gram21_run (by decide +kernel)

private def box30243_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram20_right.bind (run row30243Orientation.signs 32 0x8691613096baa6b986b9a9b69673765391436052a981a6819681768193816081b861934150316130b1a8a1868175b194917474537153615391435043a681938160815431803140316130))).map Grid.toRows)
private def box30243_1_gram22_run0 : Option (Grid 12) := box30243_1_gram22_run0Rows.map Grid.ofRows
private theorem box30243_1_gram22_run0_eq : (box30243_1_gram20_right.bind (run row30243Orientation.signs 32 0x8691613096baa6b986b9a9b69673765391436052a981a6819681768193816081b861934150316130b1a8a1868175b194917474537153615391435043a681938160815431803140316130)) = box30243_1_gram22_run0 := by decide +kernel

private def box30243_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram22_run0.bind (run row30243Orientation.signs 5 0x8691613096baa6b986b9))).map Grid.toRows)
private def box30243_1_gram22_run32 : Option (Grid 12) := box30243_1_gram22_run32Rows.map Grid.ofRows
private theorem box30243_1_gram22_run32_eq : (box30243_1_gram22_run0.bind (run row30243Orientation.signs 5 0x8691613096baa6b986b9)) = box30243_1_gram22_run32 := by decide +kernel

private theorem box30243_1_gram22_run : box30243_1_gram20_right.bind (run row30243Orientation.signs 37 0x8691613096baa6b986b9a9b69673765391436052a981a6819681768193816081b861934150316130b1a8a1868175b194917474537153615391435043a681938160815431803140316130) = box30243_1_gram22_run32 :=
  run_from_eq row30243Orientation.signs 32 5 0x8691613096baa6b986b9a9b69673765391436052a981a6819681768193816081b861934150316130b1a8a1868175b194917474537153615391435043a681938160815431803140316130 box30243_1_gram22_run0_eq (box30243_1_gram22_run32_eq)

def box30243_1_gram22 : Tree 12 := .close 37 0x8691613096baa6b986b9a9b69673765391436052a981a6819681768193816081b861934150316130b1a8a1868175b194917474537153615391435043a681938160815431803140316130
private theorem box30243_1_gram22_checked : box30243_1_gram22.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box30243_1_gram22_run (by decide +kernel)

def box30243_1_gram20 : Tree 12 := .split 8 0x61a86053504354319184548384314031 1 3 (46323034137613) box30243_1_gram21 box30243_1_gram22
private theorem box30243_1_gram20_checked : box30243_1_gram20.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box30243_1_gram20_run box30243_1_gram20_left_eq box30243_1_gram20_right_eq box30243_1_gram21_checked box30243_1_gram22_checked

def box30243_1_gram16 : Tree 12 := .split 3 0x817571537183 3 4 (87496844437333) box30243_1_gram17 box30243_1_gram20
private theorem box30243_1_gram16_checked : box30243_1_gram16.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box30243_1_gram16_run box30243_1_gram16_left_eq box30243_1_gram16_right_eq box30243_1_gram17_checked box30243_1_gram20_checked

private def box30243_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram15_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210))).map Grid.toRows)
private def box30243_1_gram23_run0 : Option (Grid 12) := box30243_1_gram23_run0Rows.map Grid.ofRows
private theorem box30243_1_gram23_run0_eq : (box30243_1_gram15_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210)) = box30243_1_gram23_run0 := by decide +kernel

private theorem box30243_1_gram23_run : box30243_1_gram15_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210) = box30243_1_gram23_run0 :=
  box30243_1_gram23_run0_eq

def box30243_1_gram23 : Tree 12 := .close 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210
private theorem box30243_1_gram23_checked : box30243_1_gram23.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box30243_1_gram23_run (by decide +kernel)

def box30243_1_gram15 : Tree 12 := .split 0 0x0 1 3 (77965334045587) box30243_1_gram16 box30243_1_gram23
private theorem box30243_1_gram15_checked : box30243_1_gram15.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box30243_1_gram15_run box30243_1_gram15_left_eq box30243_1_gram15_right_eq box30243_1_gram16_checked box30243_1_gram23_checked

private theorem box30243_1_gram24_run : box30243_1_gram14_right.bind (run row30243Orientation.signs 0 0x0) = box30243_1_gram14_right :=
  run_from_zero row30243Orientation.signs 0 box30243_1_gram14_right

private def box30243_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram14_right 0 0 1 3 (77965334045587) false).map Grid.toRows)
private def box30243_1_gram24_left : Option (Grid 12) := box30243_1_gram24_leftRows.map Grid.ofRows
private theorem box30243_1_gram24_left_eq : splitChild? row30243Orientation.signs box30243_1_gram14_right 0 0 1 3 (77965334045587) false = box30243_1_gram24_left := by decide +kernel

private def box30243_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram14_right 0 0 1 3 (77965334045587) true).map Grid.toRows)
private def box30243_1_gram24_right : Option (Grid 12) := box30243_1_gram24_rightRows.map Grid.ofRows
private theorem box30243_1_gram24_right_eq : splitChild? row30243Orientation.signs box30243_1_gram14_right 0 0 1 3 (77965334045587) true = box30243_1_gram24_right := by decide +kernel

private def box30243_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram24_left.bind (run row30243Orientation.signs 3 0x817571537183))).map Grid.toRows)
private def box30243_1_gram25_run0 : Option (Grid 12) := box30243_1_gram25_run0Rows.map Grid.ofRows
private theorem box30243_1_gram25_run0_eq : (box30243_1_gram24_left.bind (run row30243Orientation.signs 3 0x817571537183)) = box30243_1_gram25_run0 := by decide +kernel

private theorem box30243_1_gram25_run : box30243_1_gram24_left.bind (run row30243Orientation.signs 3 0x817571537183) = box30243_1_gram25_run0 :=
  box30243_1_gram25_run0_eq

private def box30243_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram25_run0 0 0 3 4 (165516784780697) false).map Grid.toRows)
private def box30243_1_gram25_left : Option (Grid 12) := box30243_1_gram25_leftRows.map Grid.ofRows
private theorem box30243_1_gram25_left_eq : splitChild? row30243Orientation.signs box30243_1_gram25_run0 0 0 3 4 (165516784780697) false = box30243_1_gram25_left := by decide +kernel

private def box30243_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram25_run0 0 0 3 4 (165516784780697) true).map Grid.toRows)
private def box30243_1_gram25_right : Option (Grid 12) := box30243_1_gram25_rightRows.map Grid.ofRows
private theorem box30243_1_gram25_right_eq : splitChild? row30243Orientation.signs box30243_1_gram25_run0 0 0 3 4 (165516784780697) true = box30243_1_gram25_right := by decide +kernel

private def box30243_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram25_left.bind (run row30243Orientation.signs 32 0x9174745371535431319491849381847581759184845371535431847531949381817591848453715354313194938181759184845371535431319493819184847584535431547174838431))).map Grid.toRows)
private def box30243_1_gram26_run0 : Option (Grid 12) := box30243_1_gram26_run0Rows.map Grid.ofRows
private theorem box30243_1_gram26_run0_eq : (box30243_1_gram25_left.bind (run row30243Orientation.signs 32 0x9174745371535431319491849381847581759184845371535431847531949381817591848453715354313194938181759184845371535431319493819184847584535431547174838431)) = box30243_1_gram26_run0 := by decide +kernel

private def box30243_1_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram26_run0.bind (run row30243Orientation.signs 5 0x91747453715354313194))).map Grid.toRows)
private def box30243_1_gram26_run32 : Option (Grid 12) := box30243_1_gram26_run32Rows.map Grid.ofRows
private theorem box30243_1_gram26_run32_eq : (box30243_1_gram26_run0.bind (run row30243Orientation.signs 5 0x91747453715354313194)) = box30243_1_gram26_run32 := by decide +kernel

private theorem box30243_1_gram26_run : box30243_1_gram25_left.bind (run row30243Orientation.signs 37 0x9174745371535431319491849381847581759184845371535431847531949381817591848453715354313194938181759184845371535431319493819184847584535431547174838431) = box30243_1_gram26_run32 :=
  run_from_eq row30243Orientation.signs 32 5 0x9174745371535431319491849381847581759184845371535431847531949381817591848453715354313194938181759184845371535431319493819184847584535431547174838431 box30243_1_gram26_run0_eq (box30243_1_gram26_run32_eq)

private def box30243_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram26_run32 0 0 1 3 (53160532085438) false).map Grid.toRows)
private def box30243_1_gram26_left : Option (Grid 12) := box30243_1_gram26_leftRows.map Grid.ofRows
private theorem box30243_1_gram26_left_eq : splitChild? row30243Orientation.signs box30243_1_gram26_run32 0 0 1 3 (53160532085438) false = box30243_1_gram26_left := by decide +kernel

private def box30243_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_1_gram26_run32 0 0 1 3 (53160532085438) true).map Grid.toRows)
private def box30243_1_gram26_right : Option (Grid 12) := box30243_1_gram26_rightRows.map Grid.ofRows
private theorem box30243_1_gram26_right_eq : splitChild? row30243Orientation.signs box30243_1_gram26_run32 0 0 1 3 (53160532085438) true = box30243_1_gram26_right := by decide +kernel

private def box30243_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram26_left.bind (run row30243Orientation.signs 5 0x31545493958393819341))).map Grid.toRows)
private def box30243_1_gram27_run0 : Option (Grid 12) := box30243_1_gram27_run0Rows.map Grid.ofRows
private theorem box30243_1_gram27_run0_eq : (box30243_1_gram26_left.bind (run row30243Orientation.signs 5 0x31545493958393819341)) = box30243_1_gram27_run0 := by decide +kernel

private theorem box30243_1_gram27_run : box30243_1_gram26_left.bind (run row30243Orientation.signs 5 0x31545493958393819341) = box30243_1_gram27_run0 :=
  box30243_1_gram27_run0_eq

def box30243_1_gram27 : Tree 12 := .close 5 0x31545493958393819341
private theorem box30243_1_gram27_checked : box30243_1_gram27.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box30243_1_gram27_run (by decide +kernel)

private def box30243_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram26_right.bind (run row30243Orientation.signs 6 0x319493549583918393415431))).map Grid.toRows)
private def box30243_1_gram28_run0 : Option (Grid 12) := box30243_1_gram28_run0Rows.map Grid.ofRows
private theorem box30243_1_gram28_run0_eq : (box30243_1_gram26_right.bind (run row30243Orientation.signs 6 0x319493549583918393415431)) = box30243_1_gram28_run0 := by decide +kernel

private theorem box30243_1_gram28_run : box30243_1_gram26_right.bind (run row30243Orientation.signs 6 0x319493549583918393415431) = box30243_1_gram28_run0 :=
  box30243_1_gram28_run0_eq

def box30243_1_gram28 : Tree 12 := .close 6 0x319493549583918393415431
private theorem box30243_1_gram28_checked : box30243_1_gram28.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box30243_1_gram28_run (by decide +kernel)

def box30243_1_gram26 : Tree 12 := .split 37 0x9174745371535431319491849381847581759184845371535431847531949381817591848453715354313194938181759184845371535431319493819184847584535431547174838431 1 3 (53160532085438) box30243_1_gram27 box30243_1_gram28
private theorem box30243_1_gram26_checked : box30243_1_gram26.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram25_left = true :=
  Tree.checkToFrom_split_eq box30243_1_gram26_run box30243_1_gram26_left_eq box30243_1_gram26_right_eq box30243_1_gram27_checked box30243_1_gram28_checked

private def box30243_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram25_right.bind (run row30243Orientation.signs 5 0x74515473745354717430))).map Grid.toRows)
private def box30243_1_gram29_run0 : Option (Grid 12) := box30243_1_gram29_run0Rows.map Grid.ofRows
private theorem box30243_1_gram29_run0_eq : (box30243_1_gram25_right.bind (run row30243Orientation.signs 5 0x74515473745354717430)) = box30243_1_gram29_run0 := by decide +kernel

private theorem box30243_1_gram29_run : box30243_1_gram25_right.bind (run row30243Orientation.signs 5 0x74515473745354717430) = box30243_1_gram29_run0 :=
  box30243_1_gram29_run0_eq

def box30243_1_gram29 : Tree 12 := .close 5 0x74515473745354717430
private theorem box30243_1_gram29_checked : box30243_1_gram29.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box30243_1_gram29_run (by decide +kernel)

def box30243_1_gram25 : Tree 12 := .split 3 0x817571537183 3 4 (165516784780697) box30243_1_gram26 box30243_1_gram29
private theorem box30243_1_gram25_checked : box30243_1_gram25.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box30243_1_gram25_run box30243_1_gram25_left_eq box30243_1_gram25_right_eq box30243_1_gram26_checked box30243_1_gram29_checked

private def box30243_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_1_gram24_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210))).map Grid.toRows)
private def box30243_1_gram30_run0 : Option (Grid 12) := box30243_1_gram30_run0Rows.map Grid.ofRows
private theorem box30243_1_gram30_run0_eq : (box30243_1_gram24_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210)) = box30243_1_gram30_run0 := by decide +kernel

private theorem box30243_1_gram30_run : box30243_1_gram24_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210) = box30243_1_gram30_run0 :=
  box30243_1_gram30_run0_eq

def box30243_1_gram30 : Tree 12 := .close 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210
private theorem box30243_1_gram30_checked : box30243_1_gram30.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box30243_1_gram30_run (by decide +kernel)

def box30243_1_gram24 : Tree 12 := .split 0 0x0 1 3 (77965334045587) box30243_1_gram25 box30243_1_gram30
private theorem box30243_1_gram24_checked : box30243_1_gram24.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box30243_1_gram24_run box30243_1_gram24_left_eq box30243_1_gram24_right_eq box30243_1_gram25_checked box30243_1_gram30_checked

def box30243_1_gram14 : Tree 12 := .split 0 0x0 3 4 (126506814609015) box30243_1_gram15 box30243_1_gram24
private theorem box30243_1_gram14_checked : box30243_1_gram14.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30243_1_gram14_run box30243_1_gram14_left_eq box30243_1_gram14_right_eq box30243_1_gram15_checked box30243_1_gram24_checked

def box30243_1_gram0 : Tree 12 := .split 7 0x6582218582653180615360534381 3 4 (48486874265651) box30243_1_gram1 box30243_1_gram14
private theorem box30243_1_gram0_checked : box30243_1_gram0.checkToFrom row30243Orientation.signs (fun _ => false) box30243_1_start = true :=
  Tree.checkToFrom_split_eq box30243_1_gram0_run box30243_1_gram0_left_eq box30243_1_gram0_right_eq box30243_1_gram1_checked box30243_1_gram14_checked

def box30243_1 : CoherenceTree 12 := .box box30243_1_gram0

theorem box30243_1_checked : box30243_1.withAngles row30243Pattern row30243Orientation.signs row30243Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30243Pattern) (s := row30243Orientation.signs) (cuts := row30243Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box30243_1_gram0)
    box30243_1_start_eq box30243_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
