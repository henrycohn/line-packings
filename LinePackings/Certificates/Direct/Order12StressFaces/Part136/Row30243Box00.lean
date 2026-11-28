module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30243 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30243_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30243Pattern row30243Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box30243_0_start : Option (Grid 12) := box30243_0_startRows.map Grid.ofRows
private theorem box30243_0_start_eq : (some (angleStart row30243Pattern row30243Cuts (203787883138514, 204157319045446))) = box30243_0_start := by decide +kernel

private def box30243_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_start.bind (run row30243Orientation.signs 8 0x65822185826531806153605365824381))).map Grid.toRows)
private def box30243_0_gram0_run0 : Option (Grid 12) := box30243_0_gram0_run0Rows.map Grid.ofRows
private theorem box30243_0_gram0_run0_eq : (box30243_0_start.bind (run row30243Orientation.signs 8 0x65822185826531806153605365824381)) = box30243_0_gram0_run0 := by decide +kernel

private theorem box30243_0_gram0_run : box30243_0_start.bind (run row30243Orientation.signs 8 0x65822185826531806153605365824381) = box30243_0_gram0_run0 :=
  box30243_0_gram0_run0_eq

private def box30243_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram0_run0 0 0 3 4 (46789105062251) false).map Grid.toRows)
private def box30243_0_gram0_left : Option (Grid 12) := box30243_0_gram0_leftRows.map Grid.ofRows
private theorem box30243_0_gram0_left_eq : splitChild? row30243Orientation.signs box30243_0_gram0_run0 0 0 3 4 (46789105062251) false = box30243_0_gram0_left := by decide +kernel

private def box30243_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram0_run0 0 0 3 4 (46789105062251) true).map Grid.toRows)
private def box30243_0_gram0_right : Option (Grid 12) := box30243_0_gram0_rightRows.map Grid.ofRows
private theorem box30243_0_gram0_right_eq : splitChild? row30243Orientation.signs box30243_0_gram0_run0 0 0 3 4 (46789105062251) true = box30243_0_gram0_right := by decide +kernel

private theorem box30243_0_gram1_run : box30243_0_gram0_left.bind (run row30243Orientation.signs 0 0x0) = box30243_0_gram0_left :=
  run_from_zero row30243Orientation.signs 0 box30243_0_gram0_left

private def box30243_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram0_left 0 0 3 4 (-31895001929346) false).map Grid.toRows)
private def box30243_0_gram1_left : Option (Grid 12) := box30243_0_gram1_leftRows.map Grid.ofRows
private theorem box30243_0_gram1_left_eq : splitChild? row30243Orientation.signs box30243_0_gram0_left 0 0 3 4 (-31895001929346) false = box30243_0_gram1_left := by decide +kernel

private def box30243_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram0_left 0 0 3 4 (-31895001929346) true).map Grid.toRows)
private def box30243_0_gram1_right : Option (Grid 12) := box30243_0_gram1_rightRows.map Grid.ofRows
private theorem box30243_0_gram1_right_eq : splitChild? row30243Orientation.signs box30243_0_gram0_left 0 0 3 4 (-31895001929346) true = box30243_0_gram1_right := by decide +kernel

private def box30243_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram1_left.bind (run row30243Orientation.signs 12 0x64ba61a8a184b4938453a68154316130a184318484536430))).map Grid.toRows)
private def box30243_0_gram2_run0 : Option (Grid 12) := box30243_0_gram2_run0Rows.map Grid.ofRows
private theorem box30243_0_gram2_run0_eq : (box30243_0_gram1_left.bind (run row30243Orientation.signs 12 0x64ba61a8a184b4938453a68154316130a184318484536430)) = box30243_0_gram2_run0 := by decide +kernel

private theorem box30243_0_gram2_run : box30243_0_gram1_left.bind (run row30243Orientation.signs 12 0x64ba61a8a184b4938453a68154316130a184318484536430) = box30243_0_gram2_run0 :=
  box30243_0_gram2_run0_eq

private def box30243_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram2_run0 0 0 1 3 (57045782126350) false).map Grid.toRows)
private def box30243_0_gram2_left : Option (Grid 12) := box30243_0_gram2_leftRows.map Grid.ofRows
private theorem box30243_0_gram2_left_eq : splitChild? row30243Orientation.signs box30243_0_gram2_run0 0 0 1 3 (57045782126350) false = box30243_0_gram2_left := by decide +kernel

private def box30243_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram2_run0 0 0 1 3 (57045782126350) true).map Grid.toRows)
private def box30243_0_gram2_right : Option (Grid 12) := box30243_0_gram2_rightRows.map Grid.ofRows
private theorem box30243_0_gram2_right_eq : splitChild? row30243Orientation.signs box30243_0_gram2_run0 0 0 1 3 (57045782126350) true = box30243_0_gram2_right := by decide +kernel

private def box30243_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram2_left.bind (run row30243Orientation.signs 19 0x43818461436164518631653164a861a88175a1847183845371536152a6816481653154316130))).map Grid.toRows)
private def box30243_0_gram3_run0 : Option (Grid 12) := box30243_0_gram3_run0Rows.map Grid.ofRows
private theorem box30243_0_gram3_run0_eq : (box30243_0_gram2_left.bind (run row30243Orientation.signs 19 0x43818461436164518631653164a861a88175a1847183845371536152a6816481653154316130)) = box30243_0_gram3_run0 := by decide +kernel

private theorem box30243_0_gram3_run : box30243_0_gram2_left.bind (run row30243Orientation.signs 19 0x43818461436164518631653164a861a88175a1847183845371536152a6816481653154316130) = box30243_0_gram3_run0 :=
  box30243_0_gram3_run0_eq

def box30243_0_gram3 : Tree 12 := .close 19 0x43818461436164518631653164a861a88175a1847183845371536152a6816481653154316130
private theorem box30243_0_gram3_checked : box30243_0_gram3.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box30243_0_gram3_run (by decide +kernel)

private def box30243_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram2_right.bind (run row30243Orientation.signs 4 0x86a4648184316130))).map Grid.toRows)
private def box30243_0_gram4_run0 : Option (Grid 12) := box30243_0_gram4_run0Rows.map Grid.ofRows
private theorem box30243_0_gram4_run0_eq : (box30243_0_gram2_right.bind (run row30243Orientation.signs 4 0x86a4648184316130)) = box30243_0_gram4_run0 := by decide +kernel

private theorem box30243_0_gram4_run : box30243_0_gram2_right.bind (run row30243Orientation.signs 4 0x86a4648184316130) = box30243_0_gram4_run0 :=
  box30243_0_gram4_run0_eq

def box30243_0_gram4 : Tree 12 := .close 4 0x86a4648184316130
private theorem box30243_0_gram4_checked : box30243_0_gram4.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box30243_0_gram4_run (by decide +kernel)

def box30243_0_gram2 : Tree 12 := .split 12 0x64ba61a8a184b4938453a68154316130a184318484536430 1 3 (57045782126350) box30243_0_gram3 box30243_0_gram4
private theorem box30243_0_gram2_checked : box30243_0_gram2.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box30243_0_gram2_run box30243_0_gram2_left_eq box30243_0_gram2_right_eq box30243_0_gram3_checked box30243_0_gram4_checked

private theorem box30243_0_gram5_run : box30243_0_gram1_right.bind (run row30243Orientation.signs 0 0x0) = box30243_0_gram1_right :=
  run_from_zero row30243Orientation.signs 0 box30243_0_gram1_right

private def box30243_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram1_right 0 0 1 3 (77439997631468) false).map Grid.toRows)
private def box30243_0_gram5_left : Option (Grid 12) := box30243_0_gram5_leftRows.map Grid.ofRows
private theorem box30243_0_gram5_left_eq : splitChild? row30243Orientation.signs box30243_0_gram1_right 0 0 1 3 (77439997631468) false = box30243_0_gram5_left := by decide +kernel

private def box30243_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram1_right 0 0 1 3 (77439997631468) true).map Grid.toRows)
private def box30243_0_gram5_right : Option (Grid 12) := box30243_0_gram5_rightRows.map Grid.ofRows
private theorem box30243_0_gram5_right_eq : splitChild? row30243Orientation.signs box30243_0_gram1_right 0 0 1 3 (77439997631468) true = box30243_0_gram5_right := by decide +kernel

private def box30243_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram5_left.bind (run row30243Orientation.signs 3 0x817571537183))).map Grid.toRows)
private def box30243_0_gram6_run0 : Option (Grid 12) := box30243_0_gram6_run0Rows.map Grid.ofRows
private theorem box30243_0_gram6_run0_eq : (box30243_0_gram5_left.bind (run row30243Orientation.signs 3 0x817571537183)) = box30243_0_gram6_run0 := by decide +kernel

private theorem box30243_0_gram6_run : box30243_0_gram5_left.bind (run row30243Orientation.signs 3 0x817571537183) = box30243_0_gram6_run0 :=
  box30243_0_gram6_run0_eq

private def box30243_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram6_run0 0 0 3 4 (7447051566452) false).map Grid.toRows)
private def box30243_0_gram6_left : Option (Grid 12) := box30243_0_gram6_leftRows.map Grid.ofRows
private theorem box30243_0_gram6_left_eq : splitChild? row30243Orientation.signs box30243_0_gram6_run0 0 0 3 4 (7447051566452) false = box30243_0_gram6_left := by decide +kernel

private def box30243_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram6_run0 0 0 3 4 (7447051566452) true).map Grid.toRows)
private def box30243_0_gram6_right : Option (Grid 12) := box30243_0_gram6_rightRows.map Grid.ofRows
private theorem box30243_0_gram6_right_eq : splitChild? row30243Orientation.signs box30243_0_gram6_run0 0 0 3 4 (7447051566452) true = box30243_0_gram6_right := by decide +kernel

private def box30243_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram6_left.bind (run row30243Orientation.signs 2 0x64304031))).map Grid.toRows)
private def box30243_0_gram7_run0 : Option (Grid 12) := box30243_0_gram7_run0Rows.map Grid.ofRows
private theorem box30243_0_gram7_run0_eq : (box30243_0_gram6_left.bind (run row30243Orientation.signs 2 0x64304031)) = box30243_0_gram7_run0 := by decide +kernel

private theorem box30243_0_gram7_run : box30243_0_gram6_left.bind (run row30243Orientation.signs 2 0x64304031) = box30243_0_gram7_run0 :=
  box30243_0_gram7_run0_eq

private def box30243_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram7_run0 0 0 1 3 (45524937852689) false).map Grid.toRows)
private def box30243_0_gram7_left : Option (Grid 12) := box30243_0_gram7_leftRows.map Grid.ofRows
private theorem box30243_0_gram7_left_eq : splitChild? row30243Orientation.signs box30243_0_gram7_run0 0 0 1 3 (45524937852689) false = box30243_0_gram7_left := by decide +kernel

private def box30243_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram7_run0 0 0 1 3 (45524937852689) true).map Grid.toRows)
private def box30243_0_gram7_right : Option (Grid 12) := box30243_0_gram7_rightRows.map Grid.ofRows
private theorem box30243_0_gram7_right_eq : splitChild? row30243Orientation.signs box30243_0_gram7_run0 0 0 1 3 (45524937852689) true = box30243_0_gram7_right := by decide +kernel

private def box30243_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram7_left.bind (run row30243Orientation.signs 32 0x5043506243616531612064a861a860a840a7a086a054a573a06350626052a6816081a571a341a04186316531643180316031217064ba61a8b497a1868175a184845374537153a681504154316130))).map Grid.toRows)
private def box30243_0_gram8_run0 : Option (Grid 12) := box30243_0_gram8_run0Rows.map Grid.ofRows
private theorem box30243_0_gram8_run0_eq : (box30243_0_gram7_left.bind (run row30243Orientation.signs 32 0x5043506243616531612064a861a860a840a7a086a054a573a06350626052a6816081a571a341a04186316531643180316031217064ba61a8b497a1868175a184845374537153a681504154316130)) = box30243_0_gram8_run0 := by decide +kernel

private def box30243_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram8_run0.bind (run row30243Orientation.signs 7 0x5043506243616531612064a861a8))).map Grid.toRows)
private def box30243_0_gram8_run32 : Option (Grid 12) := box30243_0_gram8_run32Rows.map Grid.ofRows
private theorem box30243_0_gram8_run32_eq : (box30243_0_gram8_run0.bind (run row30243Orientation.signs 7 0x5043506243616531612064a861a8)) = box30243_0_gram8_run32 := by decide +kernel

private theorem box30243_0_gram8_run : box30243_0_gram7_left.bind (run row30243Orientation.signs 39 0x5043506243616531612064a861a860a840a7a086a054a573a06350626052a6816081a571a341a04186316531643180316031217064ba61a8b497a1868175a184845374537153a681504154316130) = box30243_0_gram8_run32 :=
  run_from_eq row30243Orientation.signs 32 7 0x5043506243616531612064a861a860a840a7a086a054a573a06350626052a6816081a571a341a04186316531643180316031217064ba61a8b497a1868175a184845374537153a681504154316130 box30243_0_gram8_run0_eq (box30243_0_gram8_run32_eq)

def box30243_0_gram8 : Tree 12 := .close 39 0x5043506243616531612064a861a860a840a7a086a054a573a06350626052a6816081a571a341a04186316531643180316031217064ba61a8b497a1868175a184845374537153a681504154316130
private theorem box30243_0_gram8_checked : box30243_0_gram8.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box30243_0_gram8_run (by decide +kernel)

private def box30243_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram7_right.bind (run row30243Orientation.signs 12 0x613061a88175a184845381537153a6816081543180316130))).map Grid.toRows)
private def box30243_0_gram9_run0 : Option (Grid 12) := box30243_0_gram9_run0Rows.map Grid.ofRows
private theorem box30243_0_gram9_run0_eq : (box30243_0_gram7_right.bind (run row30243Orientation.signs 12 0x613061a88175a184845381537153a6816081543180316130)) = box30243_0_gram9_run0 := by decide +kernel

private theorem box30243_0_gram9_run : box30243_0_gram7_right.bind (run row30243Orientation.signs 12 0x613061a88175a184845381537153a6816081543180316130) = box30243_0_gram9_run0 :=
  box30243_0_gram9_run0_eq

def box30243_0_gram9 : Tree 12 := .close 12 0x613061a88175a184845381537153a6816081543180316130
private theorem box30243_0_gram9_checked : box30243_0_gram9.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box30243_0_gram9_run (by decide +kernel)

def box30243_0_gram7 : Tree 12 := .split 2 0x64304031 1 3 (45524937852689) box30243_0_gram8 box30243_0_gram9
private theorem box30243_0_gram7_checked : box30243_0_gram7.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box30243_0_gram7_run box30243_0_gram7_left_eq box30243_0_gram7_right_eq box30243_0_gram8_checked box30243_0_gram9_checked

private def box30243_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram6_right.bind (run row30243Orientation.signs 25 0x9143938191439381914393819143938191439381914393819143938191439381914393819143938191439381918484535431))).map Grid.toRows)
private def box30243_0_gram10_run0 : Option (Grid 12) := box30243_0_gram10_run0Rows.map Grid.ofRows
private theorem box30243_0_gram10_run0_eq : (box30243_0_gram6_right.bind (run row30243Orientation.signs 25 0x9143938191439381914393819143938191439381914393819143938191439381914393819143938191439381918484535431)) = box30243_0_gram10_run0 := by decide +kernel

private theorem box30243_0_gram10_run : box30243_0_gram6_right.bind (run row30243Orientation.signs 25 0x9143938191439381914393819143938191439381914393819143938191439381914393819143938191439381918484535431) = box30243_0_gram10_run0 :=
  box30243_0_gram10_run0_eq

private def box30243_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram10_run0 0 0 1 3 (45524937852689) false).map Grid.toRows)
private def box30243_0_gram10_left : Option (Grid 12) := box30243_0_gram10_leftRows.map Grid.ofRows
private theorem box30243_0_gram10_left_eq : splitChild? row30243Orientation.signs box30243_0_gram10_run0 0 0 1 3 (45524937852689) false = box30243_0_gram10_left := by decide +kernel

private def box30243_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram10_run0 0 0 1 3 (45524937852689) true).map Grid.toRows)
private def box30243_0_gram10_right : Option (Grid 12) := box30243_0_gram10_rightRows.map Grid.ofRows
private theorem box30243_0_gram10_right_eq : splitChild? row30243Orientation.signs box30243_0_gram10_run0 0 0 1 3 (45524937852689) true = box30243_0_gram10_right := by decide +kernel

private def box30243_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram10_left.bind (run row30243Orientation.signs 32 0x91a7a197a9b6a186a654a5739631643196ba64baa6b961a8a9b6a354a973a573914393819631a6b9a9b6a354a973a57391439381963161a8a3549143a68193816430b4978175a574a1747453715391439381543140316130))).map Grid.toRows)
private def box30243_0_gram11_run0 : Option (Grid 12) := box30243_0_gram11_run0Rows.map Grid.ofRows
private theorem box30243_0_gram11_run0_eq : (box30243_0_gram10_left.bind (run row30243Orientation.signs 32 0x91a7a197a9b6a186a654a5739631643196ba64baa6b961a8a9b6a354a973a573914393819631a6b9a9b6a354a973a57391439381963161a8a3549143a68193816430b4978175a574a1747453715391439381543140316130)) = box30243_0_gram11_run0 := by decide +kernel

private def box30243_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram11_run0.bind (run row30243Orientation.signs 12 0x91a7a197a9b6a186a654a5739631643196ba64baa6b961a8))).map Grid.toRows)
private def box30243_0_gram11_run32 : Option (Grid 12) := box30243_0_gram11_run32Rows.map Grid.ofRows
private theorem box30243_0_gram11_run32_eq : (box30243_0_gram11_run0.bind (run row30243Orientation.signs 12 0x91a7a197a9b6a186a654a5739631643196ba64baa6b961a8)) = box30243_0_gram11_run32 := by decide +kernel

private theorem box30243_0_gram11_run : box30243_0_gram10_left.bind (run row30243Orientation.signs 44 0x91a7a197a9b6a186a654a5739631643196ba64baa6b961a8a9b6a354a973a573914393819631a6b9a9b6a354a973a57391439381963161a8a3549143a68193816430b4978175a574a1747453715391439381543140316130) = box30243_0_gram11_run32 :=
  run_from_eq row30243Orientation.signs 32 12 0x91a7a197a9b6a186a654a5739631643196ba64baa6b961a8a9b6a354a973a573914393819631a6b9a9b6a354a973a57391439381963161a8a3549143a68193816430b4978175a574a1747453715391439381543140316130 box30243_0_gram11_run0_eq (box30243_0_gram11_run32_eq)

def box30243_0_gram11 : Tree 12 := .close 44 0x91a7a197a9b6a186a654a5739631643196ba64baa6b961a8a9b6a354a973a573914393819631a6b9a9b6a354a973a57391439381963161a8a3549143a68193816430b4978175a574a1747453715391439381543140316130
private theorem box30243_0_gram11_checked : box30243_0_gram11.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box30243_0_gram11_run (by decide +kernel)

private def box30243_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram10_right.bind (run row30243Orientation.signs 23 0x40a7a086706376536052a6817681a0816081a051653180315031a1868175a1747453715361535043543140316130))).map Grid.toRows)
private def box30243_0_gram12_run0 : Option (Grid 12) := box30243_0_gram12_run0Rows.map Grid.ofRows
private theorem box30243_0_gram12_run0_eq : (box30243_0_gram10_right.bind (run row30243Orientation.signs 23 0x40a7a086706376536052a6817681a0816081a051653180315031a1868175a1747453715361535043543140316130)) = box30243_0_gram12_run0 := by decide +kernel

private theorem box30243_0_gram12_run : box30243_0_gram10_right.bind (run row30243Orientation.signs 23 0x40a7a086706376536052a6817681a0816081a051653180315031a1868175a1747453715361535043543140316130) = box30243_0_gram12_run0 :=
  box30243_0_gram12_run0_eq

def box30243_0_gram12 : Tree 12 := .close 23 0x40a7a086706376536052a6817681a0816081a051653180315031a1868175a1747453715361535043543140316130
private theorem box30243_0_gram12_checked : box30243_0_gram12.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box30243_0_gram12_run (by decide +kernel)

def box30243_0_gram10 : Tree 12 := .split 25 0x9143938191439381914393819143938191439381914393819143938191439381914393819143938191439381918484535431 1 3 (45524937852689) box30243_0_gram11 box30243_0_gram12
private theorem box30243_0_gram10_checked : box30243_0_gram10.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box30243_0_gram10_run box30243_0_gram10_left_eq box30243_0_gram10_right_eq box30243_0_gram11_checked box30243_0_gram12_checked

def box30243_0_gram6 : Tree 12 := .split 3 0x817571537183 3 4 (7447051566452) box30243_0_gram7 box30243_0_gram10
private theorem box30243_0_gram6_checked : box30243_0_gram6.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box30243_0_gram6_run box30243_0_gram6_left_eq box30243_0_gram6_right_eq box30243_0_gram7_checked box30243_0_gram10_checked

private def box30243_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram5_right.bind (run row30243Orientation.signs 22 0x3210218632858265867376538253768182616531613021303210328782657153615321536032653161303210))).map Grid.toRows)
private def box30243_0_gram13_run0 : Option (Grid 12) := box30243_0_gram13_run0Rows.map Grid.ofRows
private theorem box30243_0_gram13_run0_eq : (box30243_0_gram5_right.bind (run row30243Orientation.signs 22 0x3210218632858265867376538253768182616531613021303210328782657153615321536032653161303210)) = box30243_0_gram13_run0 := by decide +kernel

private theorem box30243_0_gram13_run : box30243_0_gram5_right.bind (run row30243Orientation.signs 22 0x3210218632858265867376538253768182616531613021303210328782657153615321536032653161303210) = box30243_0_gram13_run0 :=
  box30243_0_gram13_run0_eq

def box30243_0_gram13 : Tree 12 := .close 22 0x3210218632858265867376538253768182616531613021303210328782657153615321536032653161303210
private theorem box30243_0_gram13_checked : box30243_0_gram13.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box30243_0_gram13_run (by decide +kernel)

def box30243_0_gram5 : Tree 12 := .split 0 0x0 1 3 (77439997631468) box30243_0_gram6 box30243_0_gram13
private theorem box30243_0_gram5_checked : box30243_0_gram5.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box30243_0_gram5_run box30243_0_gram5_left_eq box30243_0_gram5_right_eq box30243_0_gram6_checked box30243_0_gram13_checked

def box30243_0_gram1 : Tree 12 := .split 0 0x0 3 4 (-31895001929346) box30243_0_gram2 box30243_0_gram5
private theorem box30243_0_gram1_checked : box30243_0_gram1.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30243_0_gram1_run box30243_0_gram1_left_eq box30243_0_gram1_right_eq box30243_0_gram2_checked box30243_0_gram5_checked

private theorem box30243_0_gram14_run : box30243_0_gram0_right.bind (run row30243Orientation.signs 0 0x0) = box30243_0_gram0_right :=
  run_from_zero row30243Orientation.signs 0 box30243_0_gram0_right

private def box30243_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram0_right 0 0 3 4 (125473212053848) false).map Grid.toRows)
private def box30243_0_gram14_left : Option (Grid 12) := box30243_0_gram14_leftRows.map Grid.ofRows
private theorem box30243_0_gram14_left_eq : splitChild? row30243Orientation.signs box30243_0_gram0_right 0 0 3 4 (125473212053848) false = box30243_0_gram14_left := by decide +kernel

private def box30243_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram0_right 0 0 3 4 (125473212053848) true).map Grid.toRows)
private def box30243_0_gram14_right : Option (Grid 12) := box30243_0_gram14_rightRows.map Grid.ofRows
private theorem box30243_0_gram14_right_eq : splitChild? row30243Orientation.signs box30243_0_gram0_right 0 0 3 4 (125473212053848) true = box30243_0_gram14_right := by decide +kernel

private theorem box30243_0_gram15_run : box30243_0_gram14_left.bind (run row30243Orientation.signs 0 0x0) = box30243_0_gram14_left :=
  run_from_zero row30243Orientation.signs 0 box30243_0_gram14_left

private def box30243_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram14_left 0 0 1 3 (77439997631468) false).map Grid.toRows)
private def box30243_0_gram15_left : Option (Grid 12) := box30243_0_gram15_leftRows.map Grid.ofRows
private theorem box30243_0_gram15_left_eq : splitChild? row30243Orientation.signs box30243_0_gram14_left 0 0 1 3 (77439997631468) false = box30243_0_gram15_left := by decide +kernel

private def box30243_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram14_left 0 0 1 3 (77439997631468) true).map Grid.toRows)
private def box30243_0_gram15_right : Option (Grid 12) := box30243_0_gram15_rightRows.map Grid.ofRows
private theorem box30243_0_gram15_right_eq : splitChild? row30243Orientation.signs box30243_0_gram14_left 0 0 1 3 (77439997631468) true = box30243_0_gram15_right := by decide +kernel

private def box30243_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram15_left.bind (run row30243Orientation.signs 4 0x8175715361a87183))).map Grid.toRows)
private def box30243_0_gram16_run0 : Option (Grid 12) := box30243_0_gram16_run0Rows.map Grid.ofRows
private theorem box30243_0_gram16_run0_eq : (box30243_0_gram15_left.bind (run row30243Orientation.signs 4 0x8175715361a87183)) = box30243_0_gram16_run0 := by decide +kernel

private theorem box30243_0_gram16_run : box30243_0_gram15_left.bind (run row30243Orientation.signs 4 0x8175715361a87183) = box30243_0_gram16_run0 :=
  box30243_0_gram16_run0_eq

private def box30243_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram16_run0 0 0 3 4 (86131158558049) false).map Grid.toRows)
private def box30243_0_gram16_left : Option (Grid 12) := box30243_0_gram16_leftRows.map Grid.ofRows
private theorem box30243_0_gram16_left_eq : splitChild? row30243Orientation.signs box30243_0_gram16_run0 0 0 3 4 (86131158558049) false = box30243_0_gram16_left := by decide +kernel

private def box30243_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram16_run0 0 0 3 4 (86131158558049) true).map Grid.toRows)
private def box30243_0_gram16_right : Option (Grid 12) := box30243_0_gram16_rightRows.map Grid.ofRows
private theorem box30243_0_gram16_right_eq : splitChild? row30243Orientation.signs box30243_0_gram16_run0 0 0 3 4 (86131158558049) true = box30243_0_gram16_right := by decide +kernel

private def box30243_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram16_left.bind (run row30243Orientation.signs 19 0x9143938191439381914393819143938191439381914393819143938191439381918484538431))).map Grid.toRows)
private def box30243_0_gram17_run0 : Option (Grid 12) := box30243_0_gram17_run0Rows.map Grid.ofRows
private theorem box30243_0_gram17_run0_eq : (box30243_0_gram16_left.bind (run row30243Orientation.signs 19 0x9143938191439381914393819143938191439381914393819143938191439381918484538431)) = box30243_0_gram17_run0 := by decide +kernel

private theorem box30243_0_gram17_run : box30243_0_gram16_left.bind (run row30243Orientation.signs 19 0x9143938191439381914393819143938191439381914393819143938191439381918484538431) = box30243_0_gram17_run0 :=
  box30243_0_gram17_run0_eq

private def box30243_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram17_run0 0 0 1 3 (45524937852689) false).map Grid.toRows)
private def box30243_0_gram17_left : Option (Grid 12) := box30243_0_gram17_leftRows.map Grid.ofRows
private theorem box30243_0_gram17_left_eq : splitChild? row30243Orientation.signs box30243_0_gram17_run0 0 0 1 3 (45524937852689) false = box30243_0_gram17_left := by decide +kernel

private def box30243_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram17_run0 0 0 1 3 (45524937852689) true).map Grid.toRows)
private def box30243_0_gram17_right : Option (Grid 12) := box30243_0_gram17_rightRows.map Grid.ofRows
private theorem box30243_0_gram17_right_eq : splitChild? row30243Orientation.signs box30243_0_gram17_run0 0 0 1 3 (45524937852689) true = box30243_0_gram17_right := by decide +kernel

private def box30243_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram17_left.bind (run row30243Orientation.signs 32 0x613061b9b1a931a991a7a397a197a9b6a186a394b194a981a6819631863196baa6b961a8a9b6a186a981a6819631863196baa6b961a8a9b6a186a98193819631a6b9a9b69143a9819381963161a860839143a68193818175a1747453715391439381543180316130))).map Grid.toRows)
private def box30243_0_gram18_run0 : Option (Grid 12) := box30243_0_gram18_run0Rows.map Grid.ofRows
private theorem box30243_0_gram18_run0_eq : (box30243_0_gram17_left.bind (run row30243Orientation.signs 32 0x613061b9b1a931a991a7a397a197a9b6a186a394b194a981a6819631863196baa6b961a8a9b6a186a981a6819631863196baa6b961a8a9b6a186a98193819631a6b9a9b69143a9819381963161a860839143a68193818175a1747453715391439381543180316130)) = box30243_0_gram18_run0 := by decide +kernel

private def box30243_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram18_run0.bind (run row30243Orientation.signs 20 0x613061b9b1a931a991a7a397a197a9b6a186a394b194a981a6819631863196baa6b961a8a9b6a186))).map Grid.toRows)
private def box30243_0_gram18_run32 : Option (Grid 12) := box30243_0_gram18_run32Rows.map Grid.ofRows
private theorem box30243_0_gram18_run32_eq : (box30243_0_gram18_run0.bind (run row30243Orientation.signs 20 0x613061b9b1a931a991a7a397a197a9b6a186a394b194a981a6819631863196baa6b961a8a9b6a186)) = box30243_0_gram18_run32 := by decide +kernel

private theorem box30243_0_gram18_run : box30243_0_gram17_left.bind (run row30243Orientation.signs 52 0x613061b9b1a931a991a7a397a197a9b6a186a394b194a981a6819631863196baa6b961a8a9b6a186a981a6819631863196baa6b961a8a9b6a186a98193819631a6b9a9b69143a9819381963161a860839143a68193818175a1747453715391439381543180316130) = box30243_0_gram18_run32 :=
  run_from_eq row30243Orientation.signs 32 20 0x613061b9b1a931a991a7a397a197a9b6a186a394b194a981a6819631863196baa6b961a8a9b6a186a981a6819631863196baa6b961a8a9b6a186a98193819631a6b9a9b69143a9819381963161a860839143a68193818175a1747453715391439381543180316130 box30243_0_gram18_run0_eq (box30243_0_gram18_run32_eq)

def box30243_0_gram18 : Tree 12 := .close 52 0x613061b9b1a931a991a7a397a197a9b6a186a394b194a981a6819631863196baa6b961a8a9b6a186a981a6819631863196baa6b961a8a9b6a186a98193819631a6b9a9b69143a9819381963161a860839143a68193818175a1747453715391439381543180316130
private theorem box30243_0_gram18_checked : box30243_0_gram18.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box30243_0_gram18_run (by decide +kernel)

private def box30243_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram17_right.bind (run row30243Orientation.signs 28 0x61b9b1a9b198a197a9b6a186967376539143a981a681968176819381b86165316130b1a8a1868175b1947153615391439381608180316130))).map Grid.toRows)
private def box30243_0_gram19_run0 : Option (Grid 12) := box30243_0_gram19_run0Rows.map Grid.ofRows
private theorem box30243_0_gram19_run0_eq : (box30243_0_gram17_right.bind (run row30243Orientation.signs 28 0x61b9b1a9b198a197a9b6a186967376539143a981a681968176819381b86165316130b1a8a1868175b1947153615391439381608180316130)) = box30243_0_gram19_run0 := by decide +kernel

private theorem box30243_0_gram19_run : box30243_0_gram17_right.bind (run row30243Orientation.signs 28 0x61b9b1a9b198a197a9b6a186967376539143a981a681968176819381b86165316130b1a8a1868175b1947153615391439381608180316130) = box30243_0_gram19_run0 :=
  box30243_0_gram19_run0_eq

def box30243_0_gram19 : Tree 12 := .close 28 0x61b9b1a9b198a197a9b6a186967376539143a981a681968176819381b86165316130b1a8a1868175b1947153615391439381608180316130
private theorem box30243_0_gram19_checked : box30243_0_gram19.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box30243_0_gram19_run (by decide +kernel)

def box30243_0_gram17 : Tree 12 := .split 19 0x9143938191439381914393819143938191439381914393819143938191439381918484538431 1 3 (45524937852689) box30243_0_gram18 box30243_0_gram19
private theorem box30243_0_gram17_checked : box30243_0_gram17.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box30243_0_gram17_run box30243_0_gram17_left_eq box30243_0_gram17_right_eq box30243_0_gram18_checked box30243_0_gram19_checked

private def box30243_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram16_right.bind (run row30243Orientation.signs 28 0x9143938191439381934191439381914393819143938191439381914393819143938160539143504393819341543191845483845384314031))).map Grid.toRows)
private def box30243_0_gram20_run0 : Option (Grid 12) := box30243_0_gram20_run0Rows.map Grid.ofRows
private theorem box30243_0_gram20_run0_eq : (box30243_0_gram16_right.bind (run row30243Orientation.signs 28 0x9143938191439381934191439381914393819143938191439381914393819143938160539143504393819341543191845483845384314031)) = box30243_0_gram20_run0 := by decide +kernel

private theorem box30243_0_gram20_run : box30243_0_gram16_right.bind (run row30243Orientation.signs 28 0x9143938191439381934191439381914393819143938191439381914393819143938160539143504393819341543191845483845384314031) = box30243_0_gram20_run0 :=
  box30243_0_gram20_run0_eq

private def box30243_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram20_run0 0 0 1 3 (45524937852689) false).map Grid.toRows)
private def box30243_0_gram20_left : Option (Grid 12) := box30243_0_gram20_leftRows.map Grid.ofRows
private theorem box30243_0_gram20_left_eq : splitChild? row30243Orientation.signs box30243_0_gram20_run0 0 0 1 3 (45524937852689) false = box30243_0_gram20_left := by decide +kernel

private def box30243_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram20_run0 0 0 1 3 (45524937852689) true).map Grid.toRows)
private def box30243_0_gram20_right : Option (Grid 12) := box30243_0_gram20_rightRows.map Grid.ofRows
private theorem box30243_0_gram20_right_eq : splitChild? row30243Orientation.signs box30243_0_gram20_run0 0 0 1 3 (45524937852689) true = box30243_0_gram20_right := by decide +kernel

private def box30243_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram20_left.bind (run row30243Orientation.signs 9 0x315454939583938193419143938193415431))).map Grid.toRows)
private def box30243_0_gram21_run0 : Option (Grid 12) := box30243_0_gram21_run0Rows.map Grid.ofRows
private theorem box30243_0_gram21_run0_eq : (box30243_0_gram20_left.bind (run row30243Orientation.signs 9 0x315454939583938193419143938193415431)) = box30243_0_gram21_run0 := by decide +kernel

private theorem box30243_0_gram21_run : box30243_0_gram20_left.bind (run row30243Orientation.signs 9 0x315454939583938193419143938193415431) = box30243_0_gram21_run0 :=
  box30243_0_gram21_run0_eq

def box30243_0_gram21 : Tree 12 := .close 9 0x315454939583938193419143938193415431
private theorem box30243_0_gram21_checked : box30243_0_gram21.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box30243_0_gram21_run (by decide +kernel)

private def box30243_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram20_right.bind (run row30243Orientation.signs 16 0x86b99681b8616130b1a8a1868175b19471536153914393816081934180316130))).map Grid.toRows)
private def box30243_0_gram22_run0 : Option (Grid 12) := box30243_0_gram22_run0Rows.map Grid.ofRows
private theorem box30243_0_gram22_run0_eq : (box30243_0_gram20_right.bind (run row30243Orientation.signs 16 0x86b99681b8616130b1a8a1868175b19471536153914393816081934180316130)) = box30243_0_gram22_run0 := by decide +kernel

private theorem box30243_0_gram22_run : box30243_0_gram20_right.bind (run row30243Orientation.signs 16 0x86b99681b8616130b1a8a1868175b19471536153914393816081934180316130) = box30243_0_gram22_run0 :=
  box30243_0_gram22_run0_eq

def box30243_0_gram22 : Tree 12 := .close 16 0x86b99681b8616130b1a8a1868175b19471536153914393816081934180316130
private theorem box30243_0_gram22_checked : box30243_0_gram22.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box30243_0_gram22_run (by decide +kernel)

def box30243_0_gram20 : Tree 12 := .split 28 0x9143938191439381934191439381914393819143938191439381914393819143938160539143504393819341543191845483845384314031 1 3 (45524937852689) box30243_0_gram21 box30243_0_gram22
private theorem box30243_0_gram20_checked : box30243_0_gram20.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box30243_0_gram20_run box30243_0_gram20_left_eq box30243_0_gram20_right_eq box30243_0_gram21_checked box30243_0_gram22_checked

def box30243_0_gram16 : Tree 12 := .split 4 0x8175715361a87183 3 4 (86131158558049) box30243_0_gram17 box30243_0_gram20
private theorem box30243_0_gram16_checked : box30243_0_gram16.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box30243_0_gram16_run box30243_0_gram16_left_eq box30243_0_gram16_right_eq box30243_0_gram17_checked box30243_0_gram20_checked

private def box30243_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram15_right.bind (run row30243Orientation.signs 22 0x3210218632858265867376538253768182616531613021303210328782657153615321536032653161303210))).map Grid.toRows)
private def box30243_0_gram23_run0 : Option (Grid 12) := box30243_0_gram23_run0Rows.map Grid.ofRows
private theorem box30243_0_gram23_run0_eq : (box30243_0_gram15_right.bind (run row30243Orientation.signs 22 0x3210218632858265867376538253768182616531613021303210328782657153615321536032653161303210)) = box30243_0_gram23_run0 := by decide +kernel

private theorem box30243_0_gram23_run : box30243_0_gram15_right.bind (run row30243Orientation.signs 22 0x3210218632858265867376538253768182616531613021303210328782657153615321536032653161303210) = box30243_0_gram23_run0 :=
  box30243_0_gram23_run0_eq

def box30243_0_gram23 : Tree 12 := .close 22 0x3210218632858265867376538253768182616531613021303210328782657153615321536032653161303210
private theorem box30243_0_gram23_checked : box30243_0_gram23.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box30243_0_gram23_run (by decide +kernel)

def box30243_0_gram15 : Tree 12 := .split 0 0x0 1 3 (77439997631468) box30243_0_gram16 box30243_0_gram23
private theorem box30243_0_gram15_checked : box30243_0_gram15.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box30243_0_gram15_run box30243_0_gram15_left_eq box30243_0_gram15_right_eq box30243_0_gram16_checked box30243_0_gram23_checked

private theorem box30243_0_gram24_run : box30243_0_gram14_right.bind (run row30243Orientation.signs 0 0x0) = box30243_0_gram14_right :=
  run_from_zero row30243Orientation.signs 0 box30243_0_gram14_right

private def box30243_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram14_right 0 0 1 3 (77439997631468) false).map Grid.toRows)
private def box30243_0_gram24_left : Option (Grid 12) := box30243_0_gram24_leftRows.map Grid.ofRows
private theorem box30243_0_gram24_left_eq : splitChild? row30243Orientation.signs box30243_0_gram14_right 0 0 1 3 (77439997631468) false = box30243_0_gram24_left := by decide +kernel

private def box30243_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram14_right 0 0 1 3 (77439997631468) true).map Grid.toRows)
private def box30243_0_gram24_right : Option (Grid 12) := box30243_0_gram24_rightRows.map Grid.ofRows
private theorem box30243_0_gram24_right_eq : splitChild? row30243Orientation.signs box30243_0_gram14_right 0 0 1 3 (77439997631468) true = box30243_0_gram24_right := by decide +kernel

private def box30243_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram24_left.bind (run row30243Orientation.signs 3 0x817571537183))).map Grid.toRows)
private def box30243_0_gram25_run0 : Option (Grid 12) := box30243_0_gram25_run0Rows.map Grid.ofRows
private theorem box30243_0_gram25_run0_eq : (box30243_0_gram24_left.bind (run row30243Orientation.signs 3 0x817571537183)) = box30243_0_gram25_run0 := by decide +kernel

private theorem box30243_0_gram25_run : box30243_0_gram24_left.bind (run row30243Orientation.signs 3 0x817571537183) = box30243_0_gram25_run0 :=
  box30243_0_gram25_run0_eq

private def box30243_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram25_run0 0 0 3 4 (164815265549647) false).map Grid.toRows)
private def box30243_0_gram25_left : Option (Grid 12) := box30243_0_gram25_leftRows.map Grid.ofRows
private theorem box30243_0_gram25_left_eq : splitChild? row30243Orientation.signs box30243_0_gram25_run0 0 0 3 4 (164815265549647) false = box30243_0_gram25_left := by decide +kernel

private def box30243_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_0_gram25_run0 0 0 3 4 (164815265549647) true).map Grid.toRows)
private def box30243_0_gram25_right : Option (Grid 12) := box30243_0_gram25_rightRows.map Grid.ofRows
private theorem box30243_0_gram25_right_eq : splitChild? row30243Orientation.signs box30243_0_gram25_run0 0 0 3 4 (164815265549647) true = box30243_0_gram25_right := by decide +kernel

private def box30243_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram25_left.bind (run row30243Orientation.signs 32 0x319491839381934181759174745371535431319493818175918484537153543184753194938181757153319493815431817571533194918493818475918484535431547174838431))).map Grid.toRows)
private def box30243_0_gram26_run0 : Option (Grid 12) := box30243_0_gram26_run0Rows.map Grid.ofRows
private theorem box30243_0_gram26_run0_eq : (box30243_0_gram25_left.bind (run row30243Orientation.signs 32 0x319491839381934181759174745371535431319493818175918484537153543184753194938181757153319493815431817571533194918493818475918484535431547174838431)) = box30243_0_gram26_run0 := by decide +kernel

private def box30243_0_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram26_run0.bind (run row30243Orientation.signs 4 0x3194918393819341))).map Grid.toRows)
private def box30243_0_gram26_run32 : Option (Grid 12) := box30243_0_gram26_run32Rows.map Grid.ofRows
private theorem box30243_0_gram26_run32_eq : (box30243_0_gram26_run0.bind (run row30243Orientation.signs 4 0x3194918393819341)) = box30243_0_gram26_run32 := by decide +kernel

private theorem box30243_0_gram26_run : box30243_0_gram25_left.bind (run row30243Orientation.signs 36 0x319491839381934181759174745371535431319493818175918484537153543184753194938181757153319493815431817571533194918493818475918484535431547174838431) = box30243_0_gram26_run32 :=
  run_from_eq row30243Orientation.signs 32 4 0x319491839381934181759174745371535431319493818175918484537153543184753194938181757153319493815431817571533194918493818475918484535431547174838431 box30243_0_gram26_run0_eq (box30243_0_gram26_run32_eq)

def box30243_0_gram26 : Tree 12 := .close 36 0x319491839381934181759174745371535431319493818175918484537153543184753194938181757153319493815431817571533194918493818475918484535431547174838431
private theorem box30243_0_gram26_checked : box30243_0_gram26.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box30243_0_gram26_run (by decide +kernel)

private def box30243_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram25_right.bind (run row30243Orientation.signs 5 0x74515473745354717430))).map Grid.toRows)
private def box30243_0_gram27_run0 : Option (Grid 12) := box30243_0_gram27_run0Rows.map Grid.ofRows
private theorem box30243_0_gram27_run0_eq : (box30243_0_gram25_right.bind (run row30243Orientation.signs 5 0x74515473745354717430)) = box30243_0_gram27_run0 := by decide +kernel

private theorem box30243_0_gram27_run : box30243_0_gram25_right.bind (run row30243Orientation.signs 5 0x74515473745354717430) = box30243_0_gram27_run0 :=
  box30243_0_gram27_run0_eq

def box30243_0_gram27 : Tree 12 := .close 5 0x74515473745354717430
private theorem box30243_0_gram27_checked : box30243_0_gram27.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box30243_0_gram27_run (by decide +kernel)

def box30243_0_gram25 : Tree 12 := .split 3 0x817571537183 3 4 (164815265549647) box30243_0_gram26 box30243_0_gram27
private theorem box30243_0_gram25_checked : box30243_0_gram25.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box30243_0_gram25_run box30243_0_gram25_left_eq box30243_0_gram25_right_eq box30243_0_gram26_checked box30243_0_gram27_checked

private def box30243_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_0_gram24_right.bind (run row30243Orientation.signs 22 0x3210218632858265867376538253768182616531613021303210328782657153615321536032653161303210))).map Grid.toRows)
private def box30243_0_gram28_run0 : Option (Grid 12) := box30243_0_gram28_run0Rows.map Grid.ofRows
private theorem box30243_0_gram28_run0_eq : (box30243_0_gram24_right.bind (run row30243Orientation.signs 22 0x3210218632858265867376538253768182616531613021303210328782657153615321536032653161303210)) = box30243_0_gram28_run0 := by decide +kernel

private theorem box30243_0_gram28_run : box30243_0_gram24_right.bind (run row30243Orientation.signs 22 0x3210218632858265867376538253768182616531613021303210328782657153615321536032653161303210) = box30243_0_gram28_run0 :=
  box30243_0_gram28_run0_eq

def box30243_0_gram28 : Tree 12 := .close 22 0x3210218632858265867376538253768182616531613021303210328782657153615321536032653161303210
private theorem box30243_0_gram28_checked : box30243_0_gram28.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box30243_0_gram28_run (by decide +kernel)

def box30243_0_gram24 : Tree 12 := .split 0 0x0 1 3 (77439997631468) box30243_0_gram25 box30243_0_gram28
private theorem box30243_0_gram24_checked : box30243_0_gram24.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box30243_0_gram24_run box30243_0_gram24_left_eq box30243_0_gram24_right_eq box30243_0_gram25_checked box30243_0_gram28_checked

def box30243_0_gram14 : Tree 12 := .split 0 0x0 3 4 (125473212053848) box30243_0_gram15 box30243_0_gram24
private theorem box30243_0_gram14_checked : box30243_0_gram14.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30243_0_gram14_run box30243_0_gram14_left_eq box30243_0_gram14_right_eq box30243_0_gram15_checked box30243_0_gram24_checked

def box30243_0_gram0 : Tree 12 := .split 8 0x65822185826531806153605365824381 3 4 (46789105062251) box30243_0_gram1 box30243_0_gram14
private theorem box30243_0_gram0_checked : box30243_0_gram0.checkToFrom row30243Orientation.signs (fun _ => false) box30243_0_start = true :=
  Tree.checkToFrom_split_eq box30243_0_gram0_run box30243_0_gram0_left_eq box30243_0_gram0_right_eq box30243_0_gram1_checked box30243_0_gram14_checked

def box30243_0 : CoherenceTree 12 := .box box30243_0_gram0

theorem box30243_0_checked : box30243_0.withAngles row30243Pattern row30243Orientation.signs row30243Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30243Pattern) (s := row30243Orientation.signs) (cuts := row30243Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30243_0_gram0)
    box30243_0_start_eq box30243_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
