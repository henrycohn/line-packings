module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box08.Bounds

/-! # Gram checks for row 30312 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram13_right.bind (run row30312Orientation.signs 1 0x6175))).map Grid.toRows)
private def box30312_8_gram35_run0 : Option (Grid 12) := box30312_8_gram35_run0Rows.map Grid.ofRows
private theorem box30312_8_gram35_run0_eq : (box30312_8_gram13_right.bind (run row30312Orientation.signs 1 0x6175)) = box30312_8_gram35_run0 := by decide +kernel

private theorem box30312_8_gram35_run : box30312_8_gram13_right.bind (run row30312Orientation.signs 1 0x6175) = box30312_8_gram35_run0 :=
  box30312_8_gram35_run0_eq

private def box30312_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram35_run0 0 0 5 11 (-67859373693955) false).map Grid.toRows)
private def box30312_8_gram35_left : Option (Grid 12) := box30312_8_gram35_leftRows.map Grid.ofRows
private theorem box30312_8_gram35_left_eq : splitChild? row30312Orientation.signs box30312_8_gram35_run0 0 0 5 11 (-67859373693955) false = box30312_8_gram35_left := by decide +kernel

private def box30312_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram35_run0 0 0 5 11 (-67859373693955) true).map Grid.toRows)
private def box30312_8_gram35_right : Option (Grid 12) := box30312_8_gram35_rightRows.map Grid.ofRows
private theorem box30312_8_gram35_right_eq : splitChild? row30312Orientation.signs box30312_8_gram35_run0 0 0 5 11 (-67859373693955) true = box30312_8_gram35_right := by decide +kernel

private def box30312_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram35_left.bind (run row30312Orientation.signs 2 0x97b5b195))).map Grid.toRows)
private def box30312_8_gram36_run0 : Option (Grid 12) := box30312_8_gram36_run0Rows.map Grid.ofRows
private theorem box30312_8_gram36_run0_eq : (box30312_8_gram35_left.bind (run row30312Orientation.signs 2 0x97b5b195)) = box30312_8_gram36_run0 := by decide +kernel

private theorem box30312_8_gram36_run : box30312_8_gram35_left.bind (run row30312Orientation.signs 2 0x97b5b195) = box30312_8_gram36_run0 :=
  box30312_8_gram36_run0_eq

private def box30312_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram36_run0 0 0 1 6 (16579585305426) false).map Grid.toRows)
private def box30312_8_gram36_left : Option (Grid 12) := box30312_8_gram36_leftRows.map Grid.ofRows
private theorem box30312_8_gram36_left_eq : splitChild? row30312Orientation.signs box30312_8_gram36_run0 0 0 1 6 (16579585305426) false = box30312_8_gram36_left := by decide +kernel

private def box30312_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram36_run0 0 0 1 6 (16579585305426) true).map Grid.toRows)
private def box30312_8_gram36_right : Option (Grid 12) := box30312_8_gram36_rightRows.map Grid.ofRows
private theorem box30312_8_gram36_right_eq : splitChild? row30312Orientation.signs box30312_8_gram36_run0 0 0 1 6 (16579585305426) true = box30312_8_gram36_right := by decide +kernel

private def box30312_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram36_left.bind (run row30312Orientation.signs 32 0x9175a265b16571656571321031767165637276b16571b56131207451327064a9b1a972a54295a975a26571652165706254916571ba61a76172a59175b165716560526571a76150617651))).map Grid.toRows)
private def box30312_8_gram37_run0 : Option (Grid 12) := box30312_8_gram37_run0Rows.map Grid.ofRows
private theorem box30312_8_gram37_run0_eq : (box30312_8_gram36_left.bind (run row30312Orientation.signs 32 0x9175a265b16571656571321031767165637276b16571b56131207451327064a9b1a972a54295a975a26571652165706254916571ba61a76172a59175b165716560526571a76150617651)) = box30312_8_gram37_run0 := by decide +kernel

private def box30312_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram37_run0.bind (run row30312Orientation.signs 5 0x9175a265b16571656571))).map Grid.toRows)
private def box30312_8_gram37_run32 : Option (Grid 12) := box30312_8_gram37_run32Rows.map Grid.ofRows
private theorem box30312_8_gram37_run32_eq : (box30312_8_gram37_run0.bind (run row30312Orientation.signs 5 0x9175a265b16571656571)) = box30312_8_gram37_run32 := by decide +kernel

private theorem box30312_8_gram37_run : box30312_8_gram36_left.bind (run row30312Orientation.signs 37 0x9175a265b16571656571321031767165637276b16571b56131207451327064a9b1a972a54295a975a26571652165706254916571ba61a76172a59175b165716560526571a76150617651) = box30312_8_gram37_run32 :=
  run_from_eq row30312Orientation.signs 32 5 0x9175a265b16571656571321031767165637276b16571b56131207451327064a9b1a972a54295a975a26571652165706254916571ba61a76172a59175b165716560526571a76150617651 box30312_8_gram37_run0_eq (box30312_8_gram37_run32_eq)

private def box30312_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram37_run32 0 0 5 11 (-89342658971264) false).map Grid.toRows)
private def box30312_8_gram37_left : Option (Grid 12) := box30312_8_gram37_leftRows.map Grid.ofRows
private theorem box30312_8_gram37_left_eq : splitChild? row30312Orientation.signs box30312_8_gram37_run32 0 0 5 11 (-89342658971264) false = box30312_8_gram37_left := by decide +kernel

private def box30312_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram37_run32 0 0 5 11 (-89342658971264) true).map Grid.toRows)
private def box30312_8_gram37_right : Option (Grid 12) := box30312_8_gram37_rightRows.map Grid.ofRows
private theorem box30312_8_gram37_right_eq : splitChild? row30312Orientation.signs box30312_8_gram37_run32 0 0 5 11 (-89342658971264) true = box30312_8_gram37_right := by decide +kernel

private def box30312_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram37_left.bind (run row30312Orientation.signs 5 0x51b991b5b195b16565b1))).map Grid.toRows)
private def box30312_8_gram38_run0 : Option (Grid 12) := box30312_8_gram38_run0Rows.map Grid.ofRows
private theorem box30312_8_gram38_run0_eq : (box30312_8_gram37_left.bind (run row30312Orientation.signs 5 0x51b991b5b195b16565b1)) = box30312_8_gram38_run0 := by decide +kernel

private theorem box30312_8_gram38_run : box30312_8_gram37_left.bind (run row30312Orientation.signs 5 0x51b991b5b195b16565b1) = box30312_8_gram38_run0 :=
  box30312_8_gram38_run0_eq

def box30312_8_gram38 : Tree 12 := .close 5 0x51b991b5b195b16565b1
private theorem box30312_8_gram38_checked : box30312_8_gram38.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box30312_8_gram38_run (by decide +kernel)

private def box30312_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram37_right.bind (run row30312Orientation.signs 32 0x74b9b4a943a8a498b4a698a47432a4716471427174b943a8a498b4a698a47432a4716471427174b9b4a943a8a498b4a698a47432a4716471427143a8a49874927432a471427143a87492a39293427432a471427143a898a474927432a471427143a87492a39293427432427174927432427143a8a392937274324271321043a831767492a39293726372a49142713120321031762176a7b572a5a295a975637276b1ba61a76193b797b5a1b5b195))).map Grid.toRows)
private def box30312_8_gram39_run0 : Option (Grid 12) := box30312_8_gram39_run0Rows.map Grid.ofRows
private theorem box30312_8_gram39_run0_eq : (box30312_8_gram37_right.bind (run row30312Orientation.signs 32 0x74b9b4a943a8a498b4a698a47432a4716471427174b943a8a498b4a698a47432a4716471427174b9b4a943a8a498b4a698a47432a4716471427143a8a49874927432a471427143a87492a39293427432a471427143a898a474927432a471427143a87492a39293427432427174927432427143a8a392937274324271321043a831767492a39293726372a49142713120321031762176a7b572a5a295a975637276b1ba61a76193b797b5a1b5b195)) = box30312_8_gram39_run0 := by decide +kernel

private def box30312_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram39_run0.bind (run row30312Orientation.signs 32 0x74b9b4a943a8a498b4a698a47432a4716471427174b943a8a498b4a698a47432a4716471427174b9b4a943a8a498b4a698a47432a4716471427143a8a49874927432a471427143a87492a39293427432a471427143a898a474927432a471427143a87492a3929342743242717492))).map Grid.toRows)
private def box30312_8_gram39_run32 : Option (Grid 12) := box30312_8_gram39_run32Rows.map Grid.ofRows
private theorem box30312_8_gram39_run32_eq : (box30312_8_gram39_run0.bind (run row30312Orientation.signs 32 0x74b9b4a943a8a498b4a698a47432a4716471427174b943a8a498b4a698a47432a4716471427174b9b4a943a8a498b4a698a47432a4716471427143a8a49874927432a471427143a87492a39293427432a471427143a898a474927432a471427143a87492a3929342743242717492)) = box30312_8_gram39_run32 := by decide +kernel

private def box30312_8_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram39_run32.bind (run row30312Orientation.signs 23 0x74b9b4a943a8a498b4a698a47432a4716471427174b943a8a498b4a698a47432a4716471427174b9b4a943a8a498))).map Grid.toRows)
private def box30312_8_gram39_run64 : Option (Grid 12) := box30312_8_gram39_run64Rows.map Grid.ofRows
private theorem box30312_8_gram39_run64_eq : (box30312_8_gram39_run32.bind (run row30312Orientation.signs 23 0x74b9b4a943a8a498b4a698a47432a4716471427174b943a8a498b4a698a47432a4716471427174b9b4a943a8a498)) = box30312_8_gram39_run64 := by decide +kernel

private theorem box30312_8_gram39_run : box30312_8_gram37_right.bind (run row30312Orientation.signs 87 0x74b9b4a943a8a498b4a698a47432a4716471427174b943a8a498b4a698a47432a4716471427174b9b4a943a8a498b4a698a47432a4716471427143a8a49874927432a471427143a87492a39293427432a471427143a898a474927432a471427143a87492a39293427432427174927432427143a8a392937274324271321043a831767492a39293726372a49142713120321031762176a7b572a5a295a975637276b1ba61a76193b797b5a1b5b195) = box30312_8_gram39_run64 :=
  run_from_eq row30312Orientation.signs 32 55 0x74b9b4a943a8a498b4a698a47432a4716471427174b943a8a498b4a698a47432a4716471427174b9b4a943a8a498b4a698a47432a4716471427143a8a49874927432a471427143a87492a39293427432a471427143a898a474927432a471427143a87492a39293427432427174927432427143a8a392937274324271321043a831767492a39293726372a49142713120321031762176a7b572a5a295a975637276b1ba61a76193b797b5a1b5b195 box30312_8_gram39_run0_eq (run_from_eq row30312Orientation.signs 32 23 0x74b9b4a943a8a498b4a698a47432a4716471427174b943a8a498b4a698a47432a4716471427174b9b4a943a8a498b4a698a47432a4716471427143a8a49874927432a471427143a87492a39293427432a471427143a898a474927432a471427143a87492a3929342743242717492 box30312_8_gram39_run32_eq (box30312_8_gram39_run64_eq))

private def box30312_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram39_run64 0 0 5 6 (97563357276476) false).map Grid.toRows)
private def box30312_8_gram39_left : Option (Grid 12) := box30312_8_gram39_leftRows.map Grid.ofRows
private theorem box30312_8_gram39_left_eq : splitChild? row30312Orientation.signs box30312_8_gram39_run64 0 0 5 6 (97563357276476) false = box30312_8_gram39_left := by decide +kernel

private def box30312_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram39_run64 0 0 5 6 (97563357276476) true).map Grid.toRows)
private def box30312_8_gram39_right : Option (Grid 12) := box30312_8_gram39_rightRows.map Grid.ofRows
private theorem box30312_8_gram39_right_eq : splitChild? row30312Orientation.signs box30312_8_gram39_run64 0 0 5 6 (97563357276476) true = box30312_8_gram39_right := by decide +kernel

private def box30312_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram39_left.bind (run row30312Orientation.signs 32 0x7432321042ba74b9b4a943a8b4a6b2763176a384a483a392439293726372934276b1a4716471427174b9b4a943a8a498b4a672a5a975a765a265b165a1657165216598a4a4716471))).map Grid.toRows)
private def box30312_8_gram40_run0 : Option (Grid 12) := box30312_8_gram40_run0Rows.map Grid.ofRows
private theorem box30312_8_gram40_run0_eq : (box30312_8_gram39_left.bind (run row30312Orientation.signs 32 0x7432321042ba74b9b4a943a8b4a6b2763176a384a483a392439293726372934276b1a4716471427174b9b4a943a8a498b4a672a5a975a765a265b165a1657165216598a4a4716471)) = box30312_8_gram40_run0 := by decide +kernel

private def box30312_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram40_run0.bind (run row30312Orientation.signs 4 0x7432321042ba74b9))).map Grid.toRows)
private def box30312_8_gram40_run32 : Option (Grid 12) := box30312_8_gram40_run32Rows.map Grid.ofRows
private theorem box30312_8_gram40_run32_eq : (box30312_8_gram40_run0.bind (run row30312Orientation.signs 4 0x7432321042ba74b9)) = box30312_8_gram40_run32 := by decide +kernel

private theorem box30312_8_gram40_run : box30312_8_gram39_left.bind (run row30312Orientation.signs 36 0x7432321042ba74b9b4a943a8b4a6b2763176a384a483a392439293726372934276b1a4716471427174b9b4a943a8a498b4a672a5a975a765a265b165a1657165216598a4a4716471) = box30312_8_gram40_run32 :=
  run_from_eq row30312Orientation.signs 32 4 0x7432321042ba74b9b4a943a8b4a6b2763176a384a483a392439293726372934276b1a4716471427174b9b4a943a8a498b4a672a5a975a765a265b165a1657165216598a4a4716471 box30312_8_gram40_run0_eq (box30312_8_gram40_run32_eq)

def box30312_8_gram40 : Tree 12 := .close 36 0x7432321042ba74b9b4a943a8b4a6b2763176a384a483a392439293726372934276b1a4716471427174b9b4a943a8a498b4a672a5a975a765a265b165a1657165216598a4a4716471
private theorem box30312_8_gram40_checked : box30312_8_gram40.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box30312_8_gram40_run (by decide +kernel)

private def box30312_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram39_right.bind (run row30312Orientation.signs 26 0x74327491439142713120321074b9b4a943a8b4a63176217672a5a97591756175a765a265716563727432a47164714271a7617651))).map Grid.toRows)
private def box30312_8_gram41_run0 : Option (Grid 12) := box30312_8_gram41_run0Rows.map Grid.ofRows
private theorem box30312_8_gram41_run0_eq : (box30312_8_gram39_right.bind (run row30312Orientation.signs 26 0x74327491439142713120321074b9b4a943a8b4a63176217672a5a97591756175a765a265716563727432a47164714271a7617651)) = box30312_8_gram41_run0 := by decide +kernel

private theorem box30312_8_gram41_run : box30312_8_gram39_right.bind (run row30312Orientation.signs 26 0x74327491439142713120321074b9b4a943a8b4a63176217672a5a97591756175a765a265716563727432a47164714271a7617651) = box30312_8_gram41_run0 :=
  box30312_8_gram41_run0_eq

def box30312_8_gram41 : Tree 12 := .close 26 0x74327491439142713120321074b9b4a943a8b4a63176217672a5a97591756175a765a265716563727432a47164714271a7617651
private theorem box30312_8_gram41_checked : box30312_8_gram41.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box30312_8_gram41_run (by decide +kernel)

def box30312_8_gram39 : Tree 12 := .split 87 0x74b9b4a943a8a498b4a698a47432a4716471427174b943a8a498b4a698a47432a4716471427174b9b4a943a8a498b4a698a47432a4716471427143a8a49874927432a471427143a87492a39293427432a471427143a898a474927432a471427143a87492a39293427432427174927432427143a8a392937274324271321043a831767492a39293726372a49142713120321031762176a7b572a5a295a975637276b1ba61a76193b797b5a1b5b195 5 6 (97563357276476) box30312_8_gram40 box30312_8_gram41
private theorem box30312_8_gram39_checked : box30312_8_gram39.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram37_right = true :=
  Tree.checkToFrom_split_eq box30312_8_gram39_run box30312_8_gram39_left_eq box30312_8_gram39_right_eq box30312_8_gram40_checked box30312_8_gram41_checked

def box30312_8_gram37 : Tree 12 := .split 37 0x9175a265b16571656571321031767165637276b16571b56131207451327064a9b1a972a54295a975a26571652165706254916571ba61a76172a59175b165716560526571a76150617651 5 11 (-89342658971264) box30312_8_gram38 box30312_8_gram39
private theorem box30312_8_gram37_checked : box30312_8_gram37.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box30312_8_gram37_run box30312_8_gram37_left_eq box30312_8_gram37_right_eq box30312_8_gram38_checked box30312_8_gram39_checked

private def box30312_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram36_right.bind (run row30312Orientation.signs 1 0x6571))).map Grid.toRows)
private def box30312_8_gram42_run0 : Option (Grid 12) := box30312_8_gram42_run0Rows.map Grid.ofRows
private theorem box30312_8_gram42_run0_eq : (box30312_8_gram36_right.bind (run row30312Orientation.signs 1 0x6571)) = box30312_8_gram42_run0 := by decide +kernel

private theorem box30312_8_gram42_run : box30312_8_gram36_right.bind (run row30312Orientation.signs 1 0x6571) = box30312_8_gram42_run0 :=
  box30312_8_gram42_run0_eq

private def box30312_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram42_run0 0 0 5 6 (109111788354536) false).map Grid.toRows)
private def box30312_8_gram42_left : Option (Grid 12) := box30312_8_gram42_leftRows.map Grid.ofRows
private theorem box30312_8_gram42_left_eq : splitChild? row30312Orientation.signs box30312_8_gram42_run0 0 0 5 6 (109111788354536) false = box30312_8_gram42_left := by decide +kernel

private def box30312_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram42_run0 0 0 5 6 (109111788354536) true).map Grid.toRows)
private def box30312_8_gram42_right : Option (Grid 12) := box30312_8_gram42_rightRows.map Grid.ofRows
private theorem box30312_8_gram42_right_eq : splitChild? row30312Orientation.signs box30312_8_gram42_run0 0 0 5 6 (109111788354536) true = box30312_8_gram42_right := by decide +kernel

private def box30312_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram42_left.bind (run row30312Orientation.signs 32 0x43a8a492a3923172934274324271321043a8a39231729342743242713120321043a8a392937231729342743242713120321043a8a39231727432427193613120321043a8a392937263723172743242713120321043a87492a39243929372317242713120321096ba3172ba6131203210b1a993b731767492b3726372ba61312032103176637276b1427132703120b1a97032ba6142517021327074b9b4a9b1a972a5a9755491ba61a761975170219175a265b165716521656152))).map Grid.toRows)
private def box30312_8_gram43_run0 : Option (Grid 12) := box30312_8_gram43_run0Rows.map Grid.ofRows
private theorem box30312_8_gram43_run0_eq : (box30312_8_gram42_left.bind (run row30312Orientation.signs 32 0x43a8a492a3923172934274324271321043a8a39231729342743242713120321043a8a392937231729342743242713120321043a8a39231727432427193613120321043a8a392937263723172743242713120321043a87492a39243929372317242713120321096ba3172ba6131203210b1a993b731767492b3726372ba61312032103176637276b1427132703120b1a97032ba6142517021327074b9b4a9b1a972a5a9755491ba61a761975170219175a265b165716521656152)) = box30312_8_gram43_run0 := by decide +kernel

private def box30312_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram43_run0.bind (run row30312Orientation.signs 32 0x43a8a492a3923172934274324271321043a8a39231729342743242713120321043a8a392937231729342743242713120321043a8a39231727432427193613120321043a8a392937263723172743242713120321043a87492a39243929372317242713120321096ba3172ba6131203210b1a993b731767492b372))).map Grid.toRows)
private def box30312_8_gram43_run32 : Option (Grid 12) := box30312_8_gram43_run32Rows.map Grid.ofRows
private theorem box30312_8_gram43_run32_eq : (box30312_8_gram43_run0.bind (run row30312Orientation.signs 32 0x43a8a492a3923172934274324271321043a8a39231729342743242713120321043a8a392937231729342743242713120321043a8a39231727432427193613120321043a8a392937263723172743242713120321043a87492a39243929372317242713120321096ba3172ba6131203210b1a993b731767492b372)) = box30312_8_gram43_run32 := by decide +kernel

private def box30312_8_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram43_run32.bind (run row30312Orientation.signs 29 0x43a8a492a3923172934274324271321043a8a39231729342743242713120321043a8a392937231729342743242713120321043a8a39231727432))).map Grid.toRows)
private def box30312_8_gram43_run64 : Option (Grid 12) := box30312_8_gram43_run64Rows.map Grid.ofRows
private theorem box30312_8_gram43_run64_eq : (box30312_8_gram43_run32.bind (run row30312Orientation.signs 29 0x43a8a492a3923172934274324271321043a8a39231729342743242713120321043a8a392937231729342743242713120321043a8a39231727432)) = box30312_8_gram43_run64 := by decide +kernel

private theorem box30312_8_gram43_run : box30312_8_gram42_left.bind (run row30312Orientation.signs 93 0x43a8a492a3923172934274324271321043a8a39231729342743242713120321043a8a392937231729342743242713120321043a8a39231727432427193613120321043a8a392937263723172743242713120321043a87492a39243929372317242713120321096ba3172ba6131203210b1a993b731767492b3726372ba61312032103176637276b1427132703120b1a97032ba6142517021327074b9b4a9b1a972a5a9755491ba61a761975170219175a265b165716521656152) = box30312_8_gram43_run64 :=
  run_from_eq row30312Orientation.signs 32 61 0x43a8a492a3923172934274324271321043a8a39231729342743242713120321043a8a392937231729342743242713120321043a8a39231727432427193613120321043a8a392937263723172743242713120321043a87492a39243929372317242713120321096ba3172ba6131203210b1a993b731767492b3726372ba61312032103176637276b1427132703120b1a97032ba6142517021327074b9b4a9b1a972a5a9755491ba61a761975170219175a265b165716521656152 box30312_8_gram43_run0_eq (run_from_eq row30312Orientation.signs 32 29 0x43a8a492a3923172934274324271321043a8a39231729342743242713120321043a8a392937231729342743242713120321043a8a39231727432427193613120321043a8a392937263723172743242713120321043a87492a39243929372317242713120321096ba3172ba6131203210b1a993b731767492b372 box30312_8_gram43_run32_eq (box30312_8_gram43_run64_eq))

private def box30312_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram43_run64 0 0 5 11 (-90673543341886) false).map Grid.toRows)
private def box30312_8_gram43_left : Option (Grid 12) := box30312_8_gram43_leftRows.map Grid.ofRows
private theorem box30312_8_gram43_left_eq : splitChild? row30312Orientation.signs box30312_8_gram43_run64 0 0 5 11 (-90673543341886) false = box30312_8_gram43_left := by decide +kernel

private def box30312_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_8_gram43_run64 0 0 5 11 (-90673543341886) true).map Grid.toRows)
private def box30312_8_gram43_right : Option (Grid 12) := box30312_8_gram43_rightRows.map Grid.ofRows
private theorem box30312_8_gram43_right_eq : splitChild? row30312Orientation.signs box30312_8_gram43_run64 0 0 5 11 (-90673543341886) true = box30312_8_gram43_right := by decide +kernel

private def box30312_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram43_left.bind (run row30312Orientation.signs 20 0x43a8a384a483a392439293729342a491427143a897b5a1b591b5b195b165a492a392934274324271))).map Grid.toRows)
private def box30312_8_gram44_run0 : Option (Grid 12) := box30312_8_gram44_run0Rows.map Grid.ofRows
private theorem box30312_8_gram44_run0_eq : (box30312_8_gram43_left.bind (run row30312Orientation.signs 20 0x43a8a384a483a392439293729342a491427143a897b5a1b591b5b195b165a492a392934274324271)) = box30312_8_gram44_run0 := by decide +kernel

private theorem box30312_8_gram44_run : box30312_8_gram43_left.bind (run row30312Orientation.signs 20 0x43a8a384a483a392439293729342a491427143a897b5a1b591b5b195b165a492a392934274324271) = box30312_8_gram44_run0 :=
  box30312_8_gram44_run0_eq

def box30312_8_gram44 : Tree 12 := .close 20 0x43a8a384a483a392439293729342a491427143a897b5a1b591b5b195b165a492a392934274324271
private theorem box30312_8_gram44_checked : box30312_8_gram44.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box30312_8_gram44_run (by decide +kernel)

private def box30312_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram43_right.bind (run row30312Orientation.signs 32 0x43a8a384a493a39243929372974293427432a471427143a8a384a483749243927432a471427143a8a4927492a3929372934274324271321043a897b5a1b5b195a492a3929372317293427432427131203210))).map Grid.toRows)
private def box30312_8_gram45_run0 : Option (Grid 12) := box30312_8_gram45_run0Rows.map Grid.ofRows
private theorem box30312_8_gram45_run0_eq : (box30312_8_gram43_right.bind (run row30312Orientation.signs 32 0x43a8a384a493a39243929372974293427432a471427143a8a384a483749243927432a471427143a8a4927492a3929372934274324271321043a897b5a1b5b195a492a3929372317293427432427131203210)) = box30312_8_gram45_run0 := by decide +kernel

private def box30312_8_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram45_run0.bind (run row30312Orientation.signs 9 0x43a8a384a493a39243929372974293427432))).map Grid.toRows)
private def box30312_8_gram45_run32 : Option (Grid 12) := box30312_8_gram45_run32Rows.map Grid.ofRows
private theorem box30312_8_gram45_run32_eq : (box30312_8_gram45_run0.bind (run row30312Orientation.signs 9 0x43a8a384a493a39243929372974293427432)) = box30312_8_gram45_run32 := by decide +kernel

private theorem box30312_8_gram45_run : box30312_8_gram43_right.bind (run row30312Orientation.signs 41 0x43a8a384a493a39243929372974293427432a471427143a8a384a483749243927432a471427143a8a4927492a3929372934274324271321043a897b5a1b5b195a492a3929372317293427432427131203210) = box30312_8_gram45_run32 :=
  run_from_eq row30312Orientation.signs 32 9 0x43a8a384a493a39243929372974293427432a471427143a8a384a483749243927432a471427143a8a4927492a3929372934274324271321043a897b5a1b5b195a492a3929372317293427432427131203210 box30312_8_gram45_run0_eq (box30312_8_gram45_run32_eq)

def box30312_8_gram45 : Tree 12 := .close 41 0x43a8a384a493a39243929372974293427432a471427143a8a384a483749243927432a471427143a8a4927492a3929372934274324271321043a897b5a1b5b195a492a3929372317293427432427131203210
private theorem box30312_8_gram45_checked : box30312_8_gram45.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box30312_8_gram45_run (by decide +kernel)

def box30312_8_gram43 : Tree 12 := .split 93 0x43a8a492a3923172934274324271321043a8a39231729342743242713120321043a8a392937231729342743242713120321043a8a39231727432427193613120321043a8a392937263723172743242713120321043a87492a39243929372317242713120321096ba3172ba6131203210b1a993b731767492b3726372ba61312032103176637276b1427132703120b1a97032ba6142517021327074b9b4a9b1a972a5a9755491ba61a761975170219175a265b165716521656152 5 11 (-90673543341886) box30312_8_gram44 box30312_8_gram45
private theorem box30312_8_gram43_checked : box30312_8_gram43.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box30312_8_gram43_run box30312_8_gram43_left_eq box30312_8_gram43_right_eq box30312_8_gram44_checked box30312_8_gram45_checked

private def box30312_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram42_right.bind (run row30312Orientation.signs 9 0x6521217672a56175a26571656152a7617651))).map Grid.toRows)
private def box30312_8_gram46_run0 : Option (Grid 12) := box30312_8_gram46_run0Rows.map Grid.ofRows
private theorem box30312_8_gram46_run0_eq : (box30312_8_gram42_right.bind (run row30312Orientation.signs 9 0x6521217672a56175a26571656152a7617651)) = box30312_8_gram46_run0 := by decide +kernel

private theorem box30312_8_gram46_run : box30312_8_gram42_right.bind (run row30312Orientation.signs 9 0x6521217672a56175a26571656152a7617651) = box30312_8_gram46_run0 :=
  box30312_8_gram46_run0_eq

def box30312_8_gram46 : Tree 12 := .close 9 0x6521217672a56175a26571656152a7617651
private theorem box30312_8_gram46_checked : box30312_8_gram46.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box30312_8_gram46_run (by decide +kernel)

def box30312_8_gram42 : Tree 12 := .split 1 0x6571 5 6 (109111788354536) box30312_8_gram43 box30312_8_gram46
private theorem box30312_8_gram42_checked : box30312_8_gram42.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box30312_8_gram42_run box30312_8_gram42_left_eq box30312_8_gram42_right_eq box30312_8_gram43_checked box30312_8_gram46_checked

def box30312_8_gram36 : Tree 12 := .split 2 0x97b5b195 1 6 (16579585305426) box30312_8_gram37 box30312_8_gram42
private theorem box30312_8_gram36_checked : box30312_8_gram36.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box30312_8_gram36_run box30312_8_gram36_left_eq box30312_8_gram36_right_eq box30312_8_gram37_checked box30312_8_gram42_checked

private def box30312_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_8_gram35_right.bind (run row30312Orientation.signs 7 0x97b5b59797b5b59797b5b59797b5))).map Grid.toRows)
private def box30312_8_gram47_run0 : Option (Grid 12) := box30312_8_gram47_run0Rows.map Grid.ofRows
private theorem box30312_8_gram47_run0_eq : (box30312_8_gram35_right.bind (run row30312Orientation.signs 7 0x97b5b59797b5b59797b5b59797b5)) = box30312_8_gram47_run0 := by decide +kernel

private theorem box30312_8_gram47_run : box30312_8_gram35_right.bind (run row30312Orientation.signs 7 0x97b5b59797b5b59797b5b59797b5) = box30312_8_gram47_run0 :=
  box30312_8_gram47_run0_eq

def box30312_8_gram47 : Tree 12 := .close 7 0x97b5b59797b5b59797b5b59797b5
private theorem box30312_8_gram47_checked : box30312_8_gram47.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box30312_8_gram47_run (by decide +kernel)

def box30312_8_gram35 : Tree 12 := .split 1 0x6175 5 11 (-67859373693955) box30312_8_gram36 box30312_8_gram47
theorem box30312_8_gram35_checked : box30312_8_gram35.checkToFrom row30312Orientation.signs (fun _ => false) box30312_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box30312_8_gram35_run box30312_8_gram35_left_eq box30312_8_gram35_right_eq box30312_8_gram36_checked box30312_8_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
