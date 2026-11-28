module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box12.Bounds

/-! # Gram checks for row 30312 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram9_right.bind (run row30312Orientation.signs 1 0x6175))).map Grid.toRows)
private def box30312_12_gram35_run0 : Option (Grid 12) := box30312_12_gram35_run0Rows.map Grid.ofRows
private theorem box30312_12_gram35_run0_eq : (box30312_12_gram9_right.bind (run row30312Orientation.signs 1 0x6175)) = box30312_12_gram35_run0 := by decide +kernel

private theorem box30312_12_gram35_run : box30312_12_gram9_right.bind (run row30312Orientation.signs 1 0x6175) = box30312_12_gram35_run0 :=
  box30312_12_gram35_run0_eq

private def box30312_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram35_run0 0 0 5 11 (-70224855844274) false).map Grid.toRows)
private def box30312_12_gram35_left : Option (Grid 12) := box30312_12_gram35_leftRows.map Grid.ofRows
private theorem box30312_12_gram35_left_eq : splitChild? row30312Orientation.signs box30312_12_gram35_run0 0 0 5 11 (-70224855844274) false = box30312_12_gram35_left := by decide +kernel

private def box30312_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram35_run0 0 0 5 11 (-70224855844274) true).map Grid.toRows)
private def box30312_12_gram35_right : Option (Grid 12) := box30312_12_gram35_rightRows.map Grid.ofRows
private theorem box30312_12_gram35_right_eq : splitChild? row30312Orientation.signs box30312_12_gram35_run0 0 0 5 11 (-70224855844274) true = box30312_12_gram35_right := by decide +kernel

private def box30312_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram35_left.bind (run row30312Orientation.signs 1 0xb195))).map Grid.toRows)
private def box30312_12_gram36_run0 : Option (Grid 12) := box30312_12_gram36_run0Rows.map Grid.ofRows
private theorem box30312_12_gram36_run0_eq : (box30312_12_gram35_left.bind (run row30312Orientation.signs 1 0xb195)) = box30312_12_gram36_run0 := by decide +kernel

private theorem box30312_12_gram36_run : box30312_12_gram35_left.bind (run row30312Orientation.signs 1 0xb195) = box30312_12_gram36_run0 :=
  box30312_12_gram36_run0_eq

private def box30312_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram36_run0 0 0 1 6 (20405712906557) false).map Grid.toRows)
private def box30312_12_gram36_left : Option (Grid 12) := box30312_12_gram36_leftRows.map Grid.ofRows
private theorem box30312_12_gram36_left_eq : splitChild? row30312Orientation.signs box30312_12_gram36_run0 0 0 1 6 (20405712906557) false = box30312_12_gram36_left := by decide +kernel

private def box30312_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram36_run0 0 0 1 6 (20405712906557) true).map Grid.toRows)
private def box30312_12_gram36_right : Option (Grid 12) := box30312_12_gram36_rightRows.map Grid.ofRows
private theorem box30312_12_gram36_right_eq : splitChild? row30312Orientation.signs box30312_12_gram36_run0 0 0 1 6 (20405712906557) true = box30312_12_gram36_right := by decide +kernel

private def box30312_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram36_left.bind (run row30312Orientation.signs 12 0xb4a9ba61a4916571a9759175b1657165657171656571a761))).map Grid.toRows)
private def box30312_12_gram37_run0 : Option (Grid 12) := box30312_12_gram37_run0Rows.map Grid.ofRows
private theorem box30312_12_gram37_run0_eq : (box30312_12_gram36_left.bind (run row30312Orientation.signs 12 0xb4a9ba61a4916571a9759175b1657165657171656571a761)) = box30312_12_gram37_run0 := by decide +kernel

private theorem box30312_12_gram37_run : box30312_12_gram36_left.bind (run row30312Orientation.signs 12 0xb4a9ba61a4916571a9759175b1657165657171656571a761) = box30312_12_gram37_run0 :=
  box30312_12_gram37_run0_eq

private def box30312_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram37_run0 0 0 5 11 (-92024847652801) false).map Grid.toRows)
private def box30312_12_gram37_left : Option (Grid 12) := box30312_12_gram37_leftRows.map Grid.ofRows
private theorem box30312_12_gram37_left_eq : splitChild? row30312Orientation.signs box30312_12_gram37_run0 0 0 5 11 (-92024847652801) false = box30312_12_gram37_left := by decide +kernel

private def box30312_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram37_run0 0 0 5 11 (-92024847652801) true).map Grid.toRows)
private def box30312_12_gram37_right : Option (Grid 12) := box30312_12_gram37_rightRows.map Grid.ofRows
private theorem box30312_12_gram37_right_eq : splitChild? row30312Orientation.signs box30312_12_gram37_run0 0 0 5 11 (-92024847652801) true = box30312_12_gram37_right := by decide +kernel

private def box30312_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram37_left.bind (run row30312Orientation.signs 3 0x51b991b5b165))).map Grid.toRows)
private def box30312_12_gram38_run0 : Option (Grid 12) := box30312_12_gram38_run0Rows.map Grid.ofRows
private theorem box30312_12_gram38_run0_eq : (box30312_12_gram37_left.bind (run row30312Orientation.signs 3 0x51b991b5b165)) = box30312_12_gram38_run0 := by decide +kernel

private theorem box30312_12_gram38_run : box30312_12_gram37_left.bind (run row30312Orientation.signs 3 0x51b991b5b165) = box30312_12_gram38_run0 :=
  box30312_12_gram38_run0_eq

def box30312_12_gram38 : Tree 12 := .close 3 0x51b991b5b165
private theorem box30312_12_gram38_checked : box30312_12_gram38.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box30312_12_gram38_run (by decide +kernel)

private def box30312_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram37_right.bind (run row30312Orientation.signs 16 0x327098a481947062605250616072a49172a576b1ba61a76174b997b5a1b5b195))).map Grid.toRows)
private def box30312_12_gram39_run0 : Option (Grid 12) := box30312_12_gram39_run0Rows.map Grid.ofRows
private theorem box30312_12_gram39_run0_eq : (box30312_12_gram37_right.bind (run row30312Orientation.signs 16 0x327098a481947062605250616072a49172a576b1ba61a76174b997b5a1b5b195)) = box30312_12_gram39_run0 := by decide +kernel

private theorem box30312_12_gram39_run : box30312_12_gram37_right.bind (run row30312Orientation.signs 16 0x327098a481947062605250616072a49172a576b1ba61a76174b997b5a1b5b195) = box30312_12_gram39_run0 :=
  box30312_12_gram39_run0_eq

private def box30312_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram39_run0 0 0 5 6 (96887332391517) false).map Grid.toRows)
private def box30312_12_gram39_left : Option (Grid 12) := box30312_12_gram39_leftRows.map Grid.ofRows
private theorem box30312_12_gram39_left_eq : splitChild? row30312Orientation.signs box30312_12_gram39_run0 0 0 5 6 (96887332391517) false = box30312_12_gram39_left := by decide +kernel

private def box30312_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram39_run0 0 0 5 6 (96887332391517) true).map Grid.toRows)
private def box30312_12_gram39_right : Option (Grid 12) := box30312_12_gram39_rightRows.map Grid.ofRows
private theorem box30312_12_gram39_right_eq : splitChild? row30312Orientation.signs box30312_12_gram39_run0 0 0 5 6 (96887332391517) true = box30312_12_gram39_right := by decide +kernel

private def box30312_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram39_left.bind (run row30312Orientation.signs 32 0x82744293748374928742873282bab8a943a8a398a38482934293b872984287428732a4714271321082bab8a943a882937492a3924392937293427432427198413120321082ba81bab8a943a8317681947492a3929372637298413120321081bab8a993b7b276317698a48194637276b1a4914271ba61312072a5a9759175a765a265b165a16571652165))).map Grid.toRows)
private def box30312_12_gram40_run0 : Option (Grid 12) := box30312_12_gram40_run0Rows.map Grid.ofRows
private theorem box30312_12_gram40_run0_eq : (box30312_12_gram39_left.bind (run row30312Orientation.signs 32 0x82744293748374928742873282bab8a943a8a398a38482934293b872984287428732a4714271321082bab8a943a882937492a3924392937293427432427198413120321082ba81bab8a943a8317681947492a3929372637298413120321081bab8a993b7b276317698a48194637276b1a4914271ba61312072a5a9759175a765a265b165a16571652165)) = box30312_12_gram40_run0 := by decide +kernel

private def box30312_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram40_run0.bind (run row30312Orientation.signs 32 0x82744293748374928742873282bab8a943a8a398a38482934293b872984287428732a4714271321082bab8a943a882937492a3924392937293427432427198413120321082ba81bab8a9))).map Grid.toRows)
private def box30312_12_gram40_run32 : Option (Grid 12) := box30312_12_gram40_run32Rows.map Grid.ofRows
private theorem box30312_12_gram40_run32_eq : (box30312_12_gram40_run0.bind (run row30312Orientation.signs 32 0x82744293748374928742873282bab8a943a8a398a38482934293b872984287428732a4714271321082bab8a943a882937492a3924392937293427432427198413120321082ba81bab8a9)) = box30312_12_gram40_run32 := by decide +kernel

private def box30312_12_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram40_run32.bind (run row30312Orientation.signs 5 0x82744293748374928742))).map Grid.toRows)
private def box30312_12_gram40_run64 : Option (Grid 12) := box30312_12_gram40_run64Rows.map Grid.ofRows
private theorem box30312_12_gram40_run64_eq : (box30312_12_gram40_run32.bind (run row30312Orientation.signs 5 0x82744293748374928742)) = box30312_12_gram40_run64 := by decide +kernel

private theorem box30312_12_gram40_run : box30312_12_gram39_left.bind (run row30312Orientation.signs 69 0x82744293748374928742873282bab8a943a8a398a38482934293b872984287428732a4714271321082bab8a943a882937492a3924392937293427432427198413120321082ba81bab8a943a8317681947492a3929372637298413120321081bab8a993b7b276317698a48194637276b1a4914271ba61312072a5a9759175a765a265b165a16571652165) = box30312_12_gram40_run64 :=
  run_from_eq row30312Orientation.signs 32 37 0x82744293748374928742873282bab8a943a8a398a38482934293b872984287428732a4714271321082bab8a943a882937492a3924392937293427432427198413120321082ba81bab8a943a8317681947492a3929372637298413120321081bab8a993b7b276317698a48194637276b1a4914271ba61312072a5a9759175a765a265b165a16571652165 box30312_12_gram40_run0_eq (run_from_eq row30312Orientation.signs 32 5 0x82744293748374928742873282bab8a943a8a398a38482934293b872984287428732a4714271321082bab8a943a882937492a3924392937293427432427198413120321082ba81bab8a9 box30312_12_gram40_run32_eq (box30312_12_gram40_run64_eq))

def box30312_12_gram40 : Tree 12 := .close 69 0x82744293748374928742873282bab8a943a8a398a38482934293b872984287428732a4714271321082bab8a943a882937492a3924392937293427432427198413120321082ba81bab8a943a8317681947492a3929372637298413120321081bab8a993b7b276317698a48194637276b1a4914271ba61312072a5a9759175a765a265b165a16571652165
private theorem box30312_12_gram40_checked : box30312_12_gram40.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box30312_12_gram40_run (by decide +kernel)

private def box30312_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram39_right.bind (run row30312Orientation.signs 32 0x31a881a63176a16571658194a3848693a392937263724372a49174916571427197519651765192519841321081bab8a986a931b73176217672a5a975a17591756175a765a265b165a165716563727651))).map Grid.toRows)
private def box30312_12_gram41_run0 : Option (Grid 12) := box30312_12_gram41_run0Rows.map Grid.ofRows
private theorem box30312_12_gram41_run0_eq : (box30312_12_gram39_right.bind (run row30312Orientation.signs 32 0x31a881a63176a16571658194a3848693a392937263724372a49174916571427197519651765192519841321081bab8a986a931b73176217672a5a975a17591756175a765a265b165a165716563727651)) = box30312_12_gram41_run0 := by decide +kernel

private def box30312_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram41_run0.bind (run row30312Orientation.signs 8 0x31a881a63176a16571658194a3848693))).map Grid.toRows)
private def box30312_12_gram41_run32 : Option (Grid 12) := box30312_12_gram41_run32Rows.map Grid.ofRows
private theorem box30312_12_gram41_run32_eq : (box30312_12_gram41_run0.bind (run row30312Orientation.signs 8 0x31a881a63176a16571658194a3848693)) = box30312_12_gram41_run32 := by decide +kernel

private theorem box30312_12_gram41_run : box30312_12_gram39_right.bind (run row30312Orientation.signs 40 0x31a881a63176a16571658194a3848693a392937263724372a49174916571427197519651765192519841321081bab8a986a931b73176217672a5a975a17591756175a765a265b165a165716563727651) = box30312_12_gram41_run32 :=
  run_from_eq row30312Orientation.signs 32 8 0x31a881a63176a16571658194a3848693a392937263724372a49174916571427197519651765192519841321081bab8a986a931b73176217672a5a975a17591756175a765a265b165a165716563727651 box30312_12_gram41_run0_eq (box30312_12_gram41_run32_eq)

def box30312_12_gram41 : Tree 12 := .close 40 0x31a881a63176a16571658194a3848693a392937263724372a49174916571427197519651765192519841321081bab8a986a931b73176217672a5a975a17591756175a765a265b165a165716563727651
private theorem box30312_12_gram41_checked : box30312_12_gram41.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box30312_12_gram41_run (by decide +kernel)

def box30312_12_gram39 : Tree 12 := .split 16 0x327098a481947062605250616072a49172a576b1ba61a76174b997b5a1b5b195 5 6 (96887332391517) box30312_12_gram40 box30312_12_gram41
private theorem box30312_12_gram39_checked : box30312_12_gram39.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box30312_12_gram39_run box30312_12_gram39_left_eq box30312_12_gram39_right_eq box30312_12_gram40_checked box30312_12_gram41_checked

def box30312_12_gram37 : Tree 12 := .split 12 0xb4a9ba61a4916571a9759175b1657165657171656571a761 5 11 (-92024847652801) box30312_12_gram38 box30312_12_gram39
private theorem box30312_12_gram37_checked : box30312_12_gram37.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box30312_12_gram37_run box30312_12_gram37_left_eq box30312_12_gram37_right_eq box30312_12_gram38_checked box30312_12_gram39_checked

private def box30312_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram36_right.bind (run row30312Orientation.signs 1 0x6571))).map Grid.toRows)
private def box30312_12_gram42_run0 : Option (Grid 12) := box30312_12_gram42_run0Rows.map Grid.ofRows
private theorem box30312_12_gram42_run0_eq : (box30312_12_gram36_right.bind (run row30312Orientation.signs 1 0x6571)) = box30312_12_gram42_run0 := by decide +kernel

private theorem box30312_12_gram42_run : box30312_12_gram36_right.bind (run row30312Orientation.signs 1 0x6571) = box30312_12_gram42_run0 :=
  box30312_12_gram42_run0_eq

private def box30312_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram42_run0 0 0 5 6 (108104364254397) false).map Grid.toRows)
private def box30312_12_gram42_left : Option (Grid 12) := box30312_12_gram42_leftRows.map Grid.ofRows
private theorem box30312_12_gram42_left_eq : splitChild? row30312Orientation.signs box30312_12_gram42_run0 0 0 5 6 (108104364254397) false = box30312_12_gram42_left := by decide +kernel

private def box30312_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram42_run0 0 0 5 6 (108104364254397) true).map Grid.toRows)
private def box30312_12_gram42_right : Option (Grid 12) := box30312_12_gram42_rightRows.map Grid.ofRows
private theorem box30312_12_gram42_right_eq : splitChild? row30312Orientation.signs box30312_12_gram42_run0 0 0 5 6 (108104364254397) true = box30312_12_gram42_right := by decide +kernel

private def box30312_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram42_left.bind (run row30312Orientation.signs 20 0xb372427131204251327074b986a9b4a9b2a972a5a9759672ba61a7617651a265b165716521656152))).map Grid.toRows)
private def box30312_12_gram43_run0 : Option (Grid 12) := box30312_12_gram43_run0Rows.map Grid.ofRows
private theorem box30312_12_gram43_run0_eq : (box30312_12_gram42_left.bind (run row30312Orientation.signs 20 0xb372427131204251327074b986a9b4a9b2a972a5a9759672ba61a7617651a265b165716521656152)) = box30312_12_gram43_run0 := by decide +kernel

private theorem box30312_12_gram43_run : box30312_12_gram42_left.bind (run row30312Orientation.signs 20 0xb372427131204251327074b986a9b4a9b2a972a5a9759672ba61a7617651a265b165716521656152) = box30312_12_gram43_run0 :=
  box30312_12_gram43_run0_eq

private def box30312_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram43_run0 0 0 5 11 (-92043203024182) false).map Grid.toRows)
private def box30312_12_gram43_left : Option (Grid 12) := box30312_12_gram43_leftRows.map Grid.ofRows
private theorem box30312_12_gram43_left_eq : splitChild? row30312Orientation.signs box30312_12_gram43_run0 0 0 5 11 (-92043203024182) false = box30312_12_gram43_left := by decide +kernel

private def box30312_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram43_run0 0 0 5 11 (-92043203024182) true).map Grid.toRows)
private def box30312_12_gram43_right : Option (Grid 12) := box30312_12_gram43_rightRows.map Grid.ofRows
private theorem box30312_12_gram43_right_eq : splitChild? row30312Orientation.signs box30312_12_gram43_run0 0 0 5 11 (-92043203024182) true = box30312_12_gram43_right := by decide +kernel

private def box30312_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram43_left.bind (run row30312Orientation.signs 32 0x9184917474929832743242313120321082ba81bab8a943a8b276317672a5a295a975a39243929382937276b1a4b14271a76198413120321082ba81bab8a9b4a9a49882a6b276317672a5a2957195a97598a481947492637276b1a491ba61a7613120321093b731b797b5a1b591b5b195b165))).map Grid.toRows)
private def box30312_12_gram44_run0 : Option (Grid 12) := box30312_12_gram44_run0Rows.map Grid.ofRows
private theorem box30312_12_gram44_run0_eq : (box30312_12_gram43_left.bind (run row30312Orientation.signs 32 0x9184917474929832743242313120321082ba81bab8a943a8b276317672a5a295a975a39243929382937276b1a4b14271a76198413120321082ba81bab8a9b4a9a49882a6b276317672a5a2957195a97598a481947492637276b1a491ba61a7613120321093b731b797b5a1b591b5b195b165)) = box30312_12_gram44_run0 := by decide +kernel

private def box30312_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram44_run0.bind (run row30312Orientation.signs 25 0x9184917474929832743242313120321082ba81bab8a943a8b276317672a5a295a975a39243929382937276b1a4b14271a761))).map Grid.toRows)
private def box30312_12_gram44_run32 : Option (Grid 12) := box30312_12_gram44_run32Rows.map Grid.ofRows
private theorem box30312_12_gram44_run32_eq : (box30312_12_gram44_run0.bind (run row30312Orientation.signs 25 0x9184917474929832743242313120321082ba81bab8a943a8b276317672a5a295a975a39243929382937276b1a4b14271a761)) = box30312_12_gram44_run32 := by decide +kernel

private theorem box30312_12_gram44_run : box30312_12_gram43_left.bind (run row30312Orientation.signs 57 0x9184917474929832743242313120321082ba81bab8a943a8b276317672a5a295a975a39243929382937276b1a4b14271a76198413120321082ba81bab8a9b4a9a49882a6b276317672a5a2957195a97598a481947492637276b1a491ba61a7613120321093b731b797b5a1b591b5b195b165) = box30312_12_gram44_run32 :=
  run_from_eq row30312Orientation.signs 32 25 0x9184917474929832743242313120321082ba81bab8a943a8b276317672a5a295a975a39243929382937276b1a4b14271a76198413120321082ba81bab8a9b4a9a49882a6b276317672a5a2957195a97598a481947492637276b1a491ba61a7613120321093b731b797b5a1b591b5b195b165 box30312_12_gram44_run0_eq (box30312_12_gram44_run32_eq)

def box30312_12_gram44 : Tree 12 := .close 57 0x9184917474929832743242313120321082ba81bab8a943a8b276317672a5a295a975a39243929382937276b1a4b14271a76198413120321082ba81bab8a9b4a9a49882a6b276317672a5a2957195a97598a481947492637276b1a491ba61a7613120321093b731b797b5a1b591b5b195b165
private theorem box30312_12_gram44_checked : box30312_12_gram44.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box30312_12_gram44_run (by decide +kernel)

private def box30312_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram43_right.bind (run row30312Orientation.signs 10 0x3270749270324271327074927032702197b5b195))).map Grid.toRows)
private def box30312_12_gram45_run0 : Option (Grid 12) := box30312_12_gram45_run0Rows.map Grid.ofRows
private theorem box30312_12_gram45_run0_eq : (box30312_12_gram43_right.bind (run row30312Orientation.signs 10 0x3270749270324271327074927032702197b5b195)) = box30312_12_gram45_run0 := by decide +kernel

private theorem box30312_12_gram45_run : box30312_12_gram43_right.bind (run row30312Orientation.signs 10 0x3270749270324271327074927032702197b5b195) = box30312_12_gram45_run0 :=
  box30312_12_gram45_run0_eq

private def box30312_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram45_run0 0 0 5 6 (95390712728677) false).map Grid.toRows)
private def box30312_12_gram45_left : Option (Grid 12) := box30312_12_gram45_leftRows.map Grid.ofRows
private theorem box30312_12_gram45_left_eq : splitChild? row30312Orientation.signs box30312_12_gram45_run0 0 0 5 6 (95390712728677) false = box30312_12_gram45_left := by decide +kernel

private def box30312_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram45_run0 0 0 5 6 (95390712728677) true).map Grid.toRows)
private def box30312_12_gram45_right : Option (Grid 12) := box30312_12_gram45_rightRows.map Grid.ofRows
private theorem box30312_12_gram45_right_eq : splitChild? row30312Orientation.signs box30312_12_gram45_run0 0 0 5 6 (95390712728677) true = box30312_12_gram45_right := by decide +kernel

private def box30312_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram45_left.bind (run row30312Orientation.signs 32 0x74324271321043a8a3847492a39293727432a47142713120321043a87492a3929372437231727432a47142713120321043a831767492a392937263724372a47142713120321093b731767492637276b14271312072a5a975a765a265b165a165716521656152))).map Grid.toRows)
private def box30312_12_gram46_run0 : Option (Grid 12) := box30312_12_gram46_run0Rows.map Grid.ofRows
private theorem box30312_12_gram46_run0_eq : (box30312_12_gram45_left.bind (run row30312Orientation.signs 32 0x74324271321043a8a3847492a39293727432a47142713120321043a87492a3929372437231727432a47142713120321043a831767492a392937263724372a47142713120321093b731767492637276b14271312072a5a975a765a265b165a165716521656152)) = box30312_12_gram46_run0 := by decide +kernel

private def box30312_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram46_run0.bind (run row30312Orientation.signs 19 0x74324271321043a8a3847492a39293727432a47142713120321043a87492a392937243723172))).map Grid.toRows)
private def box30312_12_gram46_run32 : Option (Grid 12) := box30312_12_gram46_run32Rows.map Grid.ofRows
private theorem box30312_12_gram46_run32_eq : (box30312_12_gram46_run0.bind (run row30312Orientation.signs 19 0x74324271321043a8a3847492a39293727432a47142713120321043a87492a392937243723172)) = box30312_12_gram46_run32 := by decide +kernel

private theorem box30312_12_gram46_run : box30312_12_gram45_left.bind (run row30312Orientation.signs 51 0x74324271321043a8a3847492a39293727432a47142713120321043a87492a3929372437231727432a47142713120321043a831767492a392937263724372a47142713120321093b731767492637276b14271312072a5a975a765a265b165a165716521656152) = box30312_12_gram46_run32 :=
  run_from_eq row30312Orientation.signs 32 19 0x74324271321043a8a3847492a39293727432a47142713120321043a87492a3929372437231727432a47142713120321043a831767492a392937263724372a47142713120321093b731767492637276b14271312072a5a975a765a265b165a165716521656152 box30312_12_gram46_run0_eq (box30312_12_gram46_run32_eq)

def box30312_12_gram46 : Tree 12 := .close 51 0x74324271321043a8a3847492a39293727432a47142713120321043a87492a3929372437231727432a47142713120321043a831767492a392937263724372a47142713120321093b731767492637276b14271312072a5a975a765a265b165a165716521656152
private theorem box30312_12_gram46_checked : box30312_12_gram46.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box30312_12_gram46_run (by decide +kernel)

private def box30312_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram45_right.bind (run row30312Orientation.signs 32 0x87428732427182313120321082ba81bab8a9b276317698a48194749263727652a4914271ba61975182a692a572a5a975a1759175a765a265b165a1657165216561527651))).map Grid.toRows)
private def box30312_12_gram47_run0 : Option (Grid 12) := box30312_12_gram47_run0Rows.map Grid.ofRows
private theorem box30312_12_gram47_run0_eq : (box30312_12_gram45_right.bind (run row30312Orientation.signs 32 0x87428732427182313120321082ba81bab8a9b276317698a48194749263727652a4914271ba61975182a692a572a5a975a1759175a765a265b165a1657165216561527651)) = box30312_12_gram47_run0 := by decide +kernel

private def box30312_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram47_run0.bind (run row30312Orientation.signs 2 0x87428732))).map Grid.toRows)
private def box30312_12_gram47_run32 : Option (Grid 12) := box30312_12_gram47_run32Rows.map Grid.ofRows
private theorem box30312_12_gram47_run32_eq : (box30312_12_gram47_run0.bind (run row30312Orientation.signs 2 0x87428732)) = box30312_12_gram47_run32 := by decide +kernel

private theorem box30312_12_gram47_run : box30312_12_gram45_right.bind (run row30312Orientation.signs 34 0x87428732427182313120321082ba81bab8a9b276317698a48194749263727652a4914271ba61975182a692a572a5a975a1759175a765a265b165a1657165216561527651) = box30312_12_gram47_run32 :=
  run_from_eq row30312Orientation.signs 32 2 0x87428732427182313120321082ba81bab8a9b276317698a48194749263727652a4914271ba61975182a692a572a5a975a1759175a765a265b165a1657165216561527651 box30312_12_gram47_run0_eq (box30312_12_gram47_run32_eq)

def box30312_12_gram47 : Tree 12 := .close 34 0x87428732427182313120321082ba81bab8a9b276317698a48194749263727652a4914271ba61975182a692a572a5a975a1759175a765a265b165a1657165216561527651
private theorem box30312_12_gram47_checked : box30312_12_gram47.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box30312_12_gram47_run (by decide +kernel)

def box30312_12_gram45 : Tree 12 := .split 10 0x3270749270324271327074927032702197b5b195 5 6 (95390712728677) box30312_12_gram46 box30312_12_gram47
private theorem box30312_12_gram45_checked : box30312_12_gram45.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram43_right = true :=
  Tree.checkToFrom_split_eq box30312_12_gram45_run box30312_12_gram45_left_eq box30312_12_gram45_right_eq box30312_12_gram46_checked box30312_12_gram47_checked

def box30312_12_gram43 : Tree 12 := .split 20 0xb372427131204251327074b986a9b4a9b2a972a5a9759672ba61a7617651a265b165716521656152 5 11 (-92043203024182) box30312_12_gram44 box30312_12_gram45
private theorem box30312_12_gram43_checked : box30312_12_gram43.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram42_left = true :=
  Tree.checkToFrom_split_eq box30312_12_gram43_run box30312_12_gram43_left_eq box30312_12_gram43_right_eq box30312_12_gram44_checked box30312_12_gram45_checked

private def box30312_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram42_right.bind (run row30312Orientation.signs 4 0x652121a66175a265))).map Grid.toRows)
private def box30312_12_gram48_run0 : Option (Grid 12) := box30312_12_gram48_run0Rows.map Grid.ofRows
private theorem box30312_12_gram48_run0_eq : (box30312_12_gram42_right.bind (run row30312Orientation.signs 4 0x652121a66175a265)) = box30312_12_gram48_run0 := by decide +kernel

private theorem box30312_12_gram48_run : box30312_12_gram42_right.bind (run row30312Orientation.signs 4 0x652121a66175a265) = box30312_12_gram48_run0 :=
  box30312_12_gram48_run0_eq

def box30312_12_gram48 : Tree 12 := .close 4 0x652121a66175a265
private theorem box30312_12_gram48_checked : box30312_12_gram48.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box30312_12_gram48_run (by decide +kernel)

def box30312_12_gram42 : Tree 12 := .split 1 0x6571 5 6 (108104364254397) box30312_12_gram43 box30312_12_gram48
private theorem box30312_12_gram42_checked : box30312_12_gram42.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box30312_12_gram42_run box30312_12_gram42_left_eq box30312_12_gram42_right_eq box30312_12_gram43_checked box30312_12_gram48_checked

def box30312_12_gram36 : Tree 12 := .split 1 0xb195 1 6 (20405712906557) box30312_12_gram37 box30312_12_gram42
private theorem box30312_12_gram36_checked : box30312_12_gram36.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box30312_12_gram36_run box30312_12_gram36_left_eq box30312_12_gram36_right_eq box30312_12_gram37_checked box30312_12_gram42_checked

private def box30312_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram35_right.bind (run row30312Orientation.signs 3 0x97b5b59797b5))).map Grid.toRows)
private def box30312_12_gram49_run0 : Option (Grid 12) := box30312_12_gram49_run0Rows.map Grid.ofRows
private theorem box30312_12_gram49_run0_eq : (box30312_12_gram35_right.bind (run row30312Orientation.signs 3 0x97b5b59797b5)) = box30312_12_gram49_run0 := by decide +kernel

private theorem box30312_12_gram49_run : box30312_12_gram35_right.bind (run row30312Orientation.signs 3 0x97b5b59797b5) = box30312_12_gram49_run0 :=
  box30312_12_gram49_run0_eq

def box30312_12_gram49 : Tree 12 := .close 3 0x97b5b59797b5
private theorem box30312_12_gram49_checked : box30312_12_gram49.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box30312_12_gram49_run (by decide +kernel)

def box30312_12_gram35 : Tree 12 := .split 1 0x6175 5 11 (-70224855844274) box30312_12_gram36 box30312_12_gram49
theorem box30312_12_gram35_checked : box30312_12_gram35.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box30312_12_gram35_run box30312_12_gram35_left_eq box30312_12_gram35_right_eq box30312_12_gram36_checked box30312_12_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
