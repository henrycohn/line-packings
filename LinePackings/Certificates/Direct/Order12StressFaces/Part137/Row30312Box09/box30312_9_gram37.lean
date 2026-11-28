module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box09.Bounds

/-! # Gram checks for row 30312 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram13_right.bind (run row30312Orientation.signs 1 0x6175))).map Grid.toRows)
private def box30312_9_gram37_run0 : Option (Grid 12) := box30312_9_gram37_run0Rows.map Grid.ofRows
private theorem box30312_9_gram37_run0_eq : (box30312_9_gram13_right.bind (run row30312Orientation.signs 1 0x6175)) = box30312_9_gram37_run0 := by decide +kernel

private theorem box30312_9_gram37_run : box30312_9_gram13_right.bind (run row30312Orientation.signs 1 0x6175) = box30312_9_gram37_run0 :=
  box30312_9_gram37_run0_eq

private def box30312_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram37_run0 0 0 5 11 (-68453218315524) false).map Grid.toRows)
private def box30312_9_gram37_left : Option (Grid 12) := box30312_9_gram37_leftRows.map Grid.ofRows
private theorem box30312_9_gram37_left_eq : splitChild? row30312Orientation.signs box30312_9_gram37_run0 0 0 5 11 (-68453218315524) false = box30312_9_gram37_left := by decide +kernel

private def box30312_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram37_run0 0 0 5 11 (-68453218315524) true).map Grid.toRows)
private def box30312_9_gram37_right : Option (Grid 12) := box30312_9_gram37_rightRows.map Grid.ofRows
private theorem box30312_9_gram37_right_eq : splitChild? row30312Orientation.signs box30312_9_gram37_run0 0 0 5 11 (-68453218315524) true = box30312_9_gram37_right := by decide +kernel

private def box30312_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram37_left.bind (run row30312Orientation.signs 1 0xb195))).map Grid.toRows)
private def box30312_9_gram38_run0 : Option (Grid 12) := box30312_9_gram38_run0Rows.map Grid.ofRows
private theorem box30312_9_gram38_run0_eq : (box30312_9_gram37_left.bind (run row30312Orientation.signs 1 0xb195)) = box30312_9_gram38_run0 := by decide +kernel

private theorem box30312_9_gram38_run : box30312_9_gram37_left.bind (run row30312Orientation.signs 1 0xb195) = box30312_9_gram38_run0 :=
  box30312_9_gram38_run0_eq

private def box30312_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram38_run0 0 0 1 6 (18027877304525) false).map Grid.toRows)
private def box30312_9_gram38_left : Option (Grid 12) := box30312_9_gram38_leftRows.map Grid.ofRows
private theorem box30312_9_gram38_left_eq : splitChild? row30312Orientation.signs box30312_9_gram38_run0 0 0 1 6 (18027877304525) false = box30312_9_gram38_left := by decide +kernel

private def box30312_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram38_run0 0 0 1 6 (18027877304525) true).map Grid.toRows)
private def box30312_9_gram38_right : Option (Grid 12) := box30312_9_gram38_rightRows.map Grid.ofRows
private theorem box30312_9_gram38_right_eq : splitChild? row30312Orientation.signs box30312_9_gram38_run0 0 0 1 6 (18027877304525) true = box30312_9_gram38_right := by decide +kernel

private def box30312_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram38_left.bind (run row30312Orientation.signs 29 0x6571b5613270b1a972a5a9759175a265b16571657062605276b16571ba61a761506174514295716560725491657172a59175b16571656571a761))).map Grid.toRows)
private def box30312_9_gram39_run0 : Option (Grid 12) := box30312_9_gram39_run0Rows.map Grid.ofRows
private theorem box30312_9_gram39_run0_eq : (box30312_9_gram38_left.bind (run row30312Orientation.signs 29 0x6571b5613270b1a972a5a9759175a265b16571657062605276b16571ba61a761506174514295716560725491657172a59175b16571656571a761)) = box30312_9_gram39_run0 := by decide +kernel

private theorem box30312_9_gram39_run : box30312_9_gram38_left.bind (run row30312Orientation.signs 29 0x6571b5613270b1a972a5a9759175a265b16571657062605276b16571ba61a761506174514295716560725491657172a59175b16571656571a761) = box30312_9_gram39_run0 :=
  box30312_9_gram39_run0_eq

private def box30312_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram39_run0 0 0 5 11 (-90109653532404) false).map Grid.toRows)
private def box30312_9_gram39_left : Option (Grid 12) := box30312_9_gram39_leftRows.map Grid.ofRows
private theorem box30312_9_gram39_left_eq : splitChild? row30312Orientation.signs box30312_9_gram39_run0 0 0 5 11 (-90109653532404) false = box30312_9_gram39_left := by decide +kernel

private def box30312_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram39_run0 0 0 5 11 (-90109653532404) true).map Grid.toRows)
private def box30312_9_gram39_right : Option (Grid 12) := box30312_9_gram39_rightRows.map Grid.ofRows
private theorem box30312_9_gram39_right_eq : splitChild? row30312Orientation.signs box30312_9_gram39_run0 0 0 5 11 (-90109653532404) true = box30312_9_gram39_right := by decide +kernel

private def box30312_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram39_left.bind (run row30312Orientation.signs 5 0x51b991b5b195b16565b1))).map Grid.toRows)
private def box30312_9_gram40_run0 : Option (Grid 12) := box30312_9_gram40_run0Rows.map Grid.ofRows
private theorem box30312_9_gram40_run0_eq : (box30312_9_gram39_left.bind (run row30312Orientation.signs 5 0x51b991b5b195b16565b1)) = box30312_9_gram40_run0 := by decide +kernel

private theorem box30312_9_gram40_run : box30312_9_gram39_left.bind (run row30312Orientation.signs 5 0x51b991b5b195b16565b1) = box30312_9_gram40_run0 :=
  box30312_9_gram40_run0_eq

def box30312_9_gram40 : Tree 12 := .close 5 0x51b991b5b195b16565b1
private theorem box30312_9_gram40_checked : box30312_9_gram40.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box30312_9_gram40_run (by decide +kernel)

private def box30312_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram39_right.bind (run row30312Orientation.signs 32 0x74324271749274324271749274324271863181bab8a943a898a481947492a392937263723210a498317698a46372a49131203210b2763176217672a5a295a975637276b14271ba61a76193b797b5a1b5b195))).map Grid.toRows)
private def box30312_9_gram41_run0 : Option (Grid 12) := box30312_9_gram41_run0Rows.map Grid.ofRows
private theorem box30312_9_gram41_run0_eq : (box30312_9_gram39_right.bind (run row30312Orientation.signs 32 0x74324271749274324271749274324271863181bab8a943a898a481947492a392937263723210a498317698a46372a49131203210b2763176217672a5a295a975637276b14271ba61a76193b797b5a1b5b195)) = box30312_9_gram41_run0 := by decide +kernel

private def box30312_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram41_run0.bind (run row30312Orientation.signs 9 0x743242717492743242717492743242718631))).map Grid.toRows)
private def box30312_9_gram41_run32 : Option (Grid 12) := box30312_9_gram41_run32Rows.map Grid.ofRows
private theorem box30312_9_gram41_run32_eq : (box30312_9_gram41_run0.bind (run row30312Orientation.signs 9 0x743242717492743242717492743242718631)) = box30312_9_gram41_run32 := by decide +kernel

private theorem box30312_9_gram41_run : box30312_9_gram39_right.bind (run row30312Orientation.signs 41 0x74324271749274324271749274324271863181bab8a943a898a481947492a392937263723210a498317698a46372a49131203210b2763176217672a5a295a975637276b14271ba61a76193b797b5a1b5b195) = box30312_9_gram41_run32 :=
  run_from_eq row30312Orientation.signs 32 9 0x74324271749274324271749274324271863181bab8a943a898a481947492a392937263723210a498317698a46372a49131203210b2763176217672a5a295a975637276b14271ba61a76193b797b5a1b5b195 box30312_9_gram41_run0_eq (box30312_9_gram41_run32_eq)

private def box30312_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram41_run32 0 0 5 6 (97695774043708) false).map Grid.toRows)
private def box30312_9_gram41_left : Option (Grid 12) := box30312_9_gram41_leftRows.map Grid.ofRows
private theorem box30312_9_gram41_left_eq : splitChild? row30312Orientation.signs box30312_9_gram41_run32 0 0 5 6 (97695774043708) false = box30312_9_gram41_left := by decide +kernel

private def box30312_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram41_run32 0 0 5 6 (97695774043708) true).map Grid.toRows)
private def box30312_9_gram41_right : Option (Grid 12) := box30312_9_gram41_rightRows.map Grid.ofRows
private theorem box30312_9_gram41_right_eq : splitChild? row30312Orientation.signs box30312_9_gram41_run32 0 0 5 6 (97695774043708) true = box30312_9_gram41_right := by decide +kernel

private def box30312_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram41_left.bind (run row30312Orientation.signs 32 0x719491847492983274324271321082ba81bab8a943a882a6b2763176b853a392b37293726372743276b1a4914271ba61b3619841312085ba81bab8a985a6537672a5a9759175a765a265b165a16571652165))).map Grid.toRows)
private def box30312_9_gram42_run0 : Option (Grid 12) := box30312_9_gram42_run0Rows.map Grid.ofRows
private theorem box30312_9_gram42_run0_eq : (box30312_9_gram41_left.bind (run row30312Orientation.signs 32 0x719491847492983274324271321082ba81bab8a943a882a6b2763176b853a392b37293726372743276b1a4914271ba61b3619841312085ba81bab8a985a6537672a5a9759175a765a265b165a16571652165)) = box30312_9_gram42_run0 := by decide +kernel

private def box30312_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram42_run0.bind (run row30312Orientation.signs 9 0x719491847492983274324271321082ba81ba))).map Grid.toRows)
private def box30312_9_gram42_run32 : Option (Grid 12) := box30312_9_gram42_run32Rows.map Grid.ofRows
private theorem box30312_9_gram42_run32_eq : (box30312_9_gram42_run0.bind (run row30312Orientation.signs 9 0x719491847492983274324271321082ba81ba)) = box30312_9_gram42_run32 := by decide +kernel

private theorem box30312_9_gram42_run : box30312_9_gram41_left.bind (run row30312Orientation.signs 41 0x719491847492983274324271321082ba81bab8a943a882a6b2763176b853a392b37293726372743276b1a4914271ba61b3619841312085ba81bab8a985a6537672a5a9759175a765a265b165a16571652165) = box30312_9_gram42_run32 :=
  run_from_eq row30312Orientation.signs 32 9 0x719491847492983274324271321082ba81bab8a943a882a6b2763176b853a392b37293726372743276b1a4914271ba61b3619841312085ba81bab8a985a6537672a5a9759175a765a265b165a16571652165 box30312_9_gram42_run0_eq (box30312_9_gram42_run32_eq)

def box30312_9_gram42 : Tree 12 := .close 41 0x719491847492983274324271321082ba81bab8a943a882a6b2763176b853a392b37293726372743276b1a4914271ba61b3619841312085ba81bab8a985a6537672a5a9759175a765a265b165a16571652165
private theorem box30312_9_gram42_checked : box30312_9_gram42.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box30312_9_gram42_run (by decide +kernel)

private def box30312_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram41_right.bind (run row30312Orientation.signs 20 0x8742873274327491427182313120321082a681a63176217672a591756175a765a265716563727651))).map Grid.toRows)
private def box30312_9_gram43_run0 : Option (Grid 12) := box30312_9_gram43_run0Rows.map Grid.ofRows
private theorem box30312_9_gram43_run0_eq : (box30312_9_gram41_right.bind (run row30312Orientation.signs 20 0x8742873274327491427182313120321082a681a63176217672a591756175a765a265716563727651)) = box30312_9_gram43_run0 := by decide +kernel

private theorem box30312_9_gram43_run : box30312_9_gram41_right.bind (run row30312Orientation.signs 20 0x8742873274327491427182313120321082a681a63176217672a591756175a765a265716563727651) = box30312_9_gram43_run0 :=
  box30312_9_gram43_run0_eq

def box30312_9_gram43 : Tree 12 := .close 20 0x8742873274327491427182313120321082a681a63176217672a591756175a765a265716563727651
private theorem box30312_9_gram43_checked : box30312_9_gram43.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box30312_9_gram43_run (by decide +kernel)

def box30312_9_gram41 : Tree 12 := .split 41 0x74324271749274324271749274324271863181bab8a943a898a481947492a392937263723210a498317698a46372a49131203210b2763176217672a5a295a975637276b14271ba61a76193b797b5a1b5b195 5 6 (97695774043708) box30312_9_gram42 box30312_9_gram43
private theorem box30312_9_gram41_checked : box30312_9_gram41.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram39_right = true :=
  Tree.checkToFrom_split_eq box30312_9_gram41_run box30312_9_gram41_left_eq box30312_9_gram41_right_eq box30312_9_gram42_checked box30312_9_gram43_checked

def box30312_9_gram39 : Tree 12 := .split 29 0x6571b5613270b1a972a5a9759175a265b16571657062605276b16571ba61a761506174514295716560725491657172a59175b16571656571a761 5 11 (-90109653532404) box30312_9_gram40 box30312_9_gram41
private theorem box30312_9_gram39_checked : box30312_9_gram39.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box30312_9_gram39_run box30312_9_gram39_left_eq box30312_9_gram39_right_eq box30312_9_gram40_checked box30312_9_gram41_checked

private def box30312_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram38_right.bind (run row30312Orientation.signs 1 0x6571))).map Grid.toRows)
private def box30312_9_gram44_run0 : Option (Grid 12) := box30312_9_gram44_run0Rows.map Grid.ofRows
private theorem box30312_9_gram44_run0_eq : (box30312_9_gram38_right.bind (run row30312Orientation.signs 1 0x6571)) = box30312_9_gram44_run0 := by decide +kernel

private theorem box30312_9_gram44_run : box30312_9_gram38_right.bind (run row30312Orientation.signs 1 0x6571) = box30312_9_gram44_run0 :=
  box30312_9_gram44_run0_eq

private def box30312_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram44_run0 0 0 5 6 (109191657455080) false).map Grid.toRows)
private def box30312_9_gram44_left : Option (Grid 12) := box30312_9_gram44_leftRows.map Grid.ofRows
private theorem box30312_9_gram44_left_eq : splitChild? row30312Orientation.signs box30312_9_gram44_run0 0 0 5 6 (109191657455080) false = box30312_9_gram44_left := by decide +kernel

private def box30312_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram44_run0 0 0 5 6 (109191657455080) true).map Grid.toRows)
private def box30312_9_gram44_right : Option (Grid 12) := box30312_9_gram44_rightRows.map Grid.ofRows
private theorem box30312_9_gram44_right_eq : splitChild? row30312Orientation.signs box30312_9_gram44_run0 0 0 5 6 (109191657455080) true = box30312_9_gram44_right := by decide +kernel

private def box30312_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram44_left.bind (run row30312Orientation.signs 20 0x32703120b37270327021327086a9b2a972a5429596a15491ba61a7619175a265b165716521656152))).map Grid.toRows)
private def box30312_9_gram45_run0 : Option (Grid 12) := box30312_9_gram45_run0Rows.map Grid.ofRows
private theorem box30312_9_gram45_run0_eq : (box30312_9_gram44_left.bind (run row30312Orientation.signs 20 0x32703120b37270327021327086a9b2a972a5429596a15491ba61a7619175a265b165716521656152)) = box30312_9_gram45_run0 := by decide +kernel

private theorem box30312_9_gram45_run : box30312_9_gram44_left.bind (run row30312Orientation.signs 20 0x32703120b37270327021327086a9b2a972a5429596a15491ba61a7619175a265b165716521656152) = box30312_9_gram45_run0 :=
  box30312_9_gram45_run0_eq

private def box30312_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram45_run0 0 0 5 11 (-91021124042329) false).map Grid.toRows)
private def box30312_9_gram45_left : Option (Grid 12) := box30312_9_gram45_leftRows.map Grid.ofRows
private theorem box30312_9_gram45_left_eq : splitChild? row30312Orientation.signs box30312_9_gram45_run0 0 0 5 11 (-91021124042329) false = box30312_9_gram45_left := by decide +kernel

private def box30312_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram45_run0 0 0 5 11 (-91021124042329) true).map Grid.toRows)
private def box30312_9_gram45_right : Option (Grid 12) := box30312_9_gram45_rightRows.map Grid.ofRows
private theorem box30312_9_gram45_right_eq : splitChild? row30312Orientation.signs box30312_9_gram45_run0 0 0 5 11 (-91021124042329) true = box30312_9_gram45_right := by decide +kernel

private def box30312_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram45_left.bind (run row30312Orientation.signs 32 0x91849872873282313120321082ba81bab8a982a982a6b2763176a2957195a975a265216598a48194637276b165b1a491ba613120321031b797b5a1b591b5b195b165))).map Grid.toRows)
private def box30312_9_gram46_run0 : Option (Grid 12) := box30312_9_gram46_run0Rows.map Grid.ofRows
private theorem box30312_9_gram46_run0_eq : (box30312_9_gram45_left.bind (run row30312Orientation.signs 32 0x91849872873282313120321082ba81bab8a982a982a6b2763176a2957195a975a265216598a48194637276b165b1a491ba613120321031b797b5a1b591b5b195b165)) = box30312_9_gram46_run0 := by decide +kernel

private def box30312_9_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram46_run0.bind (run row30312Orientation.signs 1 0x9184))).map Grid.toRows)
private def box30312_9_gram46_run32 : Option (Grid 12) := box30312_9_gram46_run32Rows.map Grid.ofRows
private theorem box30312_9_gram46_run32_eq : (box30312_9_gram46_run0.bind (run row30312Orientation.signs 1 0x9184)) = box30312_9_gram46_run32 := by decide +kernel

private theorem box30312_9_gram46_run : box30312_9_gram45_left.bind (run row30312Orientation.signs 33 0x91849872873282313120321082ba81bab8a982a982a6b2763176a2957195a975a265216598a48194637276b165b1a491ba613120321031b797b5a1b591b5b195b165) = box30312_9_gram46_run32 :=
  run_from_eq row30312Orientation.signs 32 1 0x91849872873282313120321082ba81bab8a982a982a6b2763176a2957195a975a265216598a48194637276b165b1a491ba613120321031b797b5a1b591b5b195b165 box30312_9_gram46_run0_eq (box30312_9_gram46_run32_eq)

def box30312_9_gram46 : Tree 12 := .close 33 0x91849872873282313120321082ba81bab8a982a982a6b2763176a2957195a975a265216598a48194637276b165b1a491ba613120321031b797b5a1b591b5b195b165
private theorem box30312_9_gram46_checked : box30312_9_gram46.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram45_left = true :=
  Tree.checkToFrom_close_eq box30312_9_gram46_run (by decide +kernel)

private def box30312_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram45_right.bind (run row30312Orientation.signs 32 0x637231723120321031723120321031723120321081bab8a998a4a4923172427131203210a49881947492317242713120321098a47492317231203210317663724271312032103176a9757492637276b14271ba6174b997b5a1b5b195))).map Grid.toRows)
private def box30312_9_gram47_run0 : Option (Grid 12) := box30312_9_gram47_run0Rows.map Grid.ofRows
private theorem box30312_9_gram47_run0_eq : (box30312_9_gram45_right.bind (run row30312Orientation.signs 32 0x637231723120321031723120321031723120321081bab8a998a4a4923172427131203210a49881947492317242713120321098a47492317231203210317663724271312032103176a9757492637276b14271ba6174b997b5a1b5b195)) = box30312_9_gram47_run0 := by decide +kernel

private def box30312_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram47_run0.bind (run row30312Orientation.signs 14 0x637231723120321031723120321031723120321081bab8a998a4a492))).map Grid.toRows)
private def box30312_9_gram47_run32 : Option (Grid 12) := box30312_9_gram47_run32Rows.map Grid.ofRows
private theorem box30312_9_gram47_run32_eq : (box30312_9_gram47_run0.bind (run row30312Orientation.signs 14 0x637231723120321031723120321031723120321081bab8a998a4a492)) = box30312_9_gram47_run32 := by decide +kernel

private theorem box30312_9_gram47_run : box30312_9_gram45_right.bind (run row30312Orientation.signs 46 0x637231723120321031723120321031723120321081bab8a998a4a4923172427131203210a49881947492317242713120321098a47492317231203210317663724271312032103176a9757492637276b14271ba6174b997b5a1b5b195) = box30312_9_gram47_run32 :=
  run_from_eq row30312Orientation.signs 32 14 0x637231723120321031723120321031723120321081bab8a998a4a4923172427131203210a49881947492317242713120321098a47492317231203210317663724271312032103176a9757492637276b14271ba6174b997b5a1b5b195 box30312_9_gram47_run0_eq (box30312_9_gram47_run32_eq)

private def box30312_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram47_run32 0 0 5 6 (95760959895245) false).map Grid.toRows)
private def box30312_9_gram47_left : Option (Grid 12) := box30312_9_gram47_leftRows.map Grid.ofRows
private theorem box30312_9_gram47_left_eq : splitChild? row30312Orientation.signs box30312_9_gram47_run32 0 0 5 6 (95760959895245) false = box30312_9_gram47_left := by decide +kernel

private def box30312_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram47_run32 0 0 5 6 (95760959895245) true).map Grid.toRows)
private def box30312_9_gram47_right : Option (Grid 12) := box30312_9_gram47_rightRows.map Grid.ofRows
private theorem box30312_9_gram47_right_eq : splitChild? row30312Orientation.signs box30312_9_gram47_run32 0 0 5 6 (95760959895245) true = box30312_9_gram47_right := by decide +kernel

private def box30312_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram47_left.bind (run row30312Orientation.signs 18 0x7432321043a8a4927492a39243929372317242713120321072a5a975a765a26571652165))).map Grid.toRows)
private def box30312_9_gram48_run0 : Option (Grid 12) := box30312_9_gram48_run0Rows.map Grid.ofRows
private theorem box30312_9_gram48_run0_eq : (box30312_9_gram47_left.bind (run row30312Orientation.signs 18 0x7432321043a8a4927492a39243929372317242713120321072a5a975a765a26571652165)) = box30312_9_gram48_run0 := by decide +kernel

private theorem box30312_9_gram48_run : box30312_9_gram47_left.bind (run row30312Orientation.signs 18 0x7432321043a8a4927492a39243929372317242713120321072a5a975a765a26571652165) = box30312_9_gram48_run0 :=
  box30312_9_gram48_run0_eq

def box30312_9_gram48 : Tree 12 := .close 18 0x7432321043a8a4927492a39243929372317242713120321072a5a975a765a26571652165
private theorem box30312_9_gram48_checked : box30312_9_gram48.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box30312_9_gram48_run (by decide +kernel)

private def box30312_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram47_right.bind (run row30312Orientation.signs 21 0x91849872817287329751321082a621a692a572a5a9759175a765a265a165716531726152863131203210))).map Grid.toRows)
private def box30312_9_gram49_run0 : Option (Grid 12) := box30312_9_gram49_run0Rows.map Grid.ofRows
private theorem box30312_9_gram49_run0_eq : (box30312_9_gram47_right.bind (run row30312Orientation.signs 21 0x91849872817287329751321082a621a692a572a5a9759175a765a265a165716531726152863131203210)) = box30312_9_gram49_run0 := by decide +kernel

private theorem box30312_9_gram49_run : box30312_9_gram47_right.bind (run row30312Orientation.signs 21 0x91849872817287329751321082a621a692a572a5a9759175a765a265a165716531726152863131203210) = box30312_9_gram49_run0 :=
  box30312_9_gram49_run0_eq

def box30312_9_gram49 : Tree 12 := .close 21 0x91849872817287329751321082a621a692a572a5a9759175a765a265a165716531726152863131203210
private theorem box30312_9_gram49_checked : box30312_9_gram49.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box30312_9_gram49_run (by decide +kernel)

def box30312_9_gram47 : Tree 12 := .split 46 0x637231723120321031723120321031723120321081bab8a998a4a4923172427131203210a49881947492317242713120321098a47492317231203210317663724271312032103176a9757492637276b14271ba6174b997b5a1b5b195 5 6 (95760959895245) box30312_9_gram48 box30312_9_gram49
private theorem box30312_9_gram47_checked : box30312_9_gram47.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram45_right = true :=
  Tree.checkToFrom_split_eq box30312_9_gram47_run box30312_9_gram47_left_eq box30312_9_gram47_right_eq box30312_9_gram48_checked box30312_9_gram49_checked

def box30312_9_gram45 : Tree 12 := .split 20 0x32703120b37270327021327086a9b2a972a5429596a15491ba61a7619175a265b165716521656152 5 11 (-91021124042329) box30312_9_gram46 box30312_9_gram47
private theorem box30312_9_gram45_checked : box30312_9_gram45.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box30312_9_gram45_run box30312_9_gram45_left_eq box30312_9_gram45_right_eq box30312_9_gram46_checked box30312_9_gram47_checked

private def box30312_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram44_right.bind (run row30312Orientation.signs 7 0x652121a6a295a9756175a765a265))).map Grid.toRows)
private def box30312_9_gram50_run0 : Option (Grid 12) := box30312_9_gram50_run0Rows.map Grid.ofRows
private theorem box30312_9_gram50_run0_eq : (box30312_9_gram44_right.bind (run row30312Orientation.signs 7 0x652121a6a295a9756175a765a265)) = box30312_9_gram50_run0 := by decide +kernel

private theorem box30312_9_gram50_run : box30312_9_gram44_right.bind (run row30312Orientation.signs 7 0x652121a6a295a9756175a765a265) = box30312_9_gram50_run0 :=
  box30312_9_gram50_run0_eq

def box30312_9_gram50 : Tree 12 := .close 7 0x652121a6a295a9756175a765a265
private theorem box30312_9_gram50_checked : box30312_9_gram50.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box30312_9_gram50_run (by decide +kernel)

def box30312_9_gram44 : Tree 12 := .split 1 0x6571 5 6 (109191657455080) box30312_9_gram45 box30312_9_gram50
private theorem box30312_9_gram44_checked : box30312_9_gram44.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram38_right = true :=
  Tree.checkToFrom_split_eq box30312_9_gram44_run box30312_9_gram44_left_eq box30312_9_gram44_right_eq box30312_9_gram45_checked box30312_9_gram50_checked

def box30312_9_gram38 : Tree 12 := .split 1 0xb195 1 6 (18027877304525) box30312_9_gram39 box30312_9_gram44
private theorem box30312_9_gram38_checked : box30312_9_gram38.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box30312_9_gram38_run box30312_9_gram38_left_eq box30312_9_gram38_right_eq box30312_9_gram39_checked box30312_9_gram44_checked

private def box30312_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram37_right.bind (run row30312Orientation.signs 5 0x97b5b59797b5b59797b5))).map Grid.toRows)
private def box30312_9_gram51_run0 : Option (Grid 12) := box30312_9_gram51_run0Rows.map Grid.ofRows
private theorem box30312_9_gram51_run0_eq : (box30312_9_gram37_right.bind (run row30312Orientation.signs 5 0x97b5b59797b5b59797b5)) = box30312_9_gram51_run0 := by decide +kernel

private theorem box30312_9_gram51_run : box30312_9_gram37_right.bind (run row30312Orientation.signs 5 0x97b5b59797b5b59797b5) = box30312_9_gram51_run0 :=
  box30312_9_gram51_run0_eq

def box30312_9_gram51 : Tree 12 := .close 5 0x97b5b59797b5b59797b5
private theorem box30312_9_gram51_checked : box30312_9_gram51.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box30312_9_gram51_run (by decide +kernel)

def box30312_9_gram37 : Tree 12 := .split 1 0x6175 5 11 (-68453218315524) box30312_9_gram38 box30312_9_gram51
theorem box30312_9_gram37_checked : box30312_9_gram37.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box30312_9_gram37_run box30312_9_gram37_left_eq box30312_9_gram37_right_eq box30312_9_gram38_checked box30312_9_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
