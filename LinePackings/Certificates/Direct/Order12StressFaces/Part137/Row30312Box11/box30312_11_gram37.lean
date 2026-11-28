module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box11.Bounds

/-! # Gram checks for row 30312 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram11_right.bind (run row30312Orientation.signs 1 0x6175))).map Grid.toRows)
private def box30312_11_gram37_run0 : Option (Grid 12) := box30312_11_gram37_run0Rows.map Grid.ofRows
private theorem box30312_11_gram37_run0_eq : (box30312_11_gram11_right.bind (run row30312Orientation.signs 1 0x6175)) = box30312_11_gram37_run0 := by decide +kernel

private theorem box30312_11_gram37_run : box30312_11_gram11_right.bind (run row30312Orientation.signs 1 0x6175) = box30312_11_gram37_run0 :=
  box30312_11_gram37_run0_eq

private def box30312_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram37_run0 0 0 5 11 (-69636031779209) false).map Grid.toRows)
private def box30312_11_gram37_left : Option (Grid 12) := box30312_11_gram37_leftRows.map Grid.ofRows
private theorem box30312_11_gram37_left_eq : splitChild? row30312Orientation.signs box30312_11_gram37_run0 0 0 5 11 (-69636031779209) false = box30312_11_gram37_left := by decide +kernel

private def box30312_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram37_run0 0 0 5 11 (-69636031779209) true).map Grid.toRows)
private def box30312_11_gram37_right : Option (Grid 12) := box30312_11_gram37_rightRows.map Grid.ofRows
private theorem box30312_11_gram37_right_eq : splitChild? row30312Orientation.signs box30312_11_gram37_run0 0 0 5 11 (-69636031779209) true = box30312_11_gram37_right := by decide +kernel

private def box30312_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram37_left.bind (run row30312Orientation.signs 1 0xb195))).map Grid.toRows)
private def box30312_11_gram38_run0 : Option (Grid 12) := box30312_11_gram38_run0Rows.map Grid.ofRows
private theorem box30312_11_gram38_run0_eq : (box30312_11_gram37_left.bind (run row30312Orientation.signs 1 0xb195)) = box30312_11_gram38_run0 := by decide +kernel

private theorem box30312_11_gram38_run : box30312_11_gram37_left.bind (run row30312Orientation.signs 1 0xb195) = box30312_11_gram38_run0 :=
  box30312_11_gram38_run0_eq

private def box30312_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram38_run0 0 0 1 6 (19558967186955) false).map Grid.toRows)
private def box30312_11_gram38_left : Option (Grid 12) := box30312_11_gram38_leftRows.map Grid.ofRows
private theorem box30312_11_gram38_left_eq : splitChild? row30312Orientation.signs box30312_11_gram38_run0 0 0 1 6 (19558967186955) false = box30312_11_gram38_left := by decide +kernel

private def box30312_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram38_run0 0 0 1 6 (19558967186955) true).map Grid.toRows)
private def box30312_11_gram38_right : Option (Grid 12) := box30312_11_gram38_rightRows.map Grid.ofRows
private theorem box30312_11_gram38_right_eq : splitChild? row30312Orientation.signs box30312_11_gram38_run0 0 0 1 6 (19558967186955) true = box30312_11_gram38_right := by decide +kernel

private def box30312_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram38_left.bind (run row30312Orientation.signs 24 0x327031202165706260526571506172a59175b165716560726571a76142513270b4a954a972a5a97571656571a7617651))).map Grid.toRows)
private def box30312_11_gram39_run0 : Option (Grid 12) := box30312_11_gram39_run0Rows.map Grid.ofRows
private theorem box30312_11_gram39_run0_eq : (box30312_11_gram38_left.bind (run row30312Orientation.signs 24 0x327031202165706260526571506172a59175b165716560726571a76142513270b4a954a972a5a97571656571a7617651)) = box30312_11_gram39_run0 := by decide +kernel

private theorem box30312_11_gram39_run : box30312_11_gram38_left.bind (run row30312Orientation.signs 24 0x327031202165706260526571506172a59175b165716560726571a76142513270b4a954a972a5a97571656571a7617651) = box30312_11_gram39_run0 :=
  box30312_11_gram39_run0_eq

private def box30312_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram39_run0 0 0 5 11 (-91370241284074) false).map Grid.toRows)
private def box30312_11_gram39_left : Option (Grid 12) := box30312_11_gram39_leftRows.map Grid.ofRows
private theorem box30312_11_gram39_left_eq : splitChild? row30312Orientation.signs box30312_11_gram39_run0 0 0 5 11 (-91370241284074) false = box30312_11_gram39_left := by decide +kernel

private def box30312_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram39_run0 0 0 5 11 (-91370241284074) true).map Grid.toRows)
private def box30312_11_gram39_right : Option (Grid 12) := box30312_11_gram39_rightRows.map Grid.ofRows
private theorem box30312_11_gram39_right_eq : splitChild? row30312Orientation.signs box30312_11_gram39_run0 0 0 5 11 (-91370241284074) true = box30312_11_gram39_right := by decide +kernel

private def box30312_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram39_left.bind (run row30312Orientation.signs 4 0x51b991b5b195b165))).map Grid.toRows)
private def box30312_11_gram40_run0 : Option (Grid 12) := box30312_11_gram40_run0Rows.map Grid.ofRows
private theorem box30312_11_gram40_run0_eq : (box30312_11_gram39_left.bind (run row30312Orientation.signs 4 0x51b991b5b195b165)) = box30312_11_gram40_run0 := by decide +kernel

private theorem box30312_11_gram40_run : box30312_11_gram39_left.bind (run row30312Orientation.signs 4 0x51b991b5b195b165) = box30312_11_gram40_run0 :=
  box30312_11_gram40_run0_eq

def box30312_11_gram40 : Tree 12 := .close 4 0x51b991b5b195b165
private theorem box30312_11_gram40_checked : box30312_11_gram40.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box30312_11_gram40_run (by decide +kernel)

private def box30312_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram39_right.bind (run row30312Orientation.signs 32 0x7432427174324271863143a87492a392937263723210317698a46372427131203210317681946372a4913210a498317672a5a295a97598a4637276b1ba61a76174b993b797b5a1b5b195))).map Grid.toRows)
private def box30312_11_gram41_run0 : Option (Grid 12) := box30312_11_gram41_run0Rows.map Grid.ofRows
private theorem box30312_11_gram41_run0_eq : (box30312_11_gram39_right.bind (run row30312Orientation.signs 32 0x7432427174324271863143a87492a392937263723210317698a46372427131203210317681946372a4913210a498317672a5a295a97598a4637276b1ba61a76174b993b797b5a1b5b195)) = box30312_11_gram41_run0 := by decide +kernel

private def box30312_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram41_run0.bind (run row30312Orientation.signs 5 0x74324271743242718631))).map Grid.toRows)
private def box30312_11_gram41_run32 : Option (Grid 12) := box30312_11_gram41_run32Rows.map Grid.ofRows
private theorem box30312_11_gram41_run32_eq : (box30312_11_gram41_run0.bind (run row30312Orientation.signs 5 0x74324271743242718631)) = box30312_11_gram41_run32 := by decide +kernel

private theorem box30312_11_gram41_run : box30312_11_gram39_right.bind (run row30312Orientation.signs 37 0x7432427174324271863143a87492a392937263723210317698a46372427131203210317681946372a4913210a498317672a5a295a97598a4637276b1ba61a76174b993b797b5a1b5b195) = box30312_11_gram41_run32 :=
  run_from_eq row30312Orientation.signs 32 5 0x7432427174324271863143a87492a392937263723210317698a46372427131203210317681946372a4913210a498317672a5a295a97598a4637276b1ba61a76174b993b797b5a1b5b195 box30312_11_gram41_run0_eq (box30312_11_gram41_run32_eq)

private def box30312_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram41_run32 0 0 5 6 (97140231805990) false).map Grid.toRows)
private def box30312_11_gram41_left : Option (Grid 12) := box30312_11_gram41_leftRows.map Grid.ofRows
private theorem box30312_11_gram41_left_eq : splitChild? row30312Orientation.signs box30312_11_gram41_run32 0 0 5 6 (97140231805990) false = box30312_11_gram41_left := by decide +kernel

private def box30312_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram41_run32 0 0 5 6 (97140231805990) true).map Grid.toRows)
private def box30312_11_gram41_right : Option (Grid 12) := box30312_11_gram41_rightRows.map Grid.ofRows
private theorem box30312_11_gram41_right_eq : splitChild? row30312Orientation.signs box30312_11_gram41_run32 0 0 5 6 (97140231805990) true = box30312_11_gram41_right := by decide +kernel

private def box30312_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram41_left.bind (run row30312Orientation.signs 32 0x918491749873874374929372437297428742934287327432427182ba81bab8a982a943a8a475a384a4934293a483b8537492a3924392b3729372874293427432a47142719841321085ba81bab8a943a885a682a65376b2763176a76598a47492a39293726372743276b1a49154914271ba61312072a5a9759175a765a265b165a16571652165))).map Grid.toRows)
private def box30312_11_gram42_run0 : Option (Grid 12) := box30312_11_gram42_run0Rows.map Grid.ofRows
private theorem box30312_11_gram42_run0_eq : (box30312_11_gram41_left.bind (run row30312Orientation.signs 32 0x918491749873874374929372437297428742934287327432427182ba81bab8a982a943a8a475a384a4934293a483b8537492a3924392b3729372874293427432a47142719841321085ba81bab8a943a885a682a65376b2763176a76598a47492a39293726372743276b1a49154914271ba61312072a5a9759175a765a265b165a16571652165)) = box30312_11_gram42_run0 := by decide +kernel

private def box30312_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram42_run0.bind (run row30312Orientation.signs 32 0x918491749873874374929372437297428742934287327432427182ba81bab8a982a943a8a475a384a4934293a483b8537492a3924392b3729372874293427432a47142719841))).map Grid.toRows)
private def box30312_11_gram42_run32 : Option (Grid 12) := box30312_11_gram42_run32Rows.map Grid.ofRows
private theorem box30312_11_gram42_run32_eq : (box30312_11_gram42_run0.bind (run row30312Orientation.signs 32 0x918491749873874374929372437297428742934287327432427182ba81bab8a982a943a8a475a384a4934293a483b8537492a3924392b3729372874293427432a47142719841)) = box30312_11_gram42_run32 := by decide +kernel

private def box30312_11_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram42_run32.bind (run row30312Orientation.signs 3 0x918491749873))).map Grid.toRows)
private def box30312_11_gram42_run64 : Option (Grid 12) := box30312_11_gram42_run64Rows.map Grid.ofRows
private theorem box30312_11_gram42_run64_eq : (box30312_11_gram42_run32.bind (run row30312Orientation.signs 3 0x918491749873)) = box30312_11_gram42_run64 := by decide +kernel

private theorem box30312_11_gram42_run : box30312_11_gram41_left.bind (run row30312Orientation.signs 67 0x918491749873874374929372437297428742934287327432427182ba81bab8a982a943a8a475a384a4934293a483b8537492a3924392b3729372874293427432a47142719841321085ba81bab8a943a885a682a65376b2763176a76598a47492a39293726372743276b1a49154914271ba61312072a5a9759175a765a265b165a16571652165) = box30312_11_gram42_run64 :=
  run_from_eq row30312Orientation.signs 32 35 0x918491749873874374929372437297428742934287327432427182ba81bab8a982a943a8a475a384a4934293a483b8537492a3924392b3729372874293427432a47142719841321085ba81bab8a943a885a682a65376b2763176a76598a47492a39293726372743276b1a49154914271ba61312072a5a9759175a765a265b165a16571652165 box30312_11_gram42_run0_eq (run_from_eq row30312Orientation.signs 32 3 0x918491749873874374929372437297428742934287327432427182ba81bab8a982a943a8a475a384a4934293a483b8537492a3924392b3729372874293427432a47142719841 box30312_11_gram42_run32_eq (box30312_11_gram42_run64_eq))

def box30312_11_gram42 : Tree 12 := .close 67 0x918491749873874374929372437297428742934287327432427182ba81bab8a982a943a8a475a384a4934293a483b8537492a3924392b3729372874293427432a47142719841321085ba81bab8a943a885a682a65376b2763176a76598a47492a39293726372743276b1a49154914271ba61312072a5a9759175a765a265b165a16571652165
private theorem box30312_11_gram42_checked : box30312_11_gram42.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box30312_11_gram42_run (by decide +kernel)

private def box30312_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram41_right.bind (run row30312Orientation.signs 29 0x87434382437287428732743274914391427182313120321082ba81bab8a982a6b2763176217672a5a295a97591756175a765a265716563727651))).map Grid.toRows)
private def box30312_11_gram43_run0 : Option (Grid 12) := box30312_11_gram43_run0Rows.map Grid.ofRows
private theorem box30312_11_gram43_run0_eq : (box30312_11_gram41_right.bind (run row30312Orientation.signs 29 0x87434382437287428732743274914391427182313120321082ba81bab8a982a6b2763176217672a5a295a97591756175a765a265716563727651)) = box30312_11_gram43_run0 := by decide +kernel

private theorem box30312_11_gram43_run : box30312_11_gram41_right.bind (run row30312Orientation.signs 29 0x87434382437287428732743274914391427182313120321082ba81bab8a982a6b2763176217672a5a295a97591756175a765a265716563727651) = box30312_11_gram43_run0 :=
  box30312_11_gram43_run0_eq

def box30312_11_gram43 : Tree 12 := .close 29 0x87434382437287428732743274914391427182313120321082ba81bab8a982a6b2763176217672a5a295a97591756175a765a265716563727651
private theorem box30312_11_gram43_checked : box30312_11_gram43.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box30312_11_gram43_run (by decide +kernel)

def box30312_11_gram41 : Tree 12 := .split 37 0x7432427174324271863143a87492a392937263723210317698a46372427131203210317681946372a4913210a498317672a5a295a97598a4637276b1ba61a76174b993b797b5a1b5b195 5 6 (97140231805990) box30312_11_gram42 box30312_11_gram43
private theorem box30312_11_gram41_checked : box30312_11_gram41.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box30312_11_gram41_run box30312_11_gram41_left_eq box30312_11_gram41_right_eq box30312_11_gram42_checked box30312_11_gram43_checked

def box30312_11_gram39 : Tree 12 := .split 24 0x327031202165706260526571506172a59175b165716560726571a76142513270b4a954a972a5a97571656571a7617651 5 11 (-91370241284074) box30312_11_gram40 box30312_11_gram41
private theorem box30312_11_gram39_checked : box30312_11_gram39.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box30312_11_gram39_run box30312_11_gram39_left_eq box30312_11_gram39_right_eq box30312_11_gram40_checked box30312_11_gram41_checked

private def box30312_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram38_right.bind (run row30312Orientation.signs 1 0x6571))).map Grid.toRows)
private def box30312_11_gram44_run0 : Option (Grid 12) := box30312_11_gram44_run0Rows.map Grid.ofRows
private theorem box30312_11_gram44_run0_eq : (box30312_11_gram38_right.bind (run row30312Orientation.signs 1 0x6571)) = box30312_11_gram44_run0 := by decide +kernel

private theorem box30312_11_gram44_run : box30312_11_gram38_right.bind (run row30312Orientation.signs 1 0x6571) = box30312_11_gram44_run0 :=
  box30312_11_gram44_run0_eq

private def box30312_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram44_run0 0 0 5 6 (108442113156771) false).map Grid.toRows)
private def box30312_11_gram44_left : Option (Grid 12) := box30312_11_gram44_leftRows.map Grid.ofRows
private theorem box30312_11_gram44_left_eq : splitChild? row30312Orientation.signs box30312_11_gram44_run0 0 0 5 6 (108442113156771) false = box30312_11_gram44_left := by decide +kernel

private def box30312_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram44_run0 0 0 5 6 (108442113156771) true).map Grid.toRows)
private def box30312_11_gram44_right : Option (Grid 12) := box30312_11_gram44_rightRows.map Grid.ofRows
private theorem box30312_11_gram44_right_eq : splitChild? row30312Orientation.signs box30312_11_gram44_run0 0 0 5 6 (108442113156771) true = box30312_11_gram44_right := by decide +kernel

private def box30312_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram44_left.bind (run row30312Orientation.signs 20 0x42713120b372327074b986a9b4a9b2a972a5a9759672ba61a76176514251a265b165716521656152))).map Grid.toRows)
private def box30312_11_gram45_run0 : Option (Grid 12) := box30312_11_gram45_run0Rows.map Grid.ofRows
private theorem box30312_11_gram45_run0_eq : (box30312_11_gram44_left.bind (run row30312Orientation.signs 20 0x42713120b372327074b986a9b4a9b2a972a5a9759672ba61a76176514251a265b165716521656152)) = box30312_11_gram45_run0 := by decide +kernel

private theorem box30312_11_gram45_run : box30312_11_gram44_left.bind (run row30312Orientation.signs 20 0x42713120b372327074b986a9b4a9b2a972a5a9759672ba61a76176514251a265b165716521656152) = box30312_11_gram45_run0 :=
  box30312_11_gram45_run0_eq

private def box30312_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram45_run0 0 0 5 11 (-91706062466265) false).map Grid.toRows)
private def box30312_11_gram45_left : Option (Grid 12) := box30312_11_gram45_leftRows.map Grid.ofRows
private theorem box30312_11_gram45_left_eq : splitChild? row30312Orientation.signs box30312_11_gram45_run0 0 0 5 11 (-91706062466265) false = box30312_11_gram45_left := by decide +kernel

private def box30312_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram45_run0 0 0 5 11 (-91706062466265) true).map Grid.toRows)
private def box30312_11_gram45_right : Option (Grid 12) := box30312_11_gram45_rightRows.map Grid.ofRows
private theorem box30312_11_gram45_right_eq : splitChild? row30312Orientation.signs box30312_11_gram45_run0 0 0 5 11 (-91706062466265) true = box30312_11_gram45_right := by decide +kernel

private def box30312_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram45_left.bind (run row30312Orientation.signs 32 0x93729742934274324271321074a843a83176216587927492a39293829372873276b165b1a4b14271a761984182313120321082ba81bab8a9b4a982a9a49882a6b276317672a5a2957195a975a26598a4819474926372615276b165b1a491ba61a7613120321093b731b797b5a1b591b5b195b165))).map Grid.toRows)
private def box30312_11_gram46_run0 : Option (Grid 12) := box30312_11_gram46_run0Rows.map Grid.ofRows
private theorem box30312_11_gram46_run0_eq : (box30312_11_gram45_left.bind (run row30312Orientation.signs 32 0x93729742934274324271321074a843a83176216587927492a39293829372873276b165b1a4b14271a761984182313120321082ba81bab8a9b4a982a9a49882a6b276317672a5a2957195a975a26598a4819474926372615276b165b1a491ba61a7613120321093b731b797b5a1b591b5b195b165)) = box30312_11_gram46_run0 := by decide +kernel

private def box30312_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram46_run0.bind (run row30312Orientation.signs 26 0x93729742934274324271321074a843a83176216587927492a39293829372873276b165b1a4b14271a761984182313120321082ba))).map Grid.toRows)
private def box30312_11_gram46_run32 : Option (Grid 12) := box30312_11_gram46_run32Rows.map Grid.ofRows
private theorem box30312_11_gram46_run32_eq : (box30312_11_gram46_run0.bind (run row30312Orientation.signs 26 0x93729742934274324271321074a843a83176216587927492a39293829372873276b165b1a4b14271a761984182313120321082ba)) = box30312_11_gram46_run32 := by decide +kernel

private theorem box30312_11_gram46_run : box30312_11_gram45_left.bind (run row30312Orientation.signs 58 0x93729742934274324271321074a843a83176216587927492a39293829372873276b165b1a4b14271a761984182313120321082ba81bab8a9b4a982a9a49882a6b276317672a5a2957195a975a26598a4819474926372615276b165b1a491ba61a7613120321093b731b797b5a1b591b5b195b165) = box30312_11_gram46_run32 :=
  run_from_eq row30312Orientation.signs 32 26 0x93729742934274324271321074a843a83176216587927492a39293829372873276b165b1a4b14271a761984182313120321082ba81bab8a9b4a982a9a49882a6b276317672a5a2957195a975a26598a4819474926372615276b165b1a491ba61a7613120321093b731b797b5a1b591b5b195b165 box30312_11_gram46_run0_eq (box30312_11_gram46_run32_eq)

def box30312_11_gram46 : Tree 12 := .close 58 0x93729742934274324271321074a843a83176216587927492a39293829372873276b165b1a4b14271a761984182313120321082ba81bab8a9b4a982a9a49882a6b276317672a5a2957195a975a26598a4819474926372615276b165b1a491ba61a7613120321093b731b797b5a1b591b5b195b165
private theorem box30312_11_gram46_checked : box30312_11_gram46.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box30312_11_gram46_run (by decide +kernel)

private def box30312_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram45_right.bind (run row30312Orientation.signs 8 0x74924271327074927032702197b5b195))).map Grid.toRows)
private def box30312_11_gram47_run0 : Option (Grid 12) := box30312_11_gram47_run0Rows.map Grid.ofRows
private theorem box30312_11_gram47_run0_eq : (box30312_11_gram45_right.bind (run row30312Orientation.signs 8 0x74924271327074927032702197b5b195)) = box30312_11_gram47_run0 := by decide +kernel

private theorem box30312_11_gram47_run : box30312_11_gram45_right.bind (run row30312Orientation.signs 8 0x74924271327074927032702197b5b195) = box30312_11_gram47_run0 :=
  box30312_11_gram47_run0_eq

private def box30312_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram47_run0 0 0 5 6 (95493483113001) false).map Grid.toRows)
private def box30312_11_gram47_left : Option (Grid 12) := box30312_11_gram47_leftRows.map Grid.ofRows
private theorem box30312_11_gram47_left_eq : splitChild? row30312Orientation.signs box30312_11_gram47_run0 0 0 5 6 (95493483113001) false = box30312_11_gram47_left := by decide +kernel

private def box30312_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram47_run0 0 0 5 6 (95493483113001) true).map Grid.toRows)
private def box30312_11_gram47_right : Option (Grid 12) := box30312_11_gram47_rightRows.map Grid.ofRows
private theorem box30312_11_gram47_right_eq : splitChild? row30312Orientation.signs box30312_11_gram47_run0 0 0 5 6 (95493483113001) true = box30312_11_gram47_right := by decide +kernel

private def box30312_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram47_left.bind (run row30312Orientation.signs 32 0x92739243937243729742934274324271321043a8a384a3929372437231727432a4713120321043a8a498317698a47492a392937263724372a47142713120321093b731767492637276b14271312072a5a765a265b165a165716521656152))).map Grid.toRows)
private def box30312_11_gram48_run0 : Option (Grid 12) := box30312_11_gram48_run0Rows.map Grid.ofRows
private theorem box30312_11_gram48_run0_eq : (box30312_11_gram47_left.bind (run row30312Orientation.signs 32 0x92739243937243729742934274324271321043a8a384a3929372437231727432a4713120321043a8a498317698a47492a392937263724372a47142713120321093b731767492637276b14271312072a5a765a265b165a165716521656152)) = box30312_11_gram48_run0 := by decide +kernel

private def box30312_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram48_run0.bind (run row30312Orientation.signs 15 0x92739243937243729742934274324271321043a8a384a392937243723172))).map Grid.toRows)
private def box30312_11_gram48_run32 : Option (Grid 12) := box30312_11_gram48_run32Rows.map Grid.ofRows
private theorem box30312_11_gram48_run32_eq : (box30312_11_gram48_run0.bind (run row30312Orientation.signs 15 0x92739243937243729742934274324271321043a8a384a392937243723172)) = box30312_11_gram48_run32 := by decide +kernel

private theorem box30312_11_gram48_run : box30312_11_gram47_left.bind (run row30312Orientation.signs 47 0x92739243937243729742934274324271321043a8a384a3929372437231727432a4713120321043a8a498317698a47492a392937263724372a47142713120321093b731767492637276b14271312072a5a765a265b165a165716521656152) = box30312_11_gram48_run32 :=
  run_from_eq row30312Orientation.signs 32 15 0x92739243937243729742934274324271321043a8a384a3929372437231727432a4713120321043a8a498317698a47492a392937263724372a47142713120321093b731767492637276b14271312072a5a765a265b165a165716521656152 box30312_11_gram48_run0_eq (box30312_11_gram48_run32_eq)

def box30312_11_gram48 : Tree 12 := .close 47 0x92739243937243729742934274324271321043a8a384a3929372437231727432a4713120321043a8a498317698a47492a392937263724372a47142713120321093b731767492637276b14271312072a5a765a265b165a165716521656152
private theorem box30312_11_gram48_checked : box30312_11_gram48.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box30312_11_gram48_run (by decide +kernel)

private def box30312_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram47_right.bind (run row30312Orientation.signs 31 0x87428732427182313120321082ba81bab8a982a6b276317698a4819474926372a4914271ba619751765172a5a9759175a765a265b165a165716521656152))).map Grid.toRows)
private def box30312_11_gram49_run0 : Option (Grid 12) := box30312_11_gram49_run0Rows.map Grid.ofRows
private theorem box30312_11_gram49_run0_eq : (box30312_11_gram47_right.bind (run row30312Orientation.signs 31 0x87428732427182313120321082ba81bab8a982a6b276317698a4819474926372a4914271ba619751765172a5a9759175a765a265b165a165716521656152)) = box30312_11_gram49_run0 := by decide +kernel

private theorem box30312_11_gram49_run : box30312_11_gram47_right.bind (run row30312Orientation.signs 31 0x87428732427182313120321082ba81bab8a982a6b276317698a4819474926372a4914271ba619751765172a5a9759175a765a265b165a165716521656152) = box30312_11_gram49_run0 :=
  box30312_11_gram49_run0_eq

def box30312_11_gram49 : Tree 12 := .close 31 0x87428732427182313120321082ba81bab8a982a6b276317698a4819474926372a4914271ba619751765172a5a9759175a765a265b165a165716521656152
private theorem box30312_11_gram49_checked : box30312_11_gram49.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box30312_11_gram49_run (by decide +kernel)

def box30312_11_gram47 : Tree 12 := .split 8 0x74924271327074927032702197b5b195 5 6 (95493483113001) box30312_11_gram48 box30312_11_gram49
private theorem box30312_11_gram47_checked : box30312_11_gram47.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram45_right = true :=
  Tree.checkToFrom_split_eq box30312_11_gram47_run box30312_11_gram47_left_eq box30312_11_gram47_right_eq box30312_11_gram48_checked box30312_11_gram49_checked

def box30312_11_gram45 : Tree 12 := .split 20 0x42713120b372327074b986a9b4a9b2a972a5a9759672ba61a76176514251a265b165716521656152 5 11 (-91706062466265) box30312_11_gram46 box30312_11_gram47
private theorem box30312_11_gram45_checked : box30312_11_gram45.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box30312_11_gram45_run box30312_11_gram45_left_eq box30312_11_gram45_right_eq box30312_11_gram46_checked box30312_11_gram47_checked

private def box30312_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram44_right.bind (run row30312Orientation.signs 7 0x652121a6a295a9756175a765a265))).map Grid.toRows)
private def box30312_11_gram50_run0 : Option (Grid 12) := box30312_11_gram50_run0Rows.map Grid.ofRows
private theorem box30312_11_gram50_run0_eq : (box30312_11_gram44_right.bind (run row30312Orientation.signs 7 0x652121a6a295a9756175a765a265)) = box30312_11_gram50_run0 := by decide +kernel

private theorem box30312_11_gram50_run : box30312_11_gram44_right.bind (run row30312Orientation.signs 7 0x652121a6a295a9756175a765a265) = box30312_11_gram50_run0 :=
  box30312_11_gram50_run0_eq

def box30312_11_gram50 : Tree 12 := .close 7 0x652121a6a295a9756175a765a265
private theorem box30312_11_gram50_checked : box30312_11_gram50.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box30312_11_gram50_run (by decide +kernel)

def box30312_11_gram44 : Tree 12 := .split 1 0x6571 5 6 (108442113156771) box30312_11_gram45 box30312_11_gram50
private theorem box30312_11_gram44_checked : box30312_11_gram44.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box30312_11_gram44_run box30312_11_gram44_left_eq box30312_11_gram44_right_eq box30312_11_gram45_checked box30312_11_gram50_checked

def box30312_11_gram38 : Tree 12 := .split 1 0xb195 1 6 (19558967186955) box30312_11_gram39 box30312_11_gram44
private theorem box30312_11_gram38_checked : box30312_11_gram38.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box30312_11_gram38_run box30312_11_gram38_left_eq box30312_11_gram38_right_eq box30312_11_gram39_checked box30312_11_gram44_checked

private def box30312_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram37_right.bind (run row30312Orientation.signs 4 0xb59797b5b59797b5))).map Grid.toRows)
private def box30312_11_gram51_run0 : Option (Grid 12) := box30312_11_gram51_run0Rows.map Grid.ofRows
private theorem box30312_11_gram51_run0_eq : (box30312_11_gram37_right.bind (run row30312Orientation.signs 4 0xb59797b5b59797b5)) = box30312_11_gram51_run0 := by decide +kernel

private theorem box30312_11_gram51_run : box30312_11_gram37_right.bind (run row30312Orientation.signs 4 0xb59797b5b59797b5) = box30312_11_gram51_run0 :=
  box30312_11_gram51_run0_eq

def box30312_11_gram51 : Tree 12 := .close 4 0xb59797b5b59797b5
private theorem box30312_11_gram51_checked : box30312_11_gram51.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box30312_11_gram51_run (by decide +kernel)

def box30312_11_gram37 : Tree 12 := .split 1 0x6175 5 11 (-69636031779209) box30312_11_gram38 box30312_11_gram51
theorem box30312_11_gram37_checked : box30312_11_gram37.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box30312_11_gram37_run box30312_11_gram37_left_eq box30312_11_gram37_right_eq box30312_11_gram38_checked box30312_11_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
