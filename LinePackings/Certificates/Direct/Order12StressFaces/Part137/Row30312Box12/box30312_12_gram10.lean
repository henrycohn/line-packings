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
private theorem box30312_12_gram10_run : box30312_12_gram9_left.bind (run row30312Orientation.signs 0 0x0) = box30312_12_gram9_left :=
  run_from_zero row30312Orientation.signs 0 box30312_12_gram9_left

private def box30312_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram9_left 0 0 5 11 (-70224855844274) false).map Grid.toRows)
private def box30312_12_gram10_left : Option (Grid 12) := box30312_12_gram10_leftRows.map Grid.ofRows
private theorem box30312_12_gram10_left_eq : splitChild? row30312Orientation.signs box30312_12_gram9_left 0 0 5 11 (-70224855844274) false = box30312_12_gram10_left := by decide +kernel

private def box30312_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram9_left 0 0 5 11 (-70224855844274) true).map Grid.toRows)
private def box30312_12_gram10_right : Option (Grid 12) := box30312_12_gram10_rightRows.map Grid.ofRows
private theorem box30312_12_gram10_right_eq : splitChild? row30312Orientation.signs box30312_12_gram9_left 0 0 5 11 (-70224855844274) true = box30312_12_gram10_right := by decide +kernel

private def box30312_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram10_left.bind (run row30312Orientation.signs 2 0xb1a5b195))).map Grid.toRows)
private def box30312_12_gram11_run0 : Option (Grid 12) := box30312_12_gram11_run0Rows.map Grid.ofRows
private theorem box30312_12_gram11_run0_eq : (box30312_12_gram10_left.bind (run row30312Orientation.signs 2 0xb1a5b195)) = box30312_12_gram11_run0 := by decide +kernel

private theorem box30312_12_gram11_run : box30312_12_gram10_left.bind (run row30312Orientation.signs 2 0xb1a5b195) = box30312_12_gram11_run0 :=
  box30312_12_gram11_run0_eq

private def box30312_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram11_run0 0 0 1 6 (12251425938907) false).map Grid.toRows)
private def box30312_12_gram11_left : Option (Grid 12) := box30312_12_gram11_leftRows.map Grid.ofRows
private theorem box30312_12_gram11_left_eq : splitChild? row30312Orientation.signs box30312_12_gram11_run0 0 0 1 6 (12251425938907) false = box30312_12_gram11_left := by decide +kernel

private def box30312_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram11_run0 0 0 1 6 (12251425938907) true).map Grid.toRows)
private def box30312_12_gram11_right : Option (Grid 12) := box30312_12_gram11_rightRows.map Grid.ofRows
private theorem box30312_12_gram11_right_eq : splitChild? row30312Orientation.signs box30312_12_gram11_run0 0 0 1 6 (12251425938907) true = box30312_12_gram11_right := by decide +kernel

private def box30312_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram11_left.bind (run row30312Orientation.signs 1 0x3270))).map Grid.toRows)
private def box30312_12_gram12_run0 : Option (Grid 12) := box30312_12_gram12_run0Rows.map Grid.ofRows
private theorem box30312_12_gram12_run0_eq : (box30312_12_gram11_left.bind (run row30312Orientation.signs 1 0x3270)) = box30312_12_gram12_run0 := by decide +kernel

private theorem box30312_12_gram12_run : box30312_12_gram11_left.bind (run row30312Orientation.signs 1 0x3270) = box30312_12_gram12_run0 :=
  box30312_12_gram12_run0_eq

private def box30312_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram12_run0 0 0 5 6 (59116613195466) false).map Grid.toRows)
private def box30312_12_gram12_left : Option (Grid 12) := box30312_12_gram12_leftRows.map Grid.ofRows
private theorem box30312_12_gram12_left_eq : splitChild? row30312Orientation.signs box30312_12_gram12_run0 0 0 5 6 (59116613195466) false = box30312_12_gram12_left := by decide +kernel

private def box30312_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram12_run0 0 0 5 6 (59116613195466) true).map Grid.toRows)
private def box30312_12_gram12_right : Option (Grid 12) := box30312_12_gram12_rightRows.map Grid.ofRows
private theorem box30312_12_gram12_right_eq : splitChild? row30312Orientation.signs box30312_12_gram12_run0 0 0 5 6 (59116613195466) true = box30312_12_gram12_right := by decide +kernel

private def box30312_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram12_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_12_gram13_run0 : Option (Grid 12) := box30312_12_gram13_run0Rows.map Grid.ofRows
private theorem box30312_12_gram13_run0_eq : (box30312_12_gram12_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_12_gram13_run0 := by decide +kernel

private theorem box30312_12_gram13_run : box30312_12_gram12_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_12_gram13_run0 :=
  box30312_12_gram13_run0_eq

def box30312_12_gram13 : Tree 12 := .close 1 0xa652
private theorem box30312_12_gram13_checked : box30312_12_gram13.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box30312_12_gram13_run (by decide +kernel)

private def box30312_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram12_right.bind (run row30312Orientation.signs 13 0xb3723120b4a964a9b2a9ba6142a972a5a975a765a26571652165))).map Grid.toRows)
private def box30312_12_gram14_run0 : Option (Grid 12) := box30312_12_gram14_run0Rows.map Grid.ofRows
private theorem box30312_12_gram14_run0_eq : (box30312_12_gram12_right.bind (run row30312Orientation.signs 13 0xb3723120b4a964a9b2a9ba6142a972a5a975a765a26571652165)) = box30312_12_gram14_run0 := by decide +kernel

private theorem box30312_12_gram14_run : box30312_12_gram12_right.bind (run row30312Orientation.signs 13 0xb3723120b4a964a9b2a9ba6142a972a5a975a765a26571652165) = box30312_12_gram14_run0 :=
  box30312_12_gram14_run0_eq

private def box30312_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram14_run0 0 0 5 11 (-92043203024182) false).map Grid.toRows)
private def box30312_12_gram14_left : Option (Grid 12) := box30312_12_gram14_leftRows.map Grid.ofRows
private theorem box30312_12_gram14_left_eq : splitChild? row30312Orientation.signs box30312_12_gram14_run0 0 0 5 11 (-92043203024182) false = box30312_12_gram14_left := by decide +kernel

private def box30312_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram14_run0 0 0 5 11 (-92043203024182) true).map Grid.toRows)
private def box30312_12_gram14_right : Option (Grid 12) := box30312_12_gram14_rightRows.map Grid.ofRows
private theorem box30312_12_gram14_right_eq : splitChild? row30312Orientation.signs box30312_12_gram14_run0 0 0 5 11 (-92043203024182) true = box30312_12_gram14_right := by decide +kernel

private def box30312_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram14_left.bind (run row30312Orientation.signs 32 0xa384a493a483a392439293729742934274324271321043a831767492a392937263727432a491427193413120321043a8317692a572a5a9757492a39243929372637276b1a4914271a76131203210317621a57195a975637276b1321074b993b731b797b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_12_gram15_run0 : Option (Grid 12) := box30312_12_gram15_run0Rows.map Grid.ofRows
private theorem box30312_12_gram15_run0_eq : (box30312_12_gram14_left.bind (run row30312Orientation.signs 32 0xa384a493a483a392439293729742934274324271321043a831767492a392937263727432a491427193413120321043a8317692a572a5a9757492a39243929372637276b1a4914271a76131203210317621a57195a975637276b1321074b993b731b797b5a1b591b5b1a5b195)) = box30312_12_gram15_run0 := by decide +kernel

private def box30312_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram15_run0.bind (run row30312Orientation.signs 22 0xa384a493a483a392439293729742934274324271321043a831767492a392937263727432a491427193413120))).map Grid.toRows)
private def box30312_12_gram15_run32 : Option (Grid 12) := box30312_12_gram15_run32Rows.map Grid.ofRows
private theorem box30312_12_gram15_run32_eq : (box30312_12_gram15_run0.bind (run row30312Orientation.signs 22 0xa384a493a483a392439293729742934274324271321043a831767492a392937263727432a491427193413120)) = box30312_12_gram15_run32 := by decide +kernel

private theorem box30312_12_gram15_run : box30312_12_gram14_left.bind (run row30312Orientation.signs 54 0xa384a493a483a392439293729742934274324271321043a831767492a392937263727432a491427193413120321043a8317692a572a5a9757492a39243929372637276b1a4914271a76131203210317621a57195a975637276b1321074b993b731b797b5a1b591b5b1a5b195) = box30312_12_gram15_run32 :=
  run_from_eq row30312Orientation.signs 32 22 0xa384a493a483a392439293729742934274324271321043a831767492a392937263727432a491427193413120321043a8317692a572a5a9757492a39243929372637276b1a4914271a76131203210317621a57195a975637276b1321074b993b731b797b5a1b591b5b1a5b195 box30312_12_gram15_run0_eq (box30312_12_gram15_run32_eq)

def box30312_12_gram15 : Tree 12 := .close 54 0xa384a493a483a392439293729742934274324271321043a831767492a392937263727432a491427193413120321043a8317692a572a5a9757492a39243929372637276b1a4914271a76131203210317621a57195a975637276b1321074b993b731b797b5a1b591b5b1a5b195
private theorem box30312_12_gram15_checked : box30312_12_gram15.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box30312_12_gram15_run (by decide +kernel)

private def box30312_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram14_right.bind (run row30312Orientation.signs 4 0x74b997b5a1b5b195))).map Grid.toRows)
private def box30312_12_gram16_run0 : Option (Grid 12) := box30312_12_gram16_run0Rows.map Grid.ofRows
private theorem box30312_12_gram16_run0_eq : (box30312_12_gram14_right.bind (run row30312Orientation.signs 4 0x74b997b5a1b5b195)) = box30312_12_gram16_run0 := by decide +kernel

private theorem box30312_12_gram16_run : box30312_12_gram14_right.bind (run row30312Orientation.signs 4 0x74b997b5a1b5b195) = box30312_12_gram16_run0 :=
  box30312_12_gram16_run0_eq

private def box30312_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram16_run0 0 0 1 6 (-5374836014794) false).map Grid.toRows)
private def box30312_12_gram16_left : Option (Grid 12) := box30312_12_gram16_leftRows.map Grid.ofRows
private theorem box30312_12_gram16_left_eq : splitChild? row30312Orientation.signs box30312_12_gram16_run0 0 0 1 6 (-5374836014794) false = box30312_12_gram16_left := by decide +kernel

private def box30312_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram16_run0 0 0 1 6 (-5374836014794) true).map Grid.toRows)
private def box30312_12_gram16_right : Option (Grid 12) := box30312_12_gram16_rightRows.map Grid.ofRows
private theorem box30312_12_gram16_right_eq : splitChild? row30312Orientation.signs box30312_12_gram16_run0 0 0 1 6 (-5374836014794) true = box30312_12_gram16_right := by decide +kernel

private def box30312_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram16_left.bind (run row30312Orientation.signs 25 0xb372321031766372321031767492637242713210317663a1b276317672a52175637276b1a76172a5b1657165216563a1a761))).map Grid.toRows)
private def box30312_12_gram17_run0 : Option (Grid 12) := box30312_12_gram17_run0Rows.map Grid.ofRows
private theorem box30312_12_gram17_run0_eq : (box30312_12_gram16_left.bind (run row30312Orientation.signs 25 0xb372321031766372321031767492637242713210317663a1b276317672a52175637276b1a76172a5b1657165216563a1a761)) = box30312_12_gram17_run0 := by decide +kernel

private theorem box30312_12_gram17_run : box30312_12_gram16_left.bind (run row30312Orientation.signs 25 0xb372321031766372321031767492637242713210317663a1b276317672a52175637276b1a76172a5b1657165216563a1a761) = box30312_12_gram17_run0 :=
  box30312_12_gram17_run0_eq

private def box30312_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram17_run0 0 0 5 6 (70896837199212) false).map Grid.toRows)
private def box30312_12_gram17_left : Option (Grid 12) := box30312_12_gram17_leftRows.map Grid.ofRows
private theorem box30312_12_gram17_left_eq : splitChild? row30312Orientation.signs box30312_12_gram17_run0 0 0 5 6 (70896837199212) false = box30312_12_gram17_left := by decide +kernel

private def box30312_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram17_run0 0 0 5 6 (70896837199212) true).map Grid.toRows)
private def box30312_12_gram17_right : Option (Grid 12) := box30312_12_gram17_rightRows.map Grid.ofRows
private theorem box30312_12_gram17_right_eq : splitChild? row30312Orientation.signs box30312_12_gram17_run0 0 0 5 6 (70896837199212) true = box30312_12_gram17_right := by decide +kernel

private def box30312_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram17_left.bind (run row30312Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box30312_12_gram18_run0 : Option (Grid 12) := box30312_12_gram18_run0Rows.map Grid.ofRows
private theorem box30312_12_gram18_run0_eq : (box30312_12_gram17_left.bind (run row30312Orientation.signs 2 0xa652a265)) = box30312_12_gram18_run0 := by decide +kernel

private theorem box30312_12_gram18_run : box30312_12_gram17_left.bind (run row30312Orientation.signs 2 0xa652a265) = box30312_12_gram18_run0 :=
  box30312_12_gram18_run0_eq

def box30312_12_gram18 : Tree 12 := .close 2 0xa652a265
private theorem box30312_12_gram18_checked : box30312_12_gram18.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box30312_12_gram18_run (by decide +kernel)

private def box30312_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram17_right.bind (run row30312Orientation.signs 32 0x91849174983274324271321082ba81bab8a943a831b782a6b276317698a47492a392b3729372637276b1a49174914271ba619751321086a931b7317672a5a975a1759175a765b265a265b165a1657165216563727651))).map Grid.toRows)
private def box30312_12_gram19_run0 : Option (Grid 12) := box30312_12_gram19_run0Rows.map Grid.ofRows
private theorem box30312_12_gram19_run0_eq : (box30312_12_gram17_right.bind (run row30312Orientation.signs 32 0x91849174983274324271321082ba81bab8a943a831b782a6b276317698a47492a392b3729372637276b1a49174914271ba619751321086a931b7317672a5a975a1759175a765b265a265b165a1657165216563727651)) = box30312_12_gram19_run0 := by decide +kernel

private def box30312_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram19_run0.bind (run row30312Orientation.signs 11 0x91849174983274324271321082ba81bab8a943a831b7))).map Grid.toRows)
private def box30312_12_gram19_run32 : Option (Grid 12) := box30312_12_gram19_run32Rows.map Grid.ofRows
private theorem box30312_12_gram19_run32_eq : (box30312_12_gram19_run0.bind (run row30312Orientation.signs 11 0x91849174983274324271321082ba81bab8a943a831b7)) = box30312_12_gram19_run32 := by decide +kernel

private theorem box30312_12_gram19_run : box30312_12_gram17_right.bind (run row30312Orientation.signs 43 0x91849174983274324271321082ba81bab8a943a831b782a6b276317698a47492a392b3729372637276b1a49174914271ba619751321086a931b7317672a5a975a1759175a765b265a265b165a1657165216563727651) = box30312_12_gram19_run32 :=
  run_from_eq row30312Orientation.signs 32 11 0x91849174983274324271321082ba81bab8a943a831b782a6b276317698a47492a392b3729372637276b1a49174914271ba619751321086a931b7317672a5a975a1759175a765b265a265b165a1657165216563727651 box30312_12_gram19_run0_eq (box30312_12_gram19_run32_eq)

def box30312_12_gram19 : Tree 12 := .close 43 0x91849174983274324271321082ba81bab8a943a831b782a6b276317698a47492a392b3729372637276b1a49174914271ba619751321086a931b7317672a5a975a1759175a765b265a265b165a1657165216563727651
private theorem box30312_12_gram19_checked : box30312_12_gram19.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box30312_12_gram19_run (by decide +kernel)

def box30312_12_gram17 : Tree 12 := .split 25 0xb372321031766372321031767492637242713210317663a1b276317672a52175637276b1a76172a5b1657165216563a1a761 5 6 (70896837199212) box30312_12_gram18 box30312_12_gram19
private theorem box30312_12_gram17_checked : box30312_12_gram17.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box30312_12_gram17_run box30312_12_gram17_left_eq box30312_12_gram17_right_eq box30312_12_gram18_checked box30312_12_gram19_checked

private def box30312_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram16_right.bind (run row30312Orientation.signs 6 0xb372b2653120b2a92165ba61))).map Grid.toRows)
private def box30312_12_gram20_run0 : Option (Grid 12) := box30312_12_gram20_run0Rows.map Grid.ofRows
private theorem box30312_12_gram20_run0_eq : (box30312_12_gram16_right.bind (run row30312Orientation.signs 6 0xb372b2653120b2a92165ba61)) = box30312_12_gram20_run0 := by decide +kernel

private theorem box30312_12_gram20_run : box30312_12_gram16_right.bind (run row30312Orientation.signs 6 0xb372b2653120b2a92165ba61) = box30312_12_gram20_run0 :=
  box30312_12_gram20_run0_eq

private def box30312_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram20_run0 0 0 5 6 (70896837199212) false).map Grid.toRows)
private def box30312_12_gram20_left : Option (Grid 12) := box30312_12_gram20_leftRows.map Grid.ofRows
private theorem box30312_12_gram20_left_eq : splitChild? row30312Orientation.signs box30312_12_gram20_run0 0 0 5 6 (70896837199212) false = box30312_12_gram20_left := by decide +kernel

private def box30312_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram20_run0 0 0 5 6 (70896837199212) true).map Grid.toRows)
private def box30312_12_gram20_right : Option (Grid 12) := box30312_12_gram20_rightRows.map Grid.ofRows
private theorem box30312_12_gram20_right_eq : splitChild? row30312Orientation.signs box30312_12_gram20_run0 0 0 5 6 (70896837199212) true = box30312_12_gram20_right := by decide +kernel

private def box30312_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram20_left.bind (run row30312Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box30312_12_gram21_run0 : Option (Grid 12) := box30312_12_gram21_run0Rows.map Grid.ofRows
private theorem box30312_12_gram21_run0_eq : (box30312_12_gram20_left.bind (run row30312Orientation.signs 2 0xa652a265)) = box30312_12_gram21_run0 := by decide +kernel

private theorem box30312_12_gram21_run : box30312_12_gram20_left.bind (run row30312Orientation.signs 2 0xa652a265) = box30312_12_gram21_run0 :=
  box30312_12_gram21_run0_eq

def box30312_12_gram21 : Tree 12 := .close 2 0xa652a265
private theorem box30312_12_gram21_checked : box30312_12_gram21.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box30312_12_gram21_run (by decide +kernel)

private def box30312_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram20_right.bind (run row30312Orientation.signs 32 0x213032a993a8a39831766374984374924372984297429342743264714271321082bab8a943a8a38482437492a3929372437298427432a471427143a8a49882a698a474927432a471427186313120321043a8a4987492a39293726372743242713120321043a8317698a481947492a3929372637242713120321093b7b2763176a765637276b1a491ba61321031b772a5a9759175a765a265b165a16571652165))).map Grid.toRows)
private def box30312_12_gram22_run0 : Option (Grid 12) := box30312_12_gram22_run0Rows.map Grid.ofRows
private theorem box30312_12_gram22_run0_eq : (box30312_12_gram20_right.bind (run row30312Orientation.signs 32 0x213032a993a8a39831766374984374924372984297429342743264714271321082bab8a943a8a38482437492a3929372437298427432a471427143a8a49882a698a474927432a471427186313120321043a8a4987492a39293726372743242713120321043a8317698a481947492a3929372637242713120321093b7b2763176a765637276b1a491ba61321031b772a5a9759175a765a265b165a16571652165)) = box30312_12_gram22_run0 := by decide +kernel

private def box30312_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram22_run0.bind (run row30312Orientation.signs 32 0x213032a993a8a39831766374984374924372984297429342743264714271321082bab8a943a8a38482437492a3929372437298427432a471427143a8a49882a698a474927432a471427186313120321043a8a4987492a3929372637274324271))).map Grid.toRows)
private def box30312_12_gram22_run32 : Option (Grid 12) := box30312_12_gram22_run32Rows.map Grid.ofRows
private theorem box30312_12_gram22_run32_eq : (box30312_12_gram22_run0.bind (run row30312Orientation.signs 32 0x213032a993a8a39831766374984374924372984297429342743264714271321082bab8a943a8a38482437492a3929372437298427432a471427143a8a49882a698a474927432a471427186313120321043a8a4987492a3929372637274324271)) = box30312_12_gram22_run32 := by decide +kernel

private def box30312_12_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram22_run32.bind (run row30312Orientation.signs 16 0x213032a993a8a398317663749843749243729842974293427432647142713210))).map Grid.toRows)
private def box30312_12_gram22_run64 : Option (Grid 12) := box30312_12_gram22_run64Rows.map Grid.ofRows
private theorem box30312_12_gram22_run64_eq : (box30312_12_gram22_run32.bind (run row30312Orientation.signs 16 0x213032a993a8a398317663749843749243729842974293427432647142713210)) = box30312_12_gram22_run64 := by decide +kernel

private theorem box30312_12_gram22_run : box30312_12_gram20_right.bind (run row30312Orientation.signs 80 0x213032a993a8a39831766374984374924372984297429342743264714271321082bab8a943a8a38482437492a3929372437298427432a471427143a8a49882a698a474927432a471427186313120321043a8a4987492a39293726372743242713120321043a8317698a481947492a3929372637242713120321093b7b2763176a765637276b1a491ba61321031b772a5a9759175a765a265b165a16571652165) = box30312_12_gram22_run64 :=
  run_from_eq row30312Orientation.signs 32 48 0x213032a993a8a39831766374984374924372984297429342743264714271321082bab8a943a8a38482437492a3929372437298427432a471427143a8a49882a698a474927432a471427186313120321043a8a4987492a39293726372743242713120321043a8317698a481947492a3929372637242713120321093b7b2763176a765637276b1a491ba61321031b772a5a9759175a765a265b165a16571652165 box30312_12_gram22_run0_eq (run_from_eq row30312Orientation.signs 32 16 0x213032a993a8a39831766374984374924372984297429342743264714271321082bab8a943a8a38482437492a3929372437298427432a471427143a8a49882a698a474927432a471427186313120321043a8a4987492a3929372637274324271 box30312_12_gram22_run32_eq (box30312_12_gram22_run64_eq))

def box30312_12_gram22 : Tree 12 := .close 80 0x213032a993a8a39831766374984374924372984297429342743264714271321082bab8a943a8a38482437492a3929372437298427432a471427143a8a49882a698a474927432a471427186313120321043a8a4987492a39293726372743242713120321043a8317698a481947492a3929372637242713120321093b7b2763176a765637276b1a491ba61321031b772a5a9759175a765a265b165a16571652165
private theorem box30312_12_gram22_checked : box30312_12_gram22.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box30312_12_gram22_run (by decide +kernel)

def box30312_12_gram20 : Tree 12 := .split 6 0xb372b2653120b2a92165ba61 5 6 (70896837199212) box30312_12_gram21 box30312_12_gram22
private theorem box30312_12_gram20_checked : box30312_12_gram20.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box30312_12_gram20_run box30312_12_gram20_left_eq box30312_12_gram20_right_eq box30312_12_gram21_checked box30312_12_gram22_checked

def box30312_12_gram16 : Tree 12 := .split 4 0x74b997b5a1b5b195 1 6 (-5374836014794) box30312_12_gram17 box30312_12_gram20
private theorem box30312_12_gram16_checked : box30312_12_gram16.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box30312_12_gram16_run box30312_12_gram16_left_eq box30312_12_gram16_right_eq box30312_12_gram17_checked box30312_12_gram20_checked

def box30312_12_gram14 : Tree 12 := .split 13 0xb3723120b4a964a9b2a9ba6142a972a5a975a765a26571652165 5 11 (-92043203024182) box30312_12_gram15 box30312_12_gram16
private theorem box30312_12_gram14_checked : box30312_12_gram14.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box30312_12_gram14_run box30312_12_gram14_left_eq box30312_12_gram14_right_eq box30312_12_gram15_checked box30312_12_gram16_checked

def box30312_12_gram12 : Tree 12 := .split 1 0x3270 5 6 (59116613195466) box30312_12_gram13 box30312_12_gram14
private theorem box30312_12_gram12_checked : box30312_12_gram12.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box30312_12_gram12_run box30312_12_gram12_left_eq box30312_12_gram12_right_eq box30312_12_gram13_checked box30312_12_gram14_checked

private def box30312_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram11_right.bind (run row30312Orientation.signs 8 0xb37242519051b4a954a9b2a9a265ba61))).map Grid.toRows)
private def box30312_12_gram23_run0 : Option (Grid 12) := box30312_12_gram23_run0Rows.map Grid.ofRows
private theorem box30312_12_gram23_run0_eq : (box30312_12_gram11_right.bind (run row30312Orientation.signs 8 0xb37242519051b4a954a9b2a9a265ba61)) = box30312_12_gram23_run0 := by decide +kernel

private theorem box30312_12_gram23_run : box30312_12_gram11_right.bind (run row30312Orientation.signs 8 0xb37242519051b4a954a9b2a9a265ba61) = box30312_12_gram23_run0 :=
  box30312_12_gram23_run0_eq

private def box30312_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram23_run0 0 0 5 11 (-92043203024182) false).map Grid.toRows)
private def box30312_12_gram23_left : Option (Grid 12) := box30312_12_gram23_leftRows.map Grid.ofRows
private theorem box30312_12_gram23_left_eq : splitChild? row30312Orientation.signs box30312_12_gram23_run0 0 0 5 11 (-92043203024182) false = box30312_12_gram23_left := by decide +kernel

private def box30312_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram23_run0 0 0 5 11 (-92043203024182) true).map Grid.toRows)
private def box30312_12_gram23_right : Option (Grid 12) := box30312_12_gram23_rightRows.map Grid.ofRows
private theorem box30312_12_gram23_right_eq : splitChild? row30312Orientation.signs box30312_12_gram23_run0 0 0 5 11 (-92043203024182) true = box30312_12_gram23_right := by decide +kernel

private def box30312_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram23_left.bind (run row30312Orientation.signs 32 0x743242717451321054b943a8b475a4753194743254714271321054b943a8b471a4717492a3924392743242713120321043a87492a39293723172934274324271321043a87492a39293723172a491427131203210317672a5a9756372a7b176b142513120321031b721a672a57195a26554b165a13120321074b993b731b721a6a7b597b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_12_gram24_run0 : Option (Grid 12) := box30312_12_gram24_run0Rows.map Grid.ofRows
private theorem box30312_12_gram24_run0_eq : (box30312_12_gram23_left.bind (run row30312Orientation.signs 32 0x743242717451321054b943a8b475a4753194743254714271321054b943a8b471a4717492a3924392743242713120321043a87492a39293723172934274324271321043a87492a39293723172a491427131203210317672a5a9756372a7b176b142513120321031b721a672a57195a26554b165a13120321074b993b731b721a6a7b597b5a1b591b5b1a5b195)) = box30312_12_gram24_run0 := by decide +kernel

private def box30312_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram24_run0.bind (run row30312Orientation.signs 32 0x743242717451321054b943a8b475a4753194743254714271321054b943a8b471a4717492a3924392743242713120321043a87492a39293723172934274324271321043a87492a39293723172))).map Grid.toRows)
private def box30312_12_gram24_run32 : Option (Grid 12) := box30312_12_gram24_run32Rows.map Grid.ofRows
private theorem box30312_12_gram24_run32_eq : (box30312_12_gram24_run0.bind (run row30312Orientation.signs 32 0x743242717451321054b943a8b475a4753194743254714271321054b943a8b471a4717492a3924392743242713120321043a87492a39293723172934274324271321043a87492a39293723172)) = box30312_12_gram24_run32 := by decide +kernel

private def box30312_12_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram24_run32.bind (run row30312Orientation.signs 6 0x743242717451321054b943a8))).map Grid.toRows)
private def box30312_12_gram24_run64 : Option (Grid 12) := box30312_12_gram24_run64Rows.map Grid.ofRows
private theorem box30312_12_gram24_run64_eq : (box30312_12_gram24_run32.bind (run row30312Orientation.signs 6 0x743242717451321054b943a8)) = box30312_12_gram24_run64 := by decide +kernel

private theorem box30312_12_gram24_run : box30312_12_gram23_left.bind (run row30312Orientation.signs 70 0x743242717451321054b943a8b475a4753194743254714271321054b943a8b471a4717492a3924392743242713120321043a87492a39293723172934274324271321043a87492a39293723172a491427131203210317672a5a9756372a7b176b142513120321031b721a672a57195a26554b165a13120321074b993b731b721a6a7b597b5a1b591b5b1a5b195) = box30312_12_gram24_run64 :=
  run_from_eq row30312Orientation.signs 32 38 0x743242717451321054b943a8b475a4753194743254714271321054b943a8b471a4717492a3924392743242713120321043a87492a39293723172934274324271321043a87492a39293723172a491427131203210317672a5a9756372a7b176b142513120321031b721a672a57195a26554b165a13120321074b993b731b721a6a7b597b5a1b591b5b1a5b195 box30312_12_gram24_run0_eq (run_from_eq row30312Orientation.signs 32 6 0x743242717451321054b943a8b475a4753194743254714271321054b943a8b471a4717492a3924392743242713120321043a87492a39293723172934274324271321043a87492a39293723172 box30312_12_gram24_run32_eq (box30312_12_gram24_run64_eq))

def box30312_12_gram24 : Tree 12 := .close 70 0x743242717451321054b943a8b475a4753194743254714271321054b943a8b471a4717492a3924392743242713120321043a87492a39293723172934274324271321043a87492a39293723172a491427131203210317672a5a9756372a7b176b142513120321031b721a672a57195a26554b165a13120321074b993b731b721a6a7b597b5a1b591b5b1a5b195
private theorem box30312_12_gram24_checked : box30312_12_gram24.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box30312_12_gram24_run (by decide +kernel)

private def box30312_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram23_right.bind (run row30312Orientation.signs 7 0xb2a9a975ba6174b9a7b597b5b165))).map Grid.toRows)
private def box30312_12_gram25_run0 : Option (Grid 12) := box30312_12_gram25_run0Rows.map Grid.ofRows
private theorem box30312_12_gram25_run0_eq : (box30312_12_gram23_right.bind (run row30312Orientation.signs 7 0xb2a9a975ba6174b9a7b597b5b165)) = box30312_12_gram25_run0 := by decide +kernel

private theorem box30312_12_gram25_run : box30312_12_gram23_right.bind (run row30312Orientation.signs 7 0xb2a9a975ba6174b9a7b597b5b165) = box30312_12_gram25_run0 :=
  box30312_12_gram25_run0_eq

private def box30312_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram25_run0 0 0 5 6 (63561867206871) false).map Grid.toRows)
private def box30312_12_gram25_left : Option (Grid 12) := box30312_12_gram25_leftRows.map Grid.ofRows
private theorem box30312_12_gram25_left_eq : splitChild? row30312Orientation.signs box30312_12_gram25_run0 0 0 5 6 (63561867206871) false = box30312_12_gram25_left := by decide +kernel

private def box30312_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram25_run0 0 0 5 6 (63561867206871) true).map Grid.toRows)
private def box30312_12_gram25_right : Option (Grid 12) := box30312_12_gram25_rightRows.map Grid.ofRows
private theorem box30312_12_gram25_right_eq : splitChild? row30312Orientation.signs box30312_12_gram25_run0 0 0 5 6 (63561867206871) true = box30312_12_gram25_right := by decide +kernel

private def box30312_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram25_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_12_gram26_run0 : Option (Grid 12) := box30312_12_gram26_run0Rows.map Grid.ofRows
private theorem box30312_12_gram26_run0_eq : (box30312_12_gram25_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_12_gram26_run0 := by decide +kernel

private theorem box30312_12_gram26_run : box30312_12_gram25_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_12_gram26_run0 :=
  box30312_12_gram26_run0_eq

def box30312_12_gram26 : Tree 12 := .close 1 0xa652
private theorem box30312_12_gram26_checked : box30312_12_gram26.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box30312_12_gram26_run (by decide +kernel)

private def box30312_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram25_right.bind (run row30312Orientation.signs 14 0xb372a06260529651502172a591a5a975a765b265a265716521656152))).map Grid.toRows)
private def box30312_12_gram27_run0 : Option (Grid 12) := box30312_12_gram27_run0Rows.map Grid.ofRows
private theorem box30312_12_gram27_run0_eq : (box30312_12_gram25_right.bind (run row30312Orientation.signs 14 0xb372a06260529651502172a591a5a975a765b265a265716521656152)) = box30312_12_gram27_run0 := by decide +kernel

private theorem box30312_12_gram27_run : box30312_12_gram25_right.bind (run row30312Orientation.signs 14 0xb372a06260529651502172a591a5a975a765b265a265716521656152) = box30312_12_gram27_run0 :=
  box30312_12_gram27_run0_eq

private def box30312_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram27_run0 0 0 1 6 (28652890089831) false).map Grid.toRows)
private def box30312_12_gram27_left : Option (Grid 12) := box30312_12_gram27_leftRows.map Grid.ofRows
private theorem box30312_12_gram27_left_eq : splitChild? row30312Orientation.signs box30312_12_gram27_run0 0 0 1 6 (28652890089831) false = box30312_12_gram27_left := by decide +kernel

private def box30312_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram27_run0 0 0 1 6 (28652890089831) true).map Grid.toRows)
private def box30312_12_gram27_right : Option (Grid 12) := box30312_12_gram27_rightRows.map Grid.ofRows
private theorem box30312_12_gram27_right_eq : splitChild? row30312Orientation.signs box30312_12_gram27_run0 0 0 1 6 (28652890089831) true = box30312_12_gram27_right := by decide +kernel

private def box30312_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram27_left.bind (run row30312Orientation.signs 9 0x42713120749290a142713270a165716576b1))).map Grid.toRows)
private def box30312_12_gram28_run0 : Option (Grid 12) := box30312_12_gram28_run0Rows.map Grid.ofRows
private theorem box30312_12_gram28_run0_eq : (box30312_12_gram27_left.bind (run row30312Orientation.signs 9 0x42713120749290a142713270a165716576b1)) = box30312_12_gram28_run0 := by decide +kernel

private theorem box30312_12_gram28_run : box30312_12_gram27_left.bind (run row30312Orientation.signs 9 0x42713120749290a142713270a165716576b1) = box30312_12_gram28_run0 :=
  box30312_12_gram28_run0_eq

private def box30312_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram28_run0 0 0 5 11 (-81134029434228) false).map Grid.toRows)
private def box30312_12_gram28_left : Option (Grid 12) := box30312_12_gram28_leftRows.map Grid.ofRows
private theorem box30312_12_gram28_left_eq : splitChild? row30312Orientation.signs box30312_12_gram28_run0 0 0 5 11 (-81134029434228) false = box30312_12_gram28_left := by decide +kernel

private def box30312_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram28_run0 0 0 5 11 (-81134029434228) true).map Grid.toRows)
private def box30312_12_gram28_right : Option (Grid 12) := box30312_12_gram28_rightRows.map Grid.ofRows
private theorem box30312_12_gram28_right_eq : splitChild? row30312Orientation.signs box30312_12_gram28_run0 0 0 5 11 (-81134029434228) true = box30312_12_gram28_right := by decide +kernel

private def box30312_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram28_left.bind (run row30312Orientation.signs 32 0x3120321021ba31a8a398a1b5b195819491849842934298324271321082ba81bab8a98293b853a392b3729372743298413120321085ba82ba81bab8a943a853b75376b27631768194a492a392b3729372637276b1427198413120321081bab8a985a6b276317672a57195a97598a481947492637276b1a491ba613120321086a931b7a7b597b596b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_12_gram29_run0 : Option (Grid 12) := box30312_12_gram29_run0Rows.map Grid.ofRows
private theorem box30312_12_gram29_run0_eq : (box30312_12_gram28_left.bind (run row30312Orientation.signs 32 0x3120321021ba31a8a398a1b5b195819491849842934298324271321082ba81bab8a98293b853a392b3729372743298413120321085ba82ba81bab8a943a853b75376b27631768194a492a392b3729372637276b1427198413120321081bab8a985a6b276317672a57195a97598a481947492637276b1a491ba613120321086a931b7a7b597b596b5a1b591b5b1a5b195)) = box30312_12_gram29_run0 := by decide +kernel

private def box30312_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram29_run0.bind (run row30312Orientation.signs 32 0x3120321021ba31a8a398a1b5b195819491849842934298324271321082ba81bab8a98293b853a392b3729372743298413120321085ba82ba81bab8a943a853b75376b27631768194a492a392b3729372))).map Grid.toRows)
private def box30312_12_gram29_run32 : Option (Grid 12) := box30312_12_gram29_run32Rows.map Grid.ofRows
private theorem box30312_12_gram29_run32_eq : (box30312_12_gram29_run0.bind (run row30312Orientation.signs 32 0x3120321021ba31a8a398a1b5b195819491849842934298324271321082ba81bab8a98293b853a392b3729372743298413120321085ba82ba81bab8a943a853b75376b27631768194a492a392b3729372)) = box30312_12_gram29_run32 := by decide +kernel

private def box30312_12_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram29_run32.bind (run row30312Orientation.signs 8 0x3120321021ba31a8a398a1b5b1958194))).map Grid.toRows)
private def box30312_12_gram29_run64 : Option (Grid 12) := box30312_12_gram29_run64Rows.map Grid.ofRows
private theorem box30312_12_gram29_run64_eq : (box30312_12_gram29_run32.bind (run row30312Orientation.signs 8 0x3120321021ba31a8a398a1b5b1958194)) = box30312_12_gram29_run64 := by decide +kernel

private theorem box30312_12_gram29_run : box30312_12_gram28_left.bind (run row30312Orientation.signs 72 0x3120321021ba31a8a398a1b5b195819491849842934298324271321082ba81bab8a98293b853a392b3729372743298413120321085ba82ba81bab8a943a853b75376b27631768194a492a392b3729372637276b1427198413120321081bab8a985a6b276317672a57195a97598a481947492637276b1a491ba613120321086a931b7a7b597b596b5a1b591b5b1a5b195) = box30312_12_gram29_run64 :=
  run_from_eq row30312Orientation.signs 32 40 0x3120321021ba31a8a398a1b5b195819491849842934298324271321082ba81bab8a98293b853a392b3729372743298413120321085ba82ba81bab8a943a853b75376b27631768194a492a392b3729372637276b1427198413120321081bab8a985a6b276317672a57195a97598a481947492637276b1a491ba613120321086a931b7a7b597b596b5a1b591b5b1a5b195 box30312_12_gram29_run0_eq (run_from_eq row30312Orientation.signs 32 8 0x3120321021ba31a8a398a1b5b195819491849842934298324271321082ba81bab8a98293b853a392b3729372743298413120321085ba82ba81bab8a943a853b75376b27631768194a492a392b3729372 box30312_12_gram29_run32_eq (box30312_12_gram29_run64_eq))

def box30312_12_gram29 : Tree 12 := .close 72 0x3120321021ba31a8a398a1b5b195819491849842934298324271321082ba81bab8a98293b853a392b3729372743298413120321085ba82ba81bab8a943a853b75376b27631768194a492a392b3729372637276b1427198413120321081bab8a985a6b276317672a57195a97598a481947492637276b1a491ba613120321086a931b7a7b597b596b5a1b591b5b1a5b195
private theorem box30312_12_gram29_checked : box30312_12_gram29.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box30312_12_gram29_run (by decide +kernel)

private def box30312_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram28_right.bind (run row30312Orientation.signs 32 0x31a8a398819491849872984287428732321082ba81bab8a98293b85398424271312085ba82bab8a982437492437298427432427143a853b7b8538243a392b372937243727432a471321085ba82bab8a943a853b798a4b8537492a392b3729372a47142713120321085bab8a9a49853b792b65376317698a4a4927492b372637242713120321096ba85a682a63176a7b572a591a5a975749263724271ba61329074b986a993b7b276a7b597b596b576b5b265b165))).map Grid.toRows)
private def box30312_12_gram30_run0 : Option (Grid 12) := box30312_12_gram30_run0Rows.map Grid.ofRows
private theorem box30312_12_gram30_run0_eq : (box30312_12_gram28_right.bind (run row30312Orientation.signs 32 0x31a8a398819491849872984287428732321082ba81bab8a98293b85398424271312085ba82bab8a982437492437298427432427143a853b7b8538243a392b372937243727432a471321085ba82bab8a943a853b798a4b8537492a392b3729372a47142713120321085bab8a9a49853b792b65376317698a4a4927492b372637242713120321096ba85a682a63176a7b572a591a5a975749263724271ba61329074b986a993b7b276a7b597b596b576b5b265b165)) = box30312_12_gram30_run0 := by decide +kernel

private def box30312_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram30_run0.bind (run row30312Orientation.signs 32 0x31a8a398819491849872984287428732321082ba81bab8a98293b85398424271312085ba82bab8a982437492437298427432427143a853b7b8538243a392b372937243727432a471321085ba82bab8a943a853b798a4b8537492a392b3729372a47142713120321085bab8a9a49853b792b65376))).map Grid.toRows)
private def box30312_12_gram30_run32 : Option (Grid 12) := box30312_12_gram30_run32Rows.map Grid.ofRows
private theorem box30312_12_gram30_run32_eq : (box30312_12_gram30_run0.bind (run row30312Orientation.signs 32 0x31a8a398819491849872984287428732321082ba81bab8a98293b85398424271312085ba82bab8a982437492437298427432427143a853b7b8538243a392b372937243727432a471321085ba82bab8a943a853b798a4b8537492a392b3729372a47142713120321085bab8a9a49853b792b65376)) = box30312_12_gram30_run32 := by decide +kernel

private def box30312_12_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram30_run32.bind (run row30312Orientation.signs 26 0x31a8a398819491849872984287428732321082ba81bab8a98293b85398424271312085ba82bab8a9824374924372984274324271))).map Grid.toRows)
private def box30312_12_gram30_run64 : Option (Grid 12) := box30312_12_gram30_run64Rows.map Grid.ofRows
private theorem box30312_12_gram30_run64_eq : (box30312_12_gram30_run32.bind (run row30312Orientation.signs 26 0x31a8a398819491849872984287428732321082ba81bab8a98293b85398424271312085ba82bab8a9824374924372984274324271)) = box30312_12_gram30_run64 := by decide +kernel

private theorem box30312_12_gram30_run : box30312_12_gram28_right.bind (run row30312Orientation.signs 90 0x31a8a398819491849872984287428732321082ba81bab8a98293b85398424271312085ba82bab8a982437492437298427432427143a853b7b8538243a392b372937243727432a471321085ba82bab8a943a853b798a4b8537492a392b3729372a47142713120321085bab8a9a49853b792b65376317698a4a4927492b372637242713120321096ba85a682a63176a7b572a591a5a975749263724271ba61329074b986a993b7b276a7b597b596b576b5b265b165) = box30312_12_gram30_run64 :=
  run_from_eq row30312Orientation.signs 32 58 0x31a8a398819491849872984287428732321082ba81bab8a98293b85398424271312085ba82bab8a982437492437298427432427143a853b7b8538243a392b372937243727432a471321085ba82bab8a943a853b798a4b8537492a392b3729372a47142713120321085bab8a9a49853b792b65376317698a4a4927492b372637242713120321096ba85a682a63176a7b572a591a5a975749263724271ba61329074b986a993b7b276a7b597b596b576b5b265b165 box30312_12_gram30_run0_eq (run_from_eq row30312Orientation.signs 32 26 0x31a8a398819491849872984287428732321082ba81bab8a98293b85398424271312085ba82bab8a982437492437298427432427143a853b7b8538243a392b372937243727432a471321085ba82bab8a943a853b798a4b8537492a392b3729372a47142713120321085bab8a9a49853b792b65376 box30312_12_gram30_run32_eq (box30312_12_gram30_run64_eq))

def box30312_12_gram30 : Tree 12 := .close 90 0x31a8a398819491849872984287428732321082ba81bab8a98293b85398424271312085ba82bab8a982437492437298427432427143a853b7b8538243a392b372937243727432a471321085ba82bab8a943a853b798a4b8537492a392b3729372a47142713120321085bab8a9a49853b792b65376317698a4a4927492b372637242713120321096ba85a682a63176a7b572a591a5a975749263724271ba61329074b986a993b7b276a7b597b596b576b5b265b165
private theorem box30312_12_gram30_checked : box30312_12_gram30.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box30312_12_gram30_run (by decide +kernel)

def box30312_12_gram28 : Tree 12 := .split 9 0x42713120749290a142713270a165716576b1 5 11 (-81134029434228) box30312_12_gram29 box30312_12_gram30
private theorem box30312_12_gram28_checked : box30312_12_gram28.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box30312_12_gram28_run box30312_12_gram28_left_eq box30312_12_gram28_right_eq box30312_12_gram29_checked box30312_12_gram30_checked

private def box30312_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram27_right.bind (run row30312Orientation.signs 23 0xb8a9b4a9a492427131207492637290a14271327096ba70a57492a062605276b14271ba617021502121a6b165a165))).map Grid.toRows)
private def box30312_12_gram31_run0 : Option (Grid 12) := box30312_12_gram31_run0Rows.map Grid.ofRows
private theorem box30312_12_gram31_run0_eq : (box30312_12_gram27_right.bind (run row30312Orientation.signs 23 0xb8a9b4a9a492427131207492637290a14271327096ba70a57492a062605276b14271ba617021502121a6b165a165)) = box30312_12_gram31_run0 := by decide +kernel

private theorem box30312_12_gram31_run : box30312_12_gram27_right.bind (run row30312Orientation.signs 23 0xb8a9b4a9a492427131207492637290a14271327096ba70a57492a062605276b14271ba617021502121a6b165a165) = box30312_12_gram31_run0 :=
  box30312_12_gram31_run0_eq

private def box30312_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram31_run0 0 0 5 11 (-81134029434228) false).map Grid.toRows)
private def box30312_12_gram31_left : Option (Grid 12) := box30312_12_gram31_leftRows.map Grid.ofRows
private theorem box30312_12_gram31_left_eq : splitChild? row30312Orientation.signs box30312_12_gram31_run0 0 0 5 11 (-81134029434228) false = box30312_12_gram31_left := by decide +kernel

private def box30312_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram31_run0 0 0 5 11 (-81134029434228) true).map Grid.toRows)
private def box30312_12_gram31_right : Option (Grid 12) := box30312_12_gram31_rightRows.map Grid.ofRows
private theorem box30312_12_gram31_right_eq : splitChild? row30312Orientation.signs box30312_12_gram31_run0 0 0 5 11 (-81134029434228) true = box30312_12_gram31_right := by decide +kernel

private def box30312_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram31_left.bind (run row30312Orientation.signs 32 0x8174748371838743814374924392438293728742873274324271321082ba81bab8a93184b853b372437274324271536198413120321085ba81bab8a943a85376b27681948293a4927492a392439293726372317276b1427198413120321081bab8a993b7317672a571a57195a97598a481947492637276b185b1a491ba613120321081ba31b7a7b597b591b5b1a5))).map Grid.toRows)
private def box30312_12_gram32_run0 : Option (Grid 12) := box30312_12_gram32_run0Rows.map Grid.ofRows
private theorem box30312_12_gram32_run0_eq : (box30312_12_gram31_left.bind (run row30312Orientation.signs 32 0x8174748371838743814374924392438293728742873274324271321082ba81bab8a93184b853b372437274324271536198413120321085ba81bab8a943a85376b27681948293a4927492a392439293726372317276b1427198413120321081bab8a993b7317672a571a57195a97598a481947492637276b185b1a491ba613120321081ba31b7a7b597b591b5b1a5)) = box30312_12_gram32_run0 := by decide +kernel

private def box30312_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram32_run0.bind (run row30312Orientation.signs 32 0x8174748371838743814374924392438293728742873274324271321082ba81bab8a93184b853b372437274324271536198413120321085ba81bab8a943a85376b27681948293a4927492a3924392))).map Grid.toRows)
private def box30312_12_gram32_run32 : Option (Grid 12) := box30312_12_gram32_run32Rows.map Grid.ofRows
private theorem box30312_12_gram32_run32_eq : (box30312_12_gram32_run0.bind (run row30312Orientation.signs 32 0x8174748371838743814374924392438293728742873274324271321082ba81bab8a93184b853b372437274324271536198413120321085ba81bab8a943a85376b27681948293a4927492a3924392)) = box30312_12_gram32_run32 := by decide +kernel

private def box30312_12_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram32_run32.bind (run row30312Orientation.signs 7 0x8174748371838743814374924392))).map Grid.toRows)
private def box30312_12_gram32_run64 : Option (Grid 12) := box30312_12_gram32_run64Rows.map Grid.ofRows
private theorem box30312_12_gram32_run64_eq : (box30312_12_gram32_run32.bind (run row30312Orientation.signs 7 0x8174748371838743814374924392)) = box30312_12_gram32_run64 := by decide +kernel

private theorem box30312_12_gram32_run : box30312_12_gram31_left.bind (run row30312Orientation.signs 71 0x8174748371838743814374924392438293728742873274324271321082ba81bab8a93184b853b372437274324271536198413120321085ba81bab8a943a85376b27681948293a4927492a392439293726372317276b1427198413120321081bab8a993b7317672a571a57195a97598a481947492637276b185b1a491ba613120321081ba31b7a7b597b591b5b1a5) = box30312_12_gram32_run64 :=
  run_from_eq row30312Orientation.signs 32 39 0x8174748371838743814374924392438293728742873274324271321082ba81bab8a93184b853b372437274324271536198413120321085ba81bab8a943a85376b27681948293a4927492a392439293726372317276b1427198413120321081bab8a993b7317672a571a57195a97598a481947492637276b185b1a491ba613120321081ba31b7a7b597b591b5b1a5 box30312_12_gram32_run0_eq (run_from_eq row30312Orientation.signs 32 7 0x8174748371838743814374924392438293728742873274324271321082ba81bab8a93184b853b372437274324271536198413120321085ba81bab8a943a85376b27681948293a4927492a3924392 box30312_12_gram32_run32_eq (box30312_12_gram32_run64_eq))

def box30312_12_gram32 : Tree 12 := .close 71 0x8174748371838743814374924392438293728742873274324271321082ba81bab8a93184b853b372437274324271536198413120321085ba81bab8a943a85376b27681948293a4927492a392439293726372317276b1427198413120321081bab8a993b7317672a571a57195a97598a481947492637276b185b1a491ba613120321081ba31b7a7b597b591b5b1a5
private theorem box30312_12_gram32_checked : box30312_12_gram32.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box30312_12_gram32_run (by decide +kernel)

private def box30312_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram31_right.bind (run row30312Orientation.signs 32 0x3194918498729372437287327432427187413120321082ba81bab8a943a88194a3843184b8538243a4927492a392b3729372437298427432427153613120321085ba82ba81bab8a943a8a49892b65376b276a4927492a392937263723172984276b142713120321096ba82bab8a982a6b276317672a591a571a5a97598a4a4927492637276b185b14271ba6132903120321074b986a993b792b6b2763176a7b597b596b576b5b265b165))).map Grid.toRows)
private def box30312_12_gram33_run0 : Option (Grid 12) := box30312_12_gram33_run0Rows.map Grid.ofRows
private theorem box30312_12_gram33_run0_eq : (box30312_12_gram31_right.bind (run row30312Orientation.signs 32 0x3194918498729372437287327432427187413120321082ba81bab8a943a88194a3843184b8538243a4927492a392b3729372437298427432427153613120321085ba82ba81bab8a943a8a49892b65376b276a4927492a392937263723172984276b142713120321096ba82bab8a982a6b276317672a591a571a5a97598a4a4927492637276b185b14271ba6132903120321074b986a993b792b6b2763176a7b597b596b576b5b265b165)) = box30312_12_gram33_run0 := by decide +kernel

private def box30312_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram33_run0.bind (run row30312Orientation.signs 32 0x3194918498729372437287327432427187413120321082ba81bab8a943a88194a3843184b8538243a4927492a392b3729372437298427432427153613120321085ba82ba81bab8a943a8a49892b65376b276a4927492a392937263723172984276b142713120321096ba))).map Grid.toRows)
private def box30312_12_gram33_run32 : Option (Grid 12) := box30312_12_gram33_run32Rows.map Grid.ofRows
private theorem box30312_12_gram33_run32_eq : (box30312_12_gram33_run0.bind (run row30312Orientation.signs 32 0x3194918498729372437287327432427187413120321082ba81bab8a943a88194a3843184b8538243a4927492a392b3729372437298427432427153613120321085ba82ba81bab8a943a8a49892b65376b276a4927492a392937263723172984276b142713120321096ba)) = box30312_12_gram33_run32 := by decide +kernel

private def box30312_12_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram33_run32.bind (run row30312Orientation.signs 21 0x3194918498729372437287327432427187413120321082ba81bab8a943a88194a3843184b8538243a492))).map Grid.toRows)
private def box30312_12_gram33_run64 : Option (Grid 12) := box30312_12_gram33_run64Rows.map Grid.ofRows
private theorem box30312_12_gram33_run64_eq : (box30312_12_gram33_run32.bind (run row30312Orientation.signs 21 0x3194918498729372437287327432427187413120321082ba81bab8a943a88194a3843184b8538243a492)) = box30312_12_gram33_run64 := by decide +kernel

private theorem box30312_12_gram33_run : box30312_12_gram31_right.bind (run row30312Orientation.signs 85 0x3194918498729372437287327432427187413120321082ba81bab8a943a88194a3843184b8538243a4927492a392b3729372437298427432427153613120321085ba82ba81bab8a943a8a49892b65376b276a4927492a392937263723172984276b142713120321096ba82bab8a982a6b276317672a591a571a5a97598a4a4927492637276b185b14271ba6132903120321074b986a993b792b6b2763176a7b597b596b576b5b265b165) = box30312_12_gram33_run64 :=
  run_from_eq row30312Orientation.signs 32 53 0x3194918498729372437287327432427187413120321082ba81bab8a943a88194a3843184b8538243a4927492a392b3729372437298427432427153613120321085ba82ba81bab8a943a8a49892b65376b276a4927492a392937263723172984276b142713120321096ba82bab8a982a6b276317672a591a571a5a97598a4a4927492637276b185b14271ba6132903120321074b986a993b792b6b2763176a7b597b596b576b5b265b165 box30312_12_gram33_run0_eq (run_from_eq row30312Orientation.signs 32 21 0x3194918498729372437287327432427187413120321082ba81bab8a943a88194a3843184b8538243a4927492a392b3729372437298427432427153613120321085ba82ba81bab8a943a8a49892b65376b276a4927492a392937263723172984276b142713120321096ba box30312_12_gram33_run32_eq (box30312_12_gram33_run64_eq))

def box30312_12_gram33 : Tree 12 := .close 85 0x3194918498729372437287327432427187413120321082ba81bab8a943a88194a3843184b8538243a4927492a392b3729372437298427432427153613120321085ba82ba81bab8a943a8a49892b65376b276a4927492a392937263723172984276b142713120321096ba82bab8a982a6b276317672a591a571a5a97598a4a4927492637276b185b14271ba6132903120321074b986a993b792b6b2763176a7b597b596b576b5b265b165
private theorem box30312_12_gram33_checked : box30312_12_gram33.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box30312_12_gram33_run (by decide +kernel)

def box30312_12_gram31 : Tree 12 := .split 23 0xb8a9b4a9a492427131207492637290a14271327096ba70a57492a062605276b14271ba617021502121a6b165a165 5 11 (-81134029434228) box30312_12_gram32 box30312_12_gram33
private theorem box30312_12_gram31_checked : box30312_12_gram31.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box30312_12_gram31_run box30312_12_gram31_left_eq box30312_12_gram31_right_eq box30312_12_gram32_checked box30312_12_gram33_checked

def box30312_12_gram27 : Tree 12 := .split 14 0xb372a06260529651502172a591a5a975a765b265a265716521656152 1 6 (28652890089831) box30312_12_gram28 box30312_12_gram31
private theorem box30312_12_gram27_checked : box30312_12_gram27.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box30312_12_gram27_run box30312_12_gram27_left_eq box30312_12_gram27_right_eq box30312_12_gram28_checked box30312_12_gram31_checked

def box30312_12_gram25 : Tree 12 := .split 7 0xb2a9a975ba6174b9a7b597b5b165 5 6 (63561867206871) box30312_12_gram26 box30312_12_gram27
private theorem box30312_12_gram25_checked : box30312_12_gram25.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box30312_12_gram25_run box30312_12_gram25_left_eq box30312_12_gram25_right_eq box30312_12_gram26_checked box30312_12_gram27_checked

def box30312_12_gram23 : Tree 12 := .split 8 0xb37242519051b4a954a9b2a9a265ba61 5 11 (-92043203024182) box30312_12_gram24 box30312_12_gram25
private theorem box30312_12_gram23_checked : box30312_12_gram23.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box30312_12_gram23_run box30312_12_gram23_left_eq box30312_12_gram23_right_eq box30312_12_gram24_checked box30312_12_gram25_checked

def box30312_12_gram11 : Tree 12 := .split 2 0xb1a5b195 1 6 (12251425938907) box30312_12_gram12 box30312_12_gram23
private theorem box30312_12_gram11_checked : box30312_12_gram11.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box30312_12_gram11_run box30312_12_gram11_left_eq box30312_12_gram11_right_eq box30312_12_gram12_checked box30312_12_gram23_checked

private def box30312_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram10_right.bind (run row30312Orientation.signs 3 0x97b5b59797b5))).map Grid.toRows)
private def box30312_12_gram34_run0 : Option (Grid 12) := box30312_12_gram34_run0Rows.map Grid.ofRows
private theorem box30312_12_gram34_run0_eq : (box30312_12_gram10_right.bind (run row30312Orientation.signs 3 0x97b5b59797b5)) = box30312_12_gram34_run0 := by decide +kernel

private theorem box30312_12_gram34_run : box30312_12_gram10_right.bind (run row30312Orientation.signs 3 0x97b5b59797b5) = box30312_12_gram34_run0 :=
  box30312_12_gram34_run0_eq

def box30312_12_gram34 : Tree 12 := .close 3 0x97b5b59797b5
private theorem box30312_12_gram34_checked : box30312_12_gram34.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box30312_12_gram34_run (by decide +kernel)

def box30312_12_gram10 : Tree 12 := .split 0 0x0 5 11 (-70224855844274) box30312_12_gram11 box30312_12_gram34
theorem box30312_12_gram10_checked : box30312_12_gram10.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box30312_12_gram10_run box30312_12_gram10_left_eq box30312_12_gram10_right_eq box30312_12_gram11_checked box30312_12_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
