module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box10.Bounds

/-! # Gram checks for row 30312 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram13_left.bind (run row30312Orientation.signs 1 0xa062))).map Grid.toRows)
private def box30312_10_gram14_run0 : Option (Grid 12) := box30312_10_gram14_run0Rows.map Grid.ofRows
private theorem box30312_10_gram14_run0_eq : (box30312_10_gram13_left.bind (run row30312Orientation.signs 1 0xa062)) = box30312_10_gram14_run0 := by decide +kernel

private theorem box30312_10_gram14_run : box30312_10_gram13_left.bind (run row30312Orientation.signs 1 0xa062) = box30312_10_gram14_run0 :=
  box30312_10_gram14_run0_eq

private def box30312_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram14_run0 0 0 5 11 (-69045461318200) false).map Grid.toRows)
private def box30312_10_gram14_left : Option (Grid 12) := box30312_10_gram14_leftRows.map Grid.ofRows
private theorem box30312_10_gram14_left_eq : splitChild? row30312Orientation.signs box30312_10_gram14_run0 0 0 5 11 (-69045461318200) false = box30312_10_gram14_left := by decide +kernel

private def box30312_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram14_run0 0 0 5 11 (-69045461318200) true).map Grid.toRows)
private def box30312_10_gram14_right : Option (Grid 12) := box30312_10_gram14_rightRows.map Grid.ofRows
private theorem box30312_10_gram14_right_eq : splitChild? row30312Orientation.signs box30312_10_gram14_run0 0 0 5 11 (-69045461318200) true = box30312_10_gram14_right := by decide +kernel

private def box30312_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195))).map Grid.toRows)
private def box30312_10_gram15_run0 : Option (Grid 12) := box30312_10_gram15_run0Rows.map Grid.ofRows
private theorem box30312_10_gram15_run0_eq : (box30312_10_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195)) = box30312_10_gram15_run0 := by decide +kernel

private theorem box30312_10_gram15_run : box30312_10_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195) = box30312_10_gram15_run0 :=
  box30312_10_gram15_run0_eq

private def box30312_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram15_run0 0 0 1 6 (11102940811183) false).map Grid.toRows)
private def box30312_10_gram15_left : Option (Grid 12) := box30312_10_gram15_leftRows.map Grid.ofRows
private theorem box30312_10_gram15_left_eq : splitChild? row30312Orientation.signs box30312_10_gram15_run0 0 0 1 6 (11102940811183) false = box30312_10_gram15_left := by decide +kernel

private def box30312_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram15_run0 0 0 1 6 (11102940811183) true).map Grid.toRows)
private def box30312_10_gram15_right : Option (Grid 12) := box30312_10_gram15_rightRows.map Grid.ofRows
private theorem box30312_10_gram15_right_eq : splitChild? row30312Orientation.signs box30312_10_gram15_run0 0 0 1 6 (11102940811183) true = box30312_10_gram15_right := by decide +kernel

private def box30312_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram15_left.bind (run row30312Orientation.signs 2 0x90515061))).map Grid.toRows)
private def box30312_10_gram16_run0 : Option (Grid 12) := box30312_10_gram16_run0Rows.map Grid.ofRows
private theorem box30312_10_gram16_run0_eq : (box30312_10_gram15_left.bind (run row30312Orientation.signs 2 0x90515061)) = box30312_10_gram16_run0 := by decide +kernel

private theorem box30312_10_gram16_run : box30312_10_gram15_left.bind (run row30312Orientation.signs 2 0x90515061) = box30312_10_gram16_run0 :=
  box30312_10_gram16_run0_eq

private def box30312_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram16_run0 0 0 5 6 (56221917773703) false).map Grid.toRows)
private def box30312_10_gram16_left : Option (Grid 12) := box30312_10_gram16_leftRows.map Grid.ofRows
private theorem box30312_10_gram16_left_eq : splitChild? row30312Orientation.signs box30312_10_gram16_run0 0 0 5 6 (56221917773703) false = box30312_10_gram16_left := by decide +kernel

private def box30312_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram16_run0 0 0 5 6 (56221917773703) true).map Grid.toRows)
private def box30312_10_gram16_right : Option (Grid 12) := box30312_10_gram16_rightRows.map Grid.ofRows
private theorem box30312_10_gram16_right_eq : splitChild? row30312Orientation.signs box30312_10_gram16_run0 0 0 5 6 (56221917773703) true = box30312_10_gram16_right := by decide +kernel

private def box30312_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram16_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_10_gram17_run0 : Option (Grid 12) := box30312_10_gram17_run0Rows.map Grid.ofRows
private theorem box30312_10_gram17_run0_eq : (box30312_10_gram16_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_10_gram17_run0 := by decide +kernel

private theorem box30312_10_gram17_run : box30312_10_gram16_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_10_gram17_run0 :=
  box30312_10_gram17_run0_eq

def box30312_10_gram17 : Tree 12 := .close 1 0xa652
private theorem box30312_10_gram17_checked : box30312_10_gram17.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box30312_10_gram17_run (by decide +kernel)

private def box30312_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram16_right.bind (run row30312Orientation.signs 11 0x82a6b37286a9b2a996a1ba61a9759175a765a2657165))).map Grid.toRows)
private def box30312_10_gram18_run0 : Option (Grid 12) := box30312_10_gram18_run0Rows.map Grid.ofRows
private theorem box30312_10_gram18_run0_eq : (box30312_10_gram16_right.bind (run row30312Orientation.signs 11 0x82a6b37286a9b2a996a1ba61a9759175a765a2657165)) = box30312_10_gram18_run0 := by decide +kernel

private theorem box30312_10_gram18_run : box30312_10_gram16_right.bind (run row30312Orientation.signs 11 0x82a6b37286a9b2a996a1ba61a9759175a765a2657165) = box30312_10_gram18_run0 :=
  box30312_10_gram18_run0_eq

private def box30312_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram18_run0 0 0 5 11 (-91365332545175) false).map Grid.toRows)
private def box30312_10_gram18_left : Option (Grid 12) := box30312_10_gram18_leftRows.map Grid.ofRows
private theorem box30312_10_gram18_left_eq : splitChild? row30312Orientation.signs box30312_10_gram18_run0 0 0 5 11 (-91365332545175) false = box30312_10_gram18_left := by decide +kernel

private def box30312_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram18_run0 0 0 5 11 (-91365332545175) true).map Grid.toRows)
private def box30312_10_gram18_right : Option (Grid 12) := box30312_10_gram18_rightRows.map Grid.ofRows
private theorem box30312_10_gram18_right_eq : splitChild? row30312Orientation.signs box30312_10_gram18_run0 0 0 5 11 (-91365332545175) true = box30312_10_gram18_right := by decide +kernel

private def box30312_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram18_left.bind (run row30312Orientation.signs 32 0x927392434392937293424271321074a843a83176a392937263728732a4b1876193619341823131203210b4a982a9a498317672a5a9759372637276b1a76198413120321096ba81ba74b9b8a9b4a931b772a521a57195a97598a48194a491ba61a7b597b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_10_gram19_run0 : Option (Grid 12) := box30312_10_gram19_run0Rows.map Grid.ofRows
private theorem box30312_10_gram19_run0_eq : (box30312_10_gram18_left.bind (run row30312Orientation.signs 32 0x927392434392937293424271321074a843a83176a392937263728732a4b1876193619341823131203210b4a982a9a498317672a5a9759372637276b1a76198413120321096ba81ba74b9b8a9b4a931b772a521a57195a97598a48194a491ba61a7b597b5a1b591b5b1a5b195)) = box30312_10_gram19_run0 := by decide +kernel

private def box30312_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram19_run0.bind (run row30312Orientation.signs 22 0x927392434392937293424271321074a843a83176a392937263728732a4b1876193619341823131203210b4a9))).map Grid.toRows)
private def box30312_10_gram19_run32 : Option (Grid 12) := box30312_10_gram19_run32Rows.map Grid.ofRows
private theorem box30312_10_gram19_run32_eq : (box30312_10_gram19_run0.bind (run row30312Orientation.signs 22 0x927392434392937293424271321074a843a83176a392937263728732a4b1876193619341823131203210b4a9)) = box30312_10_gram19_run32 := by decide +kernel

private theorem box30312_10_gram19_run : box30312_10_gram18_left.bind (run row30312Orientation.signs 54 0x927392434392937293424271321074a843a83176a392937263728732a4b1876193619341823131203210b4a982a9a498317672a5a9759372637276b1a76198413120321096ba81ba74b9b8a9b4a931b772a521a57195a97598a48194a491ba61a7b597b5a1b591b5b1a5b195) = box30312_10_gram19_run32 :=
  run_from_eq row30312Orientation.signs 32 22 0x927392434392937293424271321074a843a83176a392937263728732a4b1876193619341823131203210b4a982a9a498317672a5a9759372637276b1a76198413120321096ba81ba74b9b8a9b4a931b772a521a57195a97598a48194a491ba61a7b597b5a1b591b5b1a5b195 box30312_10_gram19_run0_eq (box30312_10_gram19_run32_eq)

def box30312_10_gram19 : Tree 12 := .close 54 0x927392434392937293424271321074a843a83176a392937263728732a4b1876193619341823131203210b4a982a9a498317672a5a9759372637276b1a76198413120321096ba81ba74b9b8a9b4a931b772a521a57195a97598a48194a491ba61a7b597b5a1b591b5b1a5b195
private theorem box30312_10_gram19_checked : box30312_10_gram19.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box30312_10_gram19_run (by decide +kernel)

private def box30312_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram18_right.bind (run row30312Orientation.signs 12 0xa09290a174b9b4a942a9a975a09290a1a7b597b5a1b5b195))).map Grid.toRows)
private def box30312_10_gram20_run0 : Option (Grid 12) := box30312_10_gram20_run0Rows.map Grid.ofRows
private theorem box30312_10_gram20_run0_eq : (box30312_10_gram18_right.bind (run row30312Orientation.signs 12 0xa09290a174b9b4a942a9a975a09290a1a7b597b5a1b5b195)) = box30312_10_gram20_run0 := by decide +kernel

private theorem box30312_10_gram20_run : box30312_10_gram18_right.bind (run row30312Orientation.signs 12 0xa09290a174b9b4a942a9a975a09290a1a7b597b5a1b5b195) = box30312_10_gram20_run0 :=
  box30312_10_gram20_run0_eq

private def box30312_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram20_run0 0 0 1 6 (-7214666899705) false).map Grid.toRows)
private def box30312_10_gram20_left : Option (Grid 12) := box30312_10_gram20_leftRows.map Grid.ofRows
private theorem box30312_10_gram20_left_eq : splitChild? row30312Orientation.signs box30312_10_gram20_run0 0 0 1 6 (-7214666899705) false = box30312_10_gram20_left := by decide +kernel

private def box30312_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram20_run0 0 0 1 6 (-7214666899705) true).map Grid.toRows)
private def box30312_10_gram20_right : Option (Grid 12) := box30312_10_gram20_rightRows.map Grid.ofRows
private theorem box30312_10_gram20_right_eq : splitChild? row30312Orientation.signs box30312_10_gram20_run0 0 0 1 6 (-7214666899705) true = box30312_10_gram20_right := by decide +kernel

private def box30312_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram20_left.bind (run row30312Orientation.signs 32 0x32103176b372637232103176749263724271321031767492637242713290312093b7217590a1b27672a5a975a092b37276b190a1a7613270b2a9a9759175b16571652165ba61a761))).map Grid.toRows)
private def box30312_10_gram21_run0 : Option (Grid 12) := box30312_10_gram21_run0Rows.map Grid.ofRows
private theorem box30312_10_gram21_run0_eq : (box30312_10_gram20_left.bind (run row30312Orientation.signs 32 0x32103176b372637232103176749263724271321031767492637242713290312093b7217590a1b27672a5a975a092b37276b190a1a7613270b2a9a9759175b16571652165ba61a761)) = box30312_10_gram21_run0 := by decide +kernel

private def box30312_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram21_run0.bind (run row30312Orientation.signs 4 0x32103176b3726372))).map Grid.toRows)
private def box30312_10_gram21_run32 : Option (Grid 12) := box30312_10_gram21_run32Rows.map Grid.ofRows
private theorem box30312_10_gram21_run32_eq : (box30312_10_gram21_run0.bind (run row30312Orientation.signs 4 0x32103176b3726372)) = box30312_10_gram21_run32 := by decide +kernel

private theorem box30312_10_gram21_run : box30312_10_gram20_left.bind (run row30312Orientation.signs 36 0x32103176b372637232103176749263724271321031767492637242713290312093b7217590a1b27672a5a975a092b37276b190a1a7613270b2a9a9759175b16571652165ba61a761) = box30312_10_gram21_run32 :=
  run_from_eq row30312Orientation.signs 32 4 0x32103176b372637232103176749263724271321031767492637242713290312093b7217590a1b27672a5a975a092b37276b190a1a7613270b2a9a9759175b16571652165ba61a761 box30312_10_gram21_run0_eq (box30312_10_gram21_run32_eq)

private def box30312_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram21_run32 0 0 5 6 (69324941359285) false).map Grid.toRows)
private def box30312_10_gram21_left : Option (Grid 12) := box30312_10_gram21_leftRows.map Grid.ofRows
private theorem box30312_10_gram21_left_eq : splitChild? row30312Orientation.signs box30312_10_gram21_run32 0 0 5 6 (69324941359285) false = box30312_10_gram21_left := by decide +kernel

private def box30312_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram21_run32 0 0 5 6 (69324941359285) true).map Grid.toRows)
private def box30312_10_gram21_right : Option (Grid 12) := box30312_10_gram21_rightRows.map Grid.ofRows
private theorem box30312_10_gram21_right_eq : splitChild? row30312Orientation.signs box30312_10_gram21_run32 0 0 5 6 (69324941359285) true = box30312_10_gram21_right := by decide +kernel

private def box30312_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram21_left.bind (run row30312Orientation.signs 3 0xa26565a2a265))).map Grid.toRows)
private def box30312_10_gram22_run0 : Option (Grid 12) := box30312_10_gram22_run0Rows.map Grid.ofRows
private theorem box30312_10_gram22_run0_eq : (box30312_10_gram21_left.bind (run row30312Orientation.signs 3 0xa26565a2a265)) = box30312_10_gram22_run0 := by decide +kernel

private theorem box30312_10_gram22_run : box30312_10_gram21_left.bind (run row30312Orientation.signs 3 0xa26565a2a265) = box30312_10_gram22_run0 :=
  box30312_10_gram22_run0_eq

def box30312_10_gram22 : Tree 12 := .close 3 0xa26565a2a265
private theorem box30312_10_gram22_checked : box30312_10_gram22.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box30312_10_gram22_run (by decide +kernel)

private def box30312_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram21_right.bind (run row30312Orientation.signs 32 0x71949184983274324271321082ba81bab8a943a831b7b376b276317698a47492a3929372637276b1a49174914271ba61b36197513120321031b7317672a5a9759175a765a265b165a1657165216563727651))).map Grid.toRows)
private def box30312_10_gram23_run0 : Option (Grid 12) := box30312_10_gram23_run0Rows.map Grid.ofRows
private theorem box30312_10_gram23_run0_eq : (box30312_10_gram21_right.bind (run row30312Orientation.signs 32 0x71949184983274324271321082ba81bab8a943a831b7b376b276317698a47492a3929372637276b1a49174914271ba61b36197513120321031b7317672a5a9759175a765a265b165a1657165216563727651)) = box30312_10_gram23_run0 := by decide +kernel

private def box30312_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram23_run0.bind (run row30312Orientation.signs 9 0x71949184983274324271321082ba81bab8a9))).map Grid.toRows)
private def box30312_10_gram23_run32 : Option (Grid 12) := box30312_10_gram23_run32Rows.map Grid.ofRows
private theorem box30312_10_gram23_run32_eq : (box30312_10_gram23_run0.bind (run row30312Orientation.signs 9 0x71949184983274324271321082ba81bab8a9)) = box30312_10_gram23_run32 := by decide +kernel

private theorem box30312_10_gram23_run : box30312_10_gram21_right.bind (run row30312Orientation.signs 41 0x71949184983274324271321082ba81bab8a943a831b7b376b276317698a47492a3929372637276b1a49174914271ba61b36197513120321031b7317672a5a9759175a765a265b165a1657165216563727651) = box30312_10_gram23_run32 :=
  run_from_eq row30312Orientation.signs 32 9 0x71949184983274324271321082ba81bab8a943a831b7b376b276317698a47492a3929372637276b1a49174914271ba61b36197513120321031b7317672a5a9759175a765a265b165a1657165216563727651 box30312_10_gram23_run0_eq (box30312_10_gram23_run32_eq)

def box30312_10_gram23 : Tree 12 := .close 41 0x71949184983274324271321082ba81bab8a943a831b7b376b276317698a47492a3929372637276b1a49174914271ba61b36197513120321031b7317672a5a9759175a765a265b165a1657165216563727651
private theorem box30312_10_gram23_checked : box30312_10_gram23.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box30312_10_gram23_run (by decide +kernel)

def box30312_10_gram21 : Tree 12 := .split 36 0x32103176b372637232103176749263724271321031767492637242713290312093b7217590a1b27672a5a975a092b37276b190a1a7613270b2a9a9759175b16571652165ba61a761 5 6 (69324941359285) box30312_10_gram22 box30312_10_gram23
private theorem box30312_10_gram21_checked : box30312_10_gram21.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box30312_10_gram21_run box30312_10_gram21_left_eq box30312_10_gram21_right_eq box30312_10_gram22_checked box30312_10_gram23_checked

private theorem box30312_10_gram24_run : box30312_10_gram20_right.bind (run row30312Orientation.signs 0 0x0) = box30312_10_gram20_right :=
  run_from_zero row30312Orientation.signs 0 box30312_10_gram20_right

private def box30312_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram20_right 0 0 5 6 (69324941359285) false).map Grid.toRows)
private def box30312_10_gram24_left : Option (Grid 12) := box30312_10_gram24_leftRows.map Grid.ofRows
private theorem box30312_10_gram24_left_eq : splitChild? row30312Orientation.signs box30312_10_gram20_right 0 0 5 6 (69324941359285) false = box30312_10_gram24_left := by decide +kernel

private def box30312_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram20_right 0 0 5 6 (69324941359285) true).map Grid.toRows)
private def box30312_10_gram24_right : Option (Grid 12) := box30312_10_gram24_rightRows.map Grid.ofRows
private theorem box30312_10_gram24_right_eq : splitChild? row30312Orientation.signs box30312_10_gram20_right 0 0 5 6 (69324941359285) true = box30312_10_gram24_right := by decide +kernel

private def box30312_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram24_left.bind (run row30312Orientation.signs 3 0xa26565a2a265))).map Grid.toRows)
private def box30312_10_gram25_run0 : Option (Grid 12) := box30312_10_gram25_run0Rows.map Grid.ofRows
private theorem box30312_10_gram25_run0_eq : (box30312_10_gram24_left.bind (run row30312Orientation.signs 3 0xa26565a2a265)) = box30312_10_gram25_run0 := by decide +kernel

private theorem box30312_10_gram25_run : box30312_10_gram24_left.bind (run row30312Orientation.signs 3 0xa26565a2a265) = box30312_10_gram25_run0 :=
  box30312_10_gram25_run0_eq

def box30312_10_gram25 : Tree 12 := .close 3 0xa26565a2a265
private theorem box30312_10_gram25_checked : box30312_10_gram25.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box30312_10_gram25_run (by decide +kernel)

private def box30312_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram24_right.bind (run row30312Orientation.signs 32 0x31a8a398819491849842934298324271312082ba81bab8a98293b853b3729372984274324271321085bab8a9b8a685a682a6537674324271863143a881947492a39293726372427193613120321081ba317698a463723120321096bab8a9b2763176637276b1a491ba61327096b572a5a9759175a765b265a265b165a16571652165))).map Grid.toRows)
private def box30312_10_gram26_run0 : Option (Grid 12) := box30312_10_gram26_run0Rows.map Grid.ofRows
private theorem box30312_10_gram26_run0_eq : (box30312_10_gram24_right.bind (run row30312Orientation.signs 32 0x31a8a398819491849842934298324271312082ba81bab8a98293b853b3729372984274324271321085bab8a9b8a685a682a6537674324271863143a881947492a39293726372427193613120321081ba317698a463723120321096bab8a9b2763176637276b1a491ba61327096b572a5a9759175a765b265a265b165a16571652165)) = box30312_10_gram26_run0 := by decide +kernel

private def box30312_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram26_run0.bind (run row30312Orientation.signs 32 0x31a8a398819491849842934298324271312082ba81bab8a98293b853b3729372984274324271321085bab8a9b8a685a682a6537674324271863143a881947492a392))).map Grid.toRows)
private def box30312_10_gram26_run32 : Option (Grid 12) := box30312_10_gram26_run32Rows.map Grid.ofRows
private theorem box30312_10_gram26_run32_eq : (box30312_10_gram26_run0.bind (run row30312Orientation.signs 32 0x31a8a398819491849842934298324271312082ba81bab8a98293b853b3729372984274324271321085bab8a9b8a685a682a6537674324271863143a881947492a392)) = box30312_10_gram26_run32 := by decide +kernel

private def box30312_10_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram26_run32.bind (run row30312Orientation.signs 1 0x31a8))).map Grid.toRows)
private def box30312_10_gram26_run64 : Option (Grid 12) := box30312_10_gram26_run64Rows.map Grid.ofRows
private theorem box30312_10_gram26_run64_eq : (box30312_10_gram26_run32.bind (run row30312Orientation.signs 1 0x31a8)) = box30312_10_gram26_run64 := by decide +kernel

private theorem box30312_10_gram26_run : box30312_10_gram24_right.bind (run row30312Orientation.signs 65 0x31a8a398819491849842934298324271312082ba81bab8a98293b853b3729372984274324271321085bab8a9b8a685a682a6537674324271863143a881947492a39293726372427193613120321081ba317698a463723120321096bab8a9b2763176637276b1a491ba61327096b572a5a9759175a765b265a265b165a16571652165) = box30312_10_gram26_run64 :=
  run_from_eq row30312Orientation.signs 32 33 0x31a8a398819491849842934298324271312082ba81bab8a98293b853b3729372984274324271321085bab8a9b8a685a682a6537674324271863143a881947492a39293726372427193613120321081ba317698a463723120321096bab8a9b2763176637276b1a491ba61327096b572a5a9759175a765b265a265b165a16571652165 box30312_10_gram26_run0_eq (run_from_eq row30312Orientation.signs 32 1 0x31a8a398819491849842934298324271312082ba81bab8a98293b853b3729372984274324271321085bab8a9b8a685a682a6537674324271863143a881947492a392 box30312_10_gram26_run32_eq (box30312_10_gram26_run64_eq))

def box30312_10_gram26 : Tree 12 := .close 65 0x31a8a398819491849842934298324271312082ba81bab8a98293b853b3729372984274324271321085bab8a9b8a685a682a6537674324271863143a881947492a39293726372427193613120321081ba317698a463723120321096bab8a9b2763176637276b1a491ba61327096b572a5a9759175a765b265a265b165a16571652165
private theorem box30312_10_gram26_checked : box30312_10_gram26.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box30312_10_gram26_run (by decide +kernel)

def box30312_10_gram24 : Tree 12 := .split 0 0x0 5 6 (69324941359285) box30312_10_gram25 box30312_10_gram26
private theorem box30312_10_gram24_checked : box30312_10_gram24.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box30312_10_gram24_run box30312_10_gram24_left_eq box30312_10_gram24_right_eq box30312_10_gram25_checked box30312_10_gram26_checked

def box30312_10_gram20 : Tree 12 := .split 12 0xa09290a174b9b4a942a9a975a09290a1a7b597b5a1b5b195 1 6 (-7214666899705) box30312_10_gram21 box30312_10_gram24
private theorem box30312_10_gram20_checked : box30312_10_gram20.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box30312_10_gram20_run box30312_10_gram20_left_eq box30312_10_gram20_right_eq box30312_10_gram21_checked box30312_10_gram24_checked

def box30312_10_gram18 : Tree 12 := .split 11 0x82a6b37286a9b2a996a1ba61a9759175a765a2657165 5 11 (-91365332545175) box30312_10_gram19 box30312_10_gram20
private theorem box30312_10_gram18_checked : box30312_10_gram18.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box30312_10_gram18_run box30312_10_gram18_left_eq box30312_10_gram18_right_eq box30312_10_gram19_checked box30312_10_gram20_checked

def box30312_10_gram16 : Tree 12 := .split 2 0x90515061 5 6 (56221917773703) box30312_10_gram17 box30312_10_gram18
private theorem box30312_10_gram16_checked : box30312_10_gram16.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box30312_10_gram16_run box30312_10_gram16_left_eq box30312_10_gram16_right_eq box30312_10_gram17_checked box30312_10_gram18_checked

private def box30312_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram15_right.bind (run row30312Orientation.signs 9 0x42a982a6b37286a9b4a9b2a9a265ba619651))).map Grid.toRows)
private def box30312_10_gram27_run0 : Option (Grid 12) := box30312_10_gram27_run0Rows.map Grid.ofRows
private theorem box30312_10_gram27_run0_eq : (box30312_10_gram15_right.bind (run row30312Orientation.signs 9 0x42a982a6b37286a9b4a9b2a9a265ba619651)) = box30312_10_gram27_run0 := by decide +kernel

private theorem box30312_10_gram27_run : box30312_10_gram15_right.bind (run row30312Orientation.signs 9 0x42a982a6b37286a9b4a9b2a9a265ba619651) = box30312_10_gram27_run0 :=
  box30312_10_gram27_run0_eq

private def box30312_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram27_run0 0 0 5 11 (-91365332545175) false).map Grid.toRows)
private def box30312_10_gram27_left : Option (Grid 12) := box30312_10_gram27_leftRows.map Grid.ofRows
private theorem box30312_10_gram27_left_eq : splitChild? row30312Orientation.signs box30312_10_gram27_run0 0 0 5 11 (-91365332545175) false = box30312_10_gram27_left := by decide +kernel

private def box30312_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram27_run0 0 0 5 11 (-91365332545175) true).map Grid.toRows)
private def box30312_10_gram27_right : Option (Grid 12) := box30312_10_gram27_rightRows.map Grid.ofRows
private theorem box30312_10_gram27_right_eq : splitChild? row30312Orientation.signs box30312_10_gram27_run0 0 0 5 11 (-91365332545175) true = box30312_10_gram27_right := by decide +kernel

private def box30312_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram27_left.bind (run row30312Orientation.signs 32 0xa9839843a3924392937298429742934274324271321043a84293a3929372317293427432a4b14271321082bab4a943a8a4987492a39293723172a491427198413120321081bab8a9b276317672a5a975819474926372a7b176b1425198413120321081ba74b9b8a931b721a672a57195a97598a48194ba61312054b993b7a7b597b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_10_gram28_run0 : Option (Grid 12) := box30312_10_gram28_run0Rows.map Grid.ofRows
private theorem box30312_10_gram28_run0_eq : (box30312_10_gram27_left.bind (run row30312Orientation.signs 32 0xa9839843a3924392937298429742934274324271321043a84293a3929372317293427432a4b14271321082bab4a943a8a4987492a39293723172a491427198413120321081bab8a9b276317672a5a975819474926372a7b176b1425198413120321081ba74b9b8a931b721a672a57195a97598a48194ba61312054b993b7a7b597b5a1b591b5b1a5b195)) = box30312_10_gram28_run0 := by decide +kernel

private def box30312_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram28_run0.bind (run row30312Orientation.signs 32 0xa9839843a3924392937298429742934274324271321043a84293a3929372317293427432a4b14271321082bab4a943a8a4987492a39293723172a491427198413120321081bab8a9b276))).map Grid.toRows)
private def box30312_10_gram28_run32 : Option (Grid 12) := box30312_10_gram28_run32Rows.map Grid.ofRows
private theorem box30312_10_gram28_run32_eq : (box30312_10_gram28_run0.bind (run row30312Orientation.signs 32 0xa9839843a3924392937298429742934274324271321043a84293a3929372317293427432a4b14271321082bab4a943a8a4987492a39293723172a491427198413120321081bab8a9b276)) = box30312_10_gram28_run32 := by decide +kernel

private def box30312_10_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram28_run32.bind (run row30312Orientation.signs 5 0xa9839843a39243929372))).map Grid.toRows)
private def box30312_10_gram28_run64 : Option (Grid 12) := box30312_10_gram28_run64Rows.map Grid.ofRows
private theorem box30312_10_gram28_run64_eq : (box30312_10_gram28_run32.bind (run row30312Orientation.signs 5 0xa9839843a39243929372)) = box30312_10_gram28_run64 := by decide +kernel

private theorem box30312_10_gram28_run : box30312_10_gram27_left.bind (run row30312Orientation.signs 69 0xa9839843a3924392937298429742934274324271321043a84293a3929372317293427432a4b14271321082bab4a943a8a4987492a39293723172a491427198413120321081bab8a9b276317672a5a975819474926372a7b176b1425198413120321081ba74b9b8a931b721a672a57195a97598a48194ba61312054b993b7a7b597b5a1b591b5b1a5b195) = box30312_10_gram28_run64 :=
  run_from_eq row30312Orientation.signs 32 37 0xa9839843a3924392937298429742934274324271321043a84293a3929372317293427432a4b14271321082bab4a943a8a4987492a39293723172a491427198413120321081bab8a9b276317672a5a975819474926372a7b176b1425198413120321081ba74b9b8a931b721a672a57195a97598a48194ba61312054b993b7a7b597b5a1b591b5b1a5b195 box30312_10_gram28_run0_eq (run_from_eq row30312Orientation.signs 32 5 0xa9839843a3924392937298429742934274324271321043a84293a3929372317293427432a4b14271321082bab4a943a8a4987492a39293723172a491427198413120321081bab8a9b276 box30312_10_gram28_run32_eq (box30312_10_gram28_run64_eq))

def box30312_10_gram28 : Tree 12 := .close 69 0xa9839843a3924392937298429742934274324271321043a84293a3929372317293427432a4b14271321082bab4a943a8a4987492a39293723172a491427198413120321081bab8a9b276317672a5a975819474926372a7b176b1425198413120321081ba74b9b8a931b721a672a57195a97598a48194ba61312054b993b7a7b597b5a1b591b5b1a5b195
private theorem box30312_10_gram28_checked : box30312_10_gram28.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box30312_10_gram28_run (by decide +kernel)

private def box30312_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram27_right.bind (run row30312Orientation.signs 2 0x74b997b5))).map Grid.toRows)
private def box30312_10_gram29_run0 : Option (Grid 12) := box30312_10_gram29_run0Rows.map Grid.ofRows
private theorem box30312_10_gram29_run0_eq : (box30312_10_gram27_right.bind (run row30312Orientation.signs 2 0x74b997b5)) = box30312_10_gram29_run0 := by decide +kernel

private theorem box30312_10_gram29_run : box30312_10_gram27_right.bind (run row30312Orientation.signs 2 0x74b997b5) = box30312_10_gram29_run0 :=
  box30312_10_gram29_run0_eq

private def box30312_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram29_run0 0 0 5 6 (62720412973230) false).map Grid.toRows)
private def box30312_10_gram29_left : Option (Grid 12) := box30312_10_gram29_leftRows.map Grid.ofRows
private theorem box30312_10_gram29_left_eq : splitChild? row30312Orientation.signs box30312_10_gram29_run0 0 0 5 6 (62720412973230) false = box30312_10_gram29_left := by decide +kernel

private def box30312_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram29_run0 0 0 5 6 (62720412973230) true).map Grid.toRows)
private def box30312_10_gram29_right : Option (Grid 12) := box30312_10_gram29_rightRows.map Grid.ofRows
private theorem box30312_10_gram29_right_eq : splitChild? row30312Orientation.signs box30312_10_gram29_run0 0 0 5 6 (62720412973230) true = box30312_10_gram29_right := by decide +kernel

private def box30312_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram29_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_10_gram30_run0 : Option (Grid 12) := box30312_10_gram30_run0Rows.map Grid.ofRows
private theorem box30312_10_gram30_run0_eq : (box30312_10_gram29_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_10_gram30_run0 := by decide +kernel

private theorem box30312_10_gram30_run : box30312_10_gram29_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_10_gram30_run0 :=
  box30312_10_gram30_run0_eq

def box30312_10_gram30 : Tree 12 := .close 1 0xa652
private theorem box30312_10_gram30_checked : box30312_10_gram30.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box30312_10_gram30_run (by decide +kernel)

private def box30312_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram29_right.bind (run row30312Orientation.signs 9 0x327093b772a5a765a265b165716521656152))).map Grid.toRows)
private def box30312_10_gram31_run0 : Option (Grid 12) := box30312_10_gram31_run0Rows.map Grid.ofRows
private theorem box30312_10_gram31_run0_eq : (box30312_10_gram29_right.bind (run row30312Orientation.signs 9 0x327093b772a5a765a265b165716521656152)) = box30312_10_gram31_run0 := by decide +kernel

private theorem box30312_10_gram31_run : box30312_10_gram29_right.bind (run row30312Orientation.signs 9 0x327093b772a5a765a265b165716521656152) = box30312_10_gram31_run0 :=
  box30312_10_gram31_run0_eq

private def box30312_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram31_run0 0 0 1 6 (26900248723446) false).map Grid.toRows)
private def box30312_10_gram31_left : Option (Grid 12) := box30312_10_gram31_leftRows.map Grid.ofRows
private theorem box30312_10_gram31_left_eq : splitChild? row30312Orientation.signs box30312_10_gram31_run0 0 0 1 6 (26900248723446) false = box30312_10_gram31_left := by decide +kernel

private def box30312_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram31_run0 0 0 1 6 (26900248723446) true).map Grid.toRows)
private def box30312_10_gram31_right : Option (Grid 12) := box30312_10_gram31_rightRows.map Grid.ofRows
private theorem box30312_10_gram31_right_eq : splitChild? row30312Orientation.signs box30312_10_gram31_run0 0 0 1 6 (26900248723446) true = box30312_10_gram31_right := by decide +kernel

private def box30312_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram31_left.bind (run row30312Orientation.signs 23 0x63723270703232703120749270324271327070327021327072a5703276b1ba61a761702196baa975a1657165ba61))).map Grid.toRows)
private def box30312_10_gram32_run0 : Option (Grid 12) := box30312_10_gram32_run0Rows.map Grid.ofRows
private theorem box30312_10_gram32_run0_eq : (box30312_10_gram31_left.bind (run row30312Orientation.signs 23 0x63723270703232703120749270324271327070327021327072a5703276b1ba61a761702196baa975a1657165ba61)) = box30312_10_gram32_run0 := by decide +kernel

private theorem box30312_10_gram32_run : box30312_10_gram31_left.bind (run row30312Orientation.signs 23 0x63723270703232703120749270324271327070327021327072a5703276b1ba61a761702196baa975a1657165ba61) = box30312_10_gram32_run0 :=
  box30312_10_gram32_run0_eq

private def box30312_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram32_run0 0 0 5 11 (-80205396931688) false).map Grid.toRows)
private def box30312_10_gram32_left : Option (Grid 12) := box30312_10_gram32_leftRows.map Grid.ofRows
private theorem box30312_10_gram32_left_eq : splitChild? row30312Orientation.signs box30312_10_gram32_run0 0 0 5 11 (-80205396931688) false = box30312_10_gram32_left := by decide +kernel

private def box30312_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram32_run0 0 0 5 11 (-80205396931688) true).map Grid.toRows)
private def box30312_10_gram32_right : Option (Grid 12) := box30312_10_gram32_rightRows.map Grid.ofRows
private theorem box30312_10_gram32_right_eq : splitChild? row30312Orientation.signs box30312_10_gram32_run0 0 0 5 11 (-80205396931688) true = box30312_10_gram32_right := by decide +kernel

private def box30312_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram32_left.bind (run row30312Orientation.signs 32 0xb1959184987287428732321082ba81bab8a931768293b8537492b3729372637276b1427198413120321085ba81bab8a953b7b276317672a57195a97598a481947492b372637276b185b1a491ba61321081bab8a93176a9b5a7b597b576b5a1b591b5b1a5b195b265))).map Grid.toRows)
private def box30312_10_gram33_run0 : Option (Grid 12) := box30312_10_gram33_run0Rows.map Grid.ofRows
private theorem box30312_10_gram33_run0_eq : (box30312_10_gram32_left.bind (run row30312Orientation.signs 32 0xb1959184987287428732321082ba81bab8a931768293b8537492b3729372637276b1427198413120321085ba81bab8a953b7b276317672a57195a97598a481947492b372637276b185b1a491ba61321081bab8a93176a9b5a7b597b576b5a1b591b5b1a5b195b265)) = box30312_10_gram33_run0 := by decide +kernel

private def box30312_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram33_run0.bind (run row30312Orientation.signs 20 0xb1959184987287428732321082ba81bab8a931768293b8537492b3729372637276b1427198413120))).map Grid.toRows)
private def box30312_10_gram33_run32 : Option (Grid 12) := box30312_10_gram33_run32Rows.map Grid.ofRows
private theorem box30312_10_gram33_run32_eq : (box30312_10_gram33_run0.bind (run row30312Orientation.signs 20 0xb1959184987287428732321082ba81bab8a931768293b8537492b3729372637276b1427198413120)) = box30312_10_gram33_run32 := by decide +kernel

private theorem box30312_10_gram33_run : box30312_10_gram32_left.bind (run row30312Orientation.signs 52 0xb1959184987287428732321082ba81bab8a931768293b8537492b3729372637276b1427198413120321085ba81bab8a953b7b276317672a57195a97598a481947492b372637276b185b1a491ba61321081bab8a93176a9b5a7b597b576b5a1b591b5b1a5b195b265) = box30312_10_gram33_run32 :=
  run_from_eq row30312Orientation.signs 32 20 0xb1959184987287428732321082ba81bab8a931768293b8537492b3729372637276b1427198413120321085ba81bab8a953b7b276317672a57195a97598a481947492b372637276b185b1a491ba61321081bab8a93176a9b5a7b597b576b5a1b591b5b1a5b195b265 box30312_10_gram33_run0_eq (box30312_10_gram33_run32_eq)

def box30312_10_gram33 : Tree 12 := .close 52 0xb1959184987287428732321082ba81bab8a931768293b8537492b3729372637276b1427198413120321085ba81bab8a953b7b276317672a57195a97598a481947492b372637276b185b1a491ba61321081bab8a93176a9b5a7b597b576b5a1b591b5b1a5b195b265
private theorem box30312_10_gram33_checked : box30312_10_gram33.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box30312_10_gram33_run (by decide +kernel)

private def box30312_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram32_right.bind (run row30312Orientation.signs 32 0x8274429374837283874382437492937243728742934287324271321082bab8a943a8a398a38431844293b853a4927492a392439293729842934274324271321085ba82ba81bab8a943a853b78293b853a492a392b37293729842743242713120321085ba82bab8a982a943a853b792b65376317698a4a4927492a392b3729372637242713120321096baa49892b6317672a5a97598a4a4927492637285b14271ba613120321096ba81ba74b9b8a9b4a9a9b692b6b2763176a7b597b596b576b5b265b165))).map Grid.toRows)
private def box30312_10_gram34_run0 : Option (Grid 12) := box30312_10_gram34_run0Rows.map Grid.ofRows
private theorem box30312_10_gram34_run0_eq : (box30312_10_gram32_right.bind (run row30312Orientation.signs 32 0x8274429374837283874382437492937243728742934287324271321082bab8a943a8a398a38431844293b853a4927492a392439293729842934274324271321085ba82ba81bab8a943a853b78293b853a492a392b37293729842743242713120321085ba82bab8a982a943a853b792b65376317698a4a4927492a392b3729372637242713120321096baa49892b6317672a5a97598a4a4927492637285b14271ba613120321096ba81ba74b9b8a9b4a9a9b692b6b2763176a7b597b596b576b5b265b165)) = box30312_10_gram34_run0 := by decide +kernel

private def box30312_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram34_run0.bind (run row30312Orientation.signs 32 0x8274429374837283874382437492937243728742934287324271321082bab8a943a8a398a38431844293b853a4927492a392439293729842934274324271321085ba82ba81bab8a943a853b78293b853a492a392b37293729842743242713120321085ba82bab8a982a943a853b792b65376317698a4a4927492a392b372937263724271))).map Grid.toRows)
private def box30312_10_gram34_run32 : Option (Grid 12) := box30312_10_gram34_run32Rows.map Grid.ofRows
private theorem box30312_10_gram34_run32_eq : (box30312_10_gram34_run0.bind (run row30312Orientation.signs 32 0x8274429374837283874382437492937243728742934287324271321082bab8a943a8a398a38431844293b853a4927492a392439293729842934274324271321085ba82ba81bab8a943a853b78293b853a492a392b37293729842743242713120321085ba82bab8a982a943a853b792b65376317698a4a4927492a392b372937263724271)) = box30312_10_gram34_run32 := by decide +kernel

private def box30312_10_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram34_run32.bind (run row30312Orientation.signs 32 0x8274429374837283874382437492937243728742934287324271321082bab8a943a8a398a38431844293b853a4927492a392439293729842934274324271321085ba82ba))).map Grid.toRows)
private def box30312_10_gram34_run64 : Option (Grid 12) := box30312_10_gram34_run64Rows.map Grid.ofRows
private theorem box30312_10_gram34_run64_eq : (box30312_10_gram34_run32.bind (run row30312Orientation.signs 32 0x8274429374837283874382437492937243728742934287324271321082bab8a943a8a398a38431844293b853a4927492a392439293729842934274324271321085ba82ba)) = box30312_10_gram34_run64 := by decide +kernel

private def box30312_10_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram34_run64.bind (run row30312Orientation.signs 2 0x82744293))).map Grid.toRows)
private def box30312_10_gram34_run96 : Option (Grid 12) := box30312_10_gram34_run96Rows.map Grid.ofRows
private theorem box30312_10_gram34_run96_eq : (box30312_10_gram34_run64.bind (run row30312Orientation.signs 2 0x82744293)) = box30312_10_gram34_run96 := by decide +kernel

private theorem box30312_10_gram34_run : box30312_10_gram32_right.bind (run row30312Orientation.signs 98 0x8274429374837283874382437492937243728742934287324271321082bab8a943a8a398a38431844293b853a4927492a392439293729842934274324271321085ba82ba81bab8a943a853b78293b853a492a392b37293729842743242713120321085ba82bab8a982a943a853b792b65376317698a4a4927492a392b3729372637242713120321096baa49892b6317672a5a97598a4a4927492637285b14271ba613120321096ba81ba74b9b8a9b4a9a9b692b6b2763176a7b597b596b576b5b265b165) = box30312_10_gram34_run96 :=
  run_from_eq row30312Orientation.signs 32 66 0x8274429374837283874382437492937243728742934287324271321082bab8a943a8a398a38431844293b853a4927492a392439293729842934274324271321085ba82ba81bab8a943a853b78293b853a492a392b37293729842743242713120321085ba82bab8a982a943a853b792b65376317698a4a4927492a392b3729372637242713120321096baa49892b6317672a5a97598a4a4927492637285b14271ba613120321096ba81ba74b9b8a9b4a9a9b692b6b2763176a7b597b596b576b5b265b165 box30312_10_gram34_run0_eq (run_from_eq row30312Orientation.signs 32 34 0x8274429374837283874382437492937243728742934287324271321082bab8a943a8a398a38431844293b853a4927492a392439293729842934274324271321085ba82ba81bab8a943a853b78293b853a492a392b37293729842743242713120321085ba82bab8a982a943a853b792b65376317698a4a4927492a392b372937263724271 box30312_10_gram34_run32_eq (run_from_eq row30312Orientation.signs 32 2 0x8274429374837283874382437492937243728742934287324271321082bab8a943a8a398a38431844293b853a4927492a392439293729842934274324271321085ba82ba box30312_10_gram34_run64_eq (box30312_10_gram34_run96_eq)))

def box30312_10_gram34 : Tree 12 := .close 98 0x8274429374837283874382437492937243728742934287324271321082bab8a943a8a398a38431844293b853a4927492a392439293729842934274324271321085ba82ba81bab8a943a853b78293b853a492a392b37293729842743242713120321085ba82bab8a982a943a853b792b65376317698a4a4927492a392b3729372637242713120321096baa49892b6317672a5a97598a4a4927492637285b14271ba613120321096ba81ba74b9b8a9b4a9a9b692b6b2763176a7b597b596b576b5b265b165
private theorem box30312_10_gram34_checked : box30312_10_gram34.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box30312_10_gram34_run (by decide +kernel)

def box30312_10_gram32 : Tree 12 := .split 23 0x63723270703232703120749270324271327070327021327072a5703276b1ba61a761702196baa975a1657165ba61 5 11 (-80205396931688) box30312_10_gram33 box30312_10_gram34
private theorem box30312_10_gram32_checked : box30312_10_gram32.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box30312_10_gram32_run box30312_10_gram32_left_eq box30312_10_gram32_right_eq box30312_10_gram33_checked box30312_10_gram34_checked

private def box30312_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram31_right.bind (run row30312Orientation.signs 32 0x92739243937243729742934274324271321043a8a3844293a4927492a3929372743242713120321043a8a384a483a4927492a392439293723172743242713120321043a8a4927492a39293723172743242713120321043a8a492a39293723172743242713120321043a8a492a39293723172743242713120321043a8a4927492a3929372317242713120321031767492637242713120321031766372327072a570a5a9757492a062605276b14271a76170215021312021a6b165a165))).map Grid.toRows)
private def box30312_10_gram35_run0 : Option (Grid 12) := box30312_10_gram35_run0Rows.map Grid.ofRows
private theorem box30312_10_gram35_run0_eq : (box30312_10_gram31_right.bind (run row30312Orientation.signs 32 0x92739243937243729742934274324271321043a8a3844293a4927492a3929372743242713120321043a8a384a483a4927492a392439293723172743242713120321043a8a4927492a39293723172743242713120321043a8a492a39293723172743242713120321043a8a492a39293723172743242713120321043a8a4927492a3929372317242713120321031767492637242713120321031766372327072a570a5a9757492a062605276b14271a76170215021312021a6b165a165)) = box30312_10_gram35_run0 := by decide +kernel

private def box30312_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram35_run0.bind (run row30312Orientation.signs 32 0x92739243937243729742934274324271321043a8a3844293a4927492a3929372743242713120321043a8a384a483a4927492a392439293723172743242713120321043a8a4927492a39293723172743242713120321043a8a492a39293723172743242713120321043a8a492a39293723172743242713120321043a8))).map Grid.toRows)
private def box30312_10_gram35_run32 : Option (Grid 12) := box30312_10_gram35_run32Rows.map Grid.ofRows
private theorem box30312_10_gram35_run32_eq : (box30312_10_gram35_run0.bind (run row30312Orientation.signs 32 0x92739243937243729742934274324271321043a8a3844293a4927492a3929372743242713120321043a8a384a483a4927492a392439293723172743242713120321043a8a4927492a39293723172743242713120321043a8a492a39293723172743242713120321043a8a492a39293723172743242713120321043a8)) = box30312_10_gram35_run32 := by decide +kernel

private def box30312_10_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram35_run32.bind (run row30312Orientation.signs 30 0x92739243937243729742934274324271321043a8a3844293a4927492a3929372743242713120321043a8a384a483a4927492a3924392937231727432))).map Grid.toRows)
private def box30312_10_gram35_run64 : Option (Grid 12) := box30312_10_gram35_run64Rows.map Grid.ofRows
private theorem box30312_10_gram35_run64_eq : (box30312_10_gram35_run32.bind (run row30312Orientation.signs 30 0x92739243937243729742934274324271321043a8a3844293a4927492a3929372743242713120321043a8a384a483a4927492a3924392937231727432)) = box30312_10_gram35_run64 := by decide +kernel

private theorem box30312_10_gram35_run : box30312_10_gram31_right.bind (run row30312Orientation.signs 94 0x92739243937243729742934274324271321043a8a3844293a4927492a3929372743242713120321043a8a384a483a4927492a392439293723172743242713120321043a8a4927492a39293723172743242713120321043a8a492a39293723172743242713120321043a8a492a39293723172743242713120321043a8a4927492a3929372317242713120321031767492637242713120321031766372327072a570a5a9757492a062605276b14271a76170215021312021a6b165a165) = box30312_10_gram35_run64 :=
  run_from_eq row30312Orientation.signs 32 62 0x92739243937243729742934274324271321043a8a3844293a4927492a3929372743242713120321043a8a384a483a4927492a392439293723172743242713120321043a8a4927492a39293723172743242713120321043a8a492a39293723172743242713120321043a8a492a39293723172743242713120321043a8a4927492a3929372317242713120321031767492637242713120321031766372327072a570a5a9757492a062605276b14271a76170215021312021a6b165a165 box30312_10_gram35_run0_eq (run_from_eq row30312Orientation.signs 32 30 0x92739243937243729742934274324271321043a8a3844293a4927492a3929372743242713120321043a8a384a483a4927492a392439293723172743242713120321043a8a4927492a39293723172743242713120321043a8a492a39293723172743242713120321043a8a492a39293723172743242713120321043a8 box30312_10_gram35_run32_eq (box30312_10_gram35_run64_eq))

def box30312_10_gram35 : Tree 12 := .close 94 0x92739243937243729742934274324271321043a8a3844293a4927492a3929372743242713120321043a8a384a483a4927492a392439293723172743242713120321043a8a4927492a39293723172743242713120321043a8a492a39293723172743242713120321043a8a492a39293723172743242713120321043a8a4927492a3929372317242713120321031767492637242713120321031766372327072a570a5a9757492a062605276b14271a76170215021312021a6b165a165
private theorem box30312_10_gram35_checked : box30312_10_gram35.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box30312_10_gram35_run (by decide +kernel)

def box30312_10_gram31 : Tree 12 := .split 9 0x327093b772a5a765a265b165716521656152 1 6 (26900248723446) box30312_10_gram32 box30312_10_gram35
private theorem box30312_10_gram31_checked : box30312_10_gram31.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box30312_10_gram31_run box30312_10_gram31_left_eq box30312_10_gram31_right_eq box30312_10_gram32_checked box30312_10_gram35_checked

def box30312_10_gram29 : Tree 12 := .split 2 0x74b997b5 5 6 (62720412973230) box30312_10_gram30 box30312_10_gram31
private theorem box30312_10_gram29_checked : box30312_10_gram29.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box30312_10_gram29_run box30312_10_gram29_left_eq box30312_10_gram29_right_eq box30312_10_gram30_checked box30312_10_gram31_checked

def box30312_10_gram27 : Tree 12 := .split 9 0x42a982a6b37286a9b4a9b2a9a265ba619651 5 11 (-91365332545175) box30312_10_gram28 box30312_10_gram29
private theorem box30312_10_gram27_checked : box30312_10_gram27.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box30312_10_gram27_run box30312_10_gram27_left_eq box30312_10_gram27_right_eq box30312_10_gram28_checked box30312_10_gram29_checked

def box30312_10_gram15 : Tree 12 := .split 2 0xb1a5b195 1 6 (11102940811183) box30312_10_gram16 box30312_10_gram27
private theorem box30312_10_gram15_checked : box30312_10_gram15.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box30312_10_gram15_run box30312_10_gram15_left_eq box30312_10_gram15_right_eq box30312_10_gram16_checked box30312_10_gram27_checked

private def box30312_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_gram14_right.bind (run row30312Orientation.signs 4 0x95b797b5b59797b5))).map Grid.toRows)
private def box30312_10_gram36_run0 : Option (Grid 12) := box30312_10_gram36_run0Rows.map Grid.ofRows
private theorem box30312_10_gram36_run0_eq : (box30312_10_gram14_right.bind (run row30312Orientation.signs 4 0x95b797b5b59797b5)) = box30312_10_gram36_run0 := by decide +kernel

private theorem box30312_10_gram36_run : box30312_10_gram14_right.bind (run row30312Orientation.signs 4 0x95b797b5b59797b5) = box30312_10_gram36_run0 :=
  box30312_10_gram36_run0_eq

def box30312_10_gram36 : Tree 12 := .close 4 0x95b797b5b59797b5
private theorem box30312_10_gram36_checked : box30312_10_gram36.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box30312_10_gram36_run (by decide +kernel)

def box30312_10_gram14 : Tree 12 := .split 1 0xa062 5 11 (-69045461318200) box30312_10_gram15 box30312_10_gram36
theorem box30312_10_gram14_checked : box30312_10_gram14.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box30312_10_gram14_run box30312_10_gram14_left_eq box30312_10_gram14_right_eq box30312_10_gram15_checked box30312_10_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
