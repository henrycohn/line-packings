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
private def box30312_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram13_left.bind (run row30312Orientation.signs 2 0x90515061))).map Grid.toRows)
private def box30312_11_gram14_run0 : Option (Grid 12) := box30312_11_gram14_run0Rows.map Grid.ofRows
private theorem box30312_11_gram14_run0_eq : (box30312_11_gram13_left.bind (run row30312Orientation.signs 2 0x90515061)) = box30312_11_gram14_run0 := by decide +kernel

private theorem box30312_11_gram14_run : box30312_11_gram13_left.bind (run row30312Orientation.signs 2 0x90515061) = box30312_11_gram14_run0 :=
  box30312_11_gram14_run0_eq

private def box30312_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram14_run0 0 0 5 6 (57654004472907) false).map Grid.toRows)
private def box30312_11_gram14_left : Option (Grid 12) := box30312_11_gram14_leftRows.map Grid.ofRows
private theorem box30312_11_gram14_left_eq : splitChild? row30312Orientation.signs box30312_11_gram14_run0 0 0 5 6 (57654004472907) false = box30312_11_gram14_left := by decide +kernel

private def box30312_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram14_run0 0 0 5 6 (57654004472907) true).map Grid.toRows)
private def box30312_11_gram14_right : Option (Grid 12) := box30312_11_gram14_rightRows.map Grid.ofRows
private theorem box30312_11_gram14_right_eq : splitChild? row30312Orientation.signs box30312_11_gram14_run0 0 0 5 6 (57654004472907) true = box30312_11_gram14_right := by decide +kernel

private def box30312_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram14_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_11_gram15_run0 : Option (Grid 12) := box30312_11_gram15_run0Rows.map Grid.ofRows
private theorem box30312_11_gram15_run0_eq : (box30312_11_gram14_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_11_gram15_run0 := by decide +kernel

private theorem box30312_11_gram15_run : box30312_11_gram14_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_11_gram15_run0 :=
  box30312_11_gram15_run0_eq

def box30312_11_gram15 : Tree 12 := .close 1 0xa652
private theorem box30312_11_gram15_checked : box30312_11_gram15.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box30312_11_gram15_run (by decide +kernel)

private def box30312_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram14_right.bind (run row30312Orientation.signs 13 0xb3724251b4a9b2a9ba61312072a5a9759175a765a26571652165))).map Grid.toRows)
private def box30312_11_gram16_run0 : Option (Grid 12) := box30312_11_gram16_run0Rows.map Grid.ofRows
private theorem box30312_11_gram16_run0_eq : (box30312_11_gram14_right.bind (run row30312Orientation.signs 13 0xb3724251b4a9b2a9ba61312072a5a9759175a765a26571652165)) = box30312_11_gram16_run0 := by decide +kernel

private theorem box30312_11_gram16_run : box30312_11_gram14_right.bind (run row30312Orientation.signs 13 0xb3724251b4a9b2a9ba61312072a5a9759175a765a26571652165) = box30312_11_gram16_run0 :=
  box30312_11_gram16_run0_eq

private def box30312_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram16_run0 0 0 5 11 (-91706062466265) false).map Grid.toRows)
private def box30312_11_gram16_left : Option (Grid 12) := box30312_11_gram16_leftRows.map Grid.ofRows
private theorem box30312_11_gram16_left_eq : splitChild? row30312Orientation.signs box30312_11_gram16_run0 0 0 5 11 (-91706062466265) false = box30312_11_gram16_left := by decide +kernel

private def box30312_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram16_run0 0 0 5 11 (-91706062466265) true).map Grid.toRows)
private def box30312_11_gram16_right : Option (Grid 12) := box30312_11_gram16_rightRows.map Grid.ofRows
private theorem box30312_11_gram16_right_eq : splitChild? row30312Orientation.signs box30312_11_gram16_run0 0 0 5 11 (-91706062466265) true = box30312_11_gram16_right := by decide +kernel

private def box30312_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram16_left.bind (run row30312Orientation.signs 32 0xa98398434392937298429742934274324271321082bab8a943a8317682937492a392937263727432a4914271976193413120321096ba43a8b276317672a5a97598a47492a39243929372637276b196a1a4914271a76142513120321082a9a498317672a521a57195a97598a4637276b1ba61321074b954b993b731b7a7b597b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_11_gram17_run0 : Option (Grid 12) := box30312_11_gram17_run0Rows.map Grid.ofRows
private theorem box30312_11_gram17_run0_eq : (box30312_11_gram16_left.bind (run row30312Orientation.signs 32 0xa98398434392937298429742934274324271321082bab8a943a8317682937492a392937263727432a4914271976193413120321096ba43a8b276317672a5a97598a47492a39243929372637276b196a1a4914271a76142513120321082a9a498317672a521a57195a97598a4637276b1ba61321074b954b993b731b7a7b597b5a1b591b5b1a5b195)) = box30312_11_gram17_run0 := by decide +kernel

private def box30312_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram17_run0.bind (run row30312Orientation.signs 32 0xa98398434392937298429742934274324271321082bab8a943a8317682937492a392937263727432a4914271976193413120321096ba43a8b276317672a5a97598a47492a3924392))).map Grid.toRows)
private def box30312_11_gram17_run32 : Option (Grid 12) := box30312_11_gram17_run32Rows.map Grid.ofRows
private theorem box30312_11_gram17_run32_eq : (box30312_11_gram17_run0.bind (run row30312Orientation.signs 32 0xa98398434392937298429742934274324271321082bab8a943a8317682937492a392937263727432a4914271976193413120321096ba43a8b276317672a5a97598a47492a3924392)) = box30312_11_gram17_run32 := by decide +kernel

private def box30312_11_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram17_run32.bind (run row30312Orientation.signs 4 0xa983984343929372))).map Grid.toRows)
private def box30312_11_gram17_run64 : Option (Grid 12) := box30312_11_gram17_run64Rows.map Grid.ofRows
private theorem box30312_11_gram17_run64_eq : (box30312_11_gram17_run32.bind (run row30312Orientation.signs 4 0xa983984343929372)) = box30312_11_gram17_run64 := by decide +kernel

private theorem box30312_11_gram17_run : box30312_11_gram16_left.bind (run row30312Orientation.signs 68 0xa98398434392937298429742934274324271321082bab8a943a8317682937492a392937263727432a4914271976193413120321096ba43a8b276317672a5a97598a47492a39243929372637276b196a1a4914271a76142513120321082a9a498317672a521a57195a97598a4637276b1ba61321074b954b993b731b7a7b597b5a1b591b5b1a5b195) = box30312_11_gram17_run64 :=
  run_from_eq row30312Orientation.signs 32 36 0xa98398434392937298429742934274324271321082bab8a943a8317682937492a392937263727432a4914271976193413120321096ba43a8b276317672a5a97598a47492a39243929372637276b196a1a4914271a76142513120321082a9a498317672a521a57195a97598a4637276b1ba61321074b954b993b731b7a7b597b5a1b591b5b1a5b195 box30312_11_gram17_run0_eq (run_from_eq row30312Orientation.signs 32 4 0xa98398434392937298429742934274324271321082bab8a943a8317682937492a392937263727432a4914271976193413120321096ba43a8b276317672a5a97598a47492a3924392 box30312_11_gram17_run32_eq (box30312_11_gram17_run64_eq))

def box30312_11_gram17 : Tree 12 := .close 68 0xa98398434392937298429742934274324271321082bab8a943a8317682937492a392937263727432a4914271976193413120321096ba43a8b276317672a5a97598a47492a39243929372637276b196a1a4914271a76142513120321082a9a498317672a521a57195a97598a4637276b1ba61321074b954b993b731b7a7b597b5a1b591b5b1a5b195
private theorem box30312_11_gram17_checked : box30312_11_gram17.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box30312_11_gram17_run (by decide +kernel)

private def box30312_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram16_right.bind (run row30312Orientation.signs 7 0xa09290a1a09290a174b997b5b195))).map Grid.toRows)
private def box30312_11_gram18_run0 : Option (Grid 12) := box30312_11_gram18_run0Rows.map Grid.ofRows
private theorem box30312_11_gram18_run0_eq : (box30312_11_gram16_right.bind (run row30312Orientation.signs 7 0xa09290a1a09290a174b997b5b195)) = box30312_11_gram18_run0 := by decide +kernel

private theorem box30312_11_gram18_run : box30312_11_gram16_right.bind (run row30312Orientation.signs 7 0xa09290a1a09290a174b997b5b195) = box30312_11_gram18_run0 :=
  box30312_11_gram18_run0_eq

private def box30312_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram18_run0 0 0 1 6 (-6318747372113) false).map Grid.toRows)
private def box30312_11_gram18_left : Option (Grid 12) := box30312_11_gram18_leftRows.map Grid.ofRows
private theorem box30312_11_gram18_left_eq : splitChild? row30312Orientation.signs box30312_11_gram18_run0 0 0 1 6 (-6318747372113) false = box30312_11_gram18_left := by decide +kernel

private def box30312_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram18_run0 0 0 1 6 (-6318747372113) true).map Grid.toRows)
private def box30312_11_gram18_right : Option (Grid 12) := box30312_11_gram18_rightRows.map Grid.ofRows
private theorem box30312_11_gram18_right_eq : splitChild? row30312Orientation.signs box30312_11_gram18_run0 0 0 1 6 (-6318747372113) true = box30312_11_gram18_right := by decide +kernel

private def box30312_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram18_left.bind (run row30312Orientation.signs 20 0x3210317663723210317663723290327093b7b37276b190a1b2a972a5a9759175b1657165ba61a761))).map Grid.toRows)
private def box30312_11_gram19_run0 : Option (Grid 12) := box30312_11_gram19_run0Rows.map Grid.ofRows
private theorem box30312_11_gram19_run0_eq : (box30312_11_gram18_left.bind (run row30312Orientation.signs 20 0x3210317663723210317663723290327093b7b37276b190a1b2a972a5a9759175b1657165ba61a761)) = box30312_11_gram19_run0 := by decide +kernel

private theorem box30312_11_gram19_run : box30312_11_gram18_left.bind (run row30312Orientation.signs 20 0x3210317663723210317663723290327093b7b37276b190a1b2a972a5a9759175b1657165ba61a761) = box30312_11_gram19_run0 :=
  box30312_11_gram19_run0_eq

private def box30312_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram19_run0 0 0 5 6 (70099428771069) false).map Grid.toRows)
private def box30312_11_gram19_left : Option (Grid 12) := box30312_11_gram19_leftRows.map Grid.ofRows
private theorem box30312_11_gram19_left_eq : splitChild? row30312Orientation.signs box30312_11_gram19_run0 0 0 5 6 (70099428771069) false = box30312_11_gram19_left := by decide +kernel

private def box30312_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram19_run0 0 0 5 6 (70099428771069) true).map Grid.toRows)
private def box30312_11_gram19_right : Option (Grid 12) := box30312_11_gram19_rightRows.map Grid.ofRows
private theorem box30312_11_gram19_right_eq : splitChild? row30312Orientation.signs box30312_11_gram19_run0 0 0 5 6 (70099428771069) true = box30312_11_gram19_right := by decide +kernel

private def box30312_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram19_left.bind (run row30312Orientation.signs 3 0xa26565a2a265))).map Grid.toRows)
private def box30312_11_gram20_run0 : Option (Grid 12) := box30312_11_gram20_run0Rows.map Grid.ofRows
private theorem box30312_11_gram20_run0_eq : (box30312_11_gram19_left.bind (run row30312Orientation.signs 3 0xa26565a2a265)) = box30312_11_gram20_run0 := by decide +kernel

private theorem box30312_11_gram20_run : box30312_11_gram19_left.bind (run row30312Orientation.signs 3 0xa26565a2a265) = box30312_11_gram20_run0 :=
  box30312_11_gram20_run0_eq

def box30312_11_gram20 : Tree 12 := .close 3 0xa26565a2a265
private theorem box30312_11_gram20_checked : box30312_11_gram20.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box30312_11_gram20_run (by decide +kernel)

private def box30312_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram19_right.bind (run row30312Orientation.signs 32 0x71949184983274324271321082ba81bab8a943a831b782a6b276317698a4a392b3729372637276b1a4917491ba619751321086a9b276317672a5a975a1759175a765b165a1657165216563727651))).map Grid.toRows)
private def box30312_11_gram21_run0 : Option (Grid 12) := box30312_11_gram21_run0Rows.map Grid.ofRows
private theorem box30312_11_gram21_run0_eq : (box30312_11_gram19_right.bind (run row30312Orientation.signs 32 0x71949184983274324271321082ba81bab8a943a831b782a6b276317698a4a392b3729372637276b1a4917491ba619751321086a9b276317672a5a975a1759175a765b165a1657165216563727651)) = box30312_11_gram21_run0 := by decide +kernel

private def box30312_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram21_run0.bind (run row30312Orientation.signs 7 0x71949184983274324271321082ba))).map Grid.toRows)
private def box30312_11_gram21_run32 : Option (Grid 12) := box30312_11_gram21_run32Rows.map Grid.ofRows
private theorem box30312_11_gram21_run32_eq : (box30312_11_gram21_run0.bind (run row30312Orientation.signs 7 0x71949184983274324271321082ba)) = box30312_11_gram21_run32 := by decide +kernel

private theorem box30312_11_gram21_run : box30312_11_gram19_right.bind (run row30312Orientation.signs 39 0x71949184983274324271321082ba81bab8a943a831b782a6b276317698a4a392b3729372637276b1a4917491ba619751321086a9b276317672a5a975a1759175a765b165a1657165216563727651) = box30312_11_gram21_run32 :=
  run_from_eq row30312Orientation.signs 32 7 0x71949184983274324271321082ba81bab8a943a831b782a6b276317698a4a392b3729372637276b1a4917491ba619751321086a9b276317672a5a975a1759175a765b165a1657165216563727651 box30312_11_gram21_run0_eq (box30312_11_gram21_run32_eq)

def box30312_11_gram21 : Tree 12 := .close 39 0x71949184983274324271321082ba81bab8a943a831b782a6b276317698a4a392b3729372637276b1a4917491ba619751321086a9b276317672a5a975a1759175a765b165a1657165216563727651
private theorem box30312_11_gram21_checked : box30312_11_gram21.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box30312_11_gram21_run (by decide +kernel)

def box30312_11_gram19 : Tree 12 := .split 20 0x3210317663723210317663723290327093b7b37276b190a1b2a972a5a9759175b1657165ba61a761 5 6 (70099428771069) box30312_11_gram20 box30312_11_gram21
private theorem box30312_11_gram19_checked : box30312_11_gram19.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box30312_11_gram19_run box30312_11_gram19_left_eq box30312_11_gram19_right_eq box30312_11_gram20_checked box30312_11_gram21_checked

private def box30312_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram18_right.bind (run row30312Orientation.signs 1 0x3270))).map Grid.toRows)
private def box30312_11_gram22_run0 : Option (Grid 12) := box30312_11_gram22_run0Rows.map Grid.ofRows
private theorem box30312_11_gram22_run0_eq : (box30312_11_gram18_right.bind (run row30312Orientation.signs 1 0x3270)) = box30312_11_gram22_run0 := by decide +kernel

private theorem box30312_11_gram22_run : box30312_11_gram18_right.bind (run row30312Orientation.signs 1 0x3270) = box30312_11_gram22_run0 :=
  box30312_11_gram22_run0_eq

private def box30312_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram22_run0 0 0 5 6 (70099428771069) false).map Grid.toRows)
private def box30312_11_gram22_left : Option (Grid 12) := box30312_11_gram22_leftRows.map Grid.ofRows
private theorem box30312_11_gram22_left_eq : splitChild? row30312Orientation.signs box30312_11_gram22_run0 0 0 5 6 (70099428771069) false = box30312_11_gram22_left := by decide +kernel

private def box30312_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram22_run0 0 0 5 6 (70099428771069) true).map Grid.toRows)
private def box30312_11_gram22_right : Option (Grid 12) := box30312_11_gram22_rightRows.map Grid.ofRows
private theorem box30312_11_gram22_right_eq : splitChild? row30312Orientation.signs box30312_11_gram22_run0 0 0 5 6 (70099428771069) true = box30312_11_gram22_right := by decide +kernel

private def box30312_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram22_left.bind (run row30312Orientation.signs 3 0xa26565a2a265))).map Grid.toRows)
private def box30312_11_gram23_run0 : Option (Grid 12) := box30312_11_gram23_run0Rows.map Grid.ofRows
private theorem box30312_11_gram23_run0_eq : (box30312_11_gram22_left.bind (run row30312Orientation.signs 3 0xa26565a2a265)) = box30312_11_gram23_run0 := by decide +kernel

private theorem box30312_11_gram23_run : box30312_11_gram22_left.bind (run row30312Orientation.signs 3 0xa26565a2a265) = box30312_11_gram23_run0 :=
  box30312_11_gram23_run0_eq

def box30312_11_gram23 : Tree 12 := .close 3 0xa26565a2a265
private theorem box30312_11_gram23_checked : box30312_11_gram23.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box30312_11_gram23_run (by decide +kernel)

private def box30312_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram22_right.bind (run row30312Orientation.signs 32 0x874374924372974287327432427182bab8a943a8a398a475a38454934293b87374924372984287429342873274325471427182bab8a943a853768293b8537492a392b3729372637298427432a4714271321085ba43a885a682a653767492a3927432427186313120321081bab8a943a881947492a39293726372427131203210317698a474926372321093b7b2763176a765637276b1a49154914271ba61312072a5a9759175a765b265a265b165a16571652165))).map Grid.toRows)
private def box30312_11_gram24_run0 : Option (Grid 12) := box30312_11_gram24_run0Rows.map Grid.ofRows
private theorem box30312_11_gram24_run0_eq : (box30312_11_gram22_right.bind (run row30312Orientation.signs 32 0x874374924372974287327432427182bab8a943a8a398a475a38454934293b87374924372984287429342873274325471427182bab8a943a853768293b8537492a392b3729372637298427432a4714271321085ba43a885a682a653767492a3927432427186313120321081bab8a943a881947492a39293726372427131203210317698a474926372321093b7b2763176a765637276b1a49154914271ba61312072a5a9759175a765b265a265b165a16571652165)) = box30312_11_gram24_run0 := by decide +kernel

private def box30312_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram24_run0.bind (run row30312Orientation.signs 32 0x874374924372974287327432427182bab8a943a8a398a475a38454934293b87374924372984287429342873274325471427182bab8a943a853768293b8537492a392b3729372637298427432a4714271321085ba43a885a682a653767492a3927432427186313120321081bab8a943a881947492))).map Grid.toRows)
private def box30312_11_gram24_run32 : Option (Grid 12) := box30312_11_gram24_run32Rows.map Grid.ofRows
private theorem box30312_11_gram24_run32_eq : (box30312_11_gram24_run0.bind (run row30312Orientation.signs 32 0x874374924372974287327432427182bab8a943a8a398a475a38454934293b87374924372984287429342873274325471427182bab8a943a853768293b8537492a392b3729372637298427432a4714271321085ba43a885a682a653767492a3927432427186313120321081bab8a943a881947492)) = box30312_11_gram24_run32 := by decide +kernel

private def box30312_11_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram24_run32.bind (run row30312Orientation.signs 26 0x874374924372974287327432427182bab8a943a8a398a475a38454934293b87374924372984287429342873274325471427182ba))).map Grid.toRows)
private def box30312_11_gram24_run64 : Option (Grid 12) := box30312_11_gram24_run64Rows.map Grid.ofRows
private theorem box30312_11_gram24_run64_eq : (box30312_11_gram24_run32.bind (run row30312Orientation.signs 26 0x874374924372974287327432427182bab8a943a8a398a475a38454934293b87374924372984287429342873274325471427182ba)) = box30312_11_gram24_run64 := by decide +kernel

private theorem box30312_11_gram24_run : box30312_11_gram22_right.bind (run row30312Orientation.signs 90 0x874374924372974287327432427182bab8a943a8a398a475a38454934293b87374924372984287429342873274325471427182bab8a943a853768293b8537492a392b3729372637298427432a4714271321085ba43a885a682a653767492a3927432427186313120321081bab8a943a881947492a39293726372427131203210317698a474926372321093b7b2763176a765637276b1a49154914271ba61312072a5a9759175a765b265a265b165a16571652165) = box30312_11_gram24_run64 :=
  run_from_eq row30312Orientation.signs 32 58 0x874374924372974287327432427182bab8a943a8a398a475a38454934293b87374924372984287429342873274325471427182bab8a943a853768293b8537492a392b3729372637298427432a4714271321085ba43a885a682a653767492a3927432427186313120321081bab8a943a881947492a39293726372427131203210317698a474926372321093b7b2763176a765637276b1a49154914271ba61312072a5a9759175a765b265a265b165a16571652165 box30312_11_gram24_run0_eq (run_from_eq row30312Orientation.signs 32 26 0x874374924372974287327432427182bab8a943a8a398a475a38454934293b87374924372984287429342873274325471427182bab8a943a853768293b8537492a392b3729372637298427432a4714271321085ba43a885a682a653767492a3927432427186313120321081bab8a943a881947492 box30312_11_gram24_run32_eq (box30312_11_gram24_run64_eq))

def box30312_11_gram24 : Tree 12 := .close 90 0x874374924372974287327432427182bab8a943a8a398a475a38454934293b87374924372984287429342873274325471427182bab8a943a853768293b8537492a392b3729372637298427432a4714271321085ba43a885a682a653767492a3927432427186313120321081bab8a943a881947492a39293726372427131203210317698a474926372321093b7b2763176a765637276b1a49154914271ba61312072a5a9759175a765b265a265b165a16571652165
private theorem box30312_11_gram24_checked : box30312_11_gram24.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box30312_11_gram24_run (by decide +kernel)

def box30312_11_gram22 : Tree 12 := .split 1 0x3270 5 6 (70099428771069) box30312_11_gram23 box30312_11_gram24
private theorem box30312_11_gram22_checked : box30312_11_gram22.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box30312_11_gram22_run box30312_11_gram22_left_eq box30312_11_gram22_right_eq box30312_11_gram23_checked box30312_11_gram24_checked

def box30312_11_gram18 : Tree 12 := .split 7 0xa09290a1a09290a174b997b5b195 1 6 (-6318747372113) box30312_11_gram19 box30312_11_gram22
private theorem box30312_11_gram18_checked : box30312_11_gram18.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box30312_11_gram18_run box30312_11_gram18_left_eq box30312_11_gram18_right_eq box30312_11_gram19_checked box30312_11_gram22_checked

def box30312_11_gram16 : Tree 12 := .split 13 0xb3724251b4a9b2a9ba61312072a5a9759175a765a26571652165 5 11 (-91706062466265) box30312_11_gram17 box30312_11_gram18
private theorem box30312_11_gram16_checked : box30312_11_gram16.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box30312_11_gram16_run box30312_11_gram16_left_eq box30312_11_gram16_right_eq box30312_11_gram17_checked box30312_11_gram18_checked

def box30312_11_gram14 : Tree 12 := .split 2 0x90515061 5 6 (57654004472907) box30312_11_gram15 box30312_11_gram16
theorem box30312_11_gram14_checked : box30312_11_gram14.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box30312_11_gram14_run box30312_11_gram14_left_eq box30312_11_gram14_right_eq box30312_11_gram15_checked box30312_11_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
