module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box04.Bounds

/-! # Gram checks for row 6980 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram7_left.bind (run row6980Orientation.signs 1 0x5163))).map Grid.toRows)
private def box6980_4_gram8_run0 : Option (Grid 12) := box6980_4_gram8_run0Rows.map Grid.ofRows
private theorem box6980_4_gram8_run0_eq : (box6980_4_gram7_left.bind (run row6980Orientation.signs 1 0x5163)) = box6980_4_gram8_run0 := by decide +kernel

private theorem box6980_4_gram8_run : box6980_4_gram7_left.bind (run row6980Orientation.signs 1 0x5163) = box6980_4_gram8_run0 :=
  box6980_4_gram8_run0_eq

private def box6980_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram8_run0 0 0 3 4 (64837470614226) false).map Grid.toRows)
private def box6980_4_gram8_left : Option (Grid 12) := box6980_4_gram8_leftRows.map Grid.ofRows
private theorem box6980_4_gram8_left_eq : splitChild? row6980Orientation.signs box6980_4_gram8_run0 0 0 3 4 (64837470614226) false = box6980_4_gram8_left := by decide +kernel

private def box6980_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram8_run0 0 0 3 4 (64837470614226) true).map Grid.toRows)
private def box6980_4_gram8_right : Option (Grid 12) := box6980_4_gram8_rightRows.map Grid.ofRows
private theorem box6980_4_gram8_right_eq : splitChild? row6980Orientation.signs box6980_4_gram8_run0 0 0 3 4 (64837470614226) true = box6980_4_gram8_right := by decide +kernel

private def box6980_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram8_left.bind (run row6980Orientation.signs 2 0x64314031))).map Grid.toRows)
private def box6980_4_gram9_run0 : Option (Grid 12) := box6980_4_gram9_run0Rows.map Grid.ofRows
private theorem box6980_4_gram9_run0_eq : (box6980_4_gram8_left.bind (run row6980Orientation.signs 2 0x64314031)) = box6980_4_gram9_run0 := by decide +kernel

private theorem box6980_4_gram9_run : box6980_4_gram8_left.bind (run row6980Orientation.signs 2 0x64314031) = box6980_4_gram9_run0 :=
  box6980_4_gram9_run0_eq

private def box6980_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram9_run0 0 0 1 5 (-9807338710432) false).map Grid.toRows)
private def box6980_4_gram9_left : Option (Grid 12) := box6980_4_gram9_leftRows.map Grid.ofRows
private theorem box6980_4_gram9_left_eq : splitChild? row6980Orientation.signs box6980_4_gram9_run0 0 0 1 5 (-9807338710432) false = box6980_4_gram9_left := by decide +kernel

private def box6980_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram9_run0 0 0 1 5 (-9807338710432) true).map Grid.toRows)
private def box6980_4_gram9_right : Option (Grid 12) := box6980_4_gram9_rightRows.map Grid.ofRows
private theorem box6980_4_gram9_right_eq : splitChild? row6980Orientation.signs box6980_4_gram9_run0 0 0 1 5 (-9807338710432) true = box6980_4_gram9_right := by decide +kernel

private def box6980_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram9_left.bind (run row6980Orientation.signs 3 0x827053617251))).map Grid.toRows)
private def box6980_4_gram10_run0 : Option (Grid 12) := box6980_4_gram10_run0Rows.map Grid.ofRows
private theorem box6980_4_gram10_run0_eq : (box6980_4_gram9_left.bind (run row6980Orientation.signs 3 0x827053617251)) = box6980_4_gram10_run0 := by decide +kernel

private theorem box6980_4_gram10_run : box6980_4_gram9_left.bind (run row6980Orientation.signs 3 0x827053617251) = box6980_4_gram10_run0 :=
  box6980_4_gram10_run0_eq

private def box6980_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram10_run0 0 0 3 5 (-107789102088015) false).map Grid.toRows)
private def box6980_4_gram10_left : Option (Grid 12) := box6980_4_gram10_leftRows.map Grid.ofRows
private theorem box6980_4_gram10_left_eq : splitChild? row6980Orientation.signs box6980_4_gram10_run0 0 0 3 5 (-107789102088015) false = box6980_4_gram10_left := by decide +kernel

private def box6980_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram10_run0 0 0 3 5 (-107789102088015) true).map Grid.toRows)
private def box6980_4_gram10_right : Option (Grid 12) := box6980_4_gram10_rightRows.map Grid.ofRows
private theorem box6980_4_gram10_right_eq : splitChild? row6980Orientation.signs box6980_4_gram10_run0 0 0 3 5 (-107789102088015) true = box6980_4_gram10_right := by decide +kernel

private def box6980_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram10_left.bind (run row6980Orientation.signs 6 0x618586735163875361536531))).map Grid.toRows)
private def box6980_4_gram11_run0 : Option (Grid 12) := box6980_4_gram11_run0Rows.map Grid.ofRows
private theorem box6980_4_gram11_run0_eq : (box6980_4_gram10_left.bind (run row6980Orientation.signs 6 0x618586735163875361536531)) = box6980_4_gram11_run0 := by decide +kernel

private theorem box6980_4_gram11_run : box6980_4_gram10_left.bind (run row6980Orientation.signs 6 0x618586735163875361536531) = box6980_4_gram11_run0 :=
  box6980_4_gram11_run0_eq

def box6980_4_gram11 : Tree 12 := .close 6 0x618586735163875361536531
private theorem box6980_4_gram11_checked : box6980_4_gram11.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box6980_4_gram11_run (by decide +kernel)

private def box6980_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram10_right.bind (run row6980Orientation.signs 8 0x827082653261a25172516521217032107251a2704270217042107063a571a07176517251217092868175a1747483718387536153))).map Grid.toRows)
private def box6980_4_gram12_run0 : Option (Grid 12) := box6980_4_gram12_run0Rows.map Grid.ofRows
private theorem box6980_4_gram12_run0_eq : (box6980_4_gram10_right.bind (run row6980Orientation.signs 8 0x827082653261a25172516521217032107251a2704270217042107063a571a07176517251217092868175a1747483718387536153)) = box6980_4_gram12_run0 := by decide +kernel

private def box6980_4_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram12_run0.bind (run row6980Orientation.signs 8 0x827082653261a25172516521217032107251a2704270217042107063a571a07176517251))).map Grid.toRows)
private def box6980_4_gram12_run8 : Option (Grid 12) := box6980_4_gram12_run8Rows.map Grid.ofRows
private theorem box6980_4_gram12_run8_eq : (box6980_4_gram12_run0.bind (run row6980Orientation.signs 8 0x827082653261a25172516521217032107251a2704270217042107063a571a07176517251)) = box6980_4_gram12_run8 := by decide +kernel

private def box6980_4_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram12_run8.bind (run row6980Orientation.signs 8 0x827082653261a25172516521217032107251a270))).map Grid.toRows)
private def box6980_4_gram12_run16 : Option (Grid 12) := box6980_4_gram12_run16Rows.map Grid.ofRows
private theorem box6980_4_gram12_run16_eq : (box6980_4_gram12_run8.bind (run row6980Orientation.signs 8 0x827082653261a25172516521217032107251a270)) = box6980_4_gram12_run16 := by decide +kernel

private def box6980_4_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram12_run16.bind (run row6980Orientation.signs 2 0x82708265))).map Grid.toRows)
private def box6980_4_gram12_run24 : Option (Grid 12) := box6980_4_gram12_run24Rows.map Grid.ofRows
private theorem box6980_4_gram12_run24_eq : (box6980_4_gram12_run16.bind (run row6980Orientation.signs 2 0x82708265)) = box6980_4_gram12_run24 := by decide +kernel

private theorem box6980_4_gram12_run : box6980_4_gram10_right.bind (run row6980Orientation.signs 26 0x827082653261a25172516521217032107251a2704270217042107063a571a07176517251217092868175a1747483718387536153) = box6980_4_gram12_run24 :=
  run_from_eq row6980Orientation.signs 8 18 0x827082653261a25172516521217032107251a2704270217042107063a571a07176517251217092868175a1747483718387536153 box6980_4_gram12_run0_eq (run_from_eq row6980Orientation.signs 8 10 0x827082653261a25172516521217032107251a2704270217042107063a571a07176517251 box6980_4_gram12_run8_eq (run_from_eq row6980Orientation.signs 8 2 0x827082653261a25172516521217032107251a270 box6980_4_gram12_run16_eq (box6980_4_gram12_run24_eq)))

private def box6980_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram12_run24 0 0 3 4 (41371205271068) false).map Grid.toRows)
private def box6980_4_gram12_left : Option (Grid 12) := box6980_4_gram12_leftRows.map Grid.ofRows
private theorem box6980_4_gram12_left_eq : splitChild? row6980Orientation.signs box6980_4_gram12_run24 0 0 3 4 (41371205271068) false = box6980_4_gram12_left := by decide +kernel

private def box6980_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram12_run24 0 0 3 4 (41371205271068) true).map Grid.toRows)
private def box6980_4_gram12_right : Option (Grid 12) := box6980_4_gram12_rightRows.map Grid.ofRows
private theorem box6980_4_gram12_right_eq : splitChild? row6980Orientation.signs box6980_4_gram12_run24 0 0 3 4 (41371205271068) true = box6980_4_gram12_right := by decide +kernel

private def box6980_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram12_left.bind (run row6980Orientation.signs 6 0xa571a1747421423074314031))).map Grid.toRows)
private def box6980_4_gram13_run0 : Option (Grid 12) := box6980_4_gram13_run0Rows.map Grid.ofRows
private theorem box6980_4_gram13_run0_eq : (box6980_4_gram12_left.bind (run row6980Orientation.signs 6 0xa571a1747421423074314031)) = box6980_4_gram13_run0 := by decide +kernel

private theorem box6980_4_gram13_run : box6980_4_gram12_left.bind (run row6980Orientation.signs 6 0xa571a1747421423074314031) = box6980_4_gram13_run0 :=
  box6980_4_gram13_run0_eq

private def box6980_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram13_run0 0 0 1 5 (-24462281733305) false).map Grid.toRows)
private def box6980_4_gram13_left : Option (Grid 12) := box6980_4_gram13_leftRows.map Grid.ofRows
private theorem box6980_4_gram13_left_eq : splitChild? row6980Orientation.signs box6980_4_gram13_run0 0 0 1 5 (-24462281733305) false = box6980_4_gram13_left := by decide +kernel

private def box6980_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram13_run0 0 0 1 5 (-24462281733305) true).map Grid.toRows)
private def box6980_4_gram13_right : Option (Grid 12) := box6980_4_gram13_rightRows.map Grid.ofRows
private theorem box6980_4_gram13_right_eq : splitChild? row6980Orientation.signs box6980_4_gram13_run0 0 0 1 5 (-24462281733305) true = box6980_4_gram13_right := by decide +kernel

private def box6980_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram13_left.bind (run row6980Orientation.signs 4 0x3185518353818175))).map Grid.toRows)
private def box6980_4_gram14_run0 : Option (Grid 12) := box6980_4_gram14_run0Rows.map Grid.ofRows
private theorem box6980_4_gram14_run0_eq : (box6980_4_gram13_left.bind (run row6980Orientation.signs 4 0x3185518353818175)) = box6980_4_gram14_run0 := by decide +kernel

private theorem box6980_4_gram14_run : box6980_4_gram13_left.bind (run row6980Orientation.signs 4 0x3185518353818175) = box6980_4_gram14_run0 :=
  box6980_4_gram14_run0_eq

def box6980_4_gram14 : Tree 12 := .close 4 0x3185518353818175
private theorem box6980_4_gram14_checked : box6980_4_gram14.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box6980_4_gram14_run (by decide +kernel)

private def box6980_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram13_right.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6b7a6b1a4a17474a2b152a571a271a651765172516521427042a7a2b6b286a17474a2a571a271a65182704270217042a7a2b6b286a1748673706374a2a172a271a6517651725165218270217042a7a2b6b286867370636153a651765172516521))).map Grid.toRows)
private def box6980_4_gram15_run0 : Option (Grid 12) := box6980_4_gram15_run0Rows.map Grid.ofRows
private theorem box6980_4_gram15_run0_eq : (box6980_4_gram13_right.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6b7a6b1a4a17474a2b152a571a271a651765172516521427042a7a2b6b286a17474a2a571a271a65182704270217042a7a2b6b286a1748673706374a2a172a271a6517651725165218270217042a7a2b6b286867370636153a651765172516521)) = box6980_4_gram15_run0 := by decide +kernel

private def box6980_4_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram15_run0.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6b7a6b1a4a17474a2b152a571a271a651765172516521427042a7a2b6b286a17474a2a571a271a65182704270217042a7a2b6b286a1748673706374a2a172a271a6517651725165218270217042a7a2b6))).map Grid.toRows)
private def box6980_4_gram15_run8 : Option (Grid 12) := box6980_4_gram15_run8Rows.map Grid.ofRows
private theorem box6980_4_gram15_run8_eq : (box6980_4_gram15_run0.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6b7a6b1a4a17474a2b152a571a271a651765172516521427042a7a2b6b286a17474a2a571a271a65182704270217042a7a2b6b286a1748673706374a2a172a271a6517651725165218270217042a7a2b6)) = box6980_4_gram15_run8 := by decide +kernel

private def box6980_4_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram15_run8.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6b7a6b1a4a17474a2b152a571a271a651765172516521427042a7a2b6b286a17474a2a571a271a65182704270217042a7a2b6b286a1748673706374a2a172a271))).map Grid.toRows)
private def box6980_4_gram15_run16 : Option (Grid 12) := box6980_4_gram15_run16Rows.map Grid.ofRows
private theorem box6980_4_gram15_run16_eq : (box6980_4_gram15_run8.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6b7a6b1a4a17474a2b152a571a271a651765172516521427042a7a2b6b286a17474a2a571a271a65182704270217042a7a2b6b286a1748673706374a2a172a271)) = box6980_4_gram15_run16 := by decide +kernel

private def box6980_4_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram15_run16.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6b7a6b1a4a17474a2b152a571a271a651765172516521427042a7a2b6b286a17474a2a571a271a65182704270217042a7))).map Grid.toRows)
private def box6980_4_gram15_run24 : Option (Grid 12) := box6980_4_gram15_run24Rows.map Grid.ofRows
private theorem box6980_4_gram15_run24_eq : (box6980_4_gram15_run16.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6b7a6b1a4a17474a2b152a571a271a651765172516521427042a7a2b6b286a17474a2a571a271a65182704270217042a7)) = box6980_4_gram15_run24 := by decide +kernel

private def box6980_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram15_run24.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6b7a6b1a4a17474a2b152a571a271a651765172516521427042a7a2b6b286a174))).map Grid.toRows)
private def box6980_4_gram15_run32 : Option (Grid 12) := box6980_4_gram15_run32Rows.map Grid.ofRows
private theorem box6980_4_gram15_run32_eq : (box6980_4_gram15_run24.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6b7a6b1a4a17474a2b152a571a271a651765172516521427042a7a2b6b286a174)) = box6980_4_gram15_run32 := by decide +kernel

private def box6980_4_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram15_run32.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6b7a6b1a4a17474a2b152a571a271a651))).map Grid.toRows)
private def box6980_4_gram15_run40 : Option (Grid 12) := box6980_4_gram15_run40Rows.map Grid.ofRows
private theorem box6980_4_gram15_run40_eq : (box6980_4_gram15_run32.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6b7a6b1a4a17474a2b152a571a271a651)) = box6980_4_gram15_run40 := by decide +kernel

private def box6980_4_gram15_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram15_run40.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6))).map Grid.toRows)
private def box6980_4_gram15_run48 : Option (Grid 12) := box6980_4_gram15_run48Rows.map Grid.ofRows
private theorem box6980_4_gram15_run48_eq : (box6980_4_gram15_run40.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6)) = box6980_4_gram15_run48 := by decide +kernel

private def box6980_4_gram15_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram15_run48.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271))).map Grid.toRows)
private def box6980_4_gram15_run56 : Option (Grid 12) := box6980_4_gram15_run56Rows.map Grid.ofRows
private theorem box6980_4_gram15_run56_eq : (box6980_4_gram15_run48.bind (run row6980Orientation.signs 8 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271)) = box6980_4_gram15_run56 := by decide +kernel

private def box6980_4_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram15_run56.bind (run row6980Orientation.signs 7 0xa152a142a571a27142717251a241))).map Grid.toRows)
private def box6980_4_gram15_run64 : Option (Grid 12) := box6980_4_gram15_run64Rows.map Grid.ofRows
private theorem box6980_4_gram15_run64_eq : (box6980_4_gram15_run56.bind (run row6980Orientation.signs 7 0xa152a142a571a27142717251a241)) = box6980_4_gram15_run64 := by decide +kernel

private theorem box6980_4_gram15_run : box6980_4_gram13_right.bind (run row6980Orientation.signs 71 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6b7a6b1a4a17474a2b152a571a271a651765172516521427042a7a2b6b286a17474a2a571a271a65182704270217042a7a2b6b286a1748673706374a2a172a271a6517651725165218270217042a7a2b6b286867370636153a651765172516521) = box6980_4_gram15_run64 :=
  run_from_eq row6980Orientation.signs 8 63 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6b7a6b1a4a17474a2b152a571a271a651765172516521427042a7a2b6b286a17474a2a571a271a65182704270217042a7a2b6b286a1748673706374a2a172a271a6517651725165218270217042a7a2b6b286867370636153a651765172516521 box6980_4_gram15_run0_eq (run_from_eq row6980Orientation.signs 8 55 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6b7a6b1a4a17474a2b152a571a271a651765172516521427042a7a2b6b286a17474a2a571a271a65182704270217042a7a2b6b286a1748673706374a2a172a271a6517651725165218270217042a7a2b6 box6980_4_gram15_run8_eq (run_from_eq row6980Orientation.signs 8 47 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6b7a6b1a4a17474a2b152a571a271a651765172516521427042a7a2b6b286a17474a2a571a271a65182704270217042a7a2b6b286a1748673706374a2a172a271 box6980_4_gram15_run16_eq (run_from_eq row6980Orientation.signs 8 39 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6b7a6b1a4a17474a2b152a571a271a651765172516521427042a7a2b6b286a17474a2a571a271a65182704270217042a7 box6980_4_gram15_run24_eq (run_from_eq row6980Orientation.signs 8 31 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6b7a6b1a4a17474a2b152a571a271a651765172516521427042a7a2b6b286a174 box6980_4_gram15_run32_eq (run_from_eq row6980Orientation.signs 8 23 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6b7a6b1a4a17474a2b152a571a271a651 box6980_4_gram15_run40_eq (run_from_eq row6980Orientation.signs 8 15 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6 box6980_4_gram15_run48_eq (run_from_eq row6980Orientation.signs 8 7 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271 box6980_4_gram15_run56_eq (box6980_4_gram15_run64_eq))))))))

def box6980_4_gram15 : Tree 12 := .close 71 0xa152a142a571a27142717251a241217042a7a2b671a4a17474a2a172b271a2714271a65172517421217042a7a2b6b7a6b1a4a17474a2b152a571a271a651765172516521427042a7a2b6b286a17474a2a571a271a65182704270217042a7a2b6b286a1748673706374a2a172a271a6517651725165218270217042a7a2b6b286867370636153a651765172516521
private theorem box6980_4_gram15_checked : box6980_4_gram15.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box6980_4_gram15_run (by decide +kernel)

def box6980_4_gram13 : Tree 12 := .split 6 0xa571a1747421423074314031 1 5 (-24462281733305) box6980_4_gram14 box6980_4_gram15
private theorem box6980_4_gram13_checked : box6980_4_gram13.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box6980_4_gram13_run box6980_4_gram13_left_eq box6980_4_gram13_right_eq box6980_4_gram14_checked box6980_4_gram15_checked

private def box6980_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram12_right.bind (run row6980Orientation.signs 8 0x50825042823140314321324042985086829492439241543154213240423042989384914384314031))).map Grid.toRows)
private def box6980_4_gram16_run0 : Option (Grid 12) := box6980_4_gram16_run0Rows.map Grid.ofRows
private theorem box6980_4_gram16_run0_eq : (box6980_4_gram12_right.bind (run row6980Orientation.signs 8 0x50825042823140314321324042985086829492439241543154213240423042989384914384314031)) = box6980_4_gram16_run0 := by decide +kernel

private def box6980_4_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram16_run0.bind (run row6980Orientation.signs 8 0x508250428231403143213240429850868294924392415431))).map Grid.toRows)
private def box6980_4_gram16_run8 : Option (Grid 12) := box6980_4_gram16_run8Rows.map Grid.ofRows
private theorem box6980_4_gram16_run8_eq : (box6980_4_gram16_run0.bind (run row6980Orientation.signs 8 0x508250428231403143213240429850868294924392415431)) = box6980_4_gram16_run8 := by decide +kernel

private def box6980_4_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram16_run8.bind (run row6980Orientation.signs 4 0x5082504282314031))).map Grid.toRows)
private def box6980_4_gram16_run16 : Option (Grid 12) := box6980_4_gram16_run16Rows.map Grid.ofRows
private theorem box6980_4_gram16_run16_eq : (box6980_4_gram16_run8.bind (run row6980Orientation.signs 4 0x5082504282314031)) = box6980_4_gram16_run16 := by decide +kernel

private theorem box6980_4_gram16_run : box6980_4_gram12_right.bind (run row6980Orientation.signs 20 0x50825042823140314321324042985086829492439241543154213240423042989384914384314031) = box6980_4_gram16_run16 :=
  run_from_eq row6980Orientation.signs 8 12 0x50825042823140314321324042985086829492439241543154213240423042989384914384314031 box6980_4_gram16_run0_eq (run_from_eq row6980Orientation.signs 8 4 0x508250428231403143213240429850868294924392415431 box6980_4_gram16_run8_eq (box6980_4_gram16_run16_eq))

def box6980_4_gram16 : Tree 12 := .close 20 0x50825042823140314321324042985086829492439241543154213240423042989384914384314031
private theorem box6980_4_gram16_checked : box6980_4_gram16.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box6980_4_gram16_run (by decide +kernel)

def box6980_4_gram12 : Tree 12 := .split 26 0x827082653261a25172516521217032107251a2704270217042107063a571a07176517251217092868175a1747483718387536153 3 4 (41371205271068) box6980_4_gram13 box6980_4_gram16
private theorem box6980_4_gram12_checked : box6980_4_gram12.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box6980_4_gram12_run box6980_4_gram12_left_eq box6980_4_gram12_right_eq box6980_4_gram13_checked box6980_4_gram16_checked

def box6980_4_gram10 : Tree 12 := .split 3 0x827053617251 3 5 (-107789102088015) box6980_4_gram11 box6980_4_gram12
private theorem box6980_4_gram10_checked : box6980_4_gram10.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box6980_4_gram10_run box6980_4_gram10_left_eq box6980_4_gram10_right_eq box6980_4_gram11_checked box6980_4_gram12_checked

private def box6980_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram9_right.bind (run row6980Orientation.signs 8 0xa172a072a2b6b062a651b286b165b562a5717251652182702170a1747251742121704230b5868673706332617651725121707183706387536153536176517251a27021707183706387536153a07153617651725121704210a1747183706387536153b1525361765172512170b58670636153536176517251))).map Grid.toRows)
private def box6980_4_gram17_run0 : Option (Grid 12) := box6980_4_gram17_run0Rows.map Grid.ofRows
private theorem box6980_4_gram17_run0_eq : (box6980_4_gram9_right.bind (run row6980Orientation.signs 8 0xa172a072a2b6b062a651b286b165b562a5717251652182702170a1747251742121704230b5868673706332617651725121707183706387536153536176517251a27021707183706387536153a07153617651725121704210a1747183706387536153b1525361765172512170b58670636153536176517251)) = box6980_4_gram17_run0 := by decide +kernel

private def box6980_4_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram17_run0.bind (run row6980Orientation.signs 8 0xa172a072a2b6b062a651b286b165b562a5717251652182702170a1747251742121704230b5868673706332617651725121707183706387536153536176517251a27021707183706387536153a07153617651725121704210a1747183706387536153b15253617651))).map Grid.toRows)
private def box6980_4_gram17_run8 : Option (Grid 12) := box6980_4_gram17_run8Rows.map Grid.ofRows
private theorem box6980_4_gram17_run8_eq : (box6980_4_gram17_run0.bind (run row6980Orientation.signs 8 0xa172a072a2b6b062a651b286b165b562a5717251652182702170a1747251742121704230b5868673706332617651725121707183706387536153536176517251a27021707183706387536153a07153617651725121704210a1747183706387536153b15253617651)) = box6980_4_gram17_run8 := by decide +kernel

private def box6980_4_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram17_run8.bind (run row6980Orientation.signs 8 0xa172a072a2b6b062a651b286b165b562a5717251652182702170a1747251742121704230b5868673706332617651725121707183706387536153536176517251a27021707183706387536153a07153617651725121704210))).map Grid.toRows)
private def box6980_4_gram17_run16 : Option (Grid 12) := box6980_4_gram17_run16Rows.map Grid.ofRows
private theorem box6980_4_gram17_run16_eq : (box6980_4_gram17_run8.bind (run row6980Orientation.signs 8 0xa172a072a2b6b062a651b286b165b562a5717251652182702170a1747251742121704230b5868673706332617651725121707183706387536153536176517251a27021707183706387536153a07153617651725121704210)) = box6980_4_gram17_run16 := by decide +kernel

private def box6980_4_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram17_run16.bind (run row6980Orientation.signs 8 0xa172a072a2b6b062a651b286b165b562a5717251652182702170a1747251742121704230b5868673706332617651725121707183706387536153536176517251a270217071837063))).map Grid.toRows)
private def box6980_4_gram17_run24 : Option (Grid 12) := box6980_4_gram17_run24Rows.map Grid.ofRows
private theorem box6980_4_gram17_run24_eq : (box6980_4_gram17_run16.bind (run row6980Orientation.signs 8 0xa172a072a2b6b062a651b286b165b562a5717251652182702170a1747251742121704230b5868673706332617651725121707183706387536153536176517251a270217071837063)) = box6980_4_gram17_run24 := by decide +kernel

private def box6980_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram17_run24.bind (run row6980Orientation.signs 8 0xa172a072a2b6b062a651b286b165b562a5717251652182702170a1747251742121704230b586867370633261765172512170718370638753))).map Grid.toRows)
private def box6980_4_gram17_run32 : Option (Grid 12) := box6980_4_gram17_run32Rows.map Grid.ofRows
private theorem box6980_4_gram17_run32_eq : (box6980_4_gram17_run24.bind (run row6980Orientation.signs 8 0xa172a072a2b6b062a651b286b165b562a5717251652182702170a1747251742121704230b586867370633261765172512170718370638753)) = box6980_4_gram17_run32 := by decide +kernel

private def box6980_4_gram17_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram17_run32.bind (run row6980Orientation.signs 8 0xa172a072a2b6b062a651b286b165b562a5717251652182702170a1747251742121704230b5868673))).map Grid.toRows)
private def box6980_4_gram17_run40 : Option (Grid 12) := box6980_4_gram17_run40Rows.map Grid.ofRows
private theorem box6980_4_gram17_run40_eq : (box6980_4_gram17_run32.bind (run row6980Orientation.signs 8 0xa172a072a2b6b062a651b286b165b562a5717251652182702170a1747251742121704230b5868673)) = box6980_4_gram17_run40 := by decide +kernel

private def box6980_4_gram17_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram17_run40.bind (run row6980Orientation.signs 8 0xa172a072a2b6b062a651b286b165b562a571725165218270))).map Grid.toRows)
private def box6980_4_gram17_run48 : Option (Grid 12) := box6980_4_gram17_run48Rows.map Grid.ofRows
private theorem box6980_4_gram17_run48_eq : (box6980_4_gram17_run40.bind (run row6980Orientation.signs 8 0xa172a072a2b6b062a651b286b165b562a571725165218270)) = box6980_4_gram17_run48 := by decide +kernel

private def box6980_4_gram17_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram17_run48.bind (run row6980Orientation.signs 4 0xa172a072a2b6b062))).map Grid.toRows)
private def box6980_4_gram17_run56 : Option (Grid 12) := box6980_4_gram17_run56Rows.map Grid.ofRows
private theorem box6980_4_gram17_run56_eq : (box6980_4_gram17_run48.bind (run row6980Orientation.signs 4 0xa172a072a2b6b062)) = box6980_4_gram17_run56 := by decide +kernel

private theorem box6980_4_gram17_run : box6980_4_gram9_right.bind (run row6980Orientation.signs 60 0xa172a072a2b6b062a651b286b165b562a5717251652182702170a1747251742121704230b5868673706332617651725121707183706387536153536176517251a27021707183706387536153a07153617651725121704210a1747183706387536153b1525361765172512170b58670636153536176517251) = box6980_4_gram17_run56 :=
  run_from_eq row6980Orientation.signs 8 52 0xa172a072a2b6b062a651b286b165b562a5717251652182702170a1747251742121704230b5868673706332617651725121707183706387536153536176517251a27021707183706387536153a07153617651725121704210a1747183706387536153b1525361765172512170b58670636153536176517251 box6980_4_gram17_run0_eq (run_from_eq row6980Orientation.signs 8 44 0xa172a072a2b6b062a651b286b165b562a5717251652182702170a1747251742121704230b5868673706332617651725121707183706387536153536176517251a27021707183706387536153a07153617651725121704210a1747183706387536153b15253617651 box6980_4_gram17_run8_eq (run_from_eq row6980Orientation.signs 8 36 0xa172a072a2b6b062a651b286b165b562a5717251652182702170a1747251742121704230b5868673706332617651725121707183706387536153536176517251a27021707183706387536153a07153617651725121704210 box6980_4_gram17_run16_eq (run_from_eq row6980Orientation.signs 8 28 0xa172a072a2b6b062a651b286b165b562a5717251652182702170a1747251742121704230b5868673706332617651725121707183706387536153536176517251a270217071837063 box6980_4_gram17_run24_eq (run_from_eq row6980Orientation.signs 8 20 0xa172a072a2b6b062a651b286b165b562a5717251652182702170a1747251742121704230b586867370633261765172512170718370638753 box6980_4_gram17_run32_eq (run_from_eq row6980Orientation.signs 8 12 0xa172a072a2b6b062a651b286b165b562a5717251652182702170a1747251742121704230b5868673 box6980_4_gram17_run40_eq (run_from_eq row6980Orientation.signs 8 4 0xa172a072a2b6b062a651b286b165b562a571725165218270 box6980_4_gram17_run48_eq (box6980_4_gram17_run56_eq)))))))

private def box6980_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram17_run56 0 0 3 4 (41371205271068) false).map Grid.toRows)
private def box6980_4_gram17_left : Option (Grid 12) := box6980_4_gram17_leftRows.map Grid.ofRows
private theorem box6980_4_gram17_left_eq : splitChild? row6980Orientation.signs box6980_4_gram17_run56 0 0 3 4 (41371205271068) false = box6980_4_gram17_left := by decide +kernel

private def box6980_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram17_run56 0 0 3 4 (41371205271068) true).map Grid.toRows)
private def box6980_4_gram17_right : Option (Grid 12) := box6980_4_gram17_rightRows.map Grid.ofRows
private theorem box6980_4_gram17_right_eq : splitChild? row6980Orientation.signs box6980_4_gram17_run56 0 0 3 4 (41371205271068) true = box6980_4_gram17_right := by decide +kernel

private def box6980_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram17_left.bind (run row6980Orientation.signs 8 0xa172a2b6a651a174a571a25174214230b1a4a17474314031))).map Grid.toRows)
private def box6980_4_gram18_run0 : Option (Grid 12) := box6980_4_gram18_run0Rows.map Grid.ofRows
private theorem box6980_4_gram18_run0_eq : (box6980_4_gram17_left.bind (run row6980Orientation.signs 8 0xa172a2b6a651a174a571a25174214230b1a4a17474314031)) = box6980_4_gram18_run0 := by decide +kernel

private def box6980_4_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram18_run0.bind (run row6980Orientation.signs 4 0xa172a2b6a651a174))).map Grid.toRows)
private def box6980_4_gram18_run8 : Option (Grid 12) := box6980_4_gram18_run8Rows.map Grid.ofRows
private theorem box6980_4_gram18_run8_eq : (box6980_4_gram18_run0.bind (run row6980Orientation.signs 4 0xa172a2b6a651a174)) = box6980_4_gram18_run8 := by decide +kernel

private theorem box6980_4_gram18_run : box6980_4_gram17_left.bind (run row6980Orientation.signs 12 0xa172a2b6a651a174a571a25174214230b1a4a17474314031) = box6980_4_gram18_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0xa172a2b6a651a174a571a25174214230b1a4a17474314031 box6980_4_gram18_run0_eq (box6980_4_gram18_run8_eq)

private def box6980_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram18_run8 0 0 3 5 (-96902782958801) false).map Grid.toRows)
private def box6980_4_gram18_left : Option (Grid 12) := box6980_4_gram18_leftRows.map Grid.ofRows
private theorem box6980_4_gram18_left_eq : splitChild? row6980Orientation.signs box6980_4_gram18_run8 0 0 3 5 (-96902782958801) false = box6980_4_gram18_left := by decide +kernel

private def box6980_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram18_run8 0 0 3 5 (-96902782958801) true).map Grid.toRows)
private def box6980_4_gram18_right : Option (Grid 12) := box6980_4_gram18_rightRows.map Grid.ofRows
private theorem box6980_4_gram18_right_eq : splitChild? row6980Orientation.signs box6980_4_gram18_run8 0 0 3 5 (-96902782958801) true = box6980_4_gram18_right := by decide +kernel

private def box6980_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram18_left.bind (run row6980Orientation.signs 8 0x42a3a243a372a27172513251a241217042a7a2b6b286a1767685a174768371837083867380735163706387537653745361535432a651325165315431))).map Grid.toRows)
private def box6980_4_gram19_run0 : Option (Grid 12) := box6980_4_gram19_run0Rows.map Grid.ofRows
private theorem box6980_4_gram19_run0_eq : (box6980_4_gram18_left.bind (run row6980Orientation.signs 8 0x42a3a243a372a27172513251a241217042a7a2b6b286a1767685a174768371837083867380735163706387537653745361535432a651325165315431)) = box6980_4_gram19_run0 := by decide +kernel

private def box6980_4_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram19_run0.bind (run row6980Orientation.signs 8 0x42a3a243a372a27172513251a241217042a7a2b6b286a1767685a17476837183708386738073516370638753))).map Grid.toRows)
private def box6980_4_gram19_run8 : Option (Grid 12) := box6980_4_gram19_run8Rows.map Grid.ofRows
private theorem box6980_4_gram19_run8_eq : (box6980_4_gram19_run0.bind (run row6980Orientation.signs 8 0x42a3a243a372a27172513251a241217042a7a2b6b286a1767685a17476837183708386738073516370638753)) = box6980_4_gram19_run8 := by decide +kernel

private def box6980_4_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram19_run8.bind (run row6980Orientation.signs 8 0x42a3a243a372a27172513251a241217042a7a2b6b286a1767685a174))).map Grid.toRows)
private def box6980_4_gram19_run16 : Option (Grid 12) := box6980_4_gram19_run16Rows.map Grid.ofRows
private theorem box6980_4_gram19_run16_eq : (box6980_4_gram19_run8.bind (run row6980Orientation.signs 8 0x42a3a243a372a27172513251a241217042a7a2b6b286a1767685a174)) = box6980_4_gram19_run16 := by decide +kernel

private def box6980_4_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram19_run16.bind (run row6980Orientation.signs 6 0x42a3a243a372a27172513251))).map Grid.toRows)
private def box6980_4_gram19_run24 : Option (Grid 12) := box6980_4_gram19_run24Rows.map Grid.ofRows
private theorem box6980_4_gram19_run24_eq : (box6980_4_gram19_run16.bind (run row6980Orientation.signs 6 0x42a3a243a372a27172513251)) = box6980_4_gram19_run24 := by decide +kernel

private theorem box6980_4_gram19_run : box6980_4_gram18_left.bind (run row6980Orientation.signs 30 0x42a3a243a372a27172513251a241217042a7a2b6b286a1767685a174768371837083867380735163706387537653745361535432a651325165315431) = box6980_4_gram19_run24 :=
  run_from_eq row6980Orientation.signs 8 22 0x42a3a243a372a27172513251a241217042a7a2b6b286a1767685a174768371837083867380735163706387537653745361535432a651325165315431 box6980_4_gram19_run0_eq (run_from_eq row6980Orientation.signs 8 14 0x42a3a243a372a27172513251a241217042a7a2b6b286a1767685a17476837183708386738073516370638753 box6980_4_gram19_run8_eq (run_from_eq row6980Orientation.signs 8 6 0x42a3a243a372a27172513251a241217042a7a2b6b286a1767685a174 box6980_4_gram19_run16_eq (box6980_4_gram19_run24_eq)))

def box6980_4_gram19 : Tree 12 := .close 30 0x42a3a243a372a27172513251a241217042a7a2b6b286a1767685a174768371837083867380735163706387537653745361535432a651325165315431
private theorem box6980_4_gram19_checked : box6980_4_gram19.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box6980_4_gram19_run (by decide +kernel)

private def box6980_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram18_right.bind (run row6980Orientation.signs 8 0x71a4a1727421217042a7a2b6b2a1a271725174312170a2b6b28671838673706387537653))).map Grid.toRows)
private def box6980_4_gram20_run0 : Option (Grid 12) := box6980_4_gram20_run0Rows.map Grid.ofRows
private theorem box6980_4_gram20_run0_eq : (box6980_4_gram18_right.bind (run row6980Orientation.signs 8 0x71a4a1727421217042a7a2b6b2a1a271725174312170a2b6b28671838673706387537653)) = box6980_4_gram20_run0 := by decide +kernel

private def box6980_4_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram20_run0.bind (run row6980Orientation.signs 8 0x71a4a1727421217042a7a2b6b2a1a27172517431))).map Grid.toRows)
private def box6980_4_gram20_run8 : Option (Grid 12) := box6980_4_gram20_run8Rows.map Grid.ofRows
private theorem box6980_4_gram20_run8_eq : (box6980_4_gram20_run0.bind (run row6980Orientation.signs 8 0x71a4a1727421217042a7a2b6b2a1a27172517431)) = box6980_4_gram20_run8 := by decide +kernel

private def box6980_4_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram20_run8.bind (run row6980Orientation.signs 2 0x71a4a172))).map Grid.toRows)
private def box6980_4_gram20_run16 : Option (Grid 12) := box6980_4_gram20_run16Rows.map Grid.ofRows
private theorem box6980_4_gram20_run16_eq : (box6980_4_gram20_run8.bind (run row6980Orientation.signs 2 0x71a4a172)) = box6980_4_gram20_run16 := by decide +kernel

private theorem box6980_4_gram20_run : box6980_4_gram18_right.bind (run row6980Orientation.signs 18 0x71a4a1727421217042a7a2b6b2a1a271725174312170a2b6b28671838673706387537653) = box6980_4_gram20_run16 :=
  run_from_eq row6980Orientation.signs 8 10 0x71a4a1727421217042a7a2b6b2a1a271725174312170a2b6b28671838673706387537653 box6980_4_gram20_run0_eq (run_from_eq row6980Orientation.signs 8 2 0x71a4a1727421217042a7a2b6b2a1a27172517431 box6980_4_gram20_run8_eq (box6980_4_gram20_run16_eq))

def box6980_4_gram20 : Tree 12 := .close 18 0x71a4a1727421217042a7a2b6b2a1a271725174312170a2b6b28671838673706387537653
private theorem box6980_4_gram20_checked : box6980_4_gram20.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box6980_4_gram20_run (by decide +kernel)

def box6980_4_gram18 : Tree 12 := .split 12 0xa172a2b6a651a174a571a25174214230b1a4a17474314031 3 5 (-96902782958801) box6980_4_gram19 box6980_4_gram20
private theorem box6980_4_gram18_checked : box6980_4_gram18.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram17_left = true :=
  Tree.checkToFrom_split_eq box6980_4_gram18_run box6980_4_gram18_left_eq box6980_4_gram18_right_eq box6980_4_gram19_checked box6980_4_gram20_checked

private def box6980_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram17_right.bind (run row6980Orientation.signs 8 0x64baa651b451b470b1a4b0a4a174a571a071b4616451543154217430a1747432423140314230))).map Grid.toRows)
private def box6980_4_gram21_run0 : Option (Grid 12) := box6980_4_gram21_run0Rows.map Grid.ofRows
private theorem box6980_4_gram21_run0_eq : (box6980_4_gram17_right.bind (run row6980Orientation.signs 8 0x64baa651b451b470b1a4b0a4a174a571a071b4616451543154217430a1747432423140314230)) = box6980_4_gram21_run0 := by decide +kernel

private def box6980_4_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram21_run0.bind (run row6980Orientation.signs 8 0x64baa651b451b470b1a4b0a4a174a571a071b4616451))).map Grid.toRows)
private def box6980_4_gram21_run8 : Option (Grid 12) := box6980_4_gram21_run8Rows.map Grid.ofRows
private theorem box6980_4_gram21_run8_eq : (box6980_4_gram21_run0.bind (run row6980Orientation.signs 8 0x64baa651b451b470b1a4b0a4a174a571a071b4616451)) = box6980_4_gram21_run8 := by decide +kernel

private def box6980_4_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram21_run8.bind (run row6980Orientation.signs 3 0x64baa651b451))).map Grid.toRows)
private def box6980_4_gram21_run16 : Option (Grid 12) := box6980_4_gram21_run16Rows.map Grid.ofRows
private theorem box6980_4_gram21_run16_eq : (box6980_4_gram21_run8.bind (run row6980Orientation.signs 3 0x64baa651b451)) = box6980_4_gram21_run16 := by decide +kernel

private theorem box6980_4_gram21_run : box6980_4_gram17_right.bind (run row6980Orientation.signs 19 0x64baa651b451b470b1a4b0a4a174a571a071b4616451543154217430a1747432423140314230) = box6980_4_gram21_run16 :=
  run_from_eq row6980Orientation.signs 8 11 0x64baa651b451b470b1a4b0a4a174a571a071b4616451543154217430a1747432423140314230 box6980_4_gram21_run0_eq (run_from_eq row6980Orientation.signs 8 3 0x64baa651b451b470b1a4b0a4a174a571a071b4616451 box6980_4_gram21_run8_eq (box6980_4_gram21_run16_eq))

def box6980_4_gram21 : Tree 12 := .close 19 0x64baa651b451b470b1a4b0a4a174a571a071b4616451543154217430a1747432423140314230
private theorem box6980_4_gram21_checked : box6980_4_gram21.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box6980_4_gram21_run (by decide +kernel)

def box6980_4_gram17 : Tree 12 := .split 60 0xa172a072a2b6b062a651b286b165b562a5717251652182702170a1747251742121704230b5868673706332617651725121707183706387536153536176517251a27021707183706387536153a07153617651725121704210a1747183706387536153b1525361765172512170b58670636153536176517251 3 4 (41371205271068) box6980_4_gram18 box6980_4_gram21
private theorem box6980_4_gram17_checked : box6980_4_gram17.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box6980_4_gram17_run box6980_4_gram17_left_eq box6980_4_gram17_right_eq box6980_4_gram18_checked box6980_4_gram21_checked

def box6980_4_gram9 : Tree 12 := .split 2 0x64314031 1 5 (-9807338710432) box6980_4_gram10 box6980_4_gram17
private theorem box6980_4_gram9_checked : box6980_4_gram9.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box6980_4_gram9_run box6980_4_gram9_left_eq box6980_4_gram9_right_eq box6980_4_gram10_checked box6980_4_gram17_checked

private def box6980_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram8_right.bind (run row6980Orientation.signs 8 0x2170706372517621217070637251762121704210326172514031))).map Grid.toRows)
private def box6980_4_gram22_run0 : Option (Grid 12) := box6980_4_gram22_run0Rows.map Grid.ofRows
private theorem box6980_4_gram22_run0_eq : (box6980_4_gram8_right.bind (run row6980Orientation.signs 8 0x2170706372517621217070637251762121704210326172514031)) = box6980_4_gram22_run0 := by decide +kernel

private def box6980_4_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram22_run0.bind (run row6980Orientation.signs 5 0x21707063725176212170))).map Grid.toRows)
private def box6980_4_gram22_run8 : Option (Grid 12) := box6980_4_gram22_run8Rows.map Grid.ofRows
private theorem box6980_4_gram22_run8_eq : (box6980_4_gram22_run0.bind (run row6980Orientation.signs 5 0x21707063725176212170)) = box6980_4_gram22_run8 := by decide +kernel

private theorem box6980_4_gram22_run : box6980_4_gram8_right.bind (run row6980Orientation.signs 13 0x2170706372517621217070637251762121704210326172514031) = box6980_4_gram22_run8 :=
  run_from_eq row6980Orientation.signs 8 5 0x2170706372517621217070637251762121704210326172514031 box6980_4_gram22_run0_eq (box6980_4_gram22_run8_eq)

private def box6980_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram22_run8 0 0 1 5 (-9807338710432) false).map Grid.toRows)
private def box6980_4_gram22_left : Option (Grid 12) := box6980_4_gram22_leftRows.map Grid.ofRows
private theorem box6980_4_gram22_left_eq : splitChild? row6980Orientation.signs box6980_4_gram22_run8 0 0 1 5 (-9807338710432) false = box6980_4_gram22_left := by decide +kernel

private def box6980_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram22_run8 0 0 1 5 (-9807338710432) true).map Grid.toRows)
private def box6980_4_gram22_right : Option (Grid 12) := box6980_4_gram22_rightRows.map Grid.ofRows
private theorem box6980_4_gram22_right_eq : splitChild? row6980Orientation.signs box6980_4_gram22_run8 0 0 1 5 (-9807338710432) true = box6980_4_gram22_right := by decide +kernel

private def box6980_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram22_left.bind (run row6980Orientation.signs 8 0x918393423261924132414231432121703240429882658165938491847251924184314231652182702170816586737063765172516521))).map Grid.toRows)
private def box6980_4_gram23_run0 : Option (Grid 12) := box6980_4_gram23_run0Rows.map Grid.ofRows
private theorem box6980_4_gram23_run0_eq : (box6980_4_gram22_left.bind (run row6980Orientation.signs 8 0x918393423261924132414231432121703240429882658165938491847251924184314231652182702170816586737063765172516521)) = box6980_4_gram23_run0 := by decide +kernel

private def box6980_4_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram23_run0.bind (run row6980Orientation.signs 8 0x9183934232619241324142314321217032404298826581659384918472519241843142316521))).map Grid.toRows)
private def box6980_4_gram23_run8 : Option (Grid 12) := box6980_4_gram23_run8Rows.map Grid.ofRows
private theorem box6980_4_gram23_run8_eq : (box6980_4_gram23_run0.bind (run row6980Orientation.signs 8 0x9183934232619241324142314321217032404298826581659384918472519241843142316521)) = box6980_4_gram23_run8 := by decide +kernel

private def box6980_4_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram23_run8.bind (run row6980Orientation.signs 8 0x91839342326192413241423143212170324042988265))).map Grid.toRows)
private def box6980_4_gram23_run16 : Option (Grid 12) := box6980_4_gram23_run16Rows.map Grid.ofRows
private theorem box6980_4_gram23_run16_eq : (box6980_4_gram23_run8.bind (run row6980Orientation.signs 8 0x91839342326192413241423143212170324042988265)) = box6980_4_gram23_run16 := by decide +kernel

private def box6980_4_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram23_run16.bind (run row6980Orientation.signs 3 0x918393423261))).map Grid.toRows)
private def box6980_4_gram23_run24 : Option (Grid 12) := box6980_4_gram23_run24Rows.map Grid.ofRows
private theorem box6980_4_gram23_run24_eq : (box6980_4_gram23_run16.bind (run row6980Orientation.signs 3 0x918393423261)) = box6980_4_gram23_run24 := by decide +kernel

private theorem box6980_4_gram23_run : box6980_4_gram22_left.bind (run row6980Orientation.signs 27 0x918393423261924132414231432121703240429882658165938491847251924184314231652182702170816586737063765172516521) = box6980_4_gram23_run24 :=
  run_from_eq row6980Orientation.signs 8 19 0x918393423261924132414231432121703240429882658165938491847251924184314231652182702170816586737063765172516521 box6980_4_gram23_run0_eq (run_from_eq row6980Orientation.signs 8 11 0x9183934232619241324142314321217032404298826581659384918472519241843142316521 box6980_4_gram23_run8_eq (run_from_eq row6980Orientation.signs 8 3 0x91839342326192413241423143212170324042988265 box6980_4_gram23_run16_eq (box6980_4_gram23_run24_eq)))

def box6980_4_gram23 : Tree 12 := .close 27 0x918393423261924132414231432121703240429882658165938491847251924184314231652182702170816586737063765172516521
private theorem box6980_4_gram23_checked : box6980_4_gram23.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box6980_4_gram23_run (by decide +kernel)

private def box6980_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram22_right.bind (run row6980Orientation.signs 8 0x95839543934253613261324154314231542143212170324043204298826593847183706387536153536132617651725192418431423165218270217081657183867370638753615353617651725132516521))).map Grid.toRows)
private def box6980_4_gram24_run0 : Option (Grid 12) := box6980_4_gram24_run0Rows.map Grid.ofRows
private theorem box6980_4_gram24_run0_eq : (box6980_4_gram22_right.bind (run row6980Orientation.signs 8 0x95839543934253613261324154314231542143212170324043204298826593847183706387536153536132617651725192418431423165218270217081657183867370638753615353617651725132516521)) = box6980_4_gram24_run0 := by decide +kernel

private def box6980_4_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram24_run0.bind (run row6980Orientation.signs 8 0x958395439342536132613241543142315421432121703240432042988265938471837063875361535361326176517251924184314231652182702170816571838673))).map Grid.toRows)
private def box6980_4_gram24_run8 : Option (Grid 12) := box6980_4_gram24_run8Rows.map Grid.ofRows
private theorem box6980_4_gram24_run8_eq : (box6980_4_gram24_run0.bind (run row6980Orientation.signs 8 0x958395439342536132613241543142315421432121703240432042988265938471837063875361535361326176517251924184314231652182702170816571838673)) = box6980_4_gram24_run8 := by decide +kernel

private def box6980_4_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram24_run8.bind (run row6980Orientation.signs 8 0x9583954393425361326132415431423154214321217032404320429882659384718370638753615353613261765172519241))).map Grid.toRows)
private def box6980_4_gram24_run16 : Option (Grid 12) := box6980_4_gram24_run16Rows.map Grid.ofRows
private theorem box6980_4_gram24_run16_eq : (box6980_4_gram24_run8.bind (run row6980Orientation.signs 8 0x9583954393425361326132415431423154214321217032404320429882659384718370638753615353613261765172519241)) = box6980_4_gram24_run16 := by decide +kernel

private def box6980_4_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram24_run16.bind (run row6980Orientation.signs 8 0x95839543934253613261324154314231542143212170324043204298826593847183))).map Grid.toRows)
private def box6980_4_gram24_run24 : Option (Grid 12) := box6980_4_gram24_run24Rows.map Grid.ofRows
private theorem box6980_4_gram24_run24_eq : (box6980_4_gram24_run16.bind (run row6980Orientation.signs 8 0x95839543934253613261324154314231542143212170324043204298826593847183)) = box6980_4_gram24_run24 := by decide +kernel

private def box6980_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram24_run24.bind (run row6980Orientation.signs 8 0x958395439342536132613241543142315421))).map Grid.toRows)
private def box6980_4_gram24_run32 : Option (Grid 12) := box6980_4_gram24_run32Rows.map Grid.ofRows
private theorem box6980_4_gram24_run32_eq : (box6980_4_gram24_run24.bind (run row6980Orientation.signs 8 0x958395439342536132613241543142315421)) = box6980_4_gram24_run32 := by decide +kernel

private def box6980_4_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram24_run32.bind (run row6980Orientation.signs 1 0x9583))).map Grid.toRows)
private def box6980_4_gram24_run40 : Option (Grid 12) := box6980_4_gram24_run40Rows.map Grid.ofRows
private theorem box6980_4_gram24_run40_eq : (box6980_4_gram24_run32.bind (run row6980Orientation.signs 1 0x9583)) = box6980_4_gram24_run40 := by decide +kernel

private theorem box6980_4_gram24_run : box6980_4_gram22_right.bind (run row6980Orientation.signs 41 0x95839543934253613261324154314231542143212170324043204298826593847183706387536153536132617651725192418431423165218270217081657183867370638753615353617651725132516521) = box6980_4_gram24_run40 :=
  run_from_eq row6980Orientation.signs 8 33 0x95839543934253613261324154314231542143212170324043204298826593847183706387536153536132617651725192418431423165218270217081657183867370638753615353617651725132516521 box6980_4_gram24_run0_eq (run_from_eq row6980Orientation.signs 8 25 0x958395439342536132613241543142315421432121703240432042988265938471837063875361535361326176517251924184314231652182702170816571838673 box6980_4_gram24_run8_eq (run_from_eq row6980Orientation.signs 8 17 0x9583954393425361326132415431423154214321217032404320429882659384718370638753615353613261765172519241 box6980_4_gram24_run16_eq (run_from_eq row6980Orientation.signs 8 9 0x95839543934253613261324154314231542143212170324043204298826593847183 box6980_4_gram24_run24_eq (run_from_eq row6980Orientation.signs 8 1 0x958395439342536132613241543142315421 box6980_4_gram24_run32_eq (box6980_4_gram24_run40_eq)))))

def box6980_4_gram24 : Tree 12 := .close 41 0x95839543934253613261324154314231542143212170324043204298826593847183706387536153536132617651725192418431423165218270217081657183867370638753615353617651725132516521
private theorem box6980_4_gram24_checked : box6980_4_gram24.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box6980_4_gram24_run (by decide +kernel)

def box6980_4_gram22 : Tree 12 := .split 13 0x2170706372517621217070637251762121704210326172514031 1 5 (-9807338710432) box6980_4_gram23 box6980_4_gram24
private theorem box6980_4_gram22_checked : box6980_4_gram22.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box6980_4_gram22_run box6980_4_gram22_left_eq box6980_4_gram22_right_eq box6980_4_gram23_checked box6980_4_gram24_checked

def box6980_4_gram8 : Tree 12 := .split 1 0x5163 3 4 (64837470614226) box6980_4_gram9 box6980_4_gram22
theorem box6980_4_gram8_checked : box6980_4_gram8.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box6980_4_gram8_run box6980_4_gram8_left_eq box6980_4_gram8_right_eq box6980_4_gram9_checked box6980_4_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
