module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_14_gram795_run : box17503_14_gram785_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram785_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram785_right

private def box17503_14_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram785_right 0 0 1 10 (126695877778564) false).map Grid.toRows)
private def box17503_14_gram795_left : Option (Grid 11) := box17503_14_gram795_leftRows.map Grid.ofRows
private theorem box17503_14_gram795_left_eq : splitChild? row17503Orientation.signs box17503_14_gram785_right 0 0 1 10 (126695877778564) false = box17503_14_gram795_left := by decide +kernel

private def box17503_14_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram785_right 0 0 1 10 (126695877778564) true).map Grid.toRows)
private def box17503_14_gram795_right : Option (Grid 11) := box17503_14_gram795_rightRows.map Grid.ofRows
private theorem box17503_14_gram795_right_eq : splitChild? row17503Orientation.signs box17503_14_gram785_right 0 0 1 10 (126695877778564) true = box17503_14_gram795_right := by decide +kernel

private def box17503_14_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram795_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_14_gram796_run0 : Option (Grid 11) := box17503_14_gram796_run0Rows.map Grid.ofRows
private theorem box17503_14_gram796_run0_eq : (box17503_14_gram795_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_14_gram796_run0 := by decide +kernel

private theorem box17503_14_gram796_run : box17503_14_gram795_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_14_gram796_run0 :=
  box17503_14_gram796_run0_eq

private def box17503_14_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram796_run0 0 0 8 10 (-126695877778564) false).map Grid.toRows)
private def box17503_14_gram796_left : Option (Grid 11) := box17503_14_gram796_leftRows.map Grid.ofRows
private theorem box17503_14_gram796_left_eq : splitChild? row17503Orientation.signs box17503_14_gram796_run0 0 0 8 10 (-126695877778564) false = box17503_14_gram796_left := by decide +kernel

private def box17503_14_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram796_run0 0 0 8 10 (-126695877778564) true).map Grid.toRows)
private def box17503_14_gram796_right : Option (Grid 11) := box17503_14_gram796_rightRows.map Grid.ofRows
private theorem box17503_14_gram796_right_eq : splitChild? row17503Orientation.signs box17503_14_gram796_run0 0 0 8 10 (-126695877778564) true = box17503_14_gram796_right := by decide +kernel

private def box17503_14_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram796_left.bind (run row17503Orientation.signs 2 0x82a584a1))).map Grid.toRows)
private def box17503_14_gram797_run0 : Option (Grid 11) := box17503_14_gram797_run0Rows.map Grid.ofRows
private theorem box17503_14_gram797_run0_eq : (box17503_14_gram796_left.bind (run row17503Orientation.signs 2 0x82a584a1)) = box17503_14_gram797_run0 := by decide +kernel

private theorem box17503_14_gram797_run : box17503_14_gram796_left.bind (run row17503Orientation.signs 2 0x82a584a1) = box17503_14_gram797_run0 :=
  box17503_14_gram797_run0_eq

private def box17503_14_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram797_run0 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram797_left : Option (Grid 11) := box17503_14_gram797_leftRows.map Grid.ofRows
private theorem box17503_14_gram797_left_eq : splitChild? row17503Orientation.signs box17503_14_gram797_run0 0 0 1 8 (80881412316146) false = box17503_14_gram797_left := by decide +kernel

private def box17503_14_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram797_run0 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram797_right : Option (Grid 11) := box17503_14_gram797_rightRows.map Grid.ofRows
private theorem box17503_14_gram797_right_eq : splitChild? row17503Orientation.signs box17503_14_gram797_run0 0 0 1 8 (80881412316146) true = box17503_14_gram797_right := by decide +kernel

private def box17503_14_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram797_left.bind (run row17503Orientation.signs 8 0x108380a2a092a940a285908490a2a0829052928184a092a082a0a98095802180824021a8a28592a4908482a1428190814081904184a0a21042109184408184a042a0a980218050a8a08140818031))).map Grid.toRows)
private def box17503_14_gram798_run0 : Option (Grid 11) := box17503_14_gram798_run0Rows.map Grid.ofRows
private theorem box17503_14_gram798_run0_eq : (box17503_14_gram797_left.bind (run row17503Orientation.signs 8 0x108380a2a092a940a285908490a2a0829052928184a092a082a0a98095802180824021a8a28592a4908482a1428190814081904184a0a21042109184408184a042a0a980218050a8a08140818031)) = box17503_14_gram798_run0 := by decide +kernel

private def box17503_14_gram798_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram798_run0.bind (run row17503Orientation.signs 8 0x108380a2a092a940a285908490a2a0829052928184a092a082a0a98095802180824021a8a28592a4908482a1428190814081904184a0a210421091844081))).map Grid.toRows)
private def box17503_14_gram798_run8 : Option (Grid 11) := box17503_14_gram798_run8Rows.map Grid.ofRows
private theorem box17503_14_gram798_run8_eq : (box17503_14_gram798_run0.bind (run row17503Orientation.signs 8 0x108380a2a092a940a285908490a2a0829052928184a092a082a0a98095802180824021a8a28592a4908482a1428190814081904184a0a210421091844081)) = box17503_14_gram798_run8 := by decide +kernel

private def box17503_14_gram798_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram798_run8.bind (run row17503Orientation.signs 8 0x108380a2a092a940a285908490a2a0829052928184a092a082a0a98095802180824021a8a28592a4908482a14281))).map Grid.toRows)
private def box17503_14_gram798_run16 : Option (Grid 11) := box17503_14_gram798_run16Rows.map Grid.ofRows
private theorem box17503_14_gram798_run16_eq : (box17503_14_gram798_run8.bind (run row17503Orientation.signs 8 0x108380a2a092a940a285908490a2a0829052928184a092a082a0a98095802180824021a8a28592a4908482a14281)) = box17503_14_gram798_run16 := by decide +kernel

private def box17503_14_gram798_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram798_run16.bind (run row17503Orientation.signs 8 0x108380a2a092a940a285908490a2a0829052928184a092a082a0a9809580))).map Grid.toRows)
private def box17503_14_gram798_run24 : Option (Grid 11) := box17503_14_gram798_run24Rows.map Grid.ofRows
private theorem box17503_14_gram798_run24_eq : (box17503_14_gram798_run16.bind (run row17503Orientation.signs 8 0x108380a2a092a940a285908490a2a0829052928184a092a082a0a9809580)) = box17503_14_gram798_run24 := by decide +kernel

private def box17503_14_gram798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram798_run24.bind (run row17503Orientation.signs 7 0x108380a2a092a940a285908490a2))).map Grid.toRows)
private def box17503_14_gram798_run32 : Option (Grid 11) := box17503_14_gram798_run32Rows.map Grid.ofRows
private theorem box17503_14_gram798_run32_eq : (box17503_14_gram798_run24.bind (run row17503Orientation.signs 7 0x108380a2a092a940a285908490a2)) = box17503_14_gram798_run32 := by decide +kernel

private theorem box17503_14_gram798_run : box17503_14_gram797_left.bind (run row17503Orientation.signs 39 0x108380a2a092a940a285908490a2a0829052928184a092a082a0a98095802180824021a8a28592a4908482a1428190814081904184a0a21042109184408184a042a0a980218050a8a08140818031) = box17503_14_gram798_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x108380a2a092a940a285908490a2a0829052928184a092a082a0a98095802180824021a8a28592a4908482a1428190814081904184a0a21042109184408184a042a0a980218050a8a08140818031 box17503_14_gram798_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x108380a2a092a940a285908490a2a0829052928184a092a082a0a98095802180824021a8a28592a4908482a1428190814081904184a0a210421091844081 box17503_14_gram798_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x108380a2a092a940a285908490a2a0829052928184a092a082a0a98095802180824021a8a28592a4908482a14281 box17503_14_gram798_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x108380a2a092a940a285908490a2a0829052928184a092a082a0a9809580 box17503_14_gram798_run24_eq (box17503_14_gram798_run32_eq))))

def box17503_14_gram798 : Tree 11 := .close 39 0x108380a2a092a940a285908490a2a0829052928184a092a082a0a98095802180824021a8a28592a4908482a1428190814081904184a0a21042109184408184a042a0a980218050a8a08140818031
private theorem box17503_14_gram798_checked : box17503_14_gram798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram797_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram798_run (by decide +kernel)

private def box17503_14_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram797_right.bind (run row17503Orientation.signs 5 0x518353a8a381a0818031))).map Grid.toRows)
private def box17503_14_gram799_run0 : Option (Grid 11) := box17503_14_gram799_run0Rows.map Grid.ofRows
private theorem box17503_14_gram799_run0_eq : (box17503_14_gram797_right.bind (run row17503Orientation.signs 5 0x518353a8a381a0818031)) = box17503_14_gram799_run0 := by decide +kernel

private theorem box17503_14_gram799_run : box17503_14_gram797_right.bind (run row17503Orientation.signs 5 0x518353a8a381a0818031) = box17503_14_gram799_run0 :=
  box17503_14_gram799_run0_eq

private def box17503_14_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram799_run0 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram799_left : Option (Grid 11) := box17503_14_gram799_leftRows.map Grid.ofRows
private theorem box17503_14_gram799_left_eq : splitChild? row17503Orientation.signs box17503_14_gram799_run0 0 0 1 10 (114367572421611) false = box17503_14_gram799_left := by decide +kernel

private def box17503_14_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram799_run0 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram799_right : Option (Grid 11) := box17503_14_gram799_rightRows.map Grid.ofRows
private theorem box17503_14_gram799_right_eq : splitChild? row17503Orientation.signs box17503_14_gram799_run0 0 0 1 10 (114367572421611) true = box17503_14_gram799_right := by decide +kernel

private def box17503_14_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram799_left.bind (run row17503Orientation.signs 3 0x408184a084a1))).map Grid.toRows)
private def box17503_14_gram800_run0 : Option (Grid 11) := box17503_14_gram800_run0Rows.map Grid.ofRows
private theorem box17503_14_gram800_run0_eq : (box17503_14_gram799_left.bind (run row17503Orientation.signs 3 0x408184a084a1)) = box17503_14_gram800_run0 := by decide +kernel

private theorem box17503_14_gram800_run : box17503_14_gram799_left.bind (run row17503Orientation.signs 3 0x408184a084a1) = box17503_14_gram800_run0 :=
  box17503_14_gram800_run0_eq

private def box17503_14_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram800_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram800_left : Option (Grid 11) := box17503_14_gram800_leftRows.map Grid.ofRows
private theorem box17503_14_gram800_left_eq : splitChild? row17503Orientation.signs box17503_14_gram800_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram800_left := by decide +kernel

private def box17503_14_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram800_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram800_right : Option (Grid 11) := box17503_14_gram800_rightRows.map Grid.ofRows
private theorem box17503_14_gram800_right_eq : splitChild? row17503Orientation.signs box17503_14_gram800_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram800_right := by decide +kernel

private def box17503_14_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram800_left.bind (run row17503Orientation.signs 8 0x809490a2a08284a092a0a980a285908482a190814081a251904184a0218051a882a59184a08184a0))).map Grid.toRows)
private def box17503_14_gram801_run0 : Option (Grid 11) := box17503_14_gram801_run0Rows.map Grid.ofRows
private theorem box17503_14_gram801_run0_eq : (box17503_14_gram800_left.bind (run row17503Orientation.signs 8 0x809490a2a08284a092a0a980a285908482a190814081a251904184a0218051a882a59184a08184a0)) = box17503_14_gram801_run0 := by decide +kernel

private def box17503_14_gram801_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram801_run0.bind (run row17503Orientation.signs 8 0x809490a2a08284a092a0a980a285908482a190814081a251))).map Grid.toRows)
private def box17503_14_gram801_run8 : Option (Grid 11) := box17503_14_gram801_run8Rows.map Grid.ofRows
private theorem box17503_14_gram801_run8_eq : (box17503_14_gram801_run0.bind (run row17503Orientation.signs 8 0x809490a2a08284a092a0a980a285908482a190814081a251)) = box17503_14_gram801_run8 := by decide +kernel

private def box17503_14_gram801_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram801_run8.bind (run row17503Orientation.signs 4 0x809490a2a08284a0))).map Grid.toRows)
private def box17503_14_gram801_run16 : Option (Grid 11) := box17503_14_gram801_run16Rows.map Grid.ofRows
private theorem box17503_14_gram801_run16_eq : (box17503_14_gram801_run8.bind (run row17503Orientation.signs 4 0x809490a2a08284a0)) = box17503_14_gram801_run16 := by decide +kernel

private theorem box17503_14_gram801_run : box17503_14_gram800_left.bind (run row17503Orientation.signs 20 0x809490a2a08284a092a0a980a285908482a190814081a251904184a0218051a882a59184a08184a0) = box17503_14_gram801_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a2a08284a092a0a980a285908482a190814081a251904184a0218051a882a59184a08184a0 box17503_14_gram801_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2a08284a092a0a980a285908482a190814081a251 box17503_14_gram801_run8_eq (box17503_14_gram801_run16_eq))

def box17503_14_gram801 : Tree 11 := .close 20 0x809490a2a08284a092a0a980a285908482a190814081a251904184a0218051a882a59184a08184a0
private theorem box17503_14_gram801_checked : box17503_14_gram801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram800_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram801_run (by decide +kernel)

private def box17503_14_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram800_right.bind (run row17503Orientation.signs 8 0x219821a772969276a285728592a1a981978182a0a087a285918484a08240421075a870a8a0874081873184a042a070a8718387a1a081408184a0))).map Grid.toRows)
private def box17503_14_gram802_run0 : Option (Grid 11) := box17503_14_gram802_run0Rows.map Grid.ofRows
private theorem box17503_14_gram802_run0_eq : (box17503_14_gram800_right.bind (run row17503Orientation.signs 8 0x219821a772969276a285728592a1a981978182a0a087a285918484a08240421075a870a8a0874081873184a042a070a8718387a1a081408184a0)) = box17503_14_gram802_run0 := by decide +kernel

private def box17503_14_gram802_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram802_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a285728592a1a981978182a0a087a285918484a08240421075a870a8a08740818731))).map Grid.toRows)
private def box17503_14_gram802_run8 : Option (Grid 11) := box17503_14_gram802_run8Rows.map Grid.ofRows
private theorem box17503_14_gram802_run8_eq : (box17503_14_gram802_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a285728592a1a981978182a0a087a285918484a08240421075a870a8a08740818731)) = box17503_14_gram802_run8 := by decide +kernel

private def box17503_14_gram802_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram802_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a285728592a1a981978182a0a087a2859184))).map Grid.toRows)
private def box17503_14_gram802_run16 : Option (Grid 11) := box17503_14_gram802_run16Rows.map Grid.ofRows
private theorem box17503_14_gram802_run16_eq : (box17503_14_gram802_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a285728592a1a981978182a0a087a2859184)) = box17503_14_gram802_run16 := by decide +kernel

private def box17503_14_gram802_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram802_run16.bind (run row17503Orientation.signs 5 0x219821a772969276a285))).map Grid.toRows)
private def box17503_14_gram802_run24 : Option (Grid 11) := box17503_14_gram802_run24Rows.map Grid.ofRows
private theorem box17503_14_gram802_run24_eq : (box17503_14_gram802_run16.bind (run row17503Orientation.signs 5 0x219821a772969276a285)) = box17503_14_gram802_run24 := by decide +kernel

private theorem box17503_14_gram802_run : box17503_14_gram800_right.bind (run row17503Orientation.signs 29 0x219821a772969276a285728592a1a981978182a0a087a285918484a08240421075a870a8a0874081873184a042a070a8718387a1a081408184a0) = box17503_14_gram802_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x219821a772969276a285728592a1a981978182a0a087a285918484a08240421075a870a8a0874081873184a042a070a8718387a1a081408184a0 box17503_14_gram802_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x219821a772969276a285728592a1a981978182a0a087a285918484a08240421075a870a8a08740818731 box17503_14_gram802_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x219821a772969276a285728592a1a981978182a0a087a2859184 box17503_14_gram802_run16_eq (box17503_14_gram802_run24_eq)))

def box17503_14_gram802 : Tree 11 := .close 29 0x219821a772969276a285728592a1a981978182a0a087a285918484a08240421075a870a8a0874081873184a042a070a8718387a1a081408184a0
private theorem box17503_14_gram802_checked : box17503_14_gram802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram800_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram802_run (by decide +kernel)

def box17503_14_gram800 : Tree 11 := .split 3 0x408184a084a1 8 10 (-139024183135517) box17503_14_gram801 box17503_14_gram802
private theorem box17503_14_gram800_checked : box17503_14_gram800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram799_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram800_run box17503_14_gram800_left_eq box17503_14_gram800_right_eq box17503_14_gram801_checked box17503_14_gram802_checked

private def box17503_14_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram799_right.bind (run row17503Orientation.signs 5 0x9041408191a484a1a041))).map Grid.toRows)
private def box17503_14_gram803_run0 : Option (Grid 11) := box17503_14_gram803_run0Rows.map Grid.ofRows
private theorem box17503_14_gram803_run0_eq : (box17503_14_gram799_right.bind (run row17503Orientation.signs 5 0x9041408191a484a1a041)) = box17503_14_gram803_run0 := by decide +kernel

private theorem box17503_14_gram803_run : box17503_14_gram799_right.bind (run row17503Orientation.signs 5 0x9041408191a484a1a041) = box17503_14_gram803_run0 :=
  box17503_14_gram803_run0_eq

private def box17503_14_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram803_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram803_left : Option (Grid 11) := box17503_14_gram803_leftRows.map Grid.ofRows
private theorem box17503_14_gram803_left_eq : splitChild? row17503Orientation.signs box17503_14_gram803_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram803_left := by decide +kernel

private def box17503_14_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram803_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram803_right : Option (Grid 11) := box17503_14_gram803_rightRows.map Grid.ofRows
private theorem box17503_14_gram803_right_eq : splitChild? row17503Orientation.signs box17503_14_gram803_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram803_right := by decide +kernel

private def box17503_14_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram803_left.bind (run row17503Orientation.signs 8 0xa940a920a285908490a2a08292a184a082a0a28582a190814081a25184a0a980218051a882a591849084a08184a0))).map Grid.toRows)
private def box17503_14_gram804_run0 : Option (Grid 11) := box17503_14_gram804_run0Rows.map Grid.ofRows
private theorem box17503_14_gram804_run0_eq : (box17503_14_gram803_left.bind (run row17503Orientation.signs 8 0xa940a920a285908490a2a08292a184a082a0a28582a190814081a25184a0a980218051a882a591849084a08184a0)) = box17503_14_gram804_run0 := by decide +kernel

private def box17503_14_gram804_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram804_run0.bind (run row17503Orientation.signs 8 0xa940a920a285908490a2a08292a184a082a0a28582a190814081a25184a0))).map Grid.toRows)
private def box17503_14_gram804_run8 : Option (Grid 11) := box17503_14_gram804_run8Rows.map Grid.ofRows
private theorem box17503_14_gram804_run8_eq : (box17503_14_gram804_run0.bind (run row17503Orientation.signs 8 0xa940a920a285908490a2a08292a184a082a0a28582a190814081a25184a0)) = box17503_14_gram804_run8 := by decide +kernel

private def box17503_14_gram804_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram804_run8.bind (run row17503Orientation.signs 7 0xa940a920a285908490a2a08292a1))).map Grid.toRows)
private def box17503_14_gram804_run16 : Option (Grid 11) := box17503_14_gram804_run16Rows.map Grid.ofRows
private theorem box17503_14_gram804_run16_eq : (box17503_14_gram804_run8.bind (run row17503Orientation.signs 7 0xa940a920a285908490a2a08292a1)) = box17503_14_gram804_run16 := by decide +kernel

private theorem box17503_14_gram804_run : box17503_14_gram803_left.bind (run row17503Orientation.signs 23 0xa940a920a285908490a2a08292a184a082a0a28582a190814081a25184a0a980218051a882a591849084a08184a0) = box17503_14_gram804_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa940a920a285908490a2a08292a184a082a0a28582a190814081a25184a0a980218051a882a591849084a08184a0 box17503_14_gram804_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa940a920a285908490a2a08292a184a082a0a28582a190814081a25184a0 box17503_14_gram804_run8_eq (box17503_14_gram804_run16_eq))

def box17503_14_gram804 : Tree 11 := .close 23 0xa940a920a285908490a2a08292a184a082a0a28582a190814081a25184a0a980218051a882a591849084a08184a0
private theorem box17503_14_gram804_checked : box17503_14_gram804.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram803_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram804_run (by decide +kernel)

private def box17503_14_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram803_right.bind (run row17503Orientation.signs 8 0x42a0425184a0718387a154a14081a25184a051a887a3a381a081408184a0))).map Grid.toRows)
private def box17503_14_gram805_run0 : Option (Grid 11) := box17503_14_gram805_run0Rows.map Grid.ofRows
private theorem box17503_14_gram805_run0_eq : (box17503_14_gram803_right.bind (run row17503Orientation.signs 8 0x42a0425184a0718387a154a14081a25184a051a887a3a381a081408184a0)) = box17503_14_gram805_run0 := by decide +kernel

private def box17503_14_gram805_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram805_run0.bind (run row17503Orientation.signs 7 0x42a0425184a0718387a154a14081))).map Grid.toRows)
private def box17503_14_gram805_run8 : Option (Grid 11) := box17503_14_gram805_run8Rows.map Grid.ofRows
private theorem box17503_14_gram805_run8_eq : (box17503_14_gram805_run0.bind (run row17503Orientation.signs 7 0x42a0425184a0718387a154a14081)) = box17503_14_gram805_run8 := by decide +kernel

private theorem box17503_14_gram805_run : box17503_14_gram803_right.bind (run row17503Orientation.signs 15 0x42a0425184a0718387a154a14081a25184a051a887a3a381a081408184a0) = box17503_14_gram805_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x42a0425184a0718387a154a14081a25184a051a887a3a381a081408184a0 box17503_14_gram805_run0_eq (box17503_14_gram805_run8_eq)

private def box17503_14_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram805_run8 0 0 1 8 (92859842076559) false).map Grid.toRows)
private def box17503_14_gram805_left : Option (Grid 11) := box17503_14_gram805_leftRows.map Grid.ofRows
private theorem box17503_14_gram805_left_eq : splitChild? row17503Orientation.signs box17503_14_gram805_run8 0 0 1 8 (92859842076559) false = box17503_14_gram805_left := by decide +kernel

private def box17503_14_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram805_run8 0 0 1 8 (92859842076559) true).map Grid.toRows)
private def box17503_14_gram805_right : Option (Grid 11) := box17503_14_gram805_rightRows.map Grid.ofRows
private theorem box17503_14_gram805_right_eq : splitChild? row17503Orientation.signs box17503_14_gram805_run8 0 0 1 8 (92859842076559) true = box17503_14_gram805_right := by decide +kernel

private def box17503_14_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram805_left.bind (run row17503Orientation.signs 8 0x905292a1a981a281a251958021808240421050a89184908450a2a08140818031))).map Grid.toRows)
private def box17503_14_gram806_run0 : Option (Grid 11) := box17503_14_gram806_run0Rows.map Grid.ofRows
private theorem box17503_14_gram806_run0_eq : (box17503_14_gram805_left.bind (run row17503Orientation.signs 8 0x905292a1a981a281a251958021808240421050a89184908450a2a08140818031)) = box17503_14_gram806_run0 := by decide +kernel

private def box17503_14_gram806_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram806_run0.bind (run row17503Orientation.signs 8 0x905292a1a981a281a251958021808240))).map Grid.toRows)
private def box17503_14_gram806_run8 : Option (Grid 11) := box17503_14_gram806_run8Rows.map Grid.ofRows
private theorem box17503_14_gram806_run8_eq : (box17503_14_gram806_run0.bind (run row17503Orientation.signs 8 0x905292a1a981a281a251958021808240)) = box17503_14_gram806_run8 := by decide +kernel

private theorem box17503_14_gram806_run : box17503_14_gram805_left.bind (run row17503Orientation.signs 16 0x905292a1a981a281a251958021808240421050a89184908450a2a08140818031) = box17503_14_gram806_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x905292a1a981a281a251958021808240421050a89184908450a2a08140818031 box17503_14_gram806_run0_eq (box17503_14_gram806_run8_eq)

def box17503_14_gram806 : Tree 11 := .close 16 0x905292a1a981a281a251958021808240421050a89184908450a2a08140818031
private theorem box17503_14_gram806_checked : box17503_14_gram806.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram805_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram806_run (by decide +kernel)

private def box17503_14_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram805_right.bind (run row17503Orientation.signs 8 0x2096927672a5a2859084608486929052605275a192a182a19781a2814081a25184a0a980958021802150824075a851a850a89184908450a2a081408187318031))).map Grid.toRows)
private def box17503_14_gram807_run0 : Option (Grid 11) := box17503_14_gram807_run0Rows.map Grid.ofRows
private theorem box17503_14_gram807_run0_eq : (box17503_14_gram805_right.bind (run row17503Orientation.signs 8 0x2096927672a5a2859084608486929052605275a192a182a19781a2814081a25184a0a980958021802150824075a851a850a89184908450a2a081408187318031)) = box17503_14_gram807_run0 := by decide +kernel

private def box17503_14_gram807_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram807_run0.bind (run row17503Orientation.signs 8 0x2096927672a5a2859084608486929052605275a192a182a19781a2814081a25184a0a980958021802150824075a851a8))).map Grid.toRows)
private def box17503_14_gram807_run8 : Option (Grid 11) := box17503_14_gram807_run8Rows.map Grid.ofRows
private theorem box17503_14_gram807_run8_eq : (box17503_14_gram807_run0.bind (run row17503Orientation.signs 8 0x2096927672a5a2859084608486929052605275a192a182a19781a2814081a25184a0a980958021802150824075a851a8)) = box17503_14_gram807_run8 := by decide +kernel

private def box17503_14_gram807_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram807_run8.bind (run row17503Orientation.signs 8 0x2096927672a5a2859084608486929052605275a192a182a19781a2814081a251))).map Grid.toRows)
private def box17503_14_gram807_run16 : Option (Grid 11) := box17503_14_gram807_run16Rows.map Grid.ofRows
private theorem box17503_14_gram807_run16_eq : (box17503_14_gram807_run8.bind (run row17503Orientation.signs 8 0x2096927672a5a2859084608486929052605275a192a182a19781a2814081a251)) = box17503_14_gram807_run16 := by decide +kernel

private def box17503_14_gram807_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram807_run16.bind (run row17503Orientation.signs 8 0x2096927672a5a2859084608486929052))).map Grid.toRows)
private def box17503_14_gram807_run24 : Option (Grid 11) := box17503_14_gram807_run24Rows.map Grid.ofRows
private theorem box17503_14_gram807_run24_eq : (box17503_14_gram807_run16.bind (run row17503Orientation.signs 8 0x2096927672a5a2859084608486929052)) = box17503_14_gram807_run24 := by decide +kernel

private theorem box17503_14_gram807_run : box17503_14_gram805_right.bind (run row17503Orientation.signs 32 0x2096927672a5a2859084608486929052605275a192a182a19781a2814081a25184a0a980958021802150824075a851a850a89184908450a2a081408187318031) = box17503_14_gram807_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x2096927672a5a2859084608486929052605275a192a182a19781a2814081a25184a0a980958021802150824075a851a850a89184908450a2a081408187318031 box17503_14_gram807_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x2096927672a5a2859084608486929052605275a192a182a19781a2814081a25184a0a980958021802150824075a851a8 box17503_14_gram807_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x2096927672a5a2859084608486929052605275a192a182a19781a2814081a251 box17503_14_gram807_run16_eq (box17503_14_gram807_run24_eq)))

def box17503_14_gram807 : Tree 11 := .close 32 0x2096927672a5a2859084608486929052605275a192a182a19781a2814081a25184a0a980958021802150824075a851a850a89184908450a2a081408187318031
private theorem box17503_14_gram807_checked : box17503_14_gram807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram805_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram807_run (by decide +kernel)

def box17503_14_gram805 : Tree 11 := .split 15 0x42a0425184a0718387a154a14081a25184a051a887a3a381a081408184a0 1 8 (92859842076559) box17503_14_gram806 box17503_14_gram807
private theorem box17503_14_gram805_checked : box17503_14_gram805.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram803_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram805_run box17503_14_gram805_left_eq box17503_14_gram805_right_eq box17503_14_gram806_checked box17503_14_gram807_checked

def box17503_14_gram803 : Tree 11 := .split 5 0x9041408191a484a1a041 8 10 (-139024183135517) box17503_14_gram804 box17503_14_gram805
private theorem box17503_14_gram803_checked : box17503_14_gram803.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram799_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram803_run box17503_14_gram803_left_eq box17503_14_gram803_right_eq box17503_14_gram804_checked box17503_14_gram805_checked

def box17503_14_gram799 : Tree 11 := .split 5 0x518353a8a381a0818031 1 10 (114367572421611) box17503_14_gram800 box17503_14_gram803
private theorem box17503_14_gram799_checked : box17503_14_gram799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram797_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram799_run box17503_14_gram799_left_eq box17503_14_gram799_right_eq box17503_14_gram800_checked box17503_14_gram803_checked

def box17503_14_gram797 : Tree 11 := .split 2 0x82a584a1 1 8 (80881412316146) box17503_14_gram798 box17503_14_gram799
private theorem box17503_14_gram797_checked : box17503_14_gram797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram796_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram797_run box17503_14_gram797_left_eq box17503_14_gram797_right_eq box17503_14_gram798_checked box17503_14_gram799_checked

private def box17503_14_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram796_right.bind (run row17503Orientation.signs 3 0x408184a0a081))).map Grid.toRows)
private def box17503_14_gram808_run0 : Option (Grid 11) := box17503_14_gram808_run0Rows.map Grid.ofRows
private theorem box17503_14_gram808_run0_eq : (box17503_14_gram796_right.bind (run row17503Orientation.signs 3 0x408184a0a081)) = box17503_14_gram808_run0 := by decide +kernel

private theorem box17503_14_gram808_run : box17503_14_gram796_right.bind (run row17503Orientation.signs 3 0x408184a0a081) = box17503_14_gram808_run0 :=
  box17503_14_gram808_run0_eq

private def box17503_14_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram808_run0 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram808_left : Option (Grid 11) := box17503_14_gram808_leftRows.map Grid.ofRows
private theorem box17503_14_gram808_left_eq : splitChild? row17503Orientation.signs box17503_14_gram808_run0 0 0 1 8 (80881412316146) false = box17503_14_gram808_left := by decide +kernel

private def box17503_14_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram808_run0 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram808_right : Option (Grid 11) := box17503_14_gram808_rightRows.map Grid.ofRows
private theorem box17503_14_gram808_right_eq : splitChild? row17503Orientation.signs box17503_14_gram808_run0 0 0 1 8 (80881412316146) true = box17503_14_gram808_right := by decide +kernel

private def box17503_14_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram808_left.bind (run row17503Orientation.signs 8 0x976297a172a192a0a9402130a920321021987296a285918490a29062603292a1a981908184a082a032a021303210a2859184408184a082a0a28582a14081904184a021a0a25050a850a2a381a0814081803184a0))).map Grid.toRows)
private def box17503_14_gram809_run0 : Option (Grid 11) := box17503_14_gram809_run0Rows.map Grid.ofRows
private theorem box17503_14_gram809_run0_eq : (box17503_14_gram808_left.bind (run row17503Orientation.signs 8 0x976297a172a192a0a9402130a920321021987296a285918490a29062603292a1a981908184a082a032a021303210a2859184408184a082a0a28582a14081904184a021a0a25050a850a2a381a0814081803184a0)) = box17503_14_gram809_run0 := by decide +kernel

private def box17503_14_gram809_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram809_run0.bind (run row17503Orientation.signs 8 0x976297a172a192a0a9402130a920321021987296a285918490a29062603292a1a981908184a082a032a021303210a2859184408184a082a0a28582a14081904184a021a0))).map Grid.toRows)
private def box17503_14_gram809_run8 : Option (Grid 11) := box17503_14_gram809_run8Rows.map Grid.ofRows
private theorem box17503_14_gram809_run8_eq : (box17503_14_gram809_run0.bind (run row17503Orientation.signs 8 0x976297a172a192a0a9402130a920321021987296a285918490a29062603292a1a981908184a082a032a021303210a2859184408184a082a0a28582a14081904184a021a0)) = box17503_14_gram809_run8 := by decide +kernel

private def box17503_14_gram809_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram809_run8.bind (run row17503Orientation.signs 8 0x976297a172a192a0a9402130a920321021987296a285918490a29062603292a1a981908184a082a032a021303210a28591844081))).map Grid.toRows)
private def box17503_14_gram809_run16 : Option (Grid 11) := box17503_14_gram809_run16Rows.map Grid.ofRows
private theorem box17503_14_gram809_run16_eq : (box17503_14_gram809_run8.bind (run row17503Orientation.signs 8 0x976297a172a192a0a9402130a920321021987296a285918490a29062603292a1a981908184a082a032a021303210a28591844081)) = box17503_14_gram809_run16 := by decide +kernel

private def box17503_14_gram809_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram809_run16.bind (run row17503Orientation.signs 8 0x976297a172a192a0a9402130a920321021987296a285918490a29062603292a1a9819081))).map Grid.toRows)
private def box17503_14_gram809_run24 : Option (Grid 11) := box17503_14_gram809_run24Rows.map Grid.ofRows
private theorem box17503_14_gram809_run24_eq : (box17503_14_gram809_run16.bind (run row17503Orientation.signs 8 0x976297a172a192a0a9402130a920321021987296a285918490a29062603292a1a9819081)) = box17503_14_gram809_run24 := by decide +kernel

private def box17503_14_gram809_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram809_run24.bind (run row17503Orientation.signs 8 0x976297a172a192a0a9402130a920321021987296))).map Grid.toRows)
private def box17503_14_gram809_run32 : Option (Grid 11) := box17503_14_gram809_run32Rows.map Grid.ofRows
private theorem box17503_14_gram809_run32_eq : (box17503_14_gram809_run24.bind (run row17503Orientation.signs 8 0x976297a172a192a0a9402130a920321021987296)) = box17503_14_gram809_run32 := by decide +kernel

private def box17503_14_gram809_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram809_run32.bind (run row17503Orientation.signs 2 0x976297a1))).map Grid.toRows)
private def box17503_14_gram809_run40 : Option (Grid 11) := box17503_14_gram809_run40Rows.map Grid.ofRows
private theorem box17503_14_gram809_run40_eq : (box17503_14_gram809_run32.bind (run row17503Orientation.signs 2 0x976297a1)) = box17503_14_gram809_run40 := by decide +kernel

private theorem box17503_14_gram809_run : box17503_14_gram808_left.bind (run row17503Orientation.signs 42 0x976297a172a192a0a9402130a920321021987296a285918490a29062603292a1a981908184a082a032a021303210a2859184408184a082a0a28582a14081904184a021a0a25050a850a2a381a0814081803184a0) = box17503_14_gram809_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x976297a172a192a0a9402130a920321021987296a285918490a29062603292a1a981908184a082a032a021303210a2859184408184a082a0a28582a14081904184a021a0a25050a850a2a381a0814081803184a0 box17503_14_gram809_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x976297a172a192a0a9402130a920321021987296a285918490a29062603292a1a981908184a082a032a021303210a2859184408184a082a0a28582a14081904184a021a0 box17503_14_gram809_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x976297a172a192a0a9402130a920321021987296a285918490a29062603292a1a981908184a082a032a021303210a28591844081 box17503_14_gram809_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x976297a172a192a0a9402130a920321021987296a285918490a29062603292a1a9819081 box17503_14_gram809_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x976297a172a192a0a9402130a920321021987296 box17503_14_gram809_run32_eq (box17503_14_gram809_run40_eq)))))

def box17503_14_gram809 : Tree 11 := .close 42 0x976297a172a192a0a9402130a920321021987296a285918490a29062603292a1a981908184a082a032a021303210a2859184408184a082a0a28582a14081904184a021a0a25050a850a2a381a0814081803184a0
private theorem box17503_14_gram809_checked : box17503_14_gram809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram808_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram809_run (by decide +kernel)

private def box17503_14_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram808_right.bind (run row17503Orientation.signs 5 0x9041408184a087318031))).map Grid.toRows)
private def box17503_14_gram810_run0 : Option (Grid 11) := box17503_14_gram810_run0Rows.map Grid.ofRows
private theorem box17503_14_gram810_run0_eq : (box17503_14_gram808_right.bind (run row17503Orientation.signs 5 0x9041408184a087318031)) = box17503_14_gram810_run0 := by decide +kernel

private theorem box17503_14_gram810_run : box17503_14_gram808_right.bind (run row17503Orientation.signs 5 0x9041408184a087318031) = box17503_14_gram810_run0 :=
  box17503_14_gram810_run0_eq

private def box17503_14_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram810_run0 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram810_left : Option (Grid 11) := box17503_14_gram810_leftRows.map Grid.ofRows
private theorem box17503_14_gram810_left_eq : splitChild? row17503Orientation.signs box17503_14_gram810_run0 0 0 1 10 (114367572421611) false = box17503_14_gram810_left := by decide +kernel

private def box17503_14_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram810_run0 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram810_right : Option (Grid 11) := box17503_14_gram810_rightRows.map Grid.ofRows
private theorem box17503_14_gram810_right_eq : splitChild? row17503Orientation.signs box17503_14_gram810_run0 0 0 1 10 (114367572421611) true = box17503_14_gram810_right := by decide +kernel

private def box17503_14_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram810_left.bind (run row17503Orientation.signs 8 0x927692857285978182a0958075a850a8a087a2859184908482a1873184a0a2502130321050a8a0877183708350a287a1408184a021a087a3a381a081))).map Grid.toRows)
private def box17503_14_gram811_run0 : Option (Grid 11) := box17503_14_gram811_run0Rows.map Grid.ofRows
private theorem box17503_14_gram811_run0_eq : (box17503_14_gram810_left.bind (run row17503Orientation.signs 8 0x927692857285978182a0958075a850a8a087a2859184908482a1873184a0a2502130321050a8a0877183708350a287a1408184a021a087a3a381a081)) = box17503_14_gram811_run0 := by decide +kernel

private def box17503_14_gram811_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram811_run0.bind (run row17503Orientation.signs 8 0x927692857285978182a0958075a850a8a087a2859184908482a1873184a0a2502130321050a8a08771837083))).map Grid.toRows)
private def box17503_14_gram811_run8 : Option (Grid 11) := box17503_14_gram811_run8Rows.map Grid.ofRows
private theorem box17503_14_gram811_run8_eq : (box17503_14_gram811_run0.bind (run row17503Orientation.signs 8 0x927692857285978182a0958075a850a8a087a2859184908482a1873184a0a2502130321050a8a08771837083)) = box17503_14_gram811_run8 := by decide +kernel

private def box17503_14_gram811_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram811_run8.bind (run row17503Orientation.signs 8 0x927692857285978182a0958075a850a8a087a2859184908482a18731))).map Grid.toRows)
private def box17503_14_gram811_run16 : Option (Grid 11) := box17503_14_gram811_run16Rows.map Grid.ofRows
private theorem box17503_14_gram811_run16_eq : (box17503_14_gram811_run8.bind (run row17503Orientation.signs 8 0x927692857285978182a0958075a850a8a087a2859184908482a18731)) = box17503_14_gram811_run16 := by decide +kernel

private def box17503_14_gram811_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram811_run16.bind (run row17503Orientation.signs 6 0x927692857285978182a09580))).map Grid.toRows)
private def box17503_14_gram811_run24 : Option (Grid 11) := box17503_14_gram811_run24Rows.map Grid.ofRows
private theorem box17503_14_gram811_run24_eq : (box17503_14_gram811_run16.bind (run row17503Orientation.signs 6 0x927692857285978182a09580)) = box17503_14_gram811_run24 := by decide +kernel

private theorem box17503_14_gram811_run : box17503_14_gram810_left.bind (run row17503Orientation.signs 30 0x927692857285978182a0958075a850a8a087a2859184908482a1873184a0a2502130321050a8a0877183708350a287a1408184a021a087a3a381a081) = box17503_14_gram811_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x927692857285978182a0958075a850a8a087a2859184908482a1873184a0a2502130321050a8a0877183708350a287a1408184a021a087a3a381a081 box17503_14_gram811_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x927692857285978182a0958075a850a8a087a2859184908482a1873184a0a2502130321050a8a08771837083 box17503_14_gram811_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x927692857285978182a0958075a850a8a087a2859184908482a18731 box17503_14_gram811_run16_eq (box17503_14_gram811_run24_eq)))

def box17503_14_gram811 : Tree 11 := .close 30 0x927692857285978182a0958075a850a8a087a2859184908482a1873184a0a2502130321050a8a0877183708350a287a1408184a021a087a3a381a081
private theorem box17503_14_gram811_checked : box17503_14_gram811.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram810_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram811_run (by decide +kernel)

private def box17503_14_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram810_right.bind (run row17503Orientation.signs 8 0x9580908484a042a0408184a050a8a041))).map Grid.toRows)
private def box17503_14_gram812_run0 : Option (Grid 11) := box17503_14_gram812_run0Rows.map Grid.ofRows
private theorem box17503_14_gram812_run0_eq : (box17503_14_gram810_right.bind (run row17503Orientation.signs 8 0x9580908484a042a0408184a050a8a041)) = box17503_14_gram812_run0 := by decide +kernel

private theorem box17503_14_gram812_run : box17503_14_gram810_right.bind (run row17503Orientation.signs 8 0x9580908484a042a0408184a050a8a041) = box17503_14_gram812_run0 :=
  box17503_14_gram812_run0_eq

private def box17503_14_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram812_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram812_left : Option (Grid 11) := box17503_14_gram812_leftRows.map Grid.ofRows
private theorem box17503_14_gram812_left_eq : splitChild? row17503Orientation.signs box17503_14_gram812_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram812_left := by decide +kernel

private def box17503_14_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram812_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram812_right : Option (Grid 11) := box17503_14_gram812_rightRows.map Grid.ofRows
private theorem box17503_14_gram812_right_eq : splitChild? row17503Orientation.signs box17503_14_gram812_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram812_right := by decide +kernel

private def box17503_14_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram812_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728591849781873184a082a0958075a8a28591849084718387a18240421050a887a3a381408184a0))).map Grid.toRows)
private def box17503_14_gram813_run0 : Option (Grid 11) := box17503_14_gram813_run0Rows.map Grid.ofRows
private theorem box17503_14_gram813_run0_eq : (box17503_14_gram812_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728591849781873184a082a0958075a8a28591849084718387a18240421050a887a3a381408184a0)) = box17503_14_gram813_run0 := by decide +kernel

private def box17503_14_gram813_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram813_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728591849781873184a082a0958075a8a285918490847183))).map Grid.toRows)
private def box17503_14_gram813_run8 : Option (Grid 11) := box17503_14_gram813_run8Rows.map Grid.ofRows
private theorem box17503_14_gram813_run8_eq : (box17503_14_gram813_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728591849781873184a082a0958075a8a285918490847183)) = box17503_14_gram813_run8 := by decide +kernel

private def box17503_14_gram813_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram813_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285918497818731))).map Grid.toRows)
private def box17503_14_gram813_run16 : Option (Grid 11) := box17503_14_gram813_run16Rows.map Grid.ofRows
private theorem box17503_14_gram813_run16_eq : (box17503_14_gram813_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285918497818731)) = box17503_14_gram813_run16 := by decide +kernel

private def box17503_14_gram813_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram813_run16.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_14_gram813_run24 : Option (Grid 11) := box17503_14_gram813_run24Rows.map Grid.ofRows
private theorem box17503_14_gram813_run24_eq : (box17503_14_gram813_run16.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_14_gram813_run24 := by decide +kernel

private theorem box17503_14_gram813_run : box17503_14_gram812_left.bind (run row17503Orientation.signs 26 0x21a7219772969276a2859285728591849781873184a082a0958075a8a28591849084718387a18240421050a887a3a381408184a0) = box17503_14_gram813_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a7219772969276a2859285728591849781873184a082a0958075a8a28591849084718387a18240421050a887a3a381408184a0 box17503_14_gram813_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276a2859285728591849781873184a082a0958075a8a285918490847183 box17503_14_gram813_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276a28592857285918497818731 box17503_14_gram813_run16_eq (box17503_14_gram813_run24_eq)))

def box17503_14_gram813 : Tree 11 := .close 26 0x21a7219772969276a2859285728591849781873184a082a0958075a8a28591849084718387a18240421050a887a3a381408184a0
private theorem box17503_14_gram813_checked : box17503_14_gram813.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram812_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram813_run (by decide +kernel)

private def box17503_14_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram812_right.bind (run row17503Orientation.signs 8 0x927692857285978182a0958075a8a28591849084718387a182a1a25184a051a850a8519887a3a381a0814081))).map Grid.toRows)
private def box17503_14_gram814_run0 : Option (Grid 11) := box17503_14_gram814_run0Rows.map Grid.ofRows
private theorem box17503_14_gram814_run0_eq : (box17503_14_gram812_right.bind (run row17503Orientation.signs 8 0x927692857285978182a0958075a8a28591849084718387a182a1a25184a051a850a8519887a3a381a0814081)) = box17503_14_gram814_run0 := by decide +kernel

private def box17503_14_gram814_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram814_run0.bind (run row17503Orientation.signs 8 0x927692857285978182a0958075a8a28591849084718387a182a1a251))).map Grid.toRows)
private def box17503_14_gram814_run8 : Option (Grid 11) := box17503_14_gram814_run8Rows.map Grid.ofRows
private theorem box17503_14_gram814_run8_eq : (box17503_14_gram814_run0.bind (run row17503Orientation.signs 8 0x927692857285978182a0958075a8a28591849084718387a182a1a251)) = box17503_14_gram814_run8 := by decide +kernel

private def box17503_14_gram814_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram814_run8.bind (run row17503Orientation.signs 6 0x927692857285978182a09580))).map Grid.toRows)
private def box17503_14_gram814_run16 : Option (Grid 11) := box17503_14_gram814_run16Rows.map Grid.ofRows
private theorem box17503_14_gram814_run16_eq : (box17503_14_gram814_run8.bind (run row17503Orientation.signs 6 0x927692857285978182a09580)) = box17503_14_gram814_run16 := by decide +kernel

private theorem box17503_14_gram814_run : box17503_14_gram812_right.bind (run row17503Orientation.signs 22 0x927692857285978182a0958075a8a28591849084718387a182a1a25184a051a850a8519887a3a381a0814081) = box17503_14_gram814_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x927692857285978182a0958075a8a28591849084718387a182a1a25184a051a850a8519887a3a381a0814081 box17503_14_gram814_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x927692857285978182a0958075a8a28591849084718387a182a1a251 box17503_14_gram814_run8_eq (box17503_14_gram814_run16_eq))

def box17503_14_gram814 : Tree 11 := .close 22 0x927692857285978182a0958075a8a28591849084718387a182a1a25184a051a850a8519887a3a381a0814081
private theorem box17503_14_gram814_checked : box17503_14_gram814.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram812_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram814_run (by decide +kernel)

def box17503_14_gram812 : Tree 11 := .split 8 0x9580908484a042a0408184a050a8a041 8 10 (-114367572421611) box17503_14_gram813 box17503_14_gram814
private theorem box17503_14_gram812_checked : box17503_14_gram812.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram810_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram812_run box17503_14_gram812_left_eq box17503_14_gram812_right_eq box17503_14_gram813_checked box17503_14_gram814_checked

def box17503_14_gram810 : Tree 11 := .split 5 0x9041408184a087318031 1 10 (114367572421611) box17503_14_gram811 box17503_14_gram812
private theorem box17503_14_gram810_checked : box17503_14_gram810.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram808_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram810_run box17503_14_gram810_left_eq box17503_14_gram810_right_eq box17503_14_gram811_checked box17503_14_gram812_checked

def box17503_14_gram808 : Tree 11 := .split 3 0x408184a0a081 1 8 (80881412316146) box17503_14_gram809 box17503_14_gram810
private theorem box17503_14_gram808_checked : box17503_14_gram808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram796_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram808_run box17503_14_gram808_left_eq box17503_14_gram808_right_eq box17503_14_gram809_checked box17503_14_gram810_checked

def box17503_14_gram796 : Tree 11 := .split 3 0xa041408184a1 8 10 (-126695877778564) box17503_14_gram797 box17503_14_gram808
private theorem box17503_14_gram796_checked : box17503_14_gram796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram795_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram796_run box17503_14_gram796_left_eq box17503_14_gram796_right_eq box17503_14_gram797_checked box17503_14_gram808_checked

private def box17503_14_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram795_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_14_gram815_run0 : Option (Grid 11) := box17503_14_gram815_run0Rows.map Grid.ofRows
private theorem box17503_14_gram815_run0_eq : (box17503_14_gram795_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_14_gram815_run0 := by decide +kernel

private theorem box17503_14_gram815_run : box17503_14_gram795_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_14_gram815_run0 :=
  box17503_14_gram815_run0_eq

private def box17503_14_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram815_run0 0 0 8 10 (-126695877778564) false).map Grid.toRows)
private def box17503_14_gram815_left : Option (Grid 11) := box17503_14_gram815_leftRows.map Grid.ofRows
private theorem box17503_14_gram815_left_eq : splitChild? row17503Orientation.signs box17503_14_gram815_run0 0 0 8 10 (-126695877778564) false = box17503_14_gram815_left := by decide +kernel

private def box17503_14_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram815_run0 0 0 8 10 (-126695877778564) true).map Grid.toRows)
private def box17503_14_gram815_right : Option (Grid 11) := box17503_14_gram815_rightRows.map Grid.ofRows
private theorem box17503_14_gram815_right_eq : splitChild? row17503Orientation.signs box17503_14_gram815_run0 0 0 8 10 (-126695877778564) true = box17503_14_gram815_right := by decide +kernel

private def box17503_14_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram815_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1))).map Grid.toRows)
private def box17503_14_gram816_run0 : Option (Grid 11) := box17503_14_gram816_run0Rows.map Grid.ofRows
private theorem box17503_14_gram816_run0_eq : (box17503_14_gram815_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1)) = box17503_14_gram816_run0 := by decide +kernel

private theorem box17503_14_gram816_run : box17503_14_gram815_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1) = box17503_14_gram816_run0 :=
  box17503_14_gram816_run0_eq

private def box17503_14_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram816_run0 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram816_left : Option (Grid 11) := box17503_14_gram816_leftRows.map Grid.ofRows
private theorem box17503_14_gram816_left_eq : splitChild? row17503Orientation.signs box17503_14_gram816_run0 0 0 1 8 (80881412316146) false = box17503_14_gram816_left := by decide +kernel

private def box17503_14_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram816_run0 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram816_right : Option (Grid 11) := box17503_14_gram816_rightRows.map Grid.ofRows
private theorem box17503_14_gram816_right_eq : splitChild? row17503Orientation.signs box17503_14_gram816_run0 0 0 1 8 (80881412316146) true = box17503_14_gram816_right := by decide +kernel

private def box17503_14_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram816_left.bind (run row17503Orientation.signs 8 0x908490a28490a940a28590a29052928182a09580a2859184908492a184a082a0a28582544281408184a0a980421050a8a0819081a0419041218040818031))).map Grid.toRows)
private def box17503_14_gram817_run0 : Option (Grid 11) := box17503_14_gram817_run0Rows.map Grid.ofRows
private theorem box17503_14_gram817_run0_eq : (box17503_14_gram816_left.bind (run row17503Orientation.signs 8 0x908490a28490a940a28590a29052928182a09580a2859184908492a184a082a0a28582544281408184a0a980421050a8a0819081a0419041218040818031)) = box17503_14_gram817_run0 := by decide +kernel

private def box17503_14_gram817_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram817_run0.bind (run row17503Orientation.signs 8 0x908490a28490a940a28590a29052928182a09580a2859184908492a184a082a0a28582544281408184a0a9804210))).map Grid.toRows)
private def box17503_14_gram817_run8 : Option (Grid 11) := box17503_14_gram817_run8Rows.map Grid.ofRows
private theorem box17503_14_gram817_run8_eq : (box17503_14_gram817_run0.bind (run row17503Orientation.signs 8 0x908490a28490a940a28590a29052928182a09580a2859184908492a184a082a0a28582544281408184a0a9804210)) = box17503_14_gram817_run8 := by decide +kernel

private def box17503_14_gram817_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram817_run8.bind (run row17503Orientation.signs 8 0x908490a28490a940a28590a29052928182a09580a2859184908492a184a0))).map Grid.toRows)
private def box17503_14_gram817_run16 : Option (Grid 11) := box17503_14_gram817_run16Rows.map Grid.ofRows
private theorem box17503_14_gram817_run16_eq : (box17503_14_gram817_run8.bind (run row17503Orientation.signs 8 0x908490a28490a940a28590a29052928182a09580a2859184908492a184a0)) = box17503_14_gram817_run16 := by decide +kernel

private def box17503_14_gram817_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram817_run16.bind (run row17503Orientation.signs 7 0x908490a28490a940a28590a29052))).map Grid.toRows)
private def box17503_14_gram817_run24 : Option (Grid 11) := box17503_14_gram817_run24Rows.map Grid.ofRows
private theorem box17503_14_gram817_run24_eq : (box17503_14_gram817_run16.bind (run row17503Orientation.signs 7 0x908490a28490a940a28590a29052)) = box17503_14_gram817_run24 := by decide +kernel

private theorem box17503_14_gram817_run : box17503_14_gram816_left.bind (run row17503Orientation.signs 31 0x908490a28490a940a28590a29052928182a09580a2859184908492a184a082a0a28582544281408184a0a980421050a8a0819081a0419041218040818031) = box17503_14_gram817_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x908490a28490a940a28590a29052928182a09580a2859184908492a184a082a0a28582544281408184a0a980421050a8a0819081a0419041218040818031 box17503_14_gram817_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x908490a28490a940a28590a29052928182a09580a2859184908492a184a082a0a28582544281408184a0a9804210 box17503_14_gram817_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x908490a28490a940a28590a29052928182a09580a2859184908492a184a0 box17503_14_gram817_run16_eq (box17503_14_gram817_run24_eq)))

def box17503_14_gram817 : Tree 11 := .close 31 0x908490a28490a940a28590a29052928182a09580a2859184908492a184a082a0a28582544281408184a0a980421050a8a0819081a0419041218040818031
private theorem box17503_14_gram817_checked : box17503_14_gram817.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram816_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram817_run (by decide +kernel)

private def box17503_14_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram816_right.bind (run row17503Orientation.signs 3 0xa04140818031))).map Grid.toRows)
private def box17503_14_gram818_run0 : Option (Grid 11) := box17503_14_gram818_run0Rows.map Grid.ofRows
private theorem box17503_14_gram818_run0_eq : (box17503_14_gram816_right.bind (run row17503Orientation.signs 3 0xa04140818031)) = box17503_14_gram818_run0 := by decide +kernel

private theorem box17503_14_gram818_run : box17503_14_gram816_right.bind (run row17503Orientation.signs 3 0xa04140818031) = box17503_14_gram818_run0 :=
  box17503_14_gram818_run0_eq

private def box17503_14_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram818_run0 0 0 1 10 (139024183135517) false).map Grid.toRows)
private def box17503_14_gram818_left : Option (Grid 11) := box17503_14_gram818_leftRows.map Grid.ofRows
private theorem box17503_14_gram818_left_eq : splitChild? row17503Orientation.signs box17503_14_gram818_run0 0 0 1 10 (139024183135517) false = box17503_14_gram818_left := by decide +kernel

private def box17503_14_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram818_run0 0 0 1 10 (139024183135517) true).map Grid.toRows)
private def box17503_14_gram818_right : Option (Grid 11) := box17503_14_gram818_rightRows.map Grid.ofRows
private theorem box17503_14_gram818_right_eq : splitChild? row17503Orientation.signs box17503_14_gram818_run0 0 0 1 10 (139024183135517) true = box17503_14_gram818_right := by decide +kernel

private def box17503_14_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram818_left.bind (run row17503Orientation.signs 6 0x908190419184408184a0a081))).map Grid.toRows)
private def box17503_14_gram819_run0 : Option (Grid 11) := box17503_14_gram819_run0Rows.map Grid.ofRows
private theorem box17503_14_gram819_run0_eq : (box17503_14_gram818_left.bind (run row17503Orientation.signs 6 0x908190419184408184a0a081)) = box17503_14_gram819_run0 := by decide +kernel

private theorem box17503_14_gram819_run : box17503_14_gram818_left.bind (run row17503Orientation.signs 6 0x908190419184408184a0a081) = box17503_14_gram819_run0 :=
  box17503_14_gram819_run0_eq

private def box17503_14_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram819_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram819_left : Option (Grid 11) := box17503_14_gram819_leftRows.map Grid.ofRows
private theorem box17503_14_gram819_left_eq : splitChild? row17503Orientation.signs box17503_14_gram819_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram819_left := by decide +kernel

private def box17503_14_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram819_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram819_right : Option (Grid 11) := box17503_14_gram819_rightRows.map Grid.ofRows
private theorem box17503_14_gram819_right_eq : splitChild? row17503Orientation.signs box17503_14_gram819_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram819_right := by decide +kernel

private def box17503_14_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram819_left.bind (run row17503Orientation.signs 8 0x846242a18490648021808620608490a28692a082605292a182a0218050a8a28582a0a980a2859184908482544281408184a042a0218082a5a285a081))).map Grid.toRows)
private def box17503_14_gram820_run0 : Option (Grid 11) := box17503_14_gram820_run0Rows.map Grid.ofRows
private theorem box17503_14_gram820_run0_eq : (box17503_14_gram819_left.bind (run row17503Orientation.signs 8 0x846242a18490648021808620608490a28692a082605292a182a0218050a8a28582a0a980a2859184908482544281408184a042a0218082a5a285a081)) = box17503_14_gram820_run0 := by decide +kernel

private def box17503_14_gram820_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram820_run0.bind (run row17503Orientation.signs 8 0x846242a18490648021808620608490a28692a082605292a182a0218050a8a28582a0a980a285918490848254))).map Grid.toRows)
private def box17503_14_gram820_run8 : Option (Grid 11) := box17503_14_gram820_run8Rows.map Grid.ofRows
private theorem box17503_14_gram820_run8_eq : (box17503_14_gram820_run0.bind (run row17503Orientation.signs 8 0x846242a18490648021808620608490a28692a082605292a182a0218050a8a28582a0a980a285918490848254)) = box17503_14_gram820_run8 := by decide +kernel

private def box17503_14_gram820_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram820_run8.bind (run row17503Orientation.signs 8 0x846242a18490648021808620608490a28692a082605292a182a02180))).map Grid.toRows)
private def box17503_14_gram820_run16 : Option (Grid 11) := box17503_14_gram820_run16Rows.map Grid.ofRows
private theorem box17503_14_gram820_run16_eq : (box17503_14_gram820_run8.bind (run row17503Orientation.signs 8 0x846242a18490648021808620608490a28692a082605292a182a02180)) = box17503_14_gram820_run16 := by decide +kernel

private def box17503_14_gram820_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram820_run16.bind (run row17503Orientation.signs 6 0x846242a18490648021808620))).map Grid.toRows)
private def box17503_14_gram820_run24 : Option (Grid 11) := box17503_14_gram820_run24Rows.map Grid.ofRows
private theorem box17503_14_gram820_run24_eq : (box17503_14_gram820_run16.bind (run row17503Orientation.signs 6 0x846242a18490648021808620)) = box17503_14_gram820_run24 := by decide +kernel

private theorem box17503_14_gram820_run : box17503_14_gram819_left.bind (run row17503Orientation.signs 30 0x846242a18490648021808620608490a28692a082605292a182a0218050a8a28582a0a980a2859184908482544281408184a042a0218082a5a285a081) = box17503_14_gram820_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x846242a18490648021808620608490a28692a082605292a182a0218050a8a28582a0a980a2859184908482544281408184a042a0218082a5a285a081 box17503_14_gram820_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x846242a18490648021808620608490a28692a082605292a182a0218050a8a28582a0a980a285918490848254 box17503_14_gram820_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x846242a18490648021808620608490a28692a082605292a182a02180 box17503_14_gram820_run16_eq (box17503_14_gram820_run24_eq)))

def box17503_14_gram820 : Tree 11 := .close 30 0x846242a18490648021808620608490a28692a082605292a182a0218050a8a28582a0a980a2859184908482544281408184a042a0218082a5a285a081
private theorem box17503_14_gram820_checked : box17503_14_gram820.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram819_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram820_run (by decide +kernel)

private def box17503_14_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram819_right.bind (run row17503Orientation.signs 4 0x84a0408184a0a081))).map Grid.toRows)
private def box17503_14_gram821_run0 : Option (Grid 11) := box17503_14_gram821_run0Rows.map Grid.ofRows
private theorem box17503_14_gram821_run0_eq : (box17503_14_gram819_right.bind (run row17503Orientation.signs 4 0x84a0408184a0a081)) = box17503_14_gram821_run0 := by decide +kernel

private theorem box17503_14_gram821_run : box17503_14_gram819_right.bind (run row17503Orientation.signs 4 0x84a0408184a0a081) = box17503_14_gram821_run0 :=
  box17503_14_gram821_run0_eq

private def box17503_14_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram821_run0 0 0 1 8 (92859842076559) false).map Grid.toRows)
private def box17503_14_gram821_left : Option (Grid 11) := box17503_14_gram821_leftRows.map Grid.ofRows
private theorem box17503_14_gram821_left_eq : splitChild? row17503Orientation.signs box17503_14_gram821_run0 0 0 1 8 (92859842076559) false = box17503_14_gram821_left := by decide +kernel

private def box17503_14_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram821_run0 0 0 1 8 (92859842076559) true).map Grid.toRows)
private def box17503_14_gram821_right : Option (Grid 11) := box17503_14_gram821_rightRows.map Grid.ofRows
private theorem box17503_14_gram821_right_eq : splitChild? row17503Orientation.signs box17503_14_gram821_run0 0 0 1 8 (92859842076559) true = box17503_14_gram821_right := by decide +kernel

private def box17503_14_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram821_left.bind (run row17503Orientation.signs 8 0x809490a2a082905292a182a1a2814081a25184a082a0a9809580218051a850a89184908484a1a08140818031))).map Grid.toRows)
private def box17503_14_gram822_run0 : Option (Grid 11) := box17503_14_gram822_run0Rows.map Grid.ofRows
private theorem box17503_14_gram822_run0_eq : (box17503_14_gram821_left.bind (run row17503Orientation.signs 8 0x809490a2a082905292a182a1a2814081a25184a082a0a9809580218051a850a89184908484a1a08140818031)) = box17503_14_gram822_run0 := by decide +kernel

private def box17503_14_gram822_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram822_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a182a1a2814081a25184a082a0a98095802180))).map Grid.toRows)
private def box17503_14_gram822_run8 : Option (Grid 11) := box17503_14_gram822_run8Rows.map Grid.ofRows
private theorem box17503_14_gram822_run8_eq : (box17503_14_gram822_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a182a1a2814081a25184a082a0a98095802180)) = box17503_14_gram822_run8 := by decide +kernel

private def box17503_14_gram822_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram822_run8.bind (run row17503Orientation.signs 6 0x809490a2a082905292a182a1))).map Grid.toRows)
private def box17503_14_gram822_run16 : Option (Grid 11) := box17503_14_gram822_run16Rows.map Grid.ofRows
private theorem box17503_14_gram822_run16_eq : (box17503_14_gram822_run8.bind (run row17503Orientation.signs 6 0x809490a2a082905292a182a1)) = box17503_14_gram822_run16 := by decide +kernel

private theorem box17503_14_gram822_run : box17503_14_gram821_left.bind (run row17503Orientation.signs 22 0x809490a2a082905292a182a1a2814081a25184a082a0a9809580218051a850a89184908484a1a08140818031) = box17503_14_gram822_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2a082905292a182a1a2814081a25184a082a0a9809580218051a850a89184908484a1a08140818031 box17503_14_gram822_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2a082905292a182a1a2814081a25184a082a0a98095802180 box17503_14_gram822_run8_eq (box17503_14_gram822_run16_eq))

def box17503_14_gram822 : Tree 11 := .close 22 0x809490a2a082905292a182a1a2814081a25184a082a0a9809580218051a850a89184908484a1a08140818031
private theorem box17503_14_gram822_checked : box17503_14_gram822.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram821_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram822_run (by decide +kernel)

private def box17503_14_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram821_right.bind (run row17503Orientation.signs 8 0xa92191802180a940a920821021a9a2859184905292a1a281a25184a082a0a98095802180215051a850a891849084a08140818031))).map Grid.toRows)
private def box17503_14_gram823_run0 : Option (Grid 11) := box17503_14_gram823_run0Rows.map Grid.ofRows
private theorem box17503_14_gram823_run0_eq : (box17503_14_gram821_right.bind (run row17503Orientation.signs 8 0xa92191802180a940a920821021a9a2859184905292a1a281a25184a082a0a98095802180215051a850a891849084a08140818031)) = box17503_14_gram823_run0 := by decide +kernel

private def box17503_14_gram823_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram823_run0.bind (run row17503Orientation.signs 8 0xa92191802180a940a920821021a9a2859184905292a1a281a25184a082a0a98095802180))).map Grid.toRows)
private def box17503_14_gram823_run8 : Option (Grid 11) := box17503_14_gram823_run8Rows.map Grid.ofRows
private theorem box17503_14_gram823_run8_eq : (box17503_14_gram823_run0.bind (run row17503Orientation.signs 8 0xa92191802180a940a920821021a9a2859184905292a1a281a25184a082a0a98095802180)) = box17503_14_gram823_run8 := by decide +kernel

private def box17503_14_gram823_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram823_run8.bind (run row17503Orientation.signs 8 0xa92191802180a940a920821021a9a28591849052))).map Grid.toRows)
private def box17503_14_gram823_run16 : Option (Grid 11) := box17503_14_gram823_run16Rows.map Grid.ofRows
private theorem box17503_14_gram823_run16_eq : (box17503_14_gram823_run8.bind (run row17503Orientation.signs 8 0xa92191802180a940a920821021a9a28591849052)) = box17503_14_gram823_run16 := by decide +kernel

private def box17503_14_gram823_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram823_run16.bind (run row17503Orientation.signs 2 0xa9219180))).map Grid.toRows)
private def box17503_14_gram823_run24 : Option (Grid 11) := box17503_14_gram823_run24Rows.map Grid.ofRows
private theorem box17503_14_gram823_run24_eq : (box17503_14_gram823_run16.bind (run row17503Orientation.signs 2 0xa9219180)) = box17503_14_gram823_run24 := by decide +kernel

private theorem box17503_14_gram823_run : box17503_14_gram821_right.bind (run row17503Orientation.signs 26 0xa92191802180a940a920821021a9a2859184905292a1a281a25184a082a0a98095802180215051a850a891849084a08140818031) = box17503_14_gram823_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa92191802180a940a920821021a9a2859184905292a1a281a25184a082a0a98095802180215051a850a891849084a08140818031 box17503_14_gram823_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa92191802180a940a920821021a9a2859184905292a1a281a25184a082a0a98095802180 box17503_14_gram823_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa92191802180a940a920821021a9a28591849052 box17503_14_gram823_run16_eq (box17503_14_gram823_run24_eq)))

def box17503_14_gram823 : Tree 11 := .close 26 0xa92191802180a940a920821021a9a2859184905292a1a281a25184a082a0a98095802180215051a850a891849084a08140818031
private theorem box17503_14_gram823_checked : box17503_14_gram823.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram821_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram823_run (by decide +kernel)

def box17503_14_gram821 : Tree 11 := .split 4 0x84a0408184a0a081 1 8 (92859842076559) box17503_14_gram822 box17503_14_gram823
private theorem box17503_14_gram821_checked : box17503_14_gram821.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram819_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram821_run box17503_14_gram821_left_eq box17503_14_gram821_right_eq box17503_14_gram822_checked box17503_14_gram823_checked

def box17503_14_gram819 : Tree 11 := .split 6 0x908190419184408184a0a081 8 10 (-139024183135517) box17503_14_gram820 box17503_14_gram821
private theorem box17503_14_gram819_checked : box17503_14_gram819.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram818_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram819_run box17503_14_gram819_left_eq box17503_14_gram819_right_eq box17503_14_gram820_checked box17503_14_gram821_checked

private def box17503_14_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram818_right.bind (run row17503Orientation.signs 5 0x40819081904191a484a1))).map Grid.toRows)
private def box17503_14_gram824_run0 : Option (Grid 11) := box17503_14_gram824_run0Rows.map Grid.ofRows
private theorem box17503_14_gram824_run0_eq : (box17503_14_gram818_right.bind (run row17503Orientation.signs 5 0x40819081904191a484a1)) = box17503_14_gram824_run0 := by decide +kernel

private theorem box17503_14_gram824_run : box17503_14_gram818_right.bind (run row17503Orientation.signs 5 0x40819081904191a484a1) = box17503_14_gram824_run0 :=
  box17503_14_gram824_run0_eq

private def box17503_14_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram824_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram824_left : Option (Grid 11) := box17503_14_gram824_leftRows.map Grid.ofRows
private theorem box17503_14_gram824_left_eq : splitChild? row17503Orientation.signs box17503_14_gram824_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram824_left := by decide +kernel

private def box17503_14_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram824_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram824_right : Option (Grid 11) := box17503_14_gram824_rightRows.map Grid.ofRows
private theorem box17503_14_gram824_right_eq : splitChild? row17503Orientation.signs box17503_14_gram824_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram824_right := by decide +kernel

private def box17503_14_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram824_left.bind (run row17503Orientation.signs 8 0x8064608286218690849064906480619491a290a28692905292a1648021806120a285869292a182a0218064a9a285605282a0a980958091a850a882a5a28584a1a081))).map Grid.toRows)
private def box17503_14_gram825_run0 : Option (Grid 11) := box17503_14_gram825_run0Rows.map Grid.ofRows
private theorem box17503_14_gram825_run0_eq : (box17503_14_gram824_left.bind (run row17503Orientation.signs 8 0x8064608286218690849064906480619491a290a28692905292a1648021806120a285869292a182a0218064a9a285605282a0a980958091a850a882a5a28584a1a081)) = box17503_14_gram825_run0 := by decide +kernel

private def box17503_14_gram825_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram825_run0.bind (run row17503Orientation.signs 8 0x8064608286218690849064906480619491a290a28692905292a1648021806120a285869292a182a0218064a9a285605282a0))).map Grid.toRows)
private def box17503_14_gram825_run8 : Option (Grid 11) := box17503_14_gram825_run8Rows.map Grid.ofRows
private theorem box17503_14_gram825_run8_eq : (box17503_14_gram825_run0.bind (run row17503Orientation.signs 8 0x8064608286218690849064906480619491a290a28692905292a1648021806120a285869292a182a0218064a9a285605282a0)) = box17503_14_gram825_run8 := by decide +kernel

private def box17503_14_gram825_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram825_run8.bind (run row17503Orientation.signs 8 0x8064608286218690849064906480619491a290a28692905292a1648021806120a285))).map Grid.toRows)
private def box17503_14_gram825_run16 : Option (Grid 11) := box17503_14_gram825_run16Rows.map Grid.ofRows
private theorem box17503_14_gram825_run16_eq : (box17503_14_gram825_run8.bind (run row17503Orientation.signs 8 0x8064608286218690849064906480619491a290a28692905292a1648021806120a285)) = box17503_14_gram825_run16 := by decide +kernel

private def box17503_14_gram825_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram825_run16.bind (run row17503Orientation.signs 8 0x8064608286218690849064906480619491a2))).map Grid.toRows)
private def box17503_14_gram825_run24 : Option (Grid 11) := box17503_14_gram825_run24Rows.map Grid.ofRows
private theorem box17503_14_gram825_run24_eq : (box17503_14_gram825_run16.bind (run row17503Orientation.signs 8 0x8064608286218690849064906480619491a2)) = box17503_14_gram825_run24 := by decide +kernel

private def box17503_14_gram825_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram825_run24.bind (run row17503Orientation.signs 1 0x8064))).map Grid.toRows)
private def box17503_14_gram825_run32 : Option (Grid 11) := box17503_14_gram825_run32Rows.map Grid.ofRows
private theorem box17503_14_gram825_run32_eq : (box17503_14_gram825_run24.bind (run row17503Orientation.signs 1 0x8064)) = box17503_14_gram825_run32 := by decide +kernel

private theorem box17503_14_gram825_run : box17503_14_gram824_left.bind (run row17503Orientation.signs 33 0x8064608286218690849064906480619491a290a28692905292a1648021806120a285869292a182a0218064a9a285605282a0a980958091a850a882a5a28584a1a081) = box17503_14_gram825_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8064608286218690849064906480619491a290a28692905292a1648021806120a285869292a182a0218064a9a285605282a0a980958091a850a882a5a28584a1a081 box17503_14_gram825_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8064608286218690849064906480619491a290a28692905292a1648021806120a285869292a182a0218064a9a285605282a0 box17503_14_gram825_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8064608286218690849064906480619491a290a28692905292a1648021806120a285 box17503_14_gram825_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x8064608286218690849064906480619491a2 box17503_14_gram825_run24_eq (box17503_14_gram825_run32_eq))))

def box17503_14_gram825 : Tree 11 := .close 33 0x8064608286218690849064906480619491a290a28692905292a1648021806120a285869292a182a0218064a9a285605282a0a980958091a850a882a5a28584a1a081
private theorem box17503_14_gram825_checked : box17503_14_gram825.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram824_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram825_run (by decide +kernel)

private theorem box17503_14_gram826_run : box17503_14_gram824_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram824_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram824_right

private def box17503_14_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram824_right 0 0 1 8 (92859842076559) false).map Grid.toRows)
private def box17503_14_gram826_left : Option (Grid 11) := box17503_14_gram826_leftRows.map Grid.ofRows
private theorem box17503_14_gram826_left_eq : splitChild? row17503Orientation.signs box17503_14_gram824_right 0 0 1 8 (92859842076559) false = box17503_14_gram826_left := by decide +kernel

private def box17503_14_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram824_right 0 0 1 8 (92859842076559) true).map Grid.toRows)
private def box17503_14_gram826_right : Option (Grid 11) := box17503_14_gram826_rightRows.map Grid.ofRows
private theorem box17503_14_gram826_right_eq : splitChild? row17503Orientation.signs box17503_14_gram824_right 0 0 1 8 (92859842076559) true = box17503_14_gram826_right := by decide +kernel

private def box17503_14_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram826_left.bind (run row17503Orientation.signs 8 0x9052953295a192a193819081a92121808210321021a9a285918492a1a25184a082a0a9809580218053a851a850a8a381a081908140818031))).map Grid.toRows)
private def box17503_14_gram827_run0 : Option (Grid 11) := box17503_14_gram827_run0Rows.map Grid.ofRows
private theorem box17503_14_gram827_run0_eq : (box17503_14_gram826_left.bind (run row17503Orientation.signs 8 0x9052953295a192a193819081a92121808210321021a9a285918492a1a25184a082a0a9809580218053a851a850a8a381a081908140818031)) = box17503_14_gram827_run0 := by decide +kernel

private def box17503_14_gram827_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram827_run0.bind (run row17503Orientation.signs 8 0x9052953295a192a193819081a92121808210321021a9a285918492a1a25184a082a0a98095802180))).map Grid.toRows)
private def box17503_14_gram827_run8 : Option (Grid 11) := box17503_14_gram827_run8Rows.map Grid.ofRows
private theorem box17503_14_gram827_run8_eq : (box17503_14_gram827_run0.bind (run row17503Orientation.signs 8 0x9052953295a192a193819081a92121808210321021a9a285918492a1a25184a082a0a98095802180)) = box17503_14_gram827_run8 := by decide +kernel

private def box17503_14_gram827_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram827_run8.bind (run row17503Orientation.signs 8 0x9052953295a192a193819081a92121808210321021a9a285))).map Grid.toRows)
private def box17503_14_gram827_run16 : Option (Grid 11) := box17503_14_gram827_run16Rows.map Grid.ofRows
private theorem box17503_14_gram827_run16_eq : (box17503_14_gram827_run8.bind (run row17503Orientation.signs 8 0x9052953295a192a193819081a92121808210321021a9a285)) = box17503_14_gram827_run16 := by decide +kernel

private def box17503_14_gram827_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram827_run16.bind (run row17503Orientation.signs 4 0x9052953295a192a1))).map Grid.toRows)
private def box17503_14_gram827_run24 : Option (Grid 11) := box17503_14_gram827_run24Rows.map Grid.ofRows
private theorem box17503_14_gram827_run24_eq : (box17503_14_gram827_run16.bind (run row17503Orientation.signs 4 0x9052953295a192a1)) = box17503_14_gram827_run24 := by decide +kernel

private theorem box17503_14_gram827_run : box17503_14_gram826_left.bind (run row17503Orientation.signs 28 0x9052953295a192a193819081a92121808210321021a9a285918492a1a25184a082a0a9809580218053a851a850a8a381a081908140818031) = box17503_14_gram827_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x9052953295a192a193819081a92121808210321021a9a285918492a1a25184a082a0a9809580218053a851a850a8a381a081908140818031 box17503_14_gram827_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x9052953295a192a193819081a92121808210321021a9a285918492a1a25184a082a0a98095802180 box17503_14_gram827_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x9052953295a192a193819081a92121808210321021a9a285 box17503_14_gram827_run16_eq (box17503_14_gram827_run24_eq)))

def box17503_14_gram827 : Tree 11 := .close 28 0x9052953295a192a193819081a92121808210321021a9a285918492a1a25184a082a0a9809580218053a851a850a8a381a081908140818031
private theorem box17503_14_gram827_checked : box17503_14_gram827.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram826_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram827_run (by decide +kernel)

private def box17503_14_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram826_right.bind (run row17503Orientation.signs 8 0x109891a491a290a2905292a1a920a28592a1a25182a0a98095802180215051a890a850a8a08190818031))).map Grid.toRows)
private def box17503_14_gram828_run0 : Option (Grid 11) := box17503_14_gram828_run0Rows.map Grid.ofRows
private theorem box17503_14_gram828_run0_eq : (box17503_14_gram826_right.bind (run row17503Orientation.signs 8 0x109891a491a290a2905292a1a920a28592a1a25182a0a98095802180215051a890a850a8a08190818031)) = box17503_14_gram828_run0 := by decide +kernel

private def box17503_14_gram828_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram828_run0.bind (run row17503Orientation.signs 8 0x109891a491a290a2905292a1a920a28592a1a25182a0a9809580))).map Grid.toRows)
private def box17503_14_gram828_run8 : Option (Grid 11) := box17503_14_gram828_run8Rows.map Grid.ofRows
private theorem box17503_14_gram828_run8_eq : (box17503_14_gram828_run0.bind (run row17503Orientation.signs 8 0x109891a491a290a2905292a1a920a28592a1a25182a0a9809580)) = box17503_14_gram828_run8 := by decide +kernel

private def box17503_14_gram828_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram828_run8.bind (run row17503Orientation.signs 5 0x109891a491a290a29052))).map Grid.toRows)
private def box17503_14_gram828_run16 : Option (Grid 11) := box17503_14_gram828_run16Rows.map Grid.ofRows
private theorem box17503_14_gram828_run16_eq : (box17503_14_gram828_run8.bind (run row17503Orientation.signs 5 0x109891a491a290a29052)) = box17503_14_gram828_run16 := by decide +kernel

private theorem box17503_14_gram828_run : box17503_14_gram826_right.bind (run row17503Orientation.signs 21 0x109891a491a290a2905292a1a920a28592a1a25182a0a98095802180215051a890a850a8a08190818031) = box17503_14_gram828_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x109891a491a290a2905292a1a920a28592a1a25182a0a98095802180215051a890a850a8a08190818031 box17503_14_gram828_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x109891a491a290a2905292a1a920a28592a1a25182a0a9809580 box17503_14_gram828_run8_eq (box17503_14_gram828_run16_eq))

def box17503_14_gram828 : Tree 11 := .close 21 0x109891a491a290a2905292a1a920a28592a1a25182a0a98095802180215051a890a850a8a08190818031
private theorem box17503_14_gram828_checked : box17503_14_gram828.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram826_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram828_run (by decide +kernel)

def box17503_14_gram826 : Tree 11 := .split 0 0x0 1 8 (92859842076559) box17503_14_gram827 box17503_14_gram828
private theorem box17503_14_gram826_checked : box17503_14_gram826.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram824_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram826_run box17503_14_gram826_left_eq box17503_14_gram826_right_eq box17503_14_gram827_checked box17503_14_gram828_checked

def box17503_14_gram824 : Tree 11 := .split 5 0x40819081904191a484a1 8 10 (-139024183135517) box17503_14_gram825 box17503_14_gram826
private theorem box17503_14_gram824_checked : box17503_14_gram824.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram818_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram824_run box17503_14_gram824_left_eq box17503_14_gram824_right_eq box17503_14_gram825_checked box17503_14_gram826_checked

def box17503_14_gram818 : Tree 11 := .split 3 0xa04140818031 1 10 (139024183135517) box17503_14_gram819 box17503_14_gram824
private theorem box17503_14_gram818_checked : box17503_14_gram818.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram816_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram818_run box17503_14_gram818_left_eq box17503_14_gram818_right_eq box17503_14_gram819_checked box17503_14_gram824_checked

def box17503_14_gram816 : Tree 11 := .split 3 0x82a5a28584a1 1 8 (80881412316146) box17503_14_gram817 box17503_14_gram818
private theorem box17503_14_gram816_checked : box17503_14_gram816.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram815_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram816_run box17503_14_gram816_left_eq box17503_14_gram816_right_eq box17503_14_gram817_checked box17503_14_gram818_checked

private def box17503_14_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram815_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_14_gram829_run0 : Option (Grid 11) := box17503_14_gram829_run0Rows.map Grid.ofRows
private theorem box17503_14_gram829_run0_eq : (box17503_14_gram815_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_14_gram829_run0 := by decide +kernel

private theorem box17503_14_gram829_run : box17503_14_gram815_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_14_gram829_run0 :=
  box17503_14_gram829_run0_eq

private def box17503_14_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram829_run0 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram829_left : Option (Grid 11) := box17503_14_gram829_leftRows.map Grid.ofRows
private theorem box17503_14_gram829_left_eq : splitChild? row17503Orientation.signs box17503_14_gram829_run0 0 0 1 8 (80881412316146) false = box17503_14_gram829_left := by decide +kernel

private def box17503_14_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram829_run0 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram829_right : Option (Grid 11) := box17503_14_gram829_rightRows.map Grid.ofRows
private theorem box17503_14_gram829_right_eq : splitChild? row17503Orientation.signs box17503_14_gram829_run0 0 0 1 8 (80881412316146) true = box17503_14_gram829_right := by decide +kernel

private def box17503_14_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram829_left.bind (run row17503Orientation.signs 8 0x4098809490a29052408192a0a980a2859285908484a082a09580a2859081824042109184408184a042a04081904184a050a8a08140818031))).map Grid.toRows)
private def box17503_14_gram830_run0 : Option (Grid 11) := box17503_14_gram830_run0Rows.map Grid.ofRows
private theorem box17503_14_gram830_run0_eq : (box17503_14_gram829_left.bind (run row17503Orientation.signs 8 0x4098809490a29052408192a0a980a2859285908484a082a09580a2859081824042109184408184a042a04081904184a050a8a08140818031)) = box17503_14_gram830_run0 := by decide +kernel

private def box17503_14_gram830_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram830_run0.bind (run row17503Orientation.signs 8 0x4098809490a29052408192a0a980a2859285908484a082a09580a2859081824042109184408184a0))).map Grid.toRows)
private def box17503_14_gram830_run8 : Option (Grid 11) := box17503_14_gram830_run8Rows.map Grid.ofRows
private theorem box17503_14_gram830_run8_eq : (box17503_14_gram830_run0.bind (run row17503Orientation.signs 8 0x4098809490a29052408192a0a980a2859285908484a082a09580a2859081824042109184408184a0)) = box17503_14_gram830_run8 := by decide +kernel

private def box17503_14_gram830_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram830_run8.bind (run row17503Orientation.signs 8 0x4098809490a29052408192a0a980a2859285908484a082a0))).map Grid.toRows)
private def box17503_14_gram830_run16 : Option (Grid 11) := box17503_14_gram830_run16Rows.map Grid.ofRows
private theorem box17503_14_gram830_run16_eq : (box17503_14_gram830_run8.bind (run row17503Orientation.signs 8 0x4098809490a29052408192a0a980a2859285908484a082a0)) = box17503_14_gram830_run16 := by decide +kernel

private def box17503_14_gram830_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram830_run16.bind (run row17503Orientation.signs 4 0x4098809490a29052))).map Grid.toRows)
private def box17503_14_gram830_run24 : Option (Grid 11) := box17503_14_gram830_run24Rows.map Grid.ofRows
private theorem box17503_14_gram830_run24_eq : (box17503_14_gram830_run16.bind (run row17503Orientation.signs 4 0x4098809490a29052)) = box17503_14_gram830_run24 := by decide +kernel

private theorem box17503_14_gram830_run : box17503_14_gram829_left.bind (run row17503Orientation.signs 28 0x4098809490a29052408192a0a980a2859285908484a082a09580a2859081824042109184408184a042a04081904184a050a8a08140818031) = box17503_14_gram830_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x4098809490a29052408192a0a980a2859285908484a082a09580a2859081824042109184408184a042a04081904184a050a8a08140818031 box17503_14_gram830_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x4098809490a29052408192a0a980a2859285908484a082a09580a2859081824042109184408184a0 box17503_14_gram830_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x4098809490a29052408192a0a980a2859285908484a082a0 box17503_14_gram830_run16_eq (box17503_14_gram830_run24_eq)))

def box17503_14_gram830 : Tree 11 := .close 28 0x4098809490a29052408192a0a980a2859285908484a082a09580a2859081824042109184408184a042a04081904184a050a8a08140818031
private theorem box17503_14_gram830_checked : box17503_14_gram830.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram829_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram830_run (by decide +kernel)

private def box17503_14_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram829_right.bind (run row17503Orientation.signs 5 0xa081a041904140818031))).map Grid.toRows)
private def box17503_14_gram831_run0 : Option (Grid 11) := box17503_14_gram831_run0Rows.map Grid.ofRows
private theorem box17503_14_gram831_run0_eq : (box17503_14_gram829_right.bind (run row17503Orientation.signs 5 0xa081a041904140818031)) = box17503_14_gram831_run0 := by decide +kernel

private theorem box17503_14_gram831_run : box17503_14_gram829_right.bind (run row17503Orientation.signs 5 0xa081a041904140818031) = box17503_14_gram831_run0 :=
  box17503_14_gram831_run0_eq

private def box17503_14_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram831_run0 0 0 1 10 (139024183135517) false).map Grid.toRows)
private def box17503_14_gram831_left : Option (Grid 11) := box17503_14_gram831_leftRows.map Grid.ofRows
private theorem box17503_14_gram831_left_eq : splitChild? row17503Orientation.signs box17503_14_gram831_run0 0 0 1 10 (139024183135517) false = box17503_14_gram831_left := by decide +kernel

private def box17503_14_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram831_run0 0 0 1 10 (139024183135517) true).map Grid.toRows)
private def box17503_14_gram831_right : Option (Grid 11) := box17503_14_gram831_rightRows.map Grid.ofRows
private theorem box17503_14_gram831_right_eq : splitChild? row17503Orientation.signs box17503_14_gram831_run0 0 0 1 10 (139024183135517) true = box17503_14_gram831_right := by decide +kernel

private def box17503_14_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram831_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_14_gram832_run0 : Option (Grid 11) := box17503_14_gram832_run0Rows.map Grid.ofRows
private theorem box17503_14_gram832_run0_eq : (box17503_14_gram831_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_14_gram832_run0 := by decide +kernel

private theorem box17503_14_gram832_run : box17503_14_gram831_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_14_gram832_run0 :=
  box17503_14_gram832_run0_eq

private def box17503_14_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram832_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram832_left : Option (Grid 11) := box17503_14_gram832_leftRows.map Grid.ofRows
private theorem box17503_14_gram832_left_eq : splitChild? row17503Orientation.signs box17503_14_gram832_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram832_left := by decide +kernel

private def box17503_14_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram832_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram832_right : Option (Grid 11) := box17503_14_gram832_rightRows.map Grid.ofRows
private theorem box17503_14_gram832_right_eq : splitChild? row17503Orientation.signs box17503_14_gram832_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram832_right := by decide +kernel

private def box17503_14_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram832_left.bind (run row17503Orientation.signs 7 0x84a04081a25151a882a5918484a0))).map Grid.toRows)
private def box17503_14_gram833_run0 : Option (Grid 11) := box17503_14_gram833_run0Rows.map Grid.ofRows
private theorem box17503_14_gram833_run0_eq : (box17503_14_gram832_left.bind (run row17503Orientation.signs 7 0x84a04081a25151a882a5918484a0)) = box17503_14_gram833_run0 := by decide +kernel

private theorem box17503_14_gram833_run : box17503_14_gram832_left.bind (run row17503Orientation.signs 7 0x84a04081a25151a882a5918484a0) = box17503_14_gram833_run0 :=
  box17503_14_gram833_run0_eq

private def box17503_14_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram833_run0 0 0 1 8 (92859842076559) false).map Grid.toRows)
private def box17503_14_gram833_left : Option (Grid 11) := box17503_14_gram833_leftRows.map Grid.ofRows
private theorem box17503_14_gram833_left_eq : splitChild? row17503Orientation.signs box17503_14_gram833_run0 0 0 1 8 (92859842076559) false = box17503_14_gram833_left := by decide +kernel

private def box17503_14_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram833_run0 0 0 1 8 (92859842076559) true).map Grid.toRows)
private def box17503_14_gram833_right : Option (Grid 11) := box17503_14_gram833_rightRows.map Grid.ofRows
private theorem box17503_14_gram833_right_eq : splitChild? row17503Orientation.signs box17503_14_gram833_run0 0 0 1 8 (92859842076559) true = box17503_14_gram833_right := by decide +kernel

private def box17503_14_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram833_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981a2814081a25184a082a095802180215051a850a89184908450a2a0818031))).map Grid.toRows)
private def box17503_14_gram834_run0 : Option (Grid 11) := box17503_14_gram834_run0Rows.map Grid.ofRows
private theorem box17503_14_gram834_run0_eq : (box17503_14_gram833_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981a2814081a25184a082a095802180215051a850a89184908450a2a0818031)) = box17503_14_gram834_run0 := by decide +kernel

private def box17503_14_gram834_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram834_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981a2814081a25184a082a095802180))).map Grid.toRows)
private def box17503_14_gram834_run8 : Option (Grid 11) := box17503_14_gram834_run8Rows.map Grid.ofRows
private theorem box17503_14_gram834_run8_eq : (box17503_14_gram834_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981a2814081a25184a082a095802180)) = box17503_14_gram834_run8 := by decide +kernel

private def box17503_14_gram834_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram834_run8.bind (run row17503Orientation.signs 3 0x8094905292a1))).map Grid.toRows)
private def box17503_14_gram834_run16 : Option (Grid 11) := box17503_14_gram834_run16Rows.map Grid.ofRows
private theorem box17503_14_gram834_run16_eq : (box17503_14_gram834_run8.bind (run row17503Orientation.signs 3 0x8094905292a1)) = box17503_14_gram834_run16 := by decide +kernel

private theorem box17503_14_gram834_run : box17503_14_gram833_left.bind (run row17503Orientation.signs 19 0x8094905292a1a981a2814081a25184a082a095802180215051a850a89184908450a2a0818031) = box17503_14_gram834_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8094905292a1a981a2814081a25184a082a095802180215051a850a89184908450a2a0818031 box17503_14_gram834_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8094905292a1a981a2814081a25184a082a095802180 box17503_14_gram834_run8_eq (box17503_14_gram834_run16_eq))

def box17503_14_gram834 : Tree 11 := .close 19 0x8094905292a1a981a2814081a25184a082a095802180215051a850a89184908450a2a0818031
private theorem box17503_14_gram834_checked : box17503_14_gram834.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram833_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram834_run (by decide +kernel)

private def box17503_14_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram833_right.bind (run row17503Orientation.signs 8 0x905295a192a1a98121802130321021a9a28591849084408184a082a0215051a850a8a981a08140818031))).map Grid.toRows)
private def box17503_14_gram835_run0 : Option (Grid 11) := box17503_14_gram835_run0Rows.map Grid.ofRows
private theorem box17503_14_gram835_run0_eq : (box17503_14_gram833_right.bind (run row17503Orientation.signs 8 0x905295a192a1a98121802130321021a9a28591849084408184a082a0215051a850a8a981a08140818031)) = box17503_14_gram835_run0 := by decide +kernel

private def box17503_14_gram835_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram835_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a98121802130321021a9a28591849084408184a0))).map Grid.toRows)
private def box17503_14_gram835_run8 : Option (Grid 11) := box17503_14_gram835_run8Rows.map Grid.ofRows
private theorem box17503_14_gram835_run8_eq : (box17503_14_gram835_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a98121802130321021a9a28591849084408184a0)) = box17503_14_gram835_run8 := by decide +kernel

private def box17503_14_gram835_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram835_run8.bind (run row17503Orientation.signs 5 0x905295a192a1a9812180))).map Grid.toRows)
private def box17503_14_gram835_run16 : Option (Grid 11) := box17503_14_gram835_run16Rows.map Grid.ofRows
private theorem box17503_14_gram835_run16_eq : (box17503_14_gram835_run8.bind (run row17503Orientation.signs 5 0x905295a192a1a9812180)) = box17503_14_gram835_run16 := by decide +kernel

private theorem box17503_14_gram835_run : box17503_14_gram833_right.bind (run row17503Orientation.signs 21 0x905295a192a1a98121802130321021a9a28591849084408184a082a0215051a850a8a981a08140818031) = box17503_14_gram835_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x905295a192a1a98121802130321021a9a28591849084408184a082a0215051a850a8a981a08140818031 box17503_14_gram835_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x905295a192a1a98121802130321021a9a28591849084408184a0 box17503_14_gram835_run8_eq (box17503_14_gram835_run16_eq))

def box17503_14_gram835 : Tree 11 := .close 21 0x905295a192a1a98121802130321021a9a28591849084408184a082a0215051a850a8a981a08140818031
private theorem box17503_14_gram835_checked : box17503_14_gram835.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram833_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram835_run (by decide +kernel)

def box17503_14_gram833 : Tree 11 := .split 7 0x84a04081a25151a882a5918484a0 1 8 (92859842076559) box17503_14_gram834 box17503_14_gram835
private theorem box17503_14_gram833_checked : box17503_14_gram833.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram832_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram833_run box17503_14_gram833_left_eq box17503_14_gram833_right_eq box17503_14_gram834_checked box17503_14_gram835_checked

private def box17503_14_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram832_right.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a09580a2859184908484a082a04081a25184a051a850a8a081))).map Grid.toRows)
private def box17503_14_gram836_run0 : Option (Grid 11) := box17503_14_gram836_run0Rows.map Grid.ofRows
private theorem box17503_14_gram836_run0_eq : (box17503_14_gram832_right.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a09580a2859184908484a082a04081a25184a051a850a8a081)) = box17503_14_gram836_run0 := by decide +kernel

private def box17503_14_gram836_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram836_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a09580a28591849084))).map Grid.toRows)
private def box17503_14_gram836_run8 : Option (Grid 11) := box17503_14_gram836_run8Rows.map Grid.ofRows
private theorem box17503_14_gram836_run8_eq : (box17503_14_gram836_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a09580a28591849084)) = box17503_14_gram836_run8 := by decide +kernel

private def box17503_14_gram836_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram836_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_14_gram836_run16 : Option (Grid 11) := box17503_14_gram836_run16Rows.map Grid.ofRows
private theorem box17503_14_gram836_run16_eq : (box17503_14_gram836_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_14_gram836_run16 := by decide +kernel

private theorem box17503_14_gram836_run : box17503_14_gram832_right.bind (run row17503Orientation.signs 17 0x8094905292a1a98121a09580a2859184908484a082a04081a25184a051a850a8a081) = box17503_14_gram836_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094905292a1a98121a09580a2859184908484a082a04081a25184a051a850a8a081 box17503_14_gram836_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905292a1a98121a09580a28591849084 box17503_14_gram836_run8_eq (box17503_14_gram836_run16_eq))

def box17503_14_gram836 : Tree 11 := .close 17 0x8094905292a1a98121a09580a2859184908484a082a04081a25184a051a850a8a081
private theorem box17503_14_gram836_checked : box17503_14_gram836.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram832_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram836_run (by decide +kernel)

def box17503_14_gram832 : Tree 11 := .split 1 0xa081 8 10 (-114367572421611) box17503_14_gram833 box17503_14_gram836
private theorem box17503_14_gram832_checked : box17503_14_gram832.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram831_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram832_run box17503_14_gram832_left_eq box17503_14_gram832_right_eq box17503_14_gram833_checked box17503_14_gram836_checked

private def box17503_14_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram831_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_14_gram837_run0 : Option (Grid 11) := box17503_14_gram837_run0Rows.map Grid.ofRows
private theorem box17503_14_gram837_run0_eq : (box17503_14_gram831_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_14_gram837_run0 := by decide +kernel

private theorem box17503_14_gram837_run : box17503_14_gram831_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_14_gram837_run0 :=
  box17503_14_gram837_run0_eq

private def box17503_14_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram837_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram837_left : Option (Grid 11) := box17503_14_gram837_leftRows.map Grid.ofRows
private theorem box17503_14_gram837_left_eq : splitChild? row17503Orientation.signs box17503_14_gram837_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram837_left := by decide +kernel

private def box17503_14_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram837_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram837_right : Option (Grid 11) := box17503_14_gram837_rightRows.map Grid.ofRows
private theorem box17503_14_gram837_right_eq : splitChild? row17503Orientation.signs box17503_14_gram837_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram837_right := by decide +kernel

private def box17503_14_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram837_left.bind (run row17503Orientation.signs 6 0x84a04081a25184a051a882a5))).map Grid.toRows)
private def box17503_14_gram838_run0 : Option (Grid 11) := box17503_14_gram838_run0Rows.map Grid.ofRows
private theorem box17503_14_gram838_run0_eq : (box17503_14_gram837_left.bind (run row17503Orientation.signs 6 0x84a04081a25184a051a882a5)) = box17503_14_gram838_run0 := by decide +kernel

private theorem box17503_14_gram838_run : box17503_14_gram837_left.bind (run row17503Orientation.signs 6 0x84a04081a25184a051a882a5) = box17503_14_gram838_run0 :=
  box17503_14_gram838_run0_eq

private def box17503_14_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram838_run0 0 0 1 8 (92859842076559) false).map Grid.toRows)
private def box17503_14_gram838_left : Option (Grid 11) := box17503_14_gram838_leftRows.map Grid.ofRows
private theorem box17503_14_gram838_left_eq : splitChild? row17503Orientation.signs box17503_14_gram838_run0 0 0 1 8 (92859842076559) false = box17503_14_gram838_left := by decide +kernel

private def box17503_14_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram838_run0 0 0 1 8 (92859842076559) true).map Grid.toRows)
private def box17503_14_gram838_right : Option (Grid 11) := box17503_14_gram838_rightRows.map Grid.ofRows
private theorem box17503_14_gram838_right_eq : splitChild? row17503Orientation.signs box17503_14_gram838_run0 0 0 1 8 (92859842076559) true = box17503_14_gram838_right := by decide +kernel

private def box17503_14_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram838_left.bind (run row17503Orientation.signs 8 0x2096609460848692905292a1a981a281a25182a06480218021505198918490849543605254a193814381a25184a053a851a850a89184a381a08140818031))).map Grid.toRows)
private def box17503_14_gram839_run0 : Option (Grid 11) := box17503_14_gram839_run0Rows.map Grid.ofRows
private theorem box17503_14_gram839_run0_eq : (box17503_14_gram838_left.bind (run row17503Orientation.signs 8 0x2096609460848692905292a1a981a281a25182a06480218021505198918490849543605254a193814381a25184a053a851a850a89184a381a08140818031)) = box17503_14_gram839_run0 := by decide +kernel

private def box17503_14_gram839_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram839_run0.bind (run row17503Orientation.signs 8 0x2096609460848692905292a1a981a281a25182a06480218021505198918490849543605254a193814381a25184a0))).map Grid.toRows)
private def box17503_14_gram839_run8 : Option (Grid 11) := box17503_14_gram839_run8Rows.map Grid.ofRows
private theorem box17503_14_gram839_run8_eq : (box17503_14_gram839_run0.bind (run row17503Orientation.signs 8 0x2096609460848692905292a1a981a281a25182a06480218021505198918490849543605254a193814381a25184a0)) = box17503_14_gram839_run8 := by decide +kernel

private def box17503_14_gram839_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram839_run8.bind (run row17503Orientation.signs 8 0x2096609460848692905292a1a981a281a25182a064802180215051989184))).map Grid.toRows)
private def box17503_14_gram839_run16 : Option (Grid 11) := box17503_14_gram839_run16Rows.map Grid.ofRows
private theorem box17503_14_gram839_run16_eq : (box17503_14_gram839_run8.bind (run row17503Orientation.signs 8 0x2096609460848692905292a1a981a281a25182a064802180215051989184)) = box17503_14_gram839_run16 := by decide +kernel

private def box17503_14_gram839_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram839_run16.bind (run row17503Orientation.signs 7 0x2096609460848692905292a1a981))).map Grid.toRows)
private def box17503_14_gram839_run24 : Option (Grid 11) := box17503_14_gram839_run24Rows.map Grid.ofRows
private theorem box17503_14_gram839_run24_eq : (box17503_14_gram839_run16.bind (run row17503Orientation.signs 7 0x2096609460848692905292a1a981)) = box17503_14_gram839_run24 := by decide +kernel

private theorem box17503_14_gram839_run : box17503_14_gram838_left.bind (run row17503Orientation.signs 31 0x2096609460848692905292a1a981a281a25182a06480218021505198918490849543605254a193814381a25184a053a851a850a89184a381a08140818031) = box17503_14_gram839_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x2096609460848692905292a1a981a281a25182a06480218021505198918490849543605254a193814381a25184a053a851a850a89184a381a08140818031 box17503_14_gram839_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x2096609460848692905292a1a981a281a25182a06480218021505198918490849543605254a193814381a25184a0 box17503_14_gram839_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x2096609460848692905292a1a981a281a25182a064802180215051989184 box17503_14_gram839_run16_eq (box17503_14_gram839_run24_eq)))

def box17503_14_gram839 : Tree 11 := .close 31 0x2096609460848692905292a1a981a281a25182a06480218021505198918490849543605254a193814381a25184a053a851a850a89184a381a08140818031
private theorem box17503_14_gram839_checked : box17503_14_gram839.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram838_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram839_run (by decide +kernel)

private def box17503_14_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram838_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a28591849084954354a193814381408184a082a053a851a850a8a0818031))).map Grid.toRows)
private def box17503_14_gram840_run0 : Option (Grid 11) := box17503_14_gram840_run0Rows.map Grid.ofRows
private theorem box17503_14_gram840_run0_eq : (box17503_14_gram838_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a28591849084954354a193814381408184a082a053a851a850a8a0818031)) = box17503_14_gram840_run0 := by decide +kernel

private def box17503_14_gram840_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram840_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a28591849084954354a193814381))).map Grid.toRows)
private def box17503_14_gram840_run8 : Option (Grid 11) := box17503_14_gram840_run8Rows.map Grid.ofRows
private theorem box17503_14_gram840_run8_eq : (box17503_14_gram840_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a28591849084954354a193814381)) = box17503_14_gram840_run8 := by decide +kernel

private def box17503_14_gram840_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram840_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0))).map Grid.toRows)
private def box17503_14_gram840_run16 : Option (Grid 11) := box17503_14_gram840_run16Rows.map Grid.ofRows
private theorem box17503_14_gram840_run16_eq : (box17503_14_gram840_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0)) = box17503_14_gram840_run16 := by decide +kernel

private theorem box17503_14_gram840_run : box17503_14_gram838_right.bind (run row17503Orientation.signs 21 0x809490a2905292a121a0a980a28591849084954354a193814381408184a082a053a851a850a8a0818031) = box17503_14_gram840_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a121a0a980a28591849084954354a193814381408184a082a053a851a850a8a0818031 box17503_14_gram840_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a121a0a980a28591849084954354a193814381 box17503_14_gram840_run8_eq (box17503_14_gram840_run16_eq))

def box17503_14_gram840 : Tree 11 := .close 21 0x809490a2905292a121a0a980a28591849084954354a193814381408184a082a053a851a850a8a0818031
private theorem box17503_14_gram840_checked : box17503_14_gram840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram838_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram840_run (by decide +kernel)

def box17503_14_gram838 : Tree 11 := .split 6 0x84a04081a25184a051a882a5 1 8 (92859842076559) box17503_14_gram839 box17503_14_gram840
private theorem box17503_14_gram838_checked : box17503_14_gram838.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram837_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram838_run box17503_14_gram838_left_eq box17503_14_gram838_right_eq box17503_14_gram839_checked box17503_14_gram840_checked

private def box17503_14_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram837_right.bind (run row17503Orientation.signs 8 0xa940a920a285905292a182a021a0a9809580a2859184908484a082a04081a25184a051a850a8a081))).map Grid.toRows)
private def box17503_14_gram841_run0 : Option (Grid 11) := box17503_14_gram841_run0Rows.map Grid.ofRows
private theorem box17503_14_gram841_run0_eq : (box17503_14_gram837_right.bind (run row17503Orientation.signs 8 0xa940a920a285905292a182a021a0a9809580a2859184908484a082a04081a25184a051a850a8a081)) = box17503_14_gram841_run0 := by decide +kernel

private def box17503_14_gram841_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram841_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a182a021a0a9809580a28591849084))).map Grid.toRows)
private def box17503_14_gram841_run8 : Option (Grid 11) := box17503_14_gram841_run8Rows.map Grid.ofRows
private theorem box17503_14_gram841_run8_eq : (box17503_14_gram841_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a182a021a0a9809580a28591849084)) = box17503_14_gram841_run8 := by decide +kernel

private def box17503_14_gram841_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram841_run8.bind (run row17503Orientation.signs 4 0xa940a920a2859052))).map Grid.toRows)
private def box17503_14_gram841_run16 : Option (Grid 11) := box17503_14_gram841_run16Rows.map Grid.ofRows
private theorem box17503_14_gram841_run16_eq : (box17503_14_gram841_run8.bind (run row17503Orientation.signs 4 0xa940a920a2859052)) = box17503_14_gram841_run16 := by decide +kernel

private theorem box17503_14_gram841_run : box17503_14_gram837_right.bind (run row17503Orientation.signs 20 0xa940a920a285905292a182a021a0a9809580a2859184908484a082a04081a25184a051a850a8a081) = box17503_14_gram841_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa940a920a285905292a182a021a0a9809580a2859184908484a082a04081a25184a051a850a8a081 box17503_14_gram841_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa940a920a285905292a182a021a0a9809580a28591849084 box17503_14_gram841_run8_eq (box17503_14_gram841_run16_eq))

def box17503_14_gram841 : Tree 11 := .close 20 0xa940a920a285905292a182a021a0a9809580a2859184908484a082a04081a25184a051a850a8a081
private theorem box17503_14_gram841_checked : box17503_14_gram841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram837_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram841_run (by decide +kernel)

def box17503_14_gram837 : Tree 11 := .split 1 0xa041 8 10 (-114367572421611) box17503_14_gram838 box17503_14_gram841
private theorem box17503_14_gram837_checked : box17503_14_gram837.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram831_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram837_run box17503_14_gram837_left_eq box17503_14_gram837_right_eq box17503_14_gram838_checked box17503_14_gram841_checked

def box17503_14_gram831 : Tree 11 := .split 5 0xa081a041904140818031 1 10 (139024183135517) box17503_14_gram832 box17503_14_gram837
private theorem box17503_14_gram831_checked : box17503_14_gram831.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram829_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram831_run box17503_14_gram831_left_eq box17503_14_gram831_right_eq box17503_14_gram832_checked box17503_14_gram837_checked

def box17503_14_gram829 : Tree 11 := .split 3 0xa041408184a1 1 8 (80881412316146) box17503_14_gram830 box17503_14_gram831
private theorem box17503_14_gram829_checked : box17503_14_gram829.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram815_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram829_run box17503_14_gram829_left_eq box17503_14_gram829_right_eq box17503_14_gram830_checked box17503_14_gram831_checked

def box17503_14_gram815 : Tree 11 := .split 2 0x91a451a4 8 10 (-126695877778564) box17503_14_gram816 box17503_14_gram829
private theorem box17503_14_gram815_checked : box17503_14_gram815.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram795_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram815_run box17503_14_gram815_left_eq box17503_14_gram815_right_eq box17503_14_gram816_checked box17503_14_gram829_checked

def box17503_14_gram795 : Tree 11 := .split 0 0x0 1 10 (126695877778564) box17503_14_gram796 box17503_14_gram815
theorem box17503_14_gram795_checked : box17503_14_gram795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram785_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram795_run box17503_14_gram795_left_eq box17503_14_gram795_right_eq box17503_14_gram796_checked box17503_14_gram815_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
