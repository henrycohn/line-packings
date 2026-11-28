module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box11.Bounds

/-! # Gram checks for row 8145 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_11_gram1_run : box8145_11_gram0_left.bind (run row8145Orientation.signs 0 0x0) = box8145_11_gram0_left :=
  run_from_zero row8145Orientation.signs 0 box8145_11_gram0_left

private def box8145_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram0_left 0 0 5 6 (108330507988080) false).map Grid.toRows)
private def box8145_11_gram1_left : Option (Grid 12) := box8145_11_gram1_leftRows.map Grid.ofRows
private theorem box8145_11_gram1_left_eq : splitChild? row8145Orientation.signs box8145_11_gram0_left 0 0 5 6 (108330507988080) false = box8145_11_gram1_left := by decide +kernel

private def box8145_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram0_left 0 0 5 6 (108330507988080) true).map Grid.toRows)
private def box8145_11_gram1_right : Option (Grid 12) := box8145_11_gram1_rightRows.map Grid.ofRows
private theorem box8145_11_gram1_right_eq : splitChild? row8145Orientation.signs box8145_11_gram0_left 0 0 5 6 (108330507988080) true = box8145_11_gram1_right := by decide +kernel

private def box8145_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram1_left.bind (run row8145Orientation.signs 3 0x82a5a2658165))).map Grid.toRows)
private def box8145_11_gram2_run0 : Option (Grid 12) := box8145_11_gram2_run0Rows.map Grid.ofRows
private theorem box8145_11_gram2_run0_eq : (box8145_11_gram1_left.bind (run row8145Orientation.signs 3 0x82a5a2658165)) = box8145_11_gram2_run0 := by decide +kernel

private theorem box8145_11_gram2_run : box8145_11_gram1_left.bind (run row8145Orientation.signs 3 0x82a5a2658165) = box8145_11_gram2_run0 :=
  box8145_11_gram2_run0_eq

private def box8145_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram2_run0 0 0 1 5 (-3626995685167) false).map Grid.toRows)
private def box8145_11_gram2_left : Option (Grid 12) := box8145_11_gram2_leftRows.map Grid.ofRows
private theorem box8145_11_gram2_left_eq : splitChild? row8145Orientation.signs box8145_11_gram2_run0 0 0 1 5 (-3626995685167) false = box8145_11_gram2_left := by decide +kernel

private def box8145_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram2_run0 0 0 1 5 (-3626995685167) true).map Grid.toRows)
private def box8145_11_gram2_right : Option (Grid 12) := box8145_11_gram2_rightRows.map Grid.ofRows
private theorem box8145_11_gram2_right_eq : splitChild? row8145Orientation.signs box8145_11_gram2_run0 0 0 1 5 (-3626995685167) true = box8145_11_gram2_right := by decide +kernel

private def box8145_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram2_left.bind (run row8145Orientation.signs 32 0xa973a362635163419321632143213210a3879387a26521849254915461542154834253425142425193416521542143214310321082a621842154865153418241542182a6816591542154546186516521))).map Grid.toRows)
private def box8145_11_gram3_run0 : Option (Grid 12) := box8145_11_gram3_run0Rows.map Grid.ofRows
private theorem box8145_11_gram3_run0_eq : (box8145_11_gram2_left.bind (run row8145Orientation.signs 32 0xa973a362635163419321632143213210a3879387a26521849254915461542154834253425142425193416521542143214310321082a621842154865153418241542182a6816591542154546186516521)) = box8145_11_gram3_run0 := by decide +kernel

private def box8145_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram3_run0.bind (run row8145Orientation.signs 8 0xa973a362635163419321632143213210))).map Grid.toRows)
private def box8145_11_gram3_run32 : Option (Grid 12) := box8145_11_gram3_run32Rows.map Grid.ofRows
private theorem box8145_11_gram3_run32_eq : (box8145_11_gram3_run0.bind (run row8145Orientation.signs 8 0xa973a362635163419321632143213210)) = box8145_11_gram3_run32 := by decide +kernel

private theorem box8145_11_gram3_run : box8145_11_gram2_left.bind (run row8145Orientation.signs 40 0xa973a362635163419321632143213210a3879387a26521849254915461542154834253425142425193416521542143214310321082a621842154865153418241542182a6816591542154546186516521) = box8145_11_gram3_run32 :=
  run_from_eq row8145Orientation.signs 32 8 0xa973a362635163419321632143213210a3879387a26521849254915461542154834253425142425193416521542143214310321082a621842154865153418241542182a6816591542154546186516521 box8145_11_gram3_run0_eq (box8145_11_gram3_run32_eq)

def box8145_11_gram3 : Tree 12 := .close 40 0xa973a362635163419321632143213210a3879387a26521849254915461542154834253425142425193416521542143214310321082a621842154865153418241542182a6816591542154546186516521
private theorem box8145_11_gram3_checked : box8145_11_gram3.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box8145_11_gram3_run (by decide +kernel)

private def box8145_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram2_right.bind (run row8145Orientation.signs 1 0x5461))).map Grid.toRows)
private def box8145_11_gram4_run0 : Option (Grid 12) := box8145_11_gram4_run0Rows.map Grid.ofRows
private theorem box8145_11_gram4_run0_eq : (box8145_11_gram2_right.bind (run row8145Orientation.signs 1 0x5461)) = box8145_11_gram4_run0 := by decide +kernel

private theorem box8145_11_gram4_run : box8145_11_gram2_right.bind (run row8145Orientation.signs 1 0x5461) = box8145_11_gram4_run0 :=
  box8145_11_gram4_run0_eq

private def box8145_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram4_run0 0 0 4 5 (88490514969879) false).map Grid.toRows)
private def box8145_11_gram4_left : Option (Grid 12) := box8145_11_gram4_leftRows.map Grid.ofRows
private theorem box8145_11_gram4_left_eq : splitChild? row8145Orientation.signs box8145_11_gram4_run0 0 0 4 5 (88490514969879) false = box8145_11_gram4_left := by decide +kernel

private def box8145_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram4_run0 0 0 4 5 (88490514969879) true).map Grid.toRows)
private def box8145_11_gram4_right : Option (Grid 12) := box8145_11_gram4_rightRows.map Grid.ofRows
private theorem box8145_11_gram4_right_eq : splitChild? row8145Orientation.signs box8145_11_gram4_run0 0 0 4 5 (88490514969879) true = box8145_11_gram4_right := by decide +kernel

private def box8145_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram4_left.bind (run row8145Orientation.signs 1 0x5341))).map Grid.toRows)
private def box8145_11_gram5_run0 : Option (Grid 12) := box8145_11_gram5_run0Rows.map Grid.ofRows
private theorem box8145_11_gram5_run0_eq : (box8145_11_gram4_left.bind (run row8145Orientation.signs 1 0x5341)) = box8145_11_gram5_run0 := by decide +kernel

private theorem box8145_11_gram5_run : box8145_11_gram4_left.bind (run row8145Orientation.signs 1 0x5341) = box8145_11_gram5_run0 :=
  box8145_11_gram5_run0_eq

private def box8145_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram5_run0 0 0 5 6 (66913239196589) false).map Grid.toRows)
private def box8145_11_gram5_left : Option (Grid 12) := box8145_11_gram5_leftRows.map Grid.ofRows
private theorem box8145_11_gram5_left_eq : splitChild? row8145Orientation.signs box8145_11_gram5_run0 0 0 5 6 (66913239196589) false = box8145_11_gram5_left := by decide +kernel

private def box8145_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram5_run0 0 0 5 6 (66913239196589) true).map Grid.toRows)
private def box8145_11_gram5_right : Option (Grid 12) := box8145_11_gram5_rightRows.map Grid.ofRows
private theorem box8145_11_gram5_right_eq : splitChild? row8145Orientation.signs box8145_11_gram5_run0 0 0 5 6 (66913239196589) true = box8145_11_gram5_right := by decide +kernel

private def box8145_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram5_left.bind (run row8145Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box8145_11_gram6_run0 : Option (Grid 12) := box8145_11_gram6_run0Rows.map Grid.ofRows
private theorem box8145_11_gram6_run0_eq : (box8145_11_gram5_left.bind (run row8145Orientation.signs 2 0xa652a265)) = box8145_11_gram6_run0 := by decide +kernel

private theorem box8145_11_gram6_run : box8145_11_gram5_left.bind (run row8145Orientation.signs 2 0xa652a265) = box8145_11_gram6_run0 :=
  box8145_11_gram6_run0_eq

def box8145_11_gram6 : Tree 12 := .close 2 0xa652a265
private theorem box8145_11_gram6_checked : box8145_11_gram6.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box8145_11_gram6_run (by decide +kernel)

private def box8145_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram5_right.bind (run row8145Orientation.signs 3 0xa26581658654))).map Grid.toRows)
private def box8145_11_gram7_run0 : Option (Grid 12) := box8145_11_gram7_run0Rows.map Grid.ofRows
private theorem box8145_11_gram7_run0_eq : (box8145_11_gram5_right.bind (run row8145Orientation.signs 3 0xa26581658654)) = box8145_11_gram7_run0 := by decide +kernel

private theorem box8145_11_gram7_run : box8145_11_gram5_right.bind (run row8145Orientation.signs 3 0xa26581658654) = box8145_11_gram7_run0 :=
  box8145_11_gram7_run0_eq

private def box8145_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram7_run0 0 0 1 5 (31681022599312) false).map Grid.toRows)
private def box8145_11_gram7_left : Option (Grid 12) := box8145_11_gram7_leftRows.map Grid.ofRows
private theorem box8145_11_gram7_left_eq : splitChild? row8145Orientation.signs box8145_11_gram7_run0 0 0 1 5 (31681022599312) false = box8145_11_gram7_left := by decide +kernel

private def box8145_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram7_run0 0 0 1 5 (31681022599312) true).map Grid.toRows)
private def box8145_11_gram7_right : Option (Grid 12) := box8145_11_gram7_rightRows.map Grid.ofRows
private theorem box8145_11_gram7_right_eq : splitChild? row8145Orientation.signs box8145_11_gram7_run0 0 0 1 5 (31681022599312) true = box8145_11_gram7_right := by decide +kernel

private def box8145_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram7_left.bind (run row8145Orientation.signs 17 0x81a6a18421848254a4618651854182a681a6a184a4618651a184a1658165a1528651))).map Grid.toRows)
private def box8145_11_gram8_run0 : Option (Grid 12) := box8145_11_gram8_run0Rows.map Grid.ofRows
private theorem box8145_11_gram8_run0_eq : (box8145_11_gram7_left.bind (run row8145Orientation.signs 17 0x81a6a18421848254a4618651854182a681a6a184a4618651a184a1658165a1528651)) = box8145_11_gram8_run0 := by decide +kernel

private theorem box8145_11_gram8_run : box8145_11_gram7_left.bind (run row8145Orientation.signs 17 0x81a6a18421848254a4618651854182a681a6a184a4618651a184a1658165a1528651) = box8145_11_gram8_run0 :=
  box8145_11_gram8_run0_eq

private def box8145_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram8_run0 0 0 4 5 (56993242687488) false).map Grid.toRows)
private def box8145_11_gram8_left : Option (Grid 12) := box8145_11_gram8_leftRows.map Grid.ofRows
private theorem box8145_11_gram8_left_eq : splitChild? row8145Orientation.signs box8145_11_gram8_run0 0 0 4 5 (56993242687488) false = box8145_11_gram8_left := by decide +kernel

private def box8145_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram8_run0 0 0 4 5 (56993242687488) true).map Grid.toRows)
private def box8145_11_gram8_right : Option (Grid 12) := box8145_11_gram8_rightRows.map Grid.ofRows
private theorem box8145_11_gram8_right_eq : splitChild? row8145Orientation.signs box8145_11_gram8_run0 0 0 4 5 (56993242687488) true = box8145_11_gram8_right := by decide +kernel

private def box8145_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram8_left.bind (run row8145Orientation.signs 15 0x51a6a18686a5a184618485618651854185a681a6a48686a5615486518541))).map Grid.toRows)
private def box8145_11_gram9_run0 : Option (Grid 12) := box8145_11_gram9_run0Rows.map Grid.ofRows
private theorem box8145_11_gram9_run0_eq : (box8145_11_gram8_left.bind (run row8145Orientation.signs 15 0x51a6a18686a5a184618485618651854185a681a6a48686a5615486518541)) = box8145_11_gram9_run0 := by decide +kernel

private theorem box8145_11_gram9_run : box8145_11_gram8_left.bind (run row8145Orientation.signs 15 0x51a6a18686a5a184618485618651854185a681a6a48686a5615486518541) = box8145_11_gram9_run0 :=
  box8145_11_gram9_run0_eq

def box8145_11_gram9 : Tree 12 := .close 15 0x51a6a18686a5a184618485618651854185a681a6a48686a5615486518541
private theorem box8145_11_gram9_checked : box8145_11_gram9.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box8145_11_gram9_run (by decide +kernel)

private def box8145_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram8_right.bind (run row8145Orientation.signs 8 0x91a8a19881a6a1659154615491426541))).map Grid.toRows)
private def box8145_11_gram10_run0 : Option (Grid 12) := box8145_11_gram10_run0Rows.map Grid.ofRows
private theorem box8145_11_gram10_run0_eq : (box8145_11_gram8_right.bind (run row8145Orientation.signs 8 0x91a8a19881a6a1659154615491426541)) = box8145_11_gram10_run0 := by decide +kernel

private theorem box8145_11_gram10_run : box8145_11_gram8_right.bind (run row8145Orientation.signs 8 0x91a8a19881a6a1659154615491426541) = box8145_11_gram10_run0 :=
  box8145_11_gram10_run0_eq

def box8145_11_gram10 : Tree 12 := .close 8 0x91a8a19881a6a1659154615491426541
private theorem box8145_11_gram10_checked : box8145_11_gram10.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box8145_11_gram10_run (by decide +kernel)

def box8145_11_gram8 : Tree 12 := .split 17 0x81a6a18421848254a4618651854182a681a6a184a4618651a184a1658165a1528651 4 5 (56993242687488) box8145_11_gram9 box8145_11_gram10
private theorem box8145_11_gram8_checked : box8145_11_gram8.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box8145_11_gram8_run box8145_11_gram8_left_eq box8145_11_gram8_right_eq box8145_11_gram9_checked box8145_11_gram10_checked

private theorem box8145_11_gram11_run : box8145_11_gram7_right.bind (run row8145Orientation.signs 0 0x0) = box8145_11_gram7_right :=
  run_from_zero row8145Orientation.signs 0 box8145_11_gram7_right

private def box8145_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram7_right 0 0 4 5 (56993242687488) false).map Grid.toRows)
private def box8145_11_gram11_left : Option (Grid 12) := box8145_11_gram11_leftRows.map Grid.ofRows
private theorem box8145_11_gram11_left_eq : splitChild? row8145Orientation.signs box8145_11_gram7_right 0 0 4 5 (56993242687488) false = box8145_11_gram11_left := by decide +kernel

private def box8145_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram7_right 0 0 4 5 (56993242687488) true).map Grid.toRows)
private def box8145_11_gram11_right : Option (Grid 12) := box8145_11_gram11_rightRows.map Grid.ofRows
private theorem box8145_11_gram11_right_eq : splitChild? row8145Orientation.signs box8145_11_gram7_right 0 0 4 5 (56993242687488) true = box8145_11_gram11_right := by decide +kernel

private def box8145_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram11_left.bind (run row8145Orientation.signs 32 0xa3b8a39893b7a397b387b385b35497a39382a362834285416341932163215321432121303210b59893b7b387a38782a52184935443828152834285418241532143212130321082a581652184854182412130321086a582a581652184865482545342854121304310321086a58165218486548254854186a582a581658654854181658654854186b9816596548654925491548541))).map Grid.toRows)
private def box8145_11_gram12_run0 : Option (Grid 12) := box8145_11_gram12_run0Rows.map Grid.ofRows
private theorem box8145_11_gram12_run0_eq : (box8145_11_gram11_left.bind (run row8145Orientation.signs 32 0xa3b8a39893b7a397b387b385b35497a39382a362834285416341932163215321432121303210b59893b7b387a38782a52184935443828152834285418241532143212130321082a581652184854182412130321086a582a581652184865482545342854121304310321086a58165218486548254854186a582a581658654854181658654854186b9816596548654925491548541)) = box8145_11_gram12_run0 := by decide +kernel

private def box8145_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram12_run0.bind (run row8145Orientation.signs 32 0xa3b8a39893b7a397b387b385b35497a39382a362834285416341932163215321432121303210b59893b7b387a38782a52184935443828152834285418241532143212130321082a5816521848541824121303210))).map Grid.toRows)
private def box8145_11_gram12_run32 : Option (Grid 12) := box8145_11_gram12_run32Rows.map Grid.ofRows
private theorem box8145_11_gram12_run32_eq : (box8145_11_gram12_run0.bind (run row8145Orientation.signs 32 0xa3b8a39893b7a397b387b385b35497a39382a362834285416341932163215321432121303210b59893b7b387a38782a52184935443828152834285418241532143212130321082a5816521848541824121303210)) = box8145_11_gram12_run32 := by decide +kernel

private def box8145_11_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram12_run32.bind (run row8145Orientation.signs 10 0xa3b8a39893b7a397b387b385b35497a39382a362))).map Grid.toRows)
private def box8145_11_gram12_run64 : Option (Grid 12) := box8145_11_gram12_run64Rows.map Grid.ofRows
private theorem box8145_11_gram12_run64_eq : (box8145_11_gram12_run32.bind (run row8145Orientation.signs 10 0xa3b8a39893b7a397b387b385b35497a39382a362)) = box8145_11_gram12_run64 := by decide +kernel

private theorem box8145_11_gram12_run : box8145_11_gram11_left.bind (run row8145Orientation.signs 74 0xa3b8a39893b7a397b387b385b35497a39382a362834285416341932163215321432121303210b59893b7b387a38782a52184935443828152834285418241532143212130321082a581652184854182412130321086a582a581652184865482545342854121304310321086a58165218486548254854186a582a581658654854181658654854186b9816596548654925491548541) = box8145_11_gram12_run64 :=
  run_from_eq row8145Orientation.signs 32 42 0xa3b8a39893b7a397b387b385b35497a39382a362834285416341932163215321432121303210b59893b7b387a38782a52184935443828152834285418241532143212130321082a581652184854182412130321086a582a581652184865482545342854121304310321086a58165218486548254854186a582a581658654854181658654854186b9816596548654925491548541 box8145_11_gram12_run0_eq (run_from_eq row8145Orientation.signs 32 10 0xa3b8a39893b7a397b387b385b35497a39382a362834285416341932163215321432121303210b59893b7b387a38782a52184935443828152834285418241532143212130321082a5816521848541824121303210 box8145_11_gram12_run32_eq (box8145_11_gram12_run64_eq))

def box8145_11_gram12 : Tree 12 := .close 74 0xa3b8a39893b7a397b387b385b35497a39382a362834285416341932163215321432121303210b59893b7b387a38782a52184935443828152834285418241532143212130321082a581652184854182412130321086a582a581652184865482545342854121304310321086a58165218486548254854186a582a581658654854181658654854186b9816596548654925491548541
private theorem box8145_11_gram12_checked : box8145_11_gram12.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box8145_11_gram12_run (by decide +kernel)

private def box8145_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram11_right.bind (run row8145Orientation.signs 22 0x107371a970a9a062a152a05290516051502121303210a18421848192829182a9a4b8b4659254915421545042))).map Grid.toRows)
private def box8145_11_gram13_run0 : Option (Grid 12) := box8145_11_gram13_run0Rows.map Grid.ofRows
private theorem box8145_11_gram13_run0_eq : (box8145_11_gram11_right.bind (run row8145Orientation.signs 22 0x107371a970a9a062a152a05290516051502121303210a18421848192829182a9a4b8b4659254915421545042)) = box8145_11_gram13_run0 := by decide +kernel

private theorem box8145_11_gram13_run : box8145_11_gram11_right.bind (run row8145Orientation.signs 22 0x107371a970a9a062a152a05290516051502121303210a18421848192829182a9a4b8b4659254915421545042) = box8145_11_gram13_run0 :=
  box8145_11_gram13_run0_eq

def box8145_11_gram13 : Tree 12 := .close 22 0x107371a970a9a062a152a05290516051502121303210a18421848192829182a9a4b8b4659254915421545042
private theorem box8145_11_gram13_checked : box8145_11_gram13.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box8145_11_gram13_run (by decide +kernel)

def box8145_11_gram11 : Tree 12 := .split 0 0x0 4 5 (56993242687488) box8145_11_gram12 box8145_11_gram13
private theorem box8145_11_gram11_checked : box8145_11_gram11.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box8145_11_gram11_run box8145_11_gram11_left_eq box8145_11_gram11_right_eq box8145_11_gram12_checked box8145_11_gram13_checked

def box8145_11_gram7 : Tree 12 := .split 3 0xa26581658654 1 5 (31681022599312) box8145_11_gram8 box8145_11_gram11
private theorem box8145_11_gram7_checked : box8145_11_gram7.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box8145_11_gram7_run box8145_11_gram7_left_eq box8145_11_gram7_right_eq box8145_11_gram8_checked box8145_11_gram11_checked

def box8145_11_gram5 : Tree 12 := .split 1 0x5341 5 6 (66913239196589) box8145_11_gram6 box8145_11_gram7
private theorem box8145_11_gram5_checked : box8145_11_gram5.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box8145_11_gram5_run box8145_11_gram5_left_eq box8145_11_gram5_right_eq box8145_11_gram6_checked box8145_11_gram7_checked

private def box8145_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram4_right.bind (run row8145Orientation.signs 32 0x4295921090a721849154a052914251429042504242519041703154215021402171302130321082a981a971a9a1842184915451429251703182a981a971a982a621a6a2658165a184825491542154a452a1528542546192516541a4b882a5b465a2658165516486549154215485426541))).map Grid.toRows)
private def box8145_11_gram14_run0 : Option (Grid 12) := box8145_11_gram14_run0Rows.map Grid.ofRows
private theorem box8145_11_gram14_run0_eq : (box8145_11_gram4_right.bind (run row8145Orientation.signs 32 0x4295921090a721849154a052914251429042504242519041703154215021402171302130321082a981a971a9a1842184915451429251703182a981a971a982a621a6a2658165a184825491542154a452a1528542546192516541a4b882a5b465a2658165516486549154215485426541)) = box8145_11_gram14_run0 := by decide +kernel

private def box8145_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram14_run0.bind (run row8145Orientation.signs 24 0x4295921090a721849154a052914251429042504242519041703154215021402171302130321082a981a971a9a1842184))).map Grid.toRows)
private def box8145_11_gram14_run32 : Option (Grid 12) := box8145_11_gram14_run32Rows.map Grid.ofRows
private theorem box8145_11_gram14_run32_eq : (box8145_11_gram14_run0.bind (run row8145Orientation.signs 24 0x4295921090a721849154a052914251429042504242519041703154215021402171302130321082a981a971a9a1842184)) = box8145_11_gram14_run32 := by decide +kernel

private theorem box8145_11_gram14_run : box8145_11_gram4_right.bind (run row8145Orientation.signs 56 0x4295921090a721849154a052914251429042504242519041703154215021402171302130321082a981a971a9a1842184915451429251703182a981a971a982a621a6a2658165a184825491542154a452a1528542546192516541a4b882a5b465a2658165516486549154215485426541) = box8145_11_gram14_run32 :=
  run_from_eq row8145Orientation.signs 32 24 0x4295921090a721849154a052914251429042504242519041703154215021402171302130321082a981a971a9a1842184915451429251703182a981a971a982a621a6a2658165a184825491542154a452a1528542546192516541a4b882a5b465a2658165516486549154215485426541 box8145_11_gram14_run0_eq (box8145_11_gram14_run32_eq)

def box8145_11_gram14 : Tree 12 := .close 56 0x4295921090a721849154a052914251429042504242519041703154215021402171302130321082a981a971a9a1842184915451429251703182a981a971a982a621a6a2658165a184825491542154a452a1528542546192516541a4b882a5b465a2658165516486549154215485426541
private theorem box8145_11_gram14_checked : box8145_11_gram14.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box8145_11_gram14_run (by decide +kernel)

def box8145_11_gram4 : Tree 12 := .split 1 0x5461 4 5 (88490514969879) box8145_11_gram5 box8145_11_gram14
private theorem box8145_11_gram4_checked : box8145_11_gram4.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box8145_11_gram4_run box8145_11_gram4_left_eq box8145_11_gram4_right_eq box8145_11_gram5_checked box8145_11_gram14_checked

def box8145_11_gram2 : Tree 12 := .split 3 0x82a5a2658165 1 5 (-3626995685167) box8145_11_gram3 box8145_11_gram4
private theorem box8145_11_gram2_checked : box8145_11_gram2.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box8145_11_gram2_run box8145_11_gram2_left_eq box8145_11_gram2_right_eq box8145_11_gram3_checked box8145_11_gram4_checked

private def box8145_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram1_right.bind (run row8145Orientation.signs 27 0x96b851a681b5a1848654b154546151a681b5a184654151a681b5a184b15481b5a195b194b18491645461654186b9a4b896a5b4655164))).map Grid.toRows)
private def box8145_11_gram15_run0 : Option (Grid 12) := box8145_11_gram15_run0Rows.map Grid.ofRows
private theorem box8145_11_gram15_run0_eq : (box8145_11_gram1_right.bind (run row8145Orientation.signs 27 0x96b851a681b5a1848654b154546151a681b5a184654151a681b5a184b15481b5a195b194b18491645461654186b9a4b896a5b4655164)) = box8145_11_gram15_run0 := by decide +kernel

private theorem box8145_11_gram15_run : box8145_11_gram1_right.bind (run row8145Orientation.signs 27 0x96b851a681b5a1848654b154546151a681b5a184654151a681b5a184b15481b5a195b194b18491645461654186b9a4b896a5b4655164) = box8145_11_gram15_run0 :=
  box8145_11_gram15_run0_eq

private def box8145_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram15_run0 0 0 5 6 (145318597722301) false).map Grid.toRows)
private def box8145_11_gram15_left : Option (Grid 12) := box8145_11_gram15_leftRows.map Grid.ofRows
private theorem box8145_11_gram15_left_eq : splitChild? row8145Orientation.signs box8145_11_gram15_run0 0 0 5 6 (145318597722301) false = box8145_11_gram15_left := by decide +kernel

private def box8145_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram15_run0 0 0 5 6 (145318597722301) true).map Grid.toRows)
private def box8145_11_gram15_right : Option (Grid 12) := box8145_11_gram15_rightRows.map Grid.ofRows
private theorem box8145_11_gram15_right_eq : splitChild? row8145Orientation.signs box8145_11_gram15_run0 0 0 5 6 (145318597722301) true = box8145_11_gram15_right := by decide +kernel

private def box8145_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram15_left.bind (run row8145Orientation.signs 18 0x61522130321051a621a661a5a284a152615282412130321082a642a651a621a5a265a184))).map Grid.toRows)
private def box8145_11_gram16_run0 : Option (Grid 12) := box8145_11_gram16_run0Rows.map Grid.ofRows
private theorem box8145_11_gram16_run0_eq : (box8145_11_gram15_left.bind (run row8145Orientation.signs 18 0x61522130321051a621a661a5a284a152615282412130321082a642a651a621a5a265a184)) = box8145_11_gram16_run0 := by decide +kernel

private theorem box8145_11_gram16_run : box8145_11_gram15_left.bind (run row8145Orientation.signs 18 0x61522130321051a621a661a5a284a152615282412130321082a642a651a621a5a265a184) = box8145_11_gram16_run0 :=
  box8145_11_gram16_run0_eq

def box8145_11_gram16 : Tree 12 := .close 18 0x61522130321051a621a661a5a284a152615282412130321082a642a651a621a5a265a184
private theorem box8145_11_gram16_checked : box8145_11_gram16.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box8145_11_gram16_run (by decide +kernel)

private def box8145_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram15_right.bind (run row8145Orientation.signs 1 0x9065))).map Grid.toRows)
private def box8145_11_gram17_run0 : Option (Grid 12) := box8145_11_gram17_run0Rows.map Grid.ofRows
private theorem box8145_11_gram17_run0_eq : (box8145_11_gram15_right.bind (run row8145Orientation.signs 1 0x9065)) = box8145_11_gram17_run0 := by decide +kernel

private theorem box8145_11_gram17_run : box8145_11_gram15_right.bind (run row8145Orientation.signs 1 0x9065) = box8145_11_gram17_run0 :=
  box8145_11_gram17_run0_eq

def box8145_11_gram17 : Tree 12 := .close 1 0x9065
private theorem box8145_11_gram17_checked : box8145_11_gram17.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box8145_11_gram17_run (by decide +kernel)

def box8145_11_gram15 : Tree 12 := .split 27 0x96b851a681b5a1848654b154546151a681b5a184654151a681b5a184b15481b5a195b194b18491645461654186b9a4b896a5b4655164 5 6 (145318597722301) box8145_11_gram16 box8145_11_gram17
private theorem box8145_11_gram15_checked : box8145_11_gram15.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box8145_11_gram15_run box8145_11_gram15_left_eq box8145_11_gram15_right_eq box8145_11_gram16_checked box8145_11_gram17_checked

def box8145_11_gram1 : Tree 12 := .split 0 0x0 5 6 (108330507988080) box8145_11_gram2 box8145_11_gram15
theorem box8145_11_gram1_checked : box8145_11_gram1.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box8145_11_gram1_run box8145_11_gram1_left_eq box8145_11_gram1_right_eq box8145_11_gram2_checked box8145_11_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
