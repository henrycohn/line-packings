module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_19_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram71_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75))).map Grid.toRows)
private def box30328_19_gram91_run0 : Option (Grid 12) := box30328_19_gram91_run0Rows.map Grid.ofRows
private theorem box30328_19_gram91_run0_eq : (box30328_19_gram71_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75)) = box30328_19_gram91_run0 := by decide +kernel

private theorem box30328_19_gram91_run : box30328_19_gram71_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75) = box30328_19_gram91_run0 :=
  box30328_19_gram91_run0_eq

private def box30328_19_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram91_run0 0 0 0 5 (92719166090920) false).map Grid.toRows)
private def box30328_19_gram91_left : Option (Grid 12) := box30328_19_gram91_leftRows.map Grid.ofRows
private theorem box30328_19_gram91_left_eq : splitChild? row30328Orientation.signs box30328_19_gram91_run0 0 0 0 5 (92719166090920) false = box30328_19_gram91_left := by decide +kernel

private def box30328_19_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram91_run0 0 0 0 5 (92719166090920) true).map Grid.toRows)
private def box30328_19_gram91_right : Option (Grid 12) := box30328_19_gram91_rightRows.map Grid.ofRows
private theorem box30328_19_gram91_right_eq : splitChild? row30328Orientation.signs box30328_19_gram91_run0 0 0 0 5 (92719166090920) true = box30328_19_gram91_right := by decide +kernel

private def box30328_19_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram91_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_19_gram92_run0 : Option (Grid 12) := box30328_19_gram92_run0Rows.map Grid.ofRows
private theorem box30328_19_gram92_run0_eq : (box30328_19_gram91_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_19_gram92_run0 := by decide +kernel

private theorem box30328_19_gram92_run : box30328_19_gram91_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_19_gram92_run0 :=
  box30328_19_gram92_run0_eq

private def box30328_19_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram92_run0 0 0 0 7 (138624396537688) false).map Grid.toRows)
private def box30328_19_gram92_left : Option (Grid 12) := box30328_19_gram92_leftRows.map Grid.ofRows
private theorem box30328_19_gram92_left_eq : splitChild? row30328Orientation.signs box30328_19_gram92_run0 0 0 0 7 (138624396537688) false = box30328_19_gram92_left := by decide +kernel

private def box30328_19_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram92_run0 0 0 0 7 (138624396537688) true).map Grid.toRows)
private def box30328_19_gram92_right : Option (Grid 12) := box30328_19_gram92_rightRows.map Grid.ofRows
private theorem box30328_19_gram92_right_eq : splitChild? row30328Orientation.signs box30328_19_gram92_run0 0 0 0 7 (138624396537688) true = box30328_19_gram92_right := by decide +kernel

private def box30328_19_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram92_left.bind (run row30328Orientation.signs 22 0xa1b753a771a5a372a07272a032707120a1b771a5a07272a0a1b7a07272a0712071a5a07272a0a07272a0a072))).map Grid.toRows)
private def box30328_19_gram93_run0 : Option (Grid 12) := box30328_19_gram93_run0Rows.map Grid.ofRows
private theorem box30328_19_gram93_run0_eq : (box30328_19_gram92_left.bind (run row30328Orientation.signs 22 0xa1b753a771a5a372a07272a032707120a1b771a5a07272a0a1b7a07272a0712071a5a07272a0a07272a0a072)) = box30328_19_gram93_run0 := by decide +kernel

private theorem box30328_19_gram93_run : box30328_19_gram92_left.bind (run row30328Orientation.signs 22 0xa1b753a771a5a372a07272a032707120a1b771a5a07272a0a1b7a07272a0712071a5a07272a0a07272a0a072) = box30328_19_gram93_run0 :=
  box30328_19_gram93_run0_eq

private def box30328_19_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram93_run0 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram93_left : Option (Grid 12) := box30328_19_gram93_leftRows.map Grid.ofRows
private theorem box30328_19_gram93_left_eq : splitChild? row30328Orientation.signs box30328_19_gram93_run0 0 0 5 7 (-143714477694947) false = box30328_19_gram93_left := by decide +kernel

private def box30328_19_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram93_run0 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram93_right : Option (Grid 12) := box30328_19_gram93_rightRows.map Grid.ofRows
private theorem box30328_19_gram93_right_eq : splitChild? row30328Orientation.signs box30328_19_gram93_run0 0 0 5 7 (-143714477694947) true = box30328_19_gram93_right := by decide +kernel

private def box30328_19_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram93_left.bind (run row30328Orientation.signs 28 0x71a55320a1b7a37272a032707120a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0ba75a07272a0))).map Grid.toRows)
private def box30328_19_gram94_run0 : Option (Grid 12) := box30328_19_gram94_run0Rows.map Grid.ofRows
private theorem box30328_19_gram94_run0_eq : (box30328_19_gram93_left.bind (run row30328Orientation.signs 28 0x71a55320a1b7a37272a032707120a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0ba75a07272a0)) = box30328_19_gram94_run0 := by decide +kernel

private theorem box30328_19_gram94_run : box30328_19_gram93_left.bind (run row30328Orientation.signs 28 0x71a55320a1b7a37272a032707120a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0ba75a07272a0) = box30328_19_gram94_run0 :=
  box30328_19_gram94_run0_eq

private def box30328_19_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram94_run0 0 0 0 5 (81242858479228) false).map Grid.toRows)
private def box30328_19_gram94_left : Option (Grid 12) := box30328_19_gram94_leftRows.map Grid.ofRows
private theorem box30328_19_gram94_left_eq : splitChild? row30328Orientation.signs box30328_19_gram94_run0 0 0 0 5 (81242858479228) false = box30328_19_gram94_left := by decide +kernel

private def box30328_19_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram94_run0 0 0 0 5 (81242858479228) true).map Grid.toRows)
private def box30328_19_gram94_right : Option (Grid 12) := box30328_19_gram94_rightRows.map Grid.ofRows
private theorem box30328_19_gram94_right_eq : splitChild? row30328Orientation.signs box30328_19_gram94_run0 0 0 0 5 (81242858479228) true = box30328_19_gram94_right := by decide +kernel

private def box30328_19_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram94_left.bind (run row30328Orientation.signs 15 0x70535370531031b7b3a5a37272a0a0b5b0737120312053b7b3a521505320))).map Grid.toRows)
private def box30328_19_gram95_run0 : Option (Grid 12) := box30328_19_gram95_run0Rows.map Grid.ofRows
private theorem box30328_19_gram95_run0_eq : (box30328_19_gram94_left.bind (run row30328Orientation.signs 15 0x70535370531031b7b3a5a37272a0a0b5b0737120312053b7b3a521505320)) = box30328_19_gram95_run0 := by decide +kernel

private theorem box30328_19_gram95_run : box30328_19_gram94_left.bind (run row30328Orientation.signs 15 0x70535370531031b7b3a5a37272a0a0b5b0737120312053b7b3a521505320) = box30328_19_gram95_run0 :=
  box30328_19_gram95_run0_eq

def box30328_19_gram95 : Tree 12 := .close 15 0x70535370531031b7b3a5a37272a0a0b5b0737120312053b7b3a521505320
private theorem box30328_19_gram95_checked : box30328_19_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram94_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram95_run (by decide +kernel)

private def box30328_19_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram94_right.bind (run row30328Orientation.signs 13 0x705353705320321053b731b7b3a5a37232707120312072102150))).map Grid.toRows)
private def box30328_19_gram96_run0 : Option (Grid 12) := box30328_19_gram96_run0Rows.map Grid.ofRows
private theorem box30328_19_gram96_run0_eq : (box30328_19_gram94_right.bind (run row30328Orientation.signs 13 0x705353705320321053b731b7b3a5a37232707120312072102150)) = box30328_19_gram96_run0 := by decide +kernel

private theorem box30328_19_gram96_run : box30328_19_gram94_right.bind (run row30328Orientation.signs 13 0x705353705320321053b731b7b3a5a37232707120312072102150) = box30328_19_gram96_run0 :=
  box30328_19_gram96_run0_eq

def box30328_19_gram96 : Tree 12 := .close 13 0x705353705320321053b731b7b3a5a37232707120312072102150
private theorem box30328_19_gram96_checked : box30328_19_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram94_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram96_run (by decide +kernel)

def box30328_19_gram94 : Tree 12 := .split 28 0x71a55320a1b7a37272a032707120a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0ba75a07272a0 0 5 (81242858479228) box30328_19_gram95 box30328_19_gram96
private theorem box30328_19_gram94_checked : box30328_19_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram93_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram94_run box30328_19_gram94_left_eq box30328_19_gram94_right_eq box30328_19_gram95_checked box30328_19_gram96_checked

private def box30328_19_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram93_right.bind (run row30328Orientation.signs 14 0x53705320321053b731b7b3a7b3a571a5ba75a37272a0327053203120))).map Grid.toRows)
private def box30328_19_gram97_run0 : Option (Grid 12) := box30328_19_gram97_run0Rows.map Grid.ofRows
private theorem box30328_19_gram97_run0_eq : (box30328_19_gram93_right.bind (run row30328Orientation.signs 14 0x53705320321053b731b7b3a7b3a571a5ba75a37272a0327053203120)) = box30328_19_gram97_run0 := by decide +kernel

private theorem box30328_19_gram97_run : box30328_19_gram93_right.bind (run row30328Orientation.signs 14 0x53705320321053b731b7b3a7b3a571a5ba75a37272a0327053203120) = box30328_19_gram97_run0 :=
  box30328_19_gram97_run0_eq

def box30328_19_gram97 : Tree 12 := .close 14 0x53705320321053b731b7b3a7b3a571a5ba75a37272a0327053203120
private theorem box30328_19_gram97_checked : box30328_19_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram93_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram97_run (by decide +kernel)

def box30328_19_gram93 : Tree 12 := .split 22 0xa1b753a771a5a372a07272a032707120a1b771a5a07272a0a1b7a07272a0712071a5a07272a0a07272a0a072 5 7 (-143714477694947) box30328_19_gram94 box30328_19_gram97
private theorem box30328_19_gram93_checked : box30328_19_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram92_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram93_run box30328_19_gram93_left_eq box30328_19_gram93_right_eq box30328_19_gram94_checked box30328_19_gram97_checked

private def box30328_19_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram92_right.bind (run row30328Orientation.signs 32 0x5320321053b7b3763276317671a56372a172617272607160762063207120612060736072a132762063b8b3a56073865065205320312063b8b3a5607380536572a372607272a0637032708650532063b853b7b3a58053a372a07272a032708650532053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a06372a07272a03270a073a0727230))).map Grid.toRows)
private def box30328_19_gram98_run0 : Option (Grid 12) := box30328_19_gram98_run0Rows.map Grid.ofRows
private theorem box30328_19_gram98_run0_eq : (box30328_19_gram92_right.bind (run row30328Orientation.signs 32 0x5320321053b7b3763276317671a56372a172617272607160762063207120612060736072a132762063b8b3a56073865065205320312063b8b3a5607380536572a372607272a0637032708650532063b853b7b3a58053a372a07272a032708650532053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a06372a07272a03270a073a0727230)) = box30328_19_gram98_run0 := by decide +kernel

private def box30328_19_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram98_run0.bind (run row30328Orientation.signs 32 0x5320321053b7b3763276317671a56372a172617272607160762063207120612060736072a132762063b8b3a56073865065205320312063b8b3a5607380536572a372607272a0637032708650532063b853b7))).map Grid.toRows)
private def box30328_19_gram98_run32 : Option (Grid 12) := box30328_19_gram98_run32Rows.map Grid.ofRows
private theorem box30328_19_gram98_run32_eq : (box30328_19_gram98_run0.bind (run row30328Orientation.signs 32 0x5320321053b7b3763276317671a56372a172617272607160762063207120612060736072a132762063b8b3a56073865065205320312063b8b3a5607380536572a372607272a0637032708650532063b853b7)) = box30328_19_gram98_run32 := by decide +kernel

private def box30328_19_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram98_run32.bind (run row30328Orientation.signs 9 0x5320321053b7b3763276317671a56372a172))).map Grid.toRows)
private def box30328_19_gram98_run64 : Option (Grid 12) := box30328_19_gram98_run64Rows.map Grid.ofRows
private theorem box30328_19_gram98_run64_eq : (box30328_19_gram98_run32.bind (run row30328Orientation.signs 9 0x5320321053b7b3763276317671a56372a172)) = box30328_19_gram98_run64 := by decide +kernel

private theorem box30328_19_gram98_run : box30328_19_gram92_right.bind (run row30328Orientation.signs 73 0x5320321053b7b3763276317671a56372a172617272607160762063207120612060736072a132762063b8b3a56073865065205320312063b8b3a5607380536572a372607272a0637032708650532063b853b7b3a58053a372a07272a032708650532053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a06372a07272a03270a073a0727230) = box30328_19_gram98_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x5320321053b7b3763276317671a56372a172617272607160762063207120612060736072a132762063b8b3a56073865065205320312063b8b3a5607380536572a372607272a0637032708650532063b853b7b3a58053a372a07272a032708650532053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a06372a07272a03270a073a0727230 box30328_19_gram98_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x5320321053b7b3763276317671a56372a172617272607160762063207120612060736072a132762063b8b3a56073865065205320312063b8b3a5607380536572a372607272a0637032708650532063b853b7 box30328_19_gram98_run32_eq (box30328_19_gram98_run64_eq))

def box30328_19_gram98 : Tree 12 := .close 73 0x5320321053b7b3763276317671a56372a172617272607160762063207120612060736072a132762063b8b3a56073865065205320312063b8b3a5607380536572a372607272a0637032708650532063b853b7b3a58053a372a07272a032708650532053b7b3a580536572a372a072607272a03270532053a7a372a07272a03270a07272a06372a07272a03270a073a0727230
private theorem box30328_19_gram98_checked : box30328_19_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram92_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram98_run (by decide +kernel)

def box30328_19_gram92 : Tree 12 := .split 1 0x2150 0 7 (138624396537688) box30328_19_gram93 box30328_19_gram98
private theorem box30328_19_gram92_checked : box30328_19_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram91_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram92_run box30328_19_gram92_left_eq box30328_19_gram92_right_eq box30328_19_gram93_checked box30328_19_gram98_checked

private def box30328_19_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram91_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_19_gram99_run0 : Option (Grid 12) := box30328_19_gram99_run0Rows.map Grid.ofRows
private theorem box30328_19_gram99_run0_eq : (box30328_19_gram91_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_19_gram99_run0 := by decide +kernel

private theorem box30328_19_gram99_run : box30328_19_gram91_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_19_gram99_run0 :=
  box30328_19_gram99_run0_eq

private def box30328_19_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram99_run0 0 0 0 7 (138624396537688) false).map Grid.toRows)
private def box30328_19_gram99_left : Option (Grid 12) := box30328_19_gram99_leftRows.map Grid.ofRows
private theorem box30328_19_gram99_left_eq : splitChild? row30328Orientation.signs box30328_19_gram99_run0 0 0 0 7 (138624396537688) false = box30328_19_gram99_left := by decide +kernel

private def box30328_19_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram99_run0 0 0 0 7 (138624396537688) true).map Grid.toRows)
private def box30328_19_gram99_right : Option (Grid 12) := box30328_19_gram99_rightRows.map Grid.ofRows
private theorem box30328_19_gram99_right_eq : splitChild? row30328Orientation.signs box30328_19_gram99_run0 0 0 0 7 (138624396537688) true = box30328_19_gram99_right := by decide +kernel

private def box30328_19_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram99_left.bind (run row30328Orientation.signs 7 0x6372a07272a0a1b7a07232707120))).map Grid.toRows)
private def box30328_19_gram100_run0 : Option (Grid 12) := box30328_19_gram100_run0Rows.map Grid.ofRows
private theorem box30328_19_gram100_run0_eq : (box30328_19_gram99_left.bind (run row30328Orientation.signs 7 0x6372a07272a0a1b7a07232707120)) = box30328_19_gram100_run0 := by decide +kernel

private theorem box30328_19_gram100_run : box30328_19_gram99_left.bind (run row30328Orientation.signs 7 0x6372a07272a0a1b7a07232707120) = box30328_19_gram100_run0 :=
  box30328_19_gram100_run0_eq

private def box30328_19_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram100_run0 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram100_left : Option (Grid 12) := box30328_19_gram100_leftRows.map Grid.ofRows
private theorem box30328_19_gram100_left_eq : splitChild? row30328Orientation.signs box30328_19_gram100_run0 0 0 5 7 (-143714477694947) false = box30328_19_gram100_left := by decide +kernel

private def box30328_19_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram100_run0 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram100_right : Option (Grid 12) := box30328_19_gram100_rightRows.map Grid.ofRows
private theorem box30328_19_gram100_right_eq : splitChild? row30328Orientation.signs box30328_19_gram100_run0 0 0 5 7 (-143714477694947) true = box30328_19_gram100_right := by decide +kernel

private def box30328_19_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram100_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_19_gram101_run0 : Option (Grid 12) := box30328_19_gram101_run0Rows.map Grid.ofRows
private theorem box30328_19_gram101_run0_eq : (box30328_19_gram100_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_19_gram101_run0 := by decide +kernel

private theorem box30328_19_gram101_run : box30328_19_gram100_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_19_gram101_run0 :=
  box30328_19_gram101_run0_eq

private def box30328_19_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram101_run0 0 0 0 5 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram101_left : Option (Grid 12) := box30328_19_gram101_leftRows.map Grid.ofRows
private theorem box30328_19_gram101_left_eq : splitChild? row30328Orientation.signs box30328_19_gram101_run0 0 0 0 5 (104195473702612) false = box30328_19_gram101_left := by decide +kernel

private def box30328_19_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram101_run0 0 0 0 5 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram101_right : Option (Grid 12) := box30328_19_gram101_rightRows.map Grid.ofRows
private theorem box30328_19_gram101_right_eq : splitChild? row30328Orientation.signs box30328_19_gram101_run0 0 0 0 5 (104195473702612) true = box30328_19_gram101_right := by decide +kernel

private def box30328_19_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram101_left.bind (run row30328Orientation.signs 24 0x705353705320321053b731b7b3a5a37253207210321053a771a5a175a372a172317232707120721071a5a1b771202150))).map Grid.toRows)
private def box30328_19_gram102_run0 : Option (Grid 12) := box30328_19_gram102_run0Rows.map Grid.ofRows
private theorem box30328_19_gram102_run0_eq : (box30328_19_gram101_left.bind (run row30328Orientation.signs 24 0x705353705320321053b731b7b3a5a37253207210321053a771a5a175a372a172317232707120721071a5a1b771202150)) = box30328_19_gram102_run0 := by decide +kernel

private theorem box30328_19_gram102_run : box30328_19_gram101_left.bind (run row30328Orientation.signs 24 0x705353705320321053b731b7b3a5a37253207210321053a771a5a175a372a172317232707120721071a5a1b771202150) = box30328_19_gram102_run0 :=
  box30328_19_gram102_run0_eq

def box30328_19_gram102 : Tree 12 := .close 24 0x705353705320321053b731b7b3a5a37253207210321053a771a5a175a372a172317232707120721071a5a1b771202150
private theorem box30328_19_gram102_checked : box30328_19_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram101_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram102_run (by decide +kernel)

private def box30328_19_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram101_right.bind (run row30328Orientation.signs 5 0x721071a5a1b771202150))).map Grid.toRows)
private def box30328_19_gram103_run0 : Option (Grid 12) := box30328_19_gram103_run0Rows.map Grid.ofRows
private theorem box30328_19_gram103_run0_eq : (box30328_19_gram101_right.bind (run row30328Orientation.signs 5 0x721071a5a1b771202150)) = box30328_19_gram103_run0 := by decide +kernel

private theorem box30328_19_gram103_run : box30328_19_gram101_right.bind (run row30328Orientation.signs 5 0x721071a5a1b771202150) = box30328_19_gram103_run0 :=
  box30328_19_gram103_run0_eq

private def box30328_19_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram103_run0 0 0 0 7 (127148088925996) false).map Grid.toRows)
private def box30328_19_gram103_left : Option (Grid 12) := box30328_19_gram103_leftRows.map Grid.ofRows
private theorem box30328_19_gram103_left_eq : splitChild? row30328Orientation.signs box30328_19_gram103_run0 0 0 0 7 (127148088925996) false = box30328_19_gram103_left := by decide +kernel

private def box30328_19_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram103_run0 0 0 0 7 (127148088925996) true).map Grid.toRows)
private def box30328_19_gram103_right : Option (Grid 12) := box30328_19_gram103_rightRows.map Grid.ofRows
private theorem box30328_19_gram103_right_eq : splitChild? row30328Orientation.signs box30328_19_gram103_run0 0 0 0 7 (127148088925996) true = box30328_19_gram103_right := by decide +kernel

private def box30328_19_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram103_left.bind (run row30328Orientation.signs 7 0xa570a075a0727251715071207210))).map Grid.toRows)
private def box30328_19_gram104_run0 : Option (Grid 12) := box30328_19_gram104_run0Rows.map Grid.ofRows
private theorem box30328_19_gram104_run0_eq : (box30328_19_gram103_left.bind (run row30328Orientation.signs 7 0xa570a075a0727251715071207210)) = box30328_19_gram104_run0 := by decide +kernel

private theorem box30328_19_gram104_run : box30328_19_gram103_left.bind (run row30328Orientation.signs 7 0xa570a075a0727251715071207210) = box30328_19_gram104_run0 :=
  box30328_19_gram104_run0_eq

def box30328_19_gram104 : Tree 12 := .close 7 0xa570a075a0727251715071207210
private theorem box30328_19_gram104_checked : box30328_19_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram103_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram104_run (by decide +kernel)

private def box30328_19_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram103_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b265658386536372653272a063705320321063b853b731b7b3a5b1a571a5a175a372a07272a086505320712053a7a07380736572a372a072607232707230))).map Grid.toRows)
private def box30328_19_gram105_run0 : Option (Grid 12) := box30328_19_gram105_run0Rows.map Grid.ofRows
private theorem box30328_19_gram105_run0_eq : (box30328_19_gram103_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b265658386536372653272a063705320321063b853b731b7b3a5b1a571a5a175a372a07272a086505320712053a7a07380736572a372a072607232707230)) = box30328_19_gram105_run0 := by decide +kernel

private def box30328_19_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram105_run0.bind (run row30328Orientation.signs 3 0x327676b572b5))).map Grid.toRows)
private def box30328_19_gram105_run32 : Option (Grid 12) := box30328_19_gram105_run32Rows.map Grid.ofRows
private theorem box30328_19_gram105_run32_eq : (box30328_19_gram105_run0.bind (run row30328Orientation.signs 3 0x327676b572b5)) = box30328_19_gram105_run32 := by decide +kernel

private theorem box30328_19_gram105_run : box30328_19_gram103_right.bind (run row30328Orientation.signs 35 0x327676b572b56385b265658386536372653272a063705320321063b853b731b7b3a5b1a571a5a175a372a07272a086505320712053a7a07380736572a372a072607232707230) = box30328_19_gram105_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x327676b572b56385b265658386536372653272a063705320321063b853b731b7b3a5b1a571a5a175a372a07272a086505320712053a7a07380736572a372a072607232707230 box30328_19_gram105_run0_eq (box30328_19_gram105_run32_eq)

def box30328_19_gram105 : Tree 12 := .close 35 0x327676b572b56385b265658386536372653272a063705320321063b853b731b7b3a5b1a571a5a175a372a07272a086505320712053a7a07380736572a372a072607232707230
private theorem box30328_19_gram105_checked : box30328_19_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram103_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram105_run (by decide +kernel)

def box30328_19_gram103 : Tree 12 := .split 5 0x721071a5a1b771202150 0 7 (127148088925996) box30328_19_gram104 box30328_19_gram105
private theorem box30328_19_gram103_checked : box30328_19_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram101_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram103_run box30328_19_gram103_left_eq box30328_19_gram103_right_eq box30328_19_gram104_checked box30328_19_gram105_checked

def box30328_19_gram101 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (104195473702612) box30328_19_gram102 box30328_19_gram103
private theorem box30328_19_gram101_checked : box30328_19_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram100_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram101_run box30328_19_gram101_left_eq box30328_19_gram101_right_eq box30328_19_gram102_checked box30328_19_gram103_checked

private def box30328_19_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram100_right.bind (run row30328Orientation.signs 22 0x705353705320321053b731b7b3a5b1a5a175a37232705320721053a771a5a3723270a1b7b3a771a5ba7572a0))).map Grid.toRows)
private def box30328_19_gram106_run0 : Option (Grid 12) := box30328_19_gram106_run0Rows.map Grid.ofRows
private theorem box30328_19_gram106_run0_eq : (box30328_19_gram100_right.bind (run row30328Orientation.signs 22 0x705353705320321053b731b7b3a5b1a5a175a37232705320721053a771a5a3723270a1b7b3a771a5ba7572a0)) = box30328_19_gram106_run0 := by decide +kernel

private theorem box30328_19_gram106_run : box30328_19_gram100_right.bind (run row30328Orientation.signs 22 0x705353705320321053b731b7b3a5b1a5a175a37232705320721053a771a5a3723270a1b7b3a771a5ba7572a0) = box30328_19_gram106_run0 :=
  box30328_19_gram106_run0_eq

def box30328_19_gram106 : Tree 12 := .close 22 0x705353705320321053b731b7b3a5b1a5a175a37232705320721053a771a5a3723270a1b7b3a771a5ba7572a0
private theorem box30328_19_gram106_checked : box30328_19_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram100_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram106_run (by decide +kernel)

def box30328_19_gram100 : Tree 12 := .split 7 0x6372a07272a0a1b7a07232707120 5 7 (-143714477694947) box30328_19_gram101 box30328_19_gram106
private theorem box30328_19_gram100_checked : box30328_19_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram99_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram100_run box30328_19_gram100_left_eq box30328_19_gram100_right_eq box30328_19_gram101_checked box30328_19_gram106_checked

private def box30328_19_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram99_right.bind (run row30328Orientation.signs 32 0x53a7a372a072607272a0a07272a0a07272a0a07272a0a07272a0a07272a06572a07272a03270a07272a0a07272a0a07272a06372a07272a0a0738073a07232707230))).map Grid.toRows)
private def box30328_19_gram107_run0 : Option (Grid 12) := box30328_19_gram107_run0Rows.map Grid.ofRows
private theorem box30328_19_gram107_run0_eq : (box30328_19_gram99_right.bind (run row30328Orientation.signs 32 0x53a7a372a072607272a0a07272a0a07272a0a07272a0a07272a0a07272a06572a07272a03270a07272a0a07272a0a07272a06372a07272a0a0738073a07232707230)) = box30328_19_gram107_run0 := by decide +kernel

private def box30328_19_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram107_run0.bind (run row30328Orientation.signs 1 0x53a7))).map Grid.toRows)
private def box30328_19_gram107_run32 : Option (Grid 12) := box30328_19_gram107_run32Rows.map Grid.ofRows
private theorem box30328_19_gram107_run32_eq : (box30328_19_gram107_run0.bind (run row30328Orientation.signs 1 0x53a7)) = box30328_19_gram107_run32 := by decide +kernel

private theorem box30328_19_gram107_run : box30328_19_gram99_right.bind (run row30328Orientation.signs 33 0x53a7a372a072607272a0a07272a0a07272a0a07272a0a07272a0a07272a06572a07272a03270a07272a0a07272a0a07272a06372a07272a0a0738073a07232707230) = box30328_19_gram107_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x53a7a372a072607272a0a07272a0a07272a0a07272a0a07272a0a07272a06572a07272a03270a07272a0a07272a0a07272a06372a07272a0a0738073a07232707230 box30328_19_gram107_run0_eq (box30328_19_gram107_run32_eq)

private def box30328_19_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram107_run32 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram107_left : Option (Grid 12) := box30328_19_gram107_leftRows.map Grid.ofRows
private theorem box30328_19_gram107_left_eq : splitChild? row30328Orientation.signs box30328_19_gram107_run32 0 0 5 7 (-143714477694947) false = box30328_19_gram107_left := by decide +kernel

private def box30328_19_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram107_run32 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram107_right : Option (Grid 12) := box30328_19_gram107_rightRows.map Grid.ofRows
private theorem box30328_19_gram107_right_eq : splitChild? row30328Orientation.signs box30328_19_gram107_run32 0 0 5 7 (-143714477694947) true = box30328_19_gram107_right := by decide +kernel

private def box30328_19_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram107_left.bind (run row30328Orientation.signs 32 0x70636372607270623270726076206320607363b88652b3a08250823082b68053a072b052637086505320b21053b7b073b3a260523270b2a7b0a7ba756572a37272a03270))).map Grid.toRows)
private def box30328_19_gram108_run0 : Option (Grid 12) := box30328_19_gram108_run0Rows.map Grid.ofRows
private theorem box30328_19_gram108_run0_eq : (box30328_19_gram107_left.bind (run row30328Orientation.signs 32 0x70636372607270623270726076206320607363b88652b3a08250823082b68053a072b052637086505320b21053b7b073b3a260523270b2a7b0a7ba756572a37272a03270)) = box30328_19_gram108_run0 := by decide +kernel

private def box30328_19_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram108_run0.bind (run row30328Orientation.signs 2 0x70636372))).map Grid.toRows)
private def box30328_19_gram108_run32 : Option (Grid 12) := box30328_19_gram108_run32Rows.map Grid.ofRows
private theorem box30328_19_gram108_run32_eq : (box30328_19_gram108_run0.bind (run row30328Orientation.signs 2 0x70636372)) = box30328_19_gram108_run32 := by decide +kernel

private theorem box30328_19_gram108_run : box30328_19_gram107_left.bind (run row30328Orientation.signs 34 0x70636372607270623270726076206320607363b88652b3a08250823082b68053a072b052637086505320b21053b7b073b3a260523270b2a7b0a7ba756572a37272a03270) = box30328_19_gram108_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x70636372607270623270726076206320607363b88652b3a08250823082b68053a072b052637086505320b21053b7b073b3a260523270b2a7b0a7ba756572a37272a03270 box30328_19_gram108_run0_eq (box30328_19_gram108_run32_eq)

def box30328_19_gram108 : Tree 12 := .close 34 0x70636372607270623270726076206320607363b88652b3a08250823082b68053a072b052637086505320b21053b7b073b3a260523270b2a7b0a7ba756572a37272a03270
private theorem box30328_19_gram108_checked : box30328_19_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram107_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram108_run (by decide +kernel)

private def box30328_19_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram107_right.bind (run row30328Orientation.signs 17 0x7632321063b8b3a58653315263b8a3b753b765a7b3a7b3a5ba756370327086505320))).map Grid.toRows)
private def box30328_19_gram109_run0 : Option (Grid 12) := box30328_19_gram109_run0Rows.map Grid.ofRows
private theorem box30328_19_gram109_run0_eq : (box30328_19_gram107_right.bind (run row30328Orientation.signs 17 0x7632321063b8b3a58653315263b8a3b753b765a7b3a7b3a5ba756370327086505320)) = box30328_19_gram109_run0 := by decide +kernel

private theorem box30328_19_gram109_run : box30328_19_gram107_right.bind (run row30328Orientation.signs 17 0x7632321063b8b3a58653315263b8a3b753b765a7b3a7b3a5ba756370327086505320) = box30328_19_gram109_run0 :=
  box30328_19_gram109_run0_eq

def box30328_19_gram109 : Tree 12 := .close 17 0x7632321063b8b3a58653315263b8a3b753b765a7b3a7b3a5ba756370327086505320
private theorem box30328_19_gram109_checked : box30328_19_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram107_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram109_run (by decide +kernel)

def box30328_19_gram107 : Tree 12 := .split 33 0x53a7a372a072607272a0a07272a0a07272a0a07272a0a07272a0a07272a06572a07272a03270a07272a0a07272a0a07272a06372a07272a0a0738073a07232707230 5 7 (-143714477694947) box30328_19_gram108 box30328_19_gram109
private theorem box30328_19_gram107_checked : box30328_19_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram99_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram107_run box30328_19_gram107_left_eq box30328_19_gram107_right_eq box30328_19_gram108_checked box30328_19_gram109_checked

def box30328_19_gram99 : Tree 12 := .split 2 0x31202150 0 7 (138624396537688) box30328_19_gram100 box30328_19_gram107
private theorem box30328_19_gram99_checked : box30328_19_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram91_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram99_run box30328_19_gram99_left_eq box30328_19_gram99_right_eq box30328_19_gram100_checked box30328_19_gram107_checked

def box30328_19_gram91 : Tree 12 := .split 3 0x65a7a1b5ba75 0 5 (92719166090920) box30328_19_gram92 box30328_19_gram99
theorem box30328_19_gram91_checked : box30328_19_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram71_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram91_run box30328_19_gram91_left_eq box30328_19_gram91_right_eq box30328_19_gram92_checked box30328_19_gram99_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
