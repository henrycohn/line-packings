module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_18_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram312_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_18_gram328_run0 : Option (Grid 12) := box30328_18_gram328_run0Rows.map Grid.ofRows
private theorem box30328_18_gram328_run0_eq : (box30328_18_gram312_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_18_gram328_run0 := by decide +kernel

private theorem box30328_18_gram328_run : box30328_18_gram312_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_18_gram328_run0 :=
  box30328_18_gram328_run0_eq

private def box30328_18_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram328_run0 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram328_left : Option (Grid 12) := box30328_18_gram328_leftRows.map Grid.ofRows
private theorem box30328_18_gram328_left_eq : splitChild? row30328Orientation.signs box30328_18_gram328_run0 0 0 5 7 (-143175304169175) false = box30328_18_gram328_left := by decide +kernel

private def box30328_18_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram328_run0 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram328_right : Option (Grid 12) := box30328_18_gram328_rightRows.map Grid.ofRows
private theorem box30328_18_gram328_right_eq : splitChild? row30328Orientation.signs box30328_18_gram328_run0 0 0 5 7 (-143175304169175) true = box30328_18_gram328_right := by decide +kernel

private def box30328_18_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram328_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram329_run0 : Option (Grid 12) := box30328_18_gram329_run0Rows.map Grid.ofRows
private theorem box30328_18_gram329_run0_eq : (box30328_18_gram328_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram329_run0 := by decide +kernel

private theorem box30328_18_gram329_run : box30328_18_gram328_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram329_run0 :=
  box30328_18_gram329_run0_eq

def box30328_18_gram329 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram329_checked : box30328_18_gram329.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram328_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram329_run (by decide +kernel)

private def box30328_18_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram328_right.bind (run row30328Orientation.signs 21 0x63706072a2b572b56372b2a072a03270a8b7b3a7a2b572b5a0b5b0a587b0b2a0b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_18_gram330_run0 : Option (Grid 12) := box30328_18_gram330_run0Rows.map Grid.ofRows
private theorem box30328_18_gram330_run0_eq : (box30328_18_gram328_right.bind (run row30328Orientation.signs 21 0x63706072a2b572b56372b2a072a03270a8b7b3a7a2b572b5a0b5b0a587b0b2a0b0a7a0b5b0a5ba75b075)) = box30328_18_gram330_run0 := by decide +kernel

private theorem box30328_18_gram330_run : box30328_18_gram328_right.bind (run row30328Orientation.signs 21 0x63706072a2b572b56372b2a072a03270a8b7b3a7a2b572b5a0b5b0a587b0b2a0b0a7a0b5b0a5ba75b075) = box30328_18_gram330_run0 :=
  box30328_18_gram330_run0_eq

private def box30328_18_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram330_run0 0 0 0 5 (195798766917345) false).map Grid.toRows)
private def box30328_18_gram330_left : Option (Grid 12) := box30328_18_gram330_leftRows.map Grid.ofRows
private theorem box30328_18_gram330_left_eq : splitChild? row30328Orientation.signs box30328_18_gram330_run0 0 0 0 5 (195798766917345) false = box30328_18_gram330_left := by decide +kernel

private def box30328_18_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram330_run0 0 0 0 5 (195798766917345) true).map Grid.toRows)
private def box30328_18_gram330_right : Option (Grid 12) := box30328_18_gram330_rightRows.map Grid.ofRows
private theorem box30328_18_gram330_right_eq : splitChild? row30328Orientation.signs box30328_18_gram330_run0 0 0 0 5 (195798766917345) true = box30328_18_gram330_right := by decide +kernel

private def box30328_18_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram330_left.bind (run row30328Orientation.signs 26 0xb2a063b8b376a2b5a0b5807331726072b05287b0b2a072a086703270a2b5a0b571a5b0a58073b05287b0a1b0b2a0a0b5b0522150))).map Grid.toRows)
private def box30328_18_gram331_run0 : Option (Grid 12) := box30328_18_gram331_run0Rows.map Grid.ofRows
private theorem box30328_18_gram331_run0_eq : (box30328_18_gram330_left.bind (run row30328Orientation.signs 26 0xb2a063b8b376a2b5a0b5807331726072b05287b0b2a072a086703270a2b5a0b571a5b0a58073b05287b0a1b0b2a0a0b5b0522150)) = box30328_18_gram331_run0 := by decide +kernel

private theorem box30328_18_gram331_run : box30328_18_gram330_left.bind (run row30328Orientation.signs 26 0xb2a063b8b376a2b5a0b5807331726072b05287b0b2a072a086703270a2b5a0b571a5b0a58073b05287b0a1b0b2a0a0b5b0522150) = box30328_18_gram331_run0 :=
  box30328_18_gram331_run0_eq

private def box30328_18_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram331_run0 0 0 0 7 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram331_left : Option (Grid 12) := box30328_18_gram331_leftRows.map Grid.ofRows
private theorem box30328_18_gram331_left_eq : splitChild? row30328Orientation.signs box30328_18_gram331_run0 0 0 0 7 (103808708221115) false = box30328_18_gram331_left := by decide +kernel

private def box30328_18_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram331_run0 0 0 0 7 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram331_right : Option (Grid 12) := box30328_18_gram331_rightRows.map Grid.ofRows
private theorem box30328_18_gram331_right_eq : splitChild? row30328Orientation.signs box30328_18_gram331_run0 0 0 0 7 (103808708221115) true = box30328_18_gram331_right := by decide +kernel

private def box30328_18_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram331_left.bind (run row30328Orientation.signs 32 0x70868076768586758765807360738763876287326532873063b882b6b3a58673807387538253a372805282a0b3105310321063b882b6b1a586736370317071306520b31063b8b376a8533172607272a086706370537032707130))).map Grid.toRows)
private def box30328_18_gram332_run0 : Option (Grid 12) := box30328_18_gram332_run0Rows.map Grid.ofRows
private theorem box30328_18_gram332_run0_eq : (box30328_18_gram331_left.bind (run row30328Orientation.signs 32 0x70868076768586758765807360738763876287326532873063b882b6b3a58673807387538253a372805282a0b3105310321063b882b6b1a586736370317071306520b31063b8b376a8533172607272a086706370537032707130)) = box30328_18_gram332_run0 := by decide +kernel

private def box30328_18_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram332_run0.bind (run row30328Orientation.signs 13 0x70868076768586758765807360738763876287326532873063b8))).map Grid.toRows)
private def box30328_18_gram332_run32 : Option (Grid 12) := box30328_18_gram332_run32Rows.map Grid.ofRows
private theorem box30328_18_gram332_run32_eq : (box30328_18_gram332_run0.bind (run row30328Orientation.signs 13 0x70868076768586758765807360738763876287326532873063b8)) = box30328_18_gram332_run32 := by decide +kernel

private theorem box30328_18_gram332_run : box30328_18_gram331_left.bind (run row30328Orientation.signs 45 0x70868076768586758765807360738763876287326532873063b882b6b3a58673807387538253a372805282a0b3105310321063b882b6b1a586736370317071306520b31063b8b376a8533172607272a086706370537032707130) = box30328_18_gram332_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x70868076768586758765807360738763876287326532873063b882b6b3a58673807387538253a372805282a0b3105310321063b882b6b1a586736370317071306520b31063b8b376a8533172607272a086706370537032707130 box30328_18_gram332_run0_eq (box30328_18_gram332_run32_eq)

def box30328_18_gram332 : Tree 12 := .close 45 0x70868076768586758765807360738763876287326532873063b882b6b3a58673807387538253a372805282a0b3105310321063b882b6b1a586736370317071306520b31063b8b376a8533172607272a086706370537032707130
private theorem box30328_18_gram332_checked : box30328_18_gram332.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram331_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram332_run (by decide +kernel)

private def box30328_18_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram331_right.bind (run row30328Orientation.signs 32 0x852082b68673807382538762805282a072a032a0531063b8a8b782b6a2b5a0b58073a853a372b05287b0b2a072a032a08670a370637031707130b310b0a5a07380733172607287b05370327072507130))).map Grid.toRows)
private def box30328_18_gram333_run0 : Option (Grid 12) := box30328_18_gram333_run0Rows.map Grid.ofRows
private theorem box30328_18_gram333_run0_eq : (box30328_18_gram331_right.bind (run row30328Orientation.signs 32 0x852082b68673807382538762805282a072a032a0531063b8a8b782b6a2b5a0b58073a853a372b05287b0b2a072a032a08670a370637031707130b310b0a5a07380733172607287b05370327072507130)) = box30328_18_gram333_run0 := by decide +kernel

private def box30328_18_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram333_run0.bind (run row30328Orientation.signs 8 0x852082b68673807382538762805282a0))).map Grid.toRows)
private def box30328_18_gram333_run32 : Option (Grid 12) := box30328_18_gram333_run32Rows.map Grid.ofRows
private theorem box30328_18_gram333_run32_eq : (box30328_18_gram333_run0.bind (run row30328Orientation.signs 8 0x852082b68673807382538762805282a0)) = box30328_18_gram333_run32 := by decide +kernel

private theorem box30328_18_gram333_run : box30328_18_gram331_right.bind (run row30328Orientation.signs 40 0x852082b68673807382538762805282a072a032a0531063b8a8b782b6a2b5a0b58073a853a372b05287b0b2a072a032a08670a370637031707130b310b0a5a07380733172607287b05370327072507130) = box30328_18_gram333_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x852082b68673807382538762805282a072a032a0531063b8a8b782b6a2b5a0b58073a853a372b05287b0b2a072a032a08670a370637031707130b310b0a5a07380733172607287b05370327072507130 box30328_18_gram333_run0_eq (box30328_18_gram333_run32_eq)

def box30328_18_gram333 : Tree 12 := .close 40 0x852082b68673807382538762805282a072a032a0531063b8a8b782b6a2b5a0b58073a853a372b05287b0b2a072a032a08670a370637031707130b310b0a5a07380733172607287b05370327072507130
private theorem box30328_18_gram333_checked : box30328_18_gram333.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram331_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram333_run (by decide +kernel)

def box30328_18_gram331 : Tree 12 := .split 26 0xb2a063b8b376a2b5a0b5807331726072b05287b0b2a072a086703270a2b5a0b571a5b0a58073b05287b0a1b0b2a0a0b5b0522150 0 7 (103808708221115) box30328_18_gram332 box30328_18_gram333
private theorem box30328_18_gram331_checked : box30328_18_gram331.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram330_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram331_run box30328_18_gram331_left_eq box30328_18_gram331_right_eq box30328_18_gram332_checked box30328_18_gram333_checked

private def box30328_18_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram330_right.bind (run row30328Orientation.signs 32 0xa850a8208520a8b782b68073805287b082a08670873082b6a2b5b0a586738073805287b0b2a082a063b882b6b376a2b5a0b5b0a58073a853a372b052805287b0b2a082a08670531063b8a8b782b6b376a2b5a0b5b0a5867380733172b05287b0b2a0637063b8b0a7b376a0b571a5b0a58675b075a075a8536072a152537032707250715021506520))).map Grid.toRows)
private def box30328_18_gram334_run0 : Option (Grid 12) := box30328_18_gram334_run0Rows.map Grid.ofRows
private theorem box30328_18_gram334_run0_eq : (box30328_18_gram330_right.bind (run row30328Orientation.signs 32 0xa850a8208520a8b782b68073805287b082a08670873082b6a2b5b0a586738073805287b0b2a082a063b882b6b376a2b5a0b5b0a58073a853a372b052805287b0b2a082a08670531063b8a8b782b6b376a2b5a0b5b0a5867380733172b05287b0b2a0637063b8b0a7b376a0b571a5b0a58675b075a075a8536072a152537032707250715021506520)) = box30328_18_gram334_run0 := by decide +kernel

private def box30328_18_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram334_run0.bind (run row30328Orientation.signs 32 0xa850a8208520a8b782b68073805287b082a08670873082b6a2b5b0a586738073805287b0b2a082a063b882b6b376a2b5a0b5b0a58073a853a372b052805287b0b2a082a086705310))).map Grid.toRows)
private def box30328_18_gram334_run32 : Option (Grid 12) := box30328_18_gram334_run32Rows.map Grid.ofRows
private theorem box30328_18_gram334_run32_eq : (box30328_18_gram334_run0.bind (run row30328Orientation.signs 32 0xa850a8208520a8b782b68073805287b082a08670873082b6a2b5b0a586738073805287b0b2a082a063b882b6b376a2b5a0b5b0a58073a853a372b052805287b0b2a082a086705310)) = box30328_18_gram334_run32 := by decide +kernel

private def box30328_18_gram334_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram334_run32.bind (run row30328Orientation.signs 4 0xa850a8208520a8b7))).map Grid.toRows)
private def box30328_18_gram334_run64 : Option (Grid 12) := box30328_18_gram334_run64Rows.map Grid.ofRows
private theorem box30328_18_gram334_run64_eq : (box30328_18_gram334_run32.bind (run row30328Orientation.signs 4 0xa850a8208520a8b7)) = box30328_18_gram334_run64 := by decide +kernel

private theorem box30328_18_gram334_run : box30328_18_gram330_right.bind (run row30328Orientation.signs 68 0xa850a8208520a8b782b68073805287b082a08670873082b6a2b5b0a586738073805287b0b2a082a063b882b6b376a2b5a0b5b0a58073a853a372b052805287b0b2a082a08670531063b8a8b782b6b376a2b5a0b5b0a5867380733172b05287b0b2a0637063b8b0a7b376a0b571a5b0a58675b075a075a8536072a152537032707250715021506520) = box30328_18_gram334_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0xa850a8208520a8b782b68073805287b082a08670873082b6a2b5b0a586738073805287b0b2a082a063b882b6b376a2b5a0b5b0a58073a853a372b052805287b0b2a082a08670531063b8a8b782b6b376a2b5a0b5b0a5867380733172b05287b0b2a0637063b8b0a7b376a0b571a5b0a58675b075a075a8536072a152537032707250715021506520 box30328_18_gram334_run0_eq (run_from_eq row30328Orientation.signs 32 4 0xa850a8208520a8b782b68073805287b082a08670873082b6a2b5b0a586738073805287b0b2a082a063b882b6b376a2b5a0b5b0a58073a853a372b052805287b0b2a082a086705310 box30328_18_gram334_run32_eq (box30328_18_gram334_run64_eq))

def box30328_18_gram334 : Tree 12 := .close 68 0xa850a8208520a8b782b68073805287b082a08670873082b6a2b5b0a586738073805287b0b2a082a063b882b6b376a2b5a0b5b0a58073a853a372b052805287b0b2a082a08670531063b8a8b782b6b376a2b5a0b5b0a5867380733172b05287b0b2a0637063b8b0a7b376a0b571a5b0a58675b075a075a8536072a152537032707250715021506520
private theorem box30328_18_gram334_checked : box30328_18_gram334.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram330_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram334_run (by decide +kernel)

def box30328_18_gram330 : Tree 12 := .split 21 0x63706072a2b572b56372b2a072a03270a8b7b3a7a2b572b5a0b5b0a587b0b2a0b0a7a0b5b0a5ba75b075 0 5 (195798766917345) box30328_18_gram331 box30328_18_gram334
private theorem box30328_18_gram330_checked : box30328_18_gram330.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram328_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram330_run box30328_18_gram330_left_eq box30328_18_gram330_right_eq box30328_18_gram331_checked box30328_18_gram334_checked

def box30328_18_gram328 : Tree 12 := .split 1 0xa073 5 7 (-143175304169175) box30328_18_gram329 box30328_18_gram330
theorem box30328_18_gram328_checked : box30328_18_gram328.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram312_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram328_run box30328_18_gram328_left_eq box30328_18_gram328_right_eq box30328_18_gram329_checked box30328_18_gram330_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
