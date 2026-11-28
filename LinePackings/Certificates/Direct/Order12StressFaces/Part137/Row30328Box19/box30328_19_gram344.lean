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
private def box30328_19_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram326_right.bind (run row30328Orientation.signs 2 0xa0b5a073))).map Grid.toRows)
private def box30328_19_gram344_run0 : Option (Grid 12) := box30328_19_gram344_run0Rows.map Grid.ofRows
private theorem box30328_19_gram344_run0_eq : (box30328_19_gram326_right.bind (run row30328Orientation.signs 2 0xa0b5a073)) = box30328_19_gram344_run0 := by decide +kernel

private theorem box30328_19_gram344_run : box30328_19_gram326_right.bind (run row30328Orientation.signs 2 0xa0b5a073) = box30328_19_gram344_run0 :=
  box30328_19_gram344_run0_eq

private def box30328_19_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram344_run0 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram344_left : Option (Grid 12) := box30328_19_gram344_leftRows.map Grid.ofRows
private theorem box30328_19_gram344_left_eq : splitChild? row30328Orientation.signs box30328_19_gram344_run0 0 0 5 7 (-143714477694947) false = box30328_19_gram344_left := by decide +kernel

private def box30328_19_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram344_run0 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram344_right : Option (Grid 12) := box30328_19_gram344_rightRows.map Grid.ofRows
private theorem box30328_19_gram344_right_eq : splitChild? row30328Orientation.signs box30328_19_gram344_run0 0 0 5 7 (-143714477694947) true = box30328_19_gram344_right := by decide +kernel

private def box30328_19_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram344_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram345_run0 : Option (Grid 12) := box30328_19_gram345_run0Rows.map Grid.ofRows
private theorem box30328_19_gram345_run0_eq : (box30328_19_gram344_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram345_run0 := by decide +kernel

private theorem box30328_19_gram345_run : box30328_19_gram344_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram345_run0 :=
  box30328_19_gram345_run0_eq

def box30328_19_gram345 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram345_checked : box30328_19_gram345.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram344_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram345_run (by decide +kernel)

private def box30328_19_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram344_right.bind (run row30328Orientation.signs 11 0x6372327072b5b0a5b2a0b3a7b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_19_gram346_run0 : Option (Grid 12) := box30328_19_gram346_run0Rows.map Grid.ofRows
private theorem box30328_19_gram346_run0_eq : (box30328_19_gram344_right.bind (run row30328Orientation.signs 11 0x6372327072b5b0a5b2a0b3a7b0a7a0b5b0a5ba75b075)) = box30328_19_gram346_run0 := by decide +kernel

private theorem box30328_19_gram346_run : box30328_19_gram344_right.bind (run row30328Orientation.signs 11 0x6372327072b5b0a5b2a0b3a7b0a7a0b5b0a5ba75b075) = box30328_19_gram346_run0 :=
  box30328_19_gram346_run0_eq

private def box30328_19_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram346_run0 0 0 0 5 (196005934596148) false).map Grid.toRows)
private def box30328_19_gram346_left : Option (Grid 12) := box30328_19_gram346_leftRows.map Grid.ofRows
private theorem box30328_19_gram346_left_eq : splitChild? row30328Orientation.signs box30328_19_gram346_run0 0 0 0 5 (196005934596148) false = box30328_19_gram346_left := by decide +kernel

private def box30328_19_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram346_run0 0 0 0 5 (196005934596148) true).map Grid.toRows)
private def box30328_19_gram346_right : Option (Grid 12) := box30328_19_gram346_rightRows.map Grid.ofRows
private theorem box30328_19_gram346_right_eq : splitChild? row30328Orientation.signs box30328_19_gram346_run0 0 0 0 5 (196005934596148) true = box30328_19_gram346_right := by decide +kernel

private def box30328_19_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram346_left.bind (run row30328Orientation.signs 23 0x72a03120a8b7a2b5a0b5b0a580736072b05287b0b2a03270a2b571a5b052a1b0b2a072a0a0b5b0a5b052b2a02150))).map Grid.toRows)
private def box30328_19_gram347_run0 : Option (Grid 12) := box30328_19_gram347_run0Rows.map Grid.ofRows
private theorem box30328_19_gram347_run0_eq : (box30328_19_gram346_left.bind (run row30328Orientation.signs 23 0x72a03120a8b7a2b5a0b5b0a580736072b05287b0b2a03270a2b571a5b052a1b0b2a072a0a0b5b0a5b052b2a02150)) = box30328_19_gram347_run0 := by decide +kernel

private theorem box30328_19_gram347_run : box30328_19_gram346_left.bind (run row30328Orientation.signs 23 0x72a03120a8b7a2b5a0b5b0a580736072b05287b0b2a03270a2b571a5b052a1b0b2a072a0a0b5b0a5b052b2a02150) = box30328_19_gram347_run0 :=
  box30328_19_gram347_run0_eq

private def box30328_19_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram347_run0 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram347_left : Option (Grid 12) := box30328_19_gram347_leftRows.map Grid.ofRows
private theorem box30328_19_gram347_left_eq : splitChild? row30328Orientation.signs box30328_19_gram347_run0 0 0 0 7 (104195473702612) false = box30328_19_gram347_left := by decide +kernel

private def box30328_19_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram347_run0 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram347_right : Option (Grid 12) := box30328_19_gram347_rightRows.map Grid.ofRows
private theorem box30328_19_gram347_right_eq : splitChild? row30328Orientation.signs box30328_19_gram347_run0 0 0 0 7 (104195473702612) true = box30328_19_gram347_right := by decide +kernel

private def box30328_19_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram347_left.bind (run row30328Orientation.signs 32 0x6320328772868276768572858675876560738763726387326532873063b882b6b3a58673807387538253a372805282a0b3105310321063b882b6b376b1a5a853a17286706370317071306520531063b8b3763172607272a08670637032707130))).map Grid.toRows)
private def box30328_19_gram348_run0 : Option (Grid 12) := box30328_19_gram348_run0Rows.map Grid.ofRows
private theorem box30328_19_gram348_run0_eq : (box30328_19_gram347_left.bind (run row30328Orientation.signs 32 0x6320328772868276768572858675876560738763726387326532873063b882b6b3a58673807387538253a372805282a0b3105310321063b882b6b376b1a5a853a17286706370317071306520531063b8b3763172607272a08670637032707130)) = box30328_19_gram348_run0 := by decide +kernel

private def box30328_19_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram348_run0.bind (run row30328Orientation.signs 16 0x6320328772868276768572858675876560738763726387326532873063b882b6))).map Grid.toRows)
private def box30328_19_gram348_run32 : Option (Grid 12) := box30328_19_gram348_run32Rows.map Grid.ofRows
private theorem box30328_19_gram348_run32_eq : (box30328_19_gram348_run0.bind (run row30328Orientation.signs 16 0x6320328772868276768572858675876560738763726387326532873063b882b6)) = box30328_19_gram348_run32 := by decide +kernel

private theorem box30328_19_gram348_run : box30328_19_gram347_left.bind (run row30328Orientation.signs 48 0x6320328772868276768572858675876560738763726387326532873063b882b6b3a58673807387538253a372805282a0b3105310321063b882b6b376b1a5a853a17286706370317071306520531063b8b3763172607272a08670637032707130) = box30328_19_gram348_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x6320328772868276768572858675876560738763726387326532873063b882b6b3a58673807387538253a372805282a0b3105310321063b882b6b376b1a5a853a17286706370317071306520531063b8b3763172607272a08670637032707130 box30328_19_gram348_run0_eq (box30328_19_gram348_run32_eq)

def box30328_19_gram348 : Tree 12 := .close 48 0x6320328772868276768572858675876560738763726387326532873063b882b6b3a58673807387538253a372805282a0b3105310321063b882b6b376b1a5a853a17286706370317071306520531063b8b3763172607272a08670637032707130
private theorem box30328_19_gram348_checked : box30328_19_gram348.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram347_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram348_run (by decide +kernel)

private def box30328_19_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram347_right.bind (run row30328Orientation.signs 31 0x852082b6867380738762805282a072a063b882b6a2b5a0b586738073a853b05287b0b2a0b310531063b8b376b0a5a0733172867063705370327072507150))).map Grid.toRows)
private def box30328_19_gram349_run0 : Option (Grid 12) := box30328_19_gram349_run0Rows.map Grid.ofRows
private theorem box30328_19_gram349_run0_eq : (box30328_19_gram347_right.bind (run row30328Orientation.signs 31 0x852082b6867380738762805282a072a063b882b6a2b5a0b586738073a853b05287b0b2a0b310531063b8b376b0a5a0733172867063705370327072507150)) = box30328_19_gram349_run0 := by decide +kernel

private theorem box30328_19_gram349_run : box30328_19_gram347_right.bind (run row30328Orientation.signs 31 0x852082b6867380738762805282a072a063b882b6a2b5a0b586738073a853b05287b0b2a0b310531063b8b376b0a5a0733172867063705370327072507150) = box30328_19_gram349_run0 :=
  box30328_19_gram349_run0_eq

def box30328_19_gram349 : Tree 12 := .close 31 0x852082b6867380738762805282a072a063b882b6a2b5a0b586738073a853b05287b0b2a0b310531063b8b376b0a5a0733172867063705370327072507150
private theorem box30328_19_gram349_checked : box30328_19_gram349.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram347_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram349_run (by decide +kernel)

def box30328_19_gram347 : Tree 12 := .split 23 0x72a03120a8b7a2b5a0b5b0a580736072b05287b0b2a03270a2b571a5b052a1b0b2a072a0a0b5b0a5b052b2a02150 0 7 (104195473702612) box30328_19_gram348 box30328_19_gram349
private theorem box30328_19_gram347_checked : box30328_19_gram347.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram346_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram347_run box30328_19_gram347_left_eq box30328_19_gram347_right_eq box30328_19_gram348_checked box30328_19_gram349_checked

private def box30328_19_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram346_right.bind (run row30328Orientation.signs 32 0xa850a8208520a8b782b6a2b5a0b58073b052805287b0b2a082a0867087308073b052805287b0b2a082a0a8b782b6a2b5a0b5b0a5a853a372b052b2a08670a2b5a0b5807387b0b2a0b0a5b075a0756072537032707250))).map Grid.toRows)
private def box30328_19_gram350_run0 : Option (Grid 12) := box30328_19_gram350_run0Rows.map Grid.ofRows
private theorem box30328_19_gram350_run0_eq : (box30328_19_gram346_right.bind (run row30328Orientation.signs 32 0xa850a8208520a8b782b6a2b5a0b58073b052805287b0b2a082a0867087308073b052805287b0b2a082a0a8b782b6a2b5a0b5b0a5a853a372b052b2a08670a2b5a0b5807387b0b2a0b0a5b075a0756072537032707250)) = box30328_19_gram350_run0 := by decide +kernel

private def box30328_19_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram350_run0.bind (run row30328Orientation.signs 11 0xa850a8208520a8b782b6a2b5a0b58073b052805287b0))).map Grid.toRows)
private def box30328_19_gram350_run32 : Option (Grid 12) := box30328_19_gram350_run32Rows.map Grid.ofRows
private theorem box30328_19_gram350_run32_eq : (box30328_19_gram350_run0.bind (run row30328Orientation.signs 11 0xa850a8208520a8b782b6a2b5a0b58073b052805287b0)) = box30328_19_gram350_run32 := by decide +kernel

private theorem box30328_19_gram350_run : box30328_19_gram346_right.bind (run row30328Orientation.signs 43 0xa850a8208520a8b782b6a2b5a0b58073b052805287b0b2a082a0867087308073b052805287b0b2a082a0a8b782b6a2b5a0b5b0a5a853a372b052b2a08670a2b5a0b5807387b0b2a0b0a5b075a0756072537032707250) = box30328_19_gram350_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0xa850a8208520a8b782b6a2b5a0b58073b052805287b0b2a082a0867087308073b052805287b0b2a082a0a8b782b6a2b5a0b5b0a5a853a372b052b2a08670a2b5a0b5807387b0b2a0b0a5b075a0756072537032707250 box30328_19_gram350_run0_eq (box30328_19_gram350_run32_eq)

def box30328_19_gram350 : Tree 12 := .close 43 0xa850a8208520a8b782b6a2b5a0b58073b052805287b0b2a082a0867087308073b052805287b0b2a082a0a8b782b6a2b5a0b5b0a5a853a372b052b2a08670a2b5a0b5807387b0b2a0b0a5b075a0756072537032707250
private theorem box30328_19_gram350_checked : box30328_19_gram350.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram346_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram350_run (by decide +kernel)

def box30328_19_gram346 : Tree 12 := .split 11 0x6372327072b5b0a5b2a0b3a7b0a7a0b5b0a5ba75b075 0 5 (196005934596148) box30328_19_gram347 box30328_19_gram350
private theorem box30328_19_gram346_checked : box30328_19_gram346.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram344_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram346_run box30328_19_gram346_left_eq box30328_19_gram346_right_eq box30328_19_gram347_checked box30328_19_gram350_checked

def box30328_19_gram344 : Tree 12 := .split 2 0xa0b5a073 5 7 (-143714477694947) box30328_19_gram345 box30328_19_gram346
theorem box30328_19_gram344_checked : box30328_19_gram344.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram326_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram344_run box30328_19_gram344_left_eq box30328_19_gram344_right_eq box30328_19_gram345_checked box30328_19_gram346_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
