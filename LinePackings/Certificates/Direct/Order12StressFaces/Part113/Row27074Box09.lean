module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27074 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27074_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27074Pattern row27074Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27074_9_start : Option (Grid 12) := box27074_9_startRows.map Grid.ofRows
private theorem box27074_9_start_eq : (some (angleStart row27074Pattern row27074Cuts (207112806300908, 207482242207841))) = box27074_9_start := by decide +kernel

private def box27074_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_start.bind (run row27074Orientation.signs 11 0xa25332102150a573a043705254918271904150212150))).map Grid.toRows)
private def box27074_9_gram0_run0 : Option (Grid 12) := box27074_9_gram0_run0Rows.map Grid.ofRows
private theorem box27074_9_gram0_run0_eq : (box27074_9_start.bind (run row27074Orientation.signs 11 0xa25332102150a573a043705254918271904150212150)) = box27074_9_gram0_run0 := by decide +kernel

private theorem box27074_9_gram0_run : box27074_9_start.bind (run row27074Orientation.signs 11 0xa25332102150a573a043705254918271904150212150) = box27074_9_gram0_run0 :=
  box27074_9_gram0_run0_eq

private def box27074_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram0_run0 0 0 4 7 (-115399824534878) false).map Grid.toRows)
private def box27074_9_gram0_left : Option (Grid 12) := box27074_9_gram0_leftRows.map Grid.ofRows
private theorem box27074_9_gram0_left_eq : splitChild? row27074Orientation.signs box27074_9_gram0_run0 0 0 4 7 (-115399824534878) false = box27074_9_gram0_left := by decide +kernel

private def box27074_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram0_run0 0 0 4 7 (-115399824534878) true).map Grid.toRows)
private def box27074_9_gram0_right : Option (Grid 12) := box27074_9_gram0_rightRows.map Grid.ofRows
private theorem box27074_9_gram0_right_eq : splitChild? row27074Orientation.signs box27074_9_gram0_run0 0 0 4 7 (-115399824534878) true = box27074_9_gram0_right := by decide +kernel

private def box27074_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram0_left.bind (run row27074Orientation.signs 2 0x804384a7))).map Grid.toRows)
private def box27074_9_gram1_run0 : Option (Grid 12) := box27074_9_gram1_run0Rows.map Grid.ofRows
private theorem box27074_9_gram1_run0_eq : (box27074_9_gram0_left.bind (run row27074Orientation.signs 2 0x804384a7)) = box27074_9_gram1_run0 := by decide +kernel

private theorem box27074_9_gram1_run : box27074_9_gram0_left.bind (run row27074Orientation.signs 2 0x804384a7) = box27074_9_gram1_run0 :=
  box27074_9_gram1_run0_eq

private def box27074_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram1_run0 0 0 0 7 (113417175218204) false).map Grid.toRows)
private def box27074_9_gram1_left : Option (Grid 12) := box27074_9_gram1_leftRows.map Grid.ofRows
private theorem box27074_9_gram1_left_eq : splitChild? row27074Orientation.signs box27074_9_gram1_run0 0 0 0 7 (113417175218204) false = box27074_9_gram1_left := by decide +kernel

private def box27074_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram1_run0 0 0 0 7 (113417175218204) true).map Grid.toRows)
private def box27074_9_gram1_right : Option (Grid 12) := box27074_9_gram1_rightRows.map Grid.ofRows
private theorem box27074_9_gram1_right_eq : splitChild? row27074Orientation.signs box27074_9_gram1_run0 0 0 0 7 (113417175218204) true = box27074_9_gram1_right := by decide +kernel

private theorem box27074_9_gram2_run : box27074_9_gram1_left.bind (run row27074Orientation.signs 0 0x0) = box27074_9_gram1_left :=
  run_from_zero row27074Orientation.signs 0 box27074_9_gram1_left

private def box27074_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram1_left 0 0 4 7 (-161441033371360) false).map Grid.toRows)
private def box27074_9_gram2_left : Option (Grid 12) := box27074_9_gram2_leftRows.map Grid.ofRows
private theorem box27074_9_gram2_left_eq : splitChild? row27074Orientation.signs box27074_9_gram1_left 0 0 4 7 (-161441033371360) false = box27074_9_gram2_left := by decide +kernel

private def box27074_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram1_left 0 0 4 7 (-161441033371360) true).map Grid.toRows)
private def box27074_9_gram2_right : Option (Grid 12) := box27074_9_gram2_rightRows.map Grid.ofRows
private theorem box27074_9_gram2_right_eq : splitChild? row27074Orientation.signs box27074_9_gram1_left 0 0 4 7 (-161441033371360) true = box27074_9_gram2_right := by decide +kernel

private def box27074_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram2_left.bind (run row27074Orientation.signs 4 0x732032a770437340))).map Grid.toRows)
private def box27074_9_gram3_run0 : Option (Grid 12) := box27074_9_gram3_run0Rows.map Grid.ofRows
private theorem box27074_9_gram3_run0_eq : (box27074_9_gram2_left.bind (run row27074Orientation.signs 4 0x732032a770437340)) = box27074_9_gram3_run0 := by decide +kernel

private theorem box27074_9_gram3_run : box27074_9_gram2_left.bind (run row27074Orientation.signs 4 0x732032a770437340) = box27074_9_gram3_run0 :=
  box27074_9_gram3_run0_eq

def box27074_9_gram3 : Tree 12 := .close 4 0x732032a770437340
private theorem box27074_9_gram3_checked : box27074_9_gram3.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27074_9_gram3_run (by decide +kernel)

private def box27074_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram2_right.bind (run row27074Orientation.signs 1 0xa074))).map Grid.toRows)
private def box27074_9_gram4_run0 : Option (Grid 12) := box27074_9_gram4_run0Rows.map Grid.ofRows
private theorem box27074_9_gram4_run0_eq : (box27074_9_gram2_right.bind (run row27074Orientation.signs 1 0xa074)) = box27074_9_gram4_run0 := by decide +kernel

private theorem box27074_9_gram4_run : box27074_9_gram2_right.bind (run row27074Orientation.signs 1 0xa074) = box27074_9_gram4_run0 :=
  box27074_9_gram4_run0_eq

private def box27074_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram4_run0 0 0 0 7 (68367291040059) false).map Grid.toRows)
private def box27074_9_gram4_left : Option (Grid 12) := box27074_9_gram4_leftRows.map Grid.ofRows
private theorem box27074_9_gram4_left_eq : splitChild? row27074Orientation.signs box27074_9_gram4_run0 0 0 0 7 (68367291040059) false = box27074_9_gram4_left := by decide +kernel

private def box27074_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram4_run0 0 0 0 7 (68367291040059) true).map Grid.toRows)
private def box27074_9_gram4_right : Option (Grid 12) := box27074_9_gram4_rightRows.map Grid.ofRows
private theorem box27074_9_gram4_right_eq : splitChild? row27074Orientation.signs box27074_9_gram4_run0 0 0 0 7 (68367291040059) true = box27074_9_gram4_right := by decide +kernel

private def box27074_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram4_left.bind (run row27074Orientation.signs 10 0x321032402140423042a732a74231427032707340))).map Grid.toRows)
private def box27074_9_gram5_run0 : Option (Grid 12) := box27074_9_gram5_run0Rows.map Grid.ofRows
private theorem box27074_9_gram5_run0_eq : (box27074_9_gram4_left.bind (run row27074Orientation.signs 10 0x321032402140423042a732a74231427032707340)) = box27074_9_gram5_run0 := by decide +kernel

private theorem box27074_9_gram5_run : box27074_9_gram4_left.bind (run row27074Orientation.signs 10 0x321032402140423042a732a74231427032707340) = box27074_9_gram5_run0 :=
  box27074_9_gram5_run0_eq

def box27074_9_gram5 : Tree 12 := .close 10 0x321032402140423042a732a74231427032707340
private theorem box27074_9_gram5_checked : box27074_9_gram5.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27074_9_gram5_run (by decide +kernel)

private def box27074_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram4_right.bind (run row27074Orientation.signs 4 0xa07470a3a0727340))).map Grid.toRows)
private def box27074_9_gram6_run0 : Option (Grid 12) := box27074_9_gram6_run0Rows.map Grid.ofRows
private theorem box27074_9_gram6_run0_eq : (box27074_9_gram4_right.bind (run row27074Orientation.signs 4 0xa07470a3a0727340)) = box27074_9_gram6_run0 := by decide +kernel

private theorem box27074_9_gram6_run : box27074_9_gram4_right.bind (run row27074Orientation.signs 4 0xa07470a3a0727340) = box27074_9_gram6_run0 :=
  box27074_9_gram6_run0_eq

def box27074_9_gram6 : Tree 12 := .close 4 0xa07470a3a0727340
private theorem box27074_9_gram6_checked : box27074_9_gram6.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box27074_9_gram6_run (by decide +kernel)

def box27074_9_gram4 : Tree 12 := .split 1 0xa074 0 7 (68367291040059) box27074_9_gram5 box27074_9_gram6
private theorem box27074_9_gram4_checked : box27074_9_gram4.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27074_9_gram4_run box27074_9_gram4_left_eq box27074_9_gram4_right_eq box27074_9_gram5_checked box27074_9_gram6_checked

def box27074_9_gram2 : Tree 12 := .split 0 0x0 4 7 (-161441033371360) box27074_9_gram3 box27074_9_gram4
private theorem box27074_9_gram2_checked : box27074_9_gram2.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27074_9_gram2_run box27074_9_gram2_left_eq box27074_9_gram2_right_eq box27074_9_gram3_checked box27074_9_gram4_checked

private def box27074_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram1_right.bind (run row27074Orientation.signs 1 0x9740))).map Grid.toRows)
private def box27074_9_gram7_run0 : Option (Grid 12) := box27074_9_gram7_run0Rows.map Grid.ofRows
private theorem box27074_9_gram7_run0_eq : (box27074_9_gram1_right.bind (run row27074Orientation.signs 1 0x9740)) = box27074_9_gram7_run0 := by decide +kernel

private theorem box27074_9_gram7_run : box27074_9_gram1_right.bind (run row27074Orientation.signs 1 0x9740) = box27074_9_gram7_run0 :=
  box27074_9_gram7_run0_eq

private def box27074_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram7_run0 0 0 4 7 (-161441033371360) false).map Grid.toRows)
private def box27074_9_gram7_left : Option (Grid 12) := box27074_9_gram7_leftRows.map Grid.ofRows
private theorem box27074_9_gram7_left_eq : splitChild? row27074Orientation.signs box27074_9_gram7_run0 0 0 4 7 (-161441033371360) false = box27074_9_gram7_left := by decide +kernel

private def box27074_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram7_run0 0 0 4 7 (-161441033371360) true).map Grid.toRows)
private def box27074_9_gram7_right : Option (Grid 12) := box27074_9_gram7_rightRows.map Grid.ofRows
private theorem box27074_9_gram7_right_eq : splitChild? row27074Orientation.signs box27074_9_gram7_run0 0 0 4 7 (-161441033371360) true = box27074_9_gram7_right := by decide +kernel

private def box27074_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram7_left.bind (run row27074Orientation.signs 3 0x732032a773a4))).map Grid.toRows)
private def box27074_9_gram8_run0 : Option (Grid 12) := box27074_9_gram8_run0Rows.map Grid.ofRows
private theorem box27074_9_gram8_run0_eq : (box27074_9_gram7_left.bind (run row27074Orientation.signs 3 0x732032a773a4)) = box27074_9_gram8_run0 := by decide +kernel

private theorem box27074_9_gram8_run : box27074_9_gram7_left.bind (run row27074Orientation.signs 3 0x732032a773a4) = box27074_9_gram8_run0 :=
  box27074_9_gram8_run0_eq

def box27074_9_gram8 : Tree 12 := .close 3 0x732032a773a4
private theorem box27074_9_gram8_checked : box27074_9_gram8.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box27074_9_gram8_run (by decide +kernel)

private def box27074_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram7_right.bind (run row27074Orientation.signs 27 0x80727042703273413241423182402140321042a780a3a253a072705250424231a03121403210429797a4a981214042a7a17454717140))).map Grid.toRows)
private def box27074_9_gram9_run0 : Option (Grid 12) := box27074_9_gram9_run0Rows.map Grid.ofRows
private theorem box27074_9_gram9_run0_eq : (box27074_9_gram7_right.bind (run row27074Orientation.signs 27 0x80727042703273413241423182402140321042a780a3a253a072705250424231a03121403210429797a4a981214042a7a17454717140)) = box27074_9_gram9_run0 := by decide +kernel

private theorem box27074_9_gram9_run : box27074_9_gram7_right.bind (run row27074Orientation.signs 27 0x80727042703273413241423182402140321042a780a3a253a072705250424231a03121403210429797a4a981214042a7a17454717140) = box27074_9_gram9_run0 :=
  box27074_9_gram9_run0_eq

def box27074_9_gram9 : Tree 12 := .close 27 0x80727042703273413241423182402140321042a780a3a253a072705250424231a03121403210429797a4a981214042a7a17454717140
private theorem box27074_9_gram9_checked : box27074_9_gram9.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box27074_9_gram9_run (by decide +kernel)

def box27074_9_gram7 : Tree 12 := .split 1 0x9740 4 7 (-161441033371360) box27074_9_gram8 box27074_9_gram9
private theorem box27074_9_gram7_checked : box27074_9_gram7.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27074_9_gram7_run box27074_9_gram7_left_eq box27074_9_gram7_right_eq box27074_9_gram8_checked box27074_9_gram9_checked

def box27074_9_gram1 : Tree 12 := .split 2 0x804384a7 0 7 (113417175218204) box27074_9_gram2 box27074_9_gram7
private theorem box27074_9_gram1_checked : box27074_9_gram1.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27074_9_gram1_run box27074_9_gram1_left_eq box27074_9_gram1_right_eq box27074_9_gram2_checked box27074_9_gram7_checked

private theorem box27074_9_gram10_run : box27074_9_gram0_right.bind (run row27074Orientation.signs 0 0x0) = box27074_9_gram0_right :=
  run_from_zero row27074Orientation.signs 0 box27074_9_gram0_right

private def box27074_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram0_right 0 0 0 7 (108730427570368) false).map Grid.toRows)
private def box27074_9_gram10_left : Option (Grid 12) := box27074_9_gram10_leftRows.map Grid.ofRows
private theorem box27074_9_gram10_left_eq : splitChild? row27074Orientation.signs box27074_9_gram0_right 0 0 0 7 (108730427570368) false = box27074_9_gram10_left := by decide +kernel

private def box27074_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram0_right 0 0 0 7 (108730427570368) true).map Grid.toRows)
private def box27074_9_gram10_right : Option (Grid 12) := box27074_9_gram10_rightRows.map Grid.ofRows
private theorem box27074_9_gram10_right_eq : splitChild? row27074Orientation.signs box27074_9_gram0_right 0 0 0 7 (108730427570368) true = box27074_9_gram10_right := by decide +kernel

private theorem box27074_9_gram11_run : box27074_9_gram10_left.bind (run row27074Orientation.signs 0 0x0) = box27074_9_gram10_left :=
  run_from_zero row27074Orientation.signs 0 box27074_9_gram10_left

private def box27074_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram10_left 0 0 4 7 (-69358615698396) false).map Grid.toRows)
private def box27074_9_gram11_left : Option (Grid 12) := box27074_9_gram11_leftRows.map Grid.ofRows
private theorem box27074_9_gram11_left_eq : splitChild? row27074Orientation.signs box27074_9_gram10_left 0 0 4 7 (-69358615698396) false = box27074_9_gram11_left := by decide +kernel

private def box27074_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram10_left 0 0 4 7 (-69358615698396) true).map Grid.toRows)
private def box27074_9_gram11_right : Option (Grid 12) := box27074_9_gram11_rightRows.map Grid.ofRows
private theorem box27074_9_gram11_right_eq : splitChild? row27074Orientation.signs box27074_9_gram10_left 0 0 4 7 (-69358615698396) true = box27074_9_gram11_right := by decide +kernel

private theorem box27074_9_gram12_run : box27074_9_gram11_left.bind (run row27074Orientation.signs 0 0x0) = box27074_9_gram11_left :=
  run_from_zero row27074Orientation.signs 0 box27074_9_gram11_left

private def box27074_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram11_left 0 0 0 7 (66023917216141) false).map Grid.toRows)
private def box27074_9_gram12_left : Option (Grid 12) := box27074_9_gram12_leftRows.map Grid.ofRows
private theorem box27074_9_gram12_left_eq : splitChild? row27074Orientation.signs box27074_9_gram11_left 0 0 0 7 (66023917216141) false = box27074_9_gram12_left := by decide +kernel

private def box27074_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram11_left 0 0 0 7 (66023917216141) true).map Grid.toRows)
private def box27074_9_gram12_right : Option (Grid 12) := box27074_9_gram12_rightRows.map Grid.ofRows
private theorem box27074_9_gram12_right_eq : splitChild? row27074Orientation.signs box27074_9_gram11_left 0 0 0 7 (66023917216141) true = box27074_9_gram12_right := by decide +kernel

private def box27074_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram12_left.bind (run row27074Orientation.signs 8 0x4230321032414231213042a742703270))).map Grid.toRows)
private def box27074_9_gram13_run0 : Option (Grid 12) := box27074_9_gram13_run0Rows.map Grid.ofRows
private theorem box27074_9_gram13_run0_eq : (box27074_9_gram12_left.bind (run row27074Orientation.signs 8 0x4230321032414231213042a742703270)) = box27074_9_gram13_run0 := by decide +kernel

private theorem box27074_9_gram13_run : box27074_9_gram12_left.bind (run row27074Orientation.signs 8 0x4230321032414231213042a742703270) = box27074_9_gram13_run0 :=
  box27074_9_gram13_run0_eq

def box27074_9_gram13 : Tree 12 := .close 8 0x4230321032414231213042a742703270
private theorem box27074_9_gram13_checked : box27074_9_gram13.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box27074_9_gram13_run (by decide +kernel)

private def box27074_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram12_right.bind (run row27074Orientation.signs 3 0x40a770a4a072))).map Grid.toRows)
private def box27074_9_gram14_run0 : Option (Grid 12) := box27074_9_gram14_run0Rows.map Grid.ofRows
private theorem box27074_9_gram14_run0_eq : (box27074_9_gram12_right.bind (run row27074Orientation.signs 3 0x40a770a4a072)) = box27074_9_gram14_run0 := by decide +kernel

private theorem box27074_9_gram14_run : box27074_9_gram12_right.bind (run row27074Orientation.signs 3 0x40a770a4a072) = box27074_9_gram14_run0 :=
  box27074_9_gram14_run0_eq

def box27074_9_gram14 : Tree 12 := .close 3 0x40a770a4a072
private theorem box27074_9_gram14_checked : box27074_9_gram14.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box27074_9_gram14_run (by decide +kernel)

def box27074_9_gram12 : Tree 12 := .split 0 0x0 0 7 (66023917216141) box27074_9_gram13 box27074_9_gram14
private theorem box27074_9_gram12_checked : box27074_9_gram12.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box27074_9_gram12_run box27074_9_gram12_left_eq box27074_9_gram12_right_eq box27074_9_gram13_checked box27074_9_gram14_checked

private theorem box27074_9_gram15_run : box27074_9_gram11_right.bind (run row27074Orientation.signs 0 0x0) = box27074_9_gram11_right :=
  run_from_zero row27074Orientation.signs 0 box27074_9_gram11_right

private def box27074_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram11_right 0 0 0 7 (66023917216141) false).map Grid.toRows)
private def box27074_9_gram15_left : Option (Grid 12) := box27074_9_gram15_leftRows.map Grid.ofRows
private theorem box27074_9_gram15_left_eq : splitChild? row27074Orientation.signs box27074_9_gram11_right 0 0 0 7 (66023917216141) false = box27074_9_gram15_left := by decide +kernel

private def box27074_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram11_right 0 0 0 7 (66023917216141) true).map Grid.toRows)
private def box27074_9_gram15_right : Option (Grid 12) := box27074_9_gram15_rightRows.map Grid.ofRows
private theorem box27074_9_gram15_right_eq : splitChild? row27074Orientation.signs box27074_9_gram11_right 0 0 0 7 (66023917216141) true = box27074_9_gram15_right := by decide +kernel

private def box27074_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram15_left.bind (run row27074Orientation.signs 14 0x72a3a273a372a241423121307320321042302130a174327073407140))).map Grid.toRows)
private def box27074_9_gram16_run0 : Option (Grid 12) := box27074_9_gram16_run0Rows.map Grid.ofRows
private theorem box27074_9_gram16_run0_eq : (box27074_9_gram15_left.bind (run row27074Orientation.signs 14 0x72a3a273a372a241423121307320321042302130a174327073407140)) = box27074_9_gram16_run0 := by decide +kernel

private theorem box27074_9_gram16_run : box27074_9_gram15_left.bind (run row27074Orientation.signs 14 0x72a3a273a372a241423121307320321042302130a174327073407140) = box27074_9_gram16_run0 :=
  box27074_9_gram16_run0_eq

def box27074_9_gram16 : Tree 12 := .close 14 0x72a3a273a372a241423121307320321042302130a174327073407140
private theorem box27074_9_gram16_checked : box27074_9_gram16.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box27074_9_gram16_run (by decide +kernel)

private def box27074_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram15_right.bind (run row27074Orientation.signs 7 0xa07280a3a253a041a530a130a072))).map Grid.toRows)
private def box27074_9_gram17_run0 : Option (Grid 12) := box27074_9_gram17_run0Rows.map Grid.ofRows
private theorem box27074_9_gram17_run0_eq : (box27074_9_gram15_right.bind (run row27074Orientation.signs 7 0xa07280a3a253a041a530a130a072)) = box27074_9_gram17_run0 := by decide +kernel

private theorem box27074_9_gram17_run : box27074_9_gram15_right.bind (run row27074Orientation.signs 7 0xa07280a3a253a041a530a130a072) = box27074_9_gram17_run0 :=
  box27074_9_gram17_run0_eq

private def box27074_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram17_run0 0 0 4 7 (-46338011280155) false).map Grid.toRows)
private def box27074_9_gram17_left : Option (Grid 12) := box27074_9_gram17_leftRows.map Grid.ofRows
private theorem box27074_9_gram17_left_eq : splitChild? row27074Orientation.signs box27074_9_gram17_run0 0 0 4 7 (-46338011280155) false = box27074_9_gram17_left := by decide +kernel

private def box27074_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram17_run0 0 0 4 7 (-46338011280155) true).map Grid.toRows)
private def box27074_9_gram17_right : Option (Grid 12) := box27074_9_gram17_rightRows.map Grid.ofRows
private theorem box27074_9_gram17_right_eq : splitChild? row27074Orientation.signs box27074_9_gram17_run0 0 0 4 7 (-46338011280155) true = box27074_9_gram17_right := by decide +kernel

private def box27074_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram17_left.bind (run row27074Orientation.signs 2 0x40a770a4))).map Grid.toRows)
private def box27074_9_gram18_run0 : Option (Grid 12) := box27074_9_gram18_run0Rows.map Grid.ofRows
private theorem box27074_9_gram18_run0_eq : (box27074_9_gram17_left.bind (run row27074Orientation.signs 2 0x40a770a4)) = box27074_9_gram18_run0 := by decide +kernel

private theorem box27074_9_gram18_run : box27074_9_gram17_left.bind (run row27074Orientation.signs 2 0x40a770a4) = box27074_9_gram18_run0 :=
  box27074_9_gram18_run0_eq

def box27074_9_gram18 : Tree 12 := .close 2 0x40a770a4
private theorem box27074_9_gram18_checked : box27074_9_gram18.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box27074_9_gram18_run (by decide +kernel)

private def box27074_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram17_right.bind (run row27074Orientation.signs 32 0x97b892a6a25398434231932153212140321092a6a253423153212140a53032104231502121403210423121403210423121404231321021404231213032108143804384702130321080438470213042a797a4b753804382718470327073407140))).map Grid.toRows)
private def box27074_9_gram19_run0 : Option (Grid 12) := box27074_9_gram19_run0Rows.map Grid.ofRows
private theorem box27074_9_gram19_run0_eq : (box27074_9_gram17_right.bind (run row27074Orientation.signs 32 0x97b892a6a25398434231932153212140321092a6a253423153212140a53032104231502121403210423121403210423121404231321021404231213032108143804384702130321080438470213042a797a4b753804382718470327073407140)) = box27074_9_gram19_run0 := by decide +kernel

private def box27074_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram19_run0.bind (run row27074Orientation.signs 16 0x97b892a6a25398434231932153212140321092a6a253423153212140a5303210))).map Grid.toRows)
private def box27074_9_gram19_run32 : Option (Grid 12) := box27074_9_gram19_run32Rows.map Grid.ofRows
private theorem box27074_9_gram19_run32_eq : (box27074_9_gram19_run0.bind (run row27074Orientation.signs 16 0x97b892a6a25398434231932153212140321092a6a253423153212140a5303210)) = box27074_9_gram19_run32 := by decide +kernel

private theorem box27074_9_gram19_run : box27074_9_gram17_right.bind (run row27074Orientation.signs 48 0x97b892a6a25398434231932153212140321092a6a253423153212140a53032104231502121403210423121403210423121404231321021404231213032108143804384702130321080438470213042a797a4b753804382718470327073407140) = box27074_9_gram19_run32 :=
  run_from_eq row27074Orientation.signs 32 16 0x97b892a6a25398434231932153212140321092a6a253423153212140a53032104231502121403210423121403210423121404231321021404231213032108143804384702130321080438470213042a797a4b753804382718470327073407140 box27074_9_gram19_run0_eq (box27074_9_gram19_run32_eq)

private def box27074_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram19_run32 0 0 0 7 (87377172393254) false).map Grid.toRows)
private def box27074_9_gram19_left : Option (Grid 12) := box27074_9_gram19_leftRows.map Grid.ofRows
private theorem box27074_9_gram19_left_eq : splitChild? row27074Orientation.signs box27074_9_gram19_run32 0 0 0 7 (87377172393254) false = box27074_9_gram19_left := by decide +kernel

private def box27074_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram19_run32 0 0 0 7 (87377172393254) true).map Grid.toRows)
private def box27074_9_gram19_right : Option (Grid 12) := box27074_9_gram19_rightRows.map Grid.ofRows
private theorem box27074_9_gram19_right_eq : splitChild? row27074Orientation.signs box27074_9_gram19_run32 0 0 0 7 (87377172393254) true = box27074_9_gram19_right := by decide +kernel

private def box27074_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram19_left.bind (run row27074Orientation.signs 12 0x70a4a073a072704274214230732071203210213032707340))).map Grid.toRows)
private def box27074_9_gram20_run0 : Option (Grid 12) := box27074_9_gram20_run0Rows.map Grid.ofRows
private theorem box27074_9_gram20_run0_eq : (box27074_9_gram19_left.bind (run row27074Orientation.signs 12 0x70a4a073a072704274214230732071203210213032707340)) = box27074_9_gram20_run0 := by decide +kernel

private theorem box27074_9_gram20_run : box27074_9_gram19_left.bind (run row27074Orientation.signs 12 0x70a4a073a072704274214230732071203210213032707340) = box27074_9_gram20_run0 :=
  box27074_9_gram20_run0_eq

def box27074_9_gram20 : Tree 12 := .close 12 0x70a4a073a072704274214230732071203210213032707340
private theorem box27074_9_gram20_checked : box27074_9_gram20.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box27074_9_gram20_run (by decide +kernel)

private def box27074_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram19_right.bind (run row27074Orientation.signs 32 0x98b58532829182719821952153218270324021404230321052a742a792a6a2969174a25380439742a98197819281a5715321847082703240a14042302130a174917481438043a072974297819281982197218470827042703270734071402140))).map Grid.toRows)
private def box27074_9_gram21_run0 : Option (Grid 12) := box27074_9_gram21_run0Rows.map Grid.ofRows
private theorem box27074_9_gram21_run0_eq : (box27074_9_gram19_right.bind (run row27074Orientation.signs 32 0x98b58532829182719821952153218270324021404230321052a742a792a6a2969174a25380439742a98197819281a5715321847082703240a14042302130a174917481438043a072974297819281982197218470827042703270734071402140)) = box27074_9_gram21_run0 := by decide +kernel

private def box27074_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram21_run0.bind (run row27074Orientation.signs 16 0x98b58532829182719821952153218270324021404230321052a742a792a6a296))).map Grid.toRows)
private def box27074_9_gram21_run32 : Option (Grid 12) := box27074_9_gram21_run32Rows.map Grid.ofRows
private theorem box27074_9_gram21_run32_eq : (box27074_9_gram21_run0.bind (run row27074Orientation.signs 16 0x98b58532829182719821952153218270324021404230321052a742a792a6a296)) = box27074_9_gram21_run32 := by decide +kernel

private theorem box27074_9_gram21_run : box27074_9_gram19_right.bind (run row27074Orientation.signs 48 0x98b58532829182719821952153218270324021404230321052a742a792a6a2969174a25380439742a98197819281a5715321847082703240a14042302130a174917481438043a072974297819281982197218470827042703270734071402140) = box27074_9_gram21_run32 :=
  run_from_eq row27074Orientation.signs 32 16 0x98b58532829182719821952153218270324021404230321052a742a792a6a2969174a25380439742a98197819281a5715321847082703240a14042302130a174917481438043a072974297819281982197218470827042703270734071402140 box27074_9_gram21_run0_eq (box27074_9_gram21_run32_eq)

def box27074_9_gram21 : Tree 12 := .close 48 0x98b58532829182719821952153218270324021404230321052a742a792a6a2969174a25380439742a98197819281a5715321847082703240a14042302130a174917481438043a072974297819281982197218470827042703270734071402140
private theorem box27074_9_gram21_checked : box27074_9_gram21.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box27074_9_gram21_run (by decide +kernel)

def box27074_9_gram19 : Tree 12 := .split 48 0x97b892a6a25398434231932153212140321092a6a253423153212140a53032104231502121403210423121403210423121404231321021404231213032108143804384702130321080438470213042a797a4b753804382718470327073407140 0 7 (87377172393254) box27074_9_gram20 box27074_9_gram21
private theorem box27074_9_gram19_checked : box27074_9_gram19.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box27074_9_gram19_run box27074_9_gram19_left_eq box27074_9_gram19_right_eq box27074_9_gram20_checked box27074_9_gram21_checked

def box27074_9_gram17 : Tree 12 := .split 7 0xa07280a3a253a041a530a130a072 4 7 (-46338011280155) box27074_9_gram18 box27074_9_gram19
private theorem box27074_9_gram17_checked : box27074_9_gram17.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box27074_9_gram17_run box27074_9_gram17_left_eq box27074_9_gram17_right_eq box27074_9_gram18_checked box27074_9_gram19_checked

def box27074_9_gram15 : Tree 12 := .split 0 0x0 0 7 (66023917216141) box27074_9_gram16 box27074_9_gram17
private theorem box27074_9_gram15_checked : box27074_9_gram15.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box27074_9_gram15_run box27074_9_gram15_left_eq box27074_9_gram15_right_eq box27074_9_gram16_checked box27074_9_gram17_checked

def box27074_9_gram11 : Tree 12 := .split 0 0x0 4 7 (-69358615698396) box27074_9_gram12 box27074_9_gram15
private theorem box27074_9_gram11_checked : box27074_9_gram11.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box27074_9_gram11_run box27074_9_gram11_left_eq box27074_9_gram11_right_eq box27074_9_gram12_checked box27074_9_gram15_checked

private theorem box27074_9_gram22_run : box27074_9_gram10_right.bind (run row27074Orientation.signs 0 0x0) = box27074_9_gram10_right :=
  run_from_zero row27074Orientation.signs 0 box27074_9_gram10_right

private def box27074_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram10_right 0 0 4 7 (-69358615698396) false).map Grid.toRows)
private def box27074_9_gram22_left : Option (Grid 12) := box27074_9_gram22_leftRows.map Grid.ofRows
private theorem box27074_9_gram22_left_eq : splitChild? row27074Orientation.signs box27074_9_gram10_right 0 0 4 7 (-69358615698396) false = box27074_9_gram22_left := by decide +kernel

private def box27074_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram10_right 0 0 4 7 (-69358615698396) true).map Grid.toRows)
private def box27074_9_gram22_right : Option (Grid 12) := box27074_9_gram22_rightRows.map Grid.ofRows
private theorem box27074_9_gram22_right_eq : splitChild? row27074Orientation.signs box27074_9_gram10_right 0 0 4 7 (-69358615698396) true = box27074_9_gram22_right := by decide +kernel

private def box27074_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram22_left.bind (run row27074Orientation.signs 32 0x5042543254a150714231a140714021404230321042a721a770a4a174a253a041325021507140a530a13050a770a4a174a072a0417140a13070a4a174a0317140a130a174a07270417140))).map Grid.toRows)
private def box27074_9_gram23_run0 : Option (Grid 12) := box27074_9_gram23_run0Rows.map Grid.ofRows
private theorem box27074_9_gram23_run0_eq : (box27074_9_gram22_left.bind (run row27074Orientation.signs 32 0x5042543254a150714231a140714021404230321042a721a770a4a174a253a041325021507140a530a13050a770a4a174a072a0417140a13070a4a174a0317140a130a174a07270417140)) = box27074_9_gram23_run0 := by decide +kernel

private def box27074_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram23_run0.bind (run row27074Orientation.signs 5 0x5042543254a150714231))).map Grid.toRows)
private def box27074_9_gram23_run32 : Option (Grid 12) := box27074_9_gram23_run32Rows.map Grid.ofRows
private theorem box27074_9_gram23_run32_eq : (box27074_9_gram23_run0.bind (run row27074Orientation.signs 5 0x5042543254a150714231)) = box27074_9_gram23_run32 := by decide +kernel

private theorem box27074_9_gram23_run : box27074_9_gram22_left.bind (run row27074Orientation.signs 37 0x5042543254a150714231a140714021404230321042a721a770a4a174a253a041325021507140a530a13050a770a4a174a072a0417140a13070a4a174a0317140a130a174a07270417140) = box27074_9_gram23_run32 :=
  run_from_eq row27074Orientation.signs 32 5 0x5042543254a150714231a140714021404230321042a721a770a4a174a253a041325021507140a530a13050a770a4a174a072a0417140a13070a4a174a0317140a130a174a07270417140 box27074_9_gram23_run0_eq (box27074_9_gram23_run32_eq)

def box27074_9_gram23 : Tree 12 := .close 37 0x5042543254a150714231a140714021404230321042a721a770a4a174a253a041325021507140a530a13050a770a4a174a072a0417140a13070a4a174a0317140a130a174a07270417140
private theorem box27074_9_gram23_checked : box27074_9_gram23.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box27074_9_gram23_run (by decide +kernel)

private def box27074_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram22_right.bind (run row27074Orientation.signs 15 0xa1304283a253a04184a0a130a1748270714080a3a573a072734170417140))).map Grid.toRows)
private def box27074_9_gram24_run0 : Option (Grid 12) := box27074_9_gram24_run0Rows.map Grid.ofRows
private theorem box27074_9_gram24_run0_eq : (box27074_9_gram22_right.bind (run row27074Orientation.signs 15 0xa1304283a253a04184a0a130a1748270714080a3a573a072734170417140)) = box27074_9_gram24_run0 := by decide +kernel

private theorem box27074_9_gram24_run : box27074_9_gram22_right.bind (run row27074Orientation.signs 15 0xa1304283a253a04184a0a130a1748270714080a3a573a072734170417140) = box27074_9_gram24_run0 :=
  box27074_9_gram24_run0_eq

private def box27074_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram24_run0 0 0 0 7 (136529677511256) false).map Grid.toRows)
private def box27074_9_gram24_left : Option (Grid 12) := box27074_9_gram24_leftRows.map Grid.ofRows
private theorem box27074_9_gram24_left_eq : splitChild? row27074Orientation.signs box27074_9_gram24_run0 0 0 0 7 (136529677511256) false = box27074_9_gram24_left := by decide +kernel

private def box27074_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram24_run0 0 0 0 7 (136529677511256) true).map Grid.toRows)
private def box27074_9_gram24_right : Option (Grid 12) := box27074_9_gram24_rightRows.map Grid.ofRows
private theorem box27074_9_gram24_right_eq : splitChild? row27074Orientation.signs box27074_9_gram24_run0 0 0 0 7 (136529677511256) true = box27074_9_gram24_right := by decide +kernel

private def box27074_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram24_left.bind (run row27074Orientation.signs 12 0x92a6a270a041a14080a3a253a07242312180827032707340))).map Grid.toRows)
private def box27074_9_gram25_run0 : Option (Grid 12) := box27074_9_gram25_run0Rows.map Grid.ofRows
private theorem box27074_9_gram25_run0_eq : (box27074_9_gram24_left.bind (run row27074Orientation.signs 12 0x92a6a270a041a14080a3a253a07242312180827032707340)) = box27074_9_gram25_run0 := by decide +kernel

private theorem box27074_9_gram25_run : box27074_9_gram24_left.bind (run row27074Orientation.signs 12 0x92a6a270a041a14080a3a253a07242312180827032707340) = box27074_9_gram25_run0 :=
  box27074_9_gram25_run0_eq

private def box27074_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram25_run0 0 0 4 7 (-46338011280155) false).map Grid.toRows)
private def box27074_9_gram25_left : Option (Grid 12) := box27074_9_gram25_leftRows.map Grid.ofRows
private theorem box27074_9_gram25_left_eq : splitChild? row27074Orientation.signs box27074_9_gram25_run0 0 0 4 7 (-46338011280155) false = box27074_9_gram25_left := by decide +kernel

private def box27074_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_9_gram25_run0 0 0 4 7 (-46338011280155) true).map Grid.toRows)
private def box27074_9_gram25_right : Option (Grid 12) := box27074_9_gram25_rightRows.map Grid.ofRows
private theorem box27074_9_gram25_right_eq : splitChild? row27074Orientation.signs box27074_9_gram25_run0 0 0 4 7 (-46338011280155) true = box27074_9_gram25_right := by decide +kernel

private def box27074_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram25_left.bind (run row27074Orientation.signs 1 0xa174))).map Grid.toRows)
private def box27074_9_gram26_run0 : Option (Grid 12) := box27074_9_gram26_run0Rows.map Grid.ofRows
private theorem box27074_9_gram26_run0_eq : (box27074_9_gram25_left.bind (run row27074Orientation.signs 1 0xa174)) = box27074_9_gram26_run0 := by decide +kernel

private theorem box27074_9_gram26_run : box27074_9_gram25_left.bind (run row27074Orientation.signs 1 0xa174) = box27074_9_gram26_run0 :=
  box27074_9_gram26_run0_eq

def box27074_9_gram26 : Tree 12 := .close 1 0xa174
private theorem box27074_9_gram26_checked : box27074_9_gram26.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box27074_9_gram26_run (by decide +kernel)

private def box27074_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram25_right.bind (run row27074Orientation.signs 28 0x42a7a29692818271a940907481439781a04198218470827021402130321097b842a7a174b753804384719821218082704270327073407140))).map Grid.toRows)
private def box27074_9_gram27_run0 : Option (Grid 12) := box27074_9_gram27_run0Rows.map Grid.ofRows
private theorem box27074_9_gram27_run0_eq : (box27074_9_gram25_right.bind (run row27074Orientation.signs 28 0x42a7a29692818271a940907481439781a04198218470827021402130321097b842a7a174b753804384719821218082704270327073407140)) = box27074_9_gram27_run0 := by decide +kernel

private theorem box27074_9_gram27_run : box27074_9_gram25_right.bind (run row27074Orientation.signs 28 0x42a7a29692818271a940907481439781a04198218470827021402130321097b842a7a174b753804384719821218082704270327073407140) = box27074_9_gram27_run0 :=
  box27074_9_gram27_run0_eq

def box27074_9_gram27 : Tree 12 := .close 28 0x42a7a29692818271a940907481439781a04198218470827021402130321097b842a7a174b753804384719821218082704270327073407140
private theorem box27074_9_gram27_checked : box27074_9_gram27.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box27074_9_gram27_run (by decide +kernel)

def box27074_9_gram25 : Tree 12 := .split 12 0x92a6a270a041a14080a3a253a07242312180827032707340 4 7 (-46338011280155) box27074_9_gram26 box27074_9_gram27
private theorem box27074_9_gram25_checked : box27074_9_gram25.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box27074_9_gram25_run box27074_9_gram25_left_eq box27074_9_gram25_right_eq box27074_9_gram26_checked box27074_9_gram27_checked

private def box27074_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_9_gram24_right.bind (run row27074Orientation.signs 15 0x1075504154a0a530508785a380a350a3a053a07285715471807150717140))).map Grid.toRows)
private def box27074_9_gram28_run0 : Option (Grid 12) := box27074_9_gram28_run0Rows.map Grid.ofRows
private theorem box27074_9_gram28_run0_eq : (box27074_9_gram24_right.bind (run row27074Orientation.signs 15 0x1075504154a0a530508785a380a350a3a053a07285715471807150717140)) = box27074_9_gram28_run0 := by decide +kernel

private theorem box27074_9_gram28_run : box27074_9_gram24_right.bind (run row27074Orientation.signs 15 0x1075504154a0a530508785a380a350a3a053a07285715471807150717140) = box27074_9_gram28_run0 :=
  box27074_9_gram28_run0_eq

def box27074_9_gram28 : Tree 12 := .close 15 0x1075504154a0a530508785a380a350a3a053a07285715471807150717140
private theorem box27074_9_gram28_checked : box27074_9_gram28.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box27074_9_gram28_run (by decide +kernel)

def box27074_9_gram24 : Tree 12 := .split 15 0xa1304283a253a04184a0a130a1748270714080a3a573a072734170417140 0 7 (136529677511256) box27074_9_gram25 box27074_9_gram28
private theorem box27074_9_gram24_checked : box27074_9_gram24.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box27074_9_gram24_run box27074_9_gram24_left_eq box27074_9_gram24_right_eq box27074_9_gram25_checked box27074_9_gram28_checked

def box27074_9_gram22 : Tree 12 := .split 0 0x0 4 7 (-69358615698396) box27074_9_gram23 box27074_9_gram24
private theorem box27074_9_gram22_checked : box27074_9_gram22.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box27074_9_gram22_run box27074_9_gram22_left_eq box27074_9_gram22_right_eq box27074_9_gram23_checked box27074_9_gram24_checked

def box27074_9_gram10 : Tree 12 := .split 0 0x0 0 7 (108730427570368) box27074_9_gram11 box27074_9_gram22
private theorem box27074_9_gram10_checked : box27074_9_gram10.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27074_9_gram10_run box27074_9_gram10_left_eq box27074_9_gram10_right_eq box27074_9_gram11_checked box27074_9_gram22_checked

def box27074_9_gram0 : Tree 12 := .split 11 0xa25332102150a573a043705254918271904150212150 4 7 (-115399824534878) box27074_9_gram1 box27074_9_gram10
private theorem box27074_9_gram0_checked : box27074_9_gram0.checkToFrom row27074Orientation.signs (fun _ => false) box27074_9_start = true :=
  Tree.checkToFrom_split_eq box27074_9_gram0_run box27074_9_gram0_left_eq box27074_9_gram0_right_eq box27074_9_gram1_checked box27074_9_gram10_checked

def box27074_9 : CoherenceTree 12 := .box box27074_9_gram0

theorem box27074_9_checked : box27074_9.withAngles row27074Pattern row27074Orientation.signs row27074Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27074Pattern) (s := row27074Orientation.signs) (cuts := row27074Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27074_9_gram0)
    box27074_9_start_eq box27074_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
