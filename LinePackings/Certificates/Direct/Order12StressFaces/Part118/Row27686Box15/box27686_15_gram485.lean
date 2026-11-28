module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram484_left.bind (run row27686Orientation.signs 2 0x321021a7))).map Grid.toRows)
private def box27686_15_gram485_run0 : Option (Grid 12) := box27686_15_gram485_run0Rows.map Grid.ofRows
private theorem box27686_15_gram485_run0_eq : (box27686_15_gram484_left.bind (run row27686Orientation.signs 2 0x321021a7)) = box27686_15_gram485_run0 := by decide +kernel

private theorem box27686_15_gram485_run : box27686_15_gram484_left.bind (run row27686Orientation.signs 2 0x321021a7) = box27686_15_gram485_run0 :=
  box27686_15_gram485_run0_eq

private def box27686_15_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram485_run0 0 0 3 7 (63323387106319) false).map Grid.toRows)
private def box27686_15_gram485_left : Option (Grid 12) := box27686_15_gram485_leftRows.map Grid.ofRows
private theorem box27686_15_gram485_left_eq : splitChild? row27686Orientation.signs box27686_15_gram485_run0 0 0 3 7 (63323387106319) false = box27686_15_gram485_left := by decide +kernel

private def box27686_15_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram485_run0 0 0 3 7 (63323387106319) true).map Grid.toRows)
private def box27686_15_gram485_right : Option (Grid 12) := box27686_15_gram485_rightRows.map Grid.ofRows
private theorem box27686_15_gram485_right_eq : splitChild? row27686Orientation.signs box27686_15_gram485_run0 0 0 3 7 (63323387106319) true = box27686_15_gram485_right := by decide +kernel

private def box27686_15_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram485_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_15_gram486_run0 : Option (Grid 12) := box27686_15_gram486_run0Rows.map Grid.ofRows
private theorem box27686_15_gram486_run0_eq : (box27686_15_gram485_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_15_gram486_run0 := by decide +kernel

private theorem box27686_15_gram486_run : box27686_15_gram485_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_15_gram486_run0 :=
  box27686_15_gram486_run0_eq

private def box27686_15_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram486_run0 0 0 1 10 (67952274218334) false).map Grid.toRows)
private def box27686_15_gram486_left : Option (Grid 12) := box27686_15_gram486_leftRows.map Grid.ofRows
private theorem box27686_15_gram486_left_eq : splitChild? row27686Orientation.signs box27686_15_gram486_run0 0 0 1 10 (67952274218334) false = box27686_15_gram486_left := by decide +kernel

private def box27686_15_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram486_run0 0 0 1 10 (67952274218334) true).map Grid.toRows)
private def box27686_15_gram486_right : Option (Grid 12) := box27686_15_gram486_rightRows.map Grid.ofRows
private theorem box27686_15_gram486_right_eq : splitChild? row27686Orientation.signs box27686_15_gram486_run0 0 0 1 10 (67952274218334) true = box27686_15_gram486_right := by decide +kernel

private def box27686_15_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram486_left.bind (run row27686Orientation.signs 4 0x3210217332102173))).map Grid.toRows)
private def box27686_15_gram487_run0 : Option (Grid 12) := box27686_15_gram487_run0Rows.map Grid.ofRows
private theorem box27686_15_gram487_run0_eq : (box27686_15_gram486_left.bind (run row27686Orientation.signs 4 0x3210217332102173)) = box27686_15_gram487_run0 := by decide +kernel

private theorem box27686_15_gram487_run : box27686_15_gram486_left.bind (run row27686Orientation.signs 4 0x3210217332102173) = box27686_15_gram487_run0 :=
  box27686_15_gram487_run0_eq

private def box27686_15_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram487_run0 0 0 1 7 (-153431845380105) false).map Grid.toRows)
private def box27686_15_gram487_left : Option (Grid 12) := box27686_15_gram487_leftRows.map Grid.ofRows
private theorem box27686_15_gram487_left_eq : splitChild? row27686Orientation.signs box27686_15_gram487_run0 0 0 1 7 (-153431845380105) false = box27686_15_gram487_left := by decide +kernel

private def box27686_15_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram487_run0 0 0 1 7 (-153431845380105) true).map Grid.toRows)
private def box27686_15_gram487_right : Option (Grid 12) := box27686_15_gram487_rightRows.map Grid.ofRows
private theorem box27686_15_gram487_right_eq : splitChild? row27686Orientation.signs box27686_15_gram487_run0 0 0 1 7 (-153431845380105) true = box27686_15_gram487_right := by decide +kernel

private def box27686_15_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram487_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_15_gram488_run0 : Option (Grid 12) := box27686_15_gram488_run0Rows.map Grid.ofRows
private theorem box27686_15_gram488_run0_eq : (box27686_15_gram487_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_15_gram488_run0 := by decide +kernel

private theorem box27686_15_gram488_run : box27686_15_gram487_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_15_gram488_run0 :=
  box27686_15_gram488_run0_eq

def box27686_15_gram488 : Tree 12 := .close 3 0x321021733271
private theorem box27686_15_gram488_checked : box27686_15_gram488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram487_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram488_run (by decide +kernel)

private def box27686_15_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram487_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_15_gram489_run0 : Option (Grid 12) := box27686_15_gram489_run0Rows.map Grid.ofRows
private theorem box27686_15_gram489_run0_eq : (box27686_15_gram487_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_15_gram489_run0 := by decide +kernel

private theorem box27686_15_gram489_run : box27686_15_gram487_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_15_gram489_run0 :=
  box27686_15_gram489_run0_eq

private def box27686_15_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram489_run0 0 0 3 7 (39420056558376) false).map Grid.toRows)
private def box27686_15_gram489_left : Option (Grid 12) := box27686_15_gram489_leftRows.map Grid.ofRows
private theorem box27686_15_gram489_left_eq : splitChild? row27686Orientation.signs box27686_15_gram489_run0 0 0 3 7 (39420056558376) false = box27686_15_gram489_left := by decide +kernel

private def box27686_15_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram489_run0 0 0 3 7 (39420056558376) true).map Grid.toRows)
private def box27686_15_gram489_right : Option (Grid 12) := box27686_15_gram489_rightRows.map Grid.ofRows
private theorem box27686_15_gram489_right_eq : splitChild? row27686Orientation.signs box27686_15_gram489_run0 0 0 3 7 (39420056558376) true = box27686_15_gram489_right := by decide +kernel

private theorem box27686_15_gram490_run : box27686_15_gram489_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram489_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram489_left

private def box27686_15_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram489_left 0 0 1 10 (44820424855727) false).map Grid.toRows)
private def box27686_15_gram490_left : Option (Grid 12) := box27686_15_gram490_leftRows.map Grid.ofRows
private theorem box27686_15_gram490_left_eq : splitChild? row27686Orientation.signs box27686_15_gram489_left 0 0 1 10 (44820424855727) false = box27686_15_gram490_left := by decide +kernel

private def box27686_15_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram489_left 0 0 1 10 (44820424855727) true).map Grid.toRows)
private def box27686_15_gram490_right : Option (Grid 12) := box27686_15_gram490_rightRows.map Grid.ofRows
private theorem box27686_15_gram490_right_eq : splitChild? row27686Orientation.signs box27686_15_gram489_left 0 0 1 10 (44820424855727) true = box27686_15_gram490_right := by decide +kernel

private def box27686_15_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram490_left.bind (run row27686Orientation.signs 5 0x2173765385a175a154a1))).map Grid.toRows)
private def box27686_15_gram491_run0 : Option (Grid 12) := box27686_15_gram491_run0Rows.map Grid.ofRows
private theorem box27686_15_gram491_run0_eq : (box27686_15_gram490_left.bind (run row27686Orientation.signs 5 0x2173765385a175a154a1)) = box27686_15_gram491_run0 := by decide +kernel

private theorem box27686_15_gram491_run : box27686_15_gram490_left.bind (run row27686Orientation.signs 5 0x2173765385a175a154a1) = box27686_15_gram491_run0 :=
  box27686_15_gram491_run0_eq

private def box27686_15_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram491_run0 0 0 1 7 (-133823909161827) false).map Grid.toRows)
private def box27686_15_gram491_left : Option (Grid 12) := box27686_15_gram491_leftRows.map Grid.ofRows
private theorem box27686_15_gram491_left_eq : splitChild? row27686Orientation.signs box27686_15_gram491_run0 0 0 1 7 (-133823909161827) false = box27686_15_gram491_left := by decide +kernel

private def box27686_15_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram491_run0 0 0 1 7 (-133823909161827) true).map Grid.toRows)
private def box27686_15_gram491_right : Option (Grid 12) := box27686_15_gram491_rightRows.map Grid.ofRows
private theorem box27686_15_gram491_right_eq : splitChild? row27686Orientation.signs box27686_15_gram491_run0 0 0 1 7 (-133823909161827) true = box27686_15_gram491_right := by decide +kernel

private def box27686_15_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram491_left.bind (run row27686Orientation.signs 32 0x8194918484939863635286a184a14371a6516370321052a784a561a5a6759673617375637653a271a2518521637043709740823021306320321052a7637591749173217376536372607275a1a4715471a27132717031))).map Grid.toRows)
private def box27686_15_gram492_run0 : Option (Grid 12) := box27686_15_gram492_run0Rows.map Grid.ofRows
private theorem box27686_15_gram492_run0_eq : (box27686_15_gram491_left.bind (run row27686Orientation.signs 32 0x8194918484939863635286a184a14371a6516370321052a784a561a5a6759673617375637653a271a2518521637043709740823021306320321052a7637591749173217376536372607275a1a4715471a27132717031)) = box27686_15_gram492_run0 := by decide +kernel

private def box27686_15_gram492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram492_run0.bind (run row27686Orientation.signs 11 0x8194918484939863635286a184a14371a65163703210))).map Grid.toRows)
private def box27686_15_gram492_run32 : Option (Grid 12) := box27686_15_gram492_run32Rows.map Grid.ofRows
private theorem box27686_15_gram492_run32_eq : (box27686_15_gram492_run0.bind (run row27686Orientation.signs 11 0x8194918484939863635286a184a14371a65163703210)) = box27686_15_gram492_run32 := by decide +kernel

private theorem box27686_15_gram492_run : box27686_15_gram491_left.bind (run row27686Orientation.signs 43 0x8194918484939863635286a184a14371a6516370321052a784a561a5a6759673617375637653a271a2518521637043709740823021306320321052a7637591749173217376536372607275a1a4715471a27132717031) = box27686_15_gram492_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x8194918484939863635286a184a14371a6516370321052a784a561a5a6759673617375637653a271a2518521637043709740823021306320321052a7637591749173217376536372607275a1a4715471a27132717031 box27686_15_gram492_run0_eq (box27686_15_gram492_run32_eq)

def box27686_15_gram492 : Tree 12 := .close 43 0x8194918484939863635286a184a14371a6516370321052a784a561a5a6759673617375637653a271a2518521637043709740823021306320321052a7637591749173217376536372607275a1a4715471a27132717031
private theorem box27686_15_gram492_checked : box27686_15_gram492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram491_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram492_run (by decide +kernel)

private def box27686_15_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram491_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031))).map Grid.toRows)
private def box27686_15_gram493_run0 : Option (Grid 12) := box27686_15_gram493_run0Rows.map Grid.ofRows
private theorem box27686_15_gram493_run0_eq : (box27686_15_gram491_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031)) = box27686_15_gram493_run0 := by decide +kernel

private theorem box27686_15_gram493_run : box27686_15_gram491_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031) = box27686_15_gram493_run0 :=
  box27686_15_gram493_run0_eq

def box27686_15_gram493 : Tree 12 := .close 11 0x987387a19871974087a3a341403143714370a4717031
private theorem box27686_15_gram493_checked : box27686_15_gram493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram491_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram493_run (by decide +kernel)

def box27686_15_gram491 : Tree 12 := .split 5 0x2173765385a175a154a1 1 7 (-133823909161827) box27686_15_gram492 box27686_15_gram493
private theorem box27686_15_gram491_checked : box27686_15_gram491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram490_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram491_run box27686_15_gram491_left_eq box27686_15_gram491_right_eq box27686_15_gram492_checked box27686_15_gram493_checked

private theorem box27686_15_gram494_run : box27686_15_gram490_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram490_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram490_right

private def box27686_15_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram490_right 0 0 1 7 (-133823909161827) false).map Grid.toRows)
private def box27686_15_gram494_left : Option (Grid 12) := box27686_15_gram494_leftRows.map Grid.ofRows
private theorem box27686_15_gram494_left_eq : splitChild? row27686Orientation.signs box27686_15_gram490_right 0 0 1 7 (-133823909161827) false = box27686_15_gram494_left := by decide +kernel

private def box27686_15_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram490_right 0 0 1 7 (-133823909161827) true).map Grid.toRows)
private def box27686_15_gram494_right : Option (Grid 12) := box27686_15_gram494_rightRows.map Grid.ofRows
private theorem box27686_15_gram494_right_eq : splitChild? row27686Orientation.signs box27686_15_gram490_right 0 0 1 7 (-133823909161827) true = box27686_15_gram494_right := by decide +kernel

private def box27686_15_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram494_left.bind (run row27686Orientation.signs 19 0xa194a9839871a3419870974087a380a3a07390734371a941a3414370974091749173a4717031))).map Grid.toRows)
private def box27686_15_gram495_run0 : Option (Grid 12) := box27686_15_gram495_run0Rows.map Grid.ofRows
private theorem box27686_15_gram495_run0_eq : (box27686_15_gram494_left.bind (run row27686Orientation.signs 19 0xa194a9839871a3419870974087a380a3a07390734371a941a3414370974091749173a4717031)) = box27686_15_gram495_run0 := by decide +kernel

private theorem box27686_15_gram495_run : box27686_15_gram494_left.bind (run row27686Orientation.signs 19 0xa194a9839871a3419870974087a380a3a07390734371a941a3414370974091749173a4717031) = box27686_15_gram495_run0 :=
  box27686_15_gram495_run0_eq

def box27686_15_gram495 : Tree 12 := .close 19 0xa194a9839871a3419870974087a380a3a07390734371a941a3414370974091749173a4717031
private theorem box27686_15_gram495_checked : box27686_15_gram495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram494_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram495_run (by decide +kernel)

private def box27686_15_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram494_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031))).map Grid.toRows)
private def box27686_15_gram496_run0 : Option (Grid 12) := box27686_15_gram496_run0Rows.map Grid.ofRows
private theorem box27686_15_gram496_run0_eq : (box27686_15_gram494_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031)) = box27686_15_gram496_run0 := by decide +kernel

private theorem box27686_15_gram496_run : box27686_15_gram494_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031) = box27686_15_gram496_run0 :=
  box27686_15_gram496_run0_eq

def box27686_15_gram496 : Tree 12 := .close 12 0x987387a19870974087a3a34140314371435154a1a4717031
private theorem box27686_15_gram496_checked : box27686_15_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram494_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram496_run (by decide +kernel)

def box27686_15_gram494 : Tree 12 := .split 0 0x0 1 7 (-133823909161827) box27686_15_gram495 box27686_15_gram496
private theorem box27686_15_gram494_checked : box27686_15_gram494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram490_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram494_run box27686_15_gram494_left_eq box27686_15_gram494_right_eq box27686_15_gram495_checked box27686_15_gram496_checked

def box27686_15_gram490 : Tree 12 := .split 0 0x0 1 10 (44820424855727) box27686_15_gram491 box27686_15_gram494
private theorem box27686_15_gram490_checked : box27686_15_gram490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram489_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram490_run box27686_15_gram490_left_eq box27686_15_gram490_right_eq box27686_15_gram491_checked box27686_15_gram494_checked

private def box27686_15_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram489_right.bind (run row27686Orientation.signs 9 0x321082739231213032109230213091733271))).map Grid.toRows)
private def box27686_15_gram497_run0 : Option (Grid 12) := box27686_15_gram497_run0Rows.map Grid.ofRows
private theorem box27686_15_gram497_run0_eq : (box27686_15_gram489_right.bind (run row27686Orientation.signs 9 0x321082739231213032109230213091733271)) = box27686_15_gram497_run0 := by decide +kernel

private theorem box27686_15_gram497_run : box27686_15_gram489_right.bind (run row27686Orientation.signs 9 0x321082739231213032109230213091733271) = box27686_15_gram497_run0 :=
  box27686_15_gram497_run0_eq

private def box27686_15_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram497_run0 0 0 1 10 (44820424855727) false).map Grid.toRows)
private def box27686_15_gram497_left : Option (Grid 12) := box27686_15_gram497_leftRows.map Grid.ofRows
private theorem box27686_15_gram497_left_eq : splitChild? row27686Orientation.signs box27686_15_gram497_run0 0 0 1 10 (44820424855727) false = box27686_15_gram497_left := by decide +kernel

private def box27686_15_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram497_run0 0 0 1 10 (44820424855727) true).map Grid.toRows)
private def box27686_15_gram497_right : Option (Grid 12) := box27686_15_gram497_rightRows.map Grid.ofRows
private theorem box27686_15_gram497_right_eq : splitChild? row27686Orientation.signs box27686_15_gram497_run0 0 0 1 10 (44820424855727) true = box27686_15_gram497_right := by decide +kernel

private def box27686_15_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram497_left.bind (run row27686Orientation.signs 1 0xa251))).map Grid.toRows)
private def box27686_15_gram498_run0 : Option (Grid 12) := box27686_15_gram498_run0Rows.map Grid.ofRows
private theorem box27686_15_gram498_run0_eq : (box27686_15_gram497_left.bind (run row27686Orientation.signs 1 0xa251)) = box27686_15_gram498_run0 := by decide +kernel

private theorem box27686_15_gram498_run : box27686_15_gram497_left.bind (run row27686Orientation.signs 1 0xa251) = box27686_15_gram498_run0 :=
  box27686_15_gram498_run0_eq

private def box27686_15_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram498_run0 0 0 1 7 (-133823909161827) false).map Grid.toRows)
private def box27686_15_gram498_left : Option (Grid 12) := box27686_15_gram498_leftRows.map Grid.ofRows
private theorem box27686_15_gram498_left_eq : splitChild? row27686Orientation.signs box27686_15_gram498_run0 0 0 1 7 (-133823909161827) false = box27686_15_gram498_left := by decide +kernel

private def box27686_15_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram498_run0 0 0 1 7 (-133823909161827) true).map Grid.toRows)
private def box27686_15_gram498_right : Option (Grid 12) := box27686_15_gram498_rightRows.map Grid.ofRows
private theorem box27686_15_gram498_right_eq : splitChild? row27686Orientation.signs box27686_15_gram498_run0 0 0 1 7 (-133823909161827) true = box27686_15_gram498_right := by decide +kernel

private def box27686_15_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram498_left.bind (run row27686Orientation.signs 8 0x9174978391739832873282a1a2713271))).map Grid.toRows)
private def box27686_15_gram499_run0 : Option (Grid 12) := box27686_15_gram499_run0Rows.map Grid.ofRows
private theorem box27686_15_gram499_run0_eq : (box27686_15_gram498_left.bind (run row27686Orientation.signs 8 0x9174978391739832873282a1a2713271)) = box27686_15_gram499_run0 := by decide +kernel

private theorem box27686_15_gram499_run : box27686_15_gram498_left.bind (run row27686Orientation.signs 8 0x9174978391739832873282a1a2713271) = box27686_15_gram499_run0 :=
  box27686_15_gram499_run0_eq

def box27686_15_gram499 : Tree 12 := .close 8 0x9174978391739832873282a1a2713271
private theorem box27686_15_gram499_checked : box27686_15_gram499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram498_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram499_run (by decide +kernel)

private def box27686_15_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram498_right.bind (run row27686Orientation.signs 5 0xa32175a142a1a471a271))).map Grid.toRows)
private def box27686_15_gram500_run0 : Option (Grid 12) := box27686_15_gram500_run0Rows.map Grid.ofRows
private theorem box27686_15_gram500_run0_eq : (box27686_15_gram498_right.bind (run row27686Orientation.signs 5 0xa32175a142a1a471a271)) = box27686_15_gram500_run0 := by decide +kernel

private theorem box27686_15_gram500_run : box27686_15_gram498_right.bind (run row27686Orientation.signs 5 0xa32175a142a1a471a271) = box27686_15_gram500_run0 :=
  box27686_15_gram500_run0_eq

private def box27686_15_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram500_run0 0 0 3 7 (51371721832347) false).map Grid.toRows)
private def box27686_15_gram500_left : Option (Grid 12) := box27686_15_gram500_leftRows.map Grid.ofRows
private theorem box27686_15_gram500_left_eq : splitChild? row27686Orientation.signs box27686_15_gram500_run0 0 0 3 7 (51371721832347) false = box27686_15_gram500_left := by decide +kernel

private def box27686_15_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram500_run0 0 0 3 7 (51371721832347) true).map Grid.toRows)
private def box27686_15_gram500_right : Option (Grid 12) := box27686_15_gram500_rightRows.map Grid.ofRows
private theorem box27686_15_gram500_right_eq : splitChild? row27686Orientation.signs box27686_15_gram500_run0 0 0 3 7 (51371721832347) true = box27686_15_gram500_right := by decide +kernel

private def box27686_15_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram500_left.bind (run row27686Orientation.signs 19 0xa84184a08490984084a58493807385a29832873282a154714371a0838273a0734372a3717031))).map Grid.toRows)
private def box27686_15_gram501_run0 : Option (Grid 12) := box27686_15_gram501_run0Rows.map Grid.ofRows
private theorem box27686_15_gram501_run0_eq : (box27686_15_gram500_left.bind (run row27686Orientation.signs 19 0xa84184a08490984084a58493807385a29832873282a154714371a0838273a0734372a3717031)) = box27686_15_gram501_run0 := by decide +kernel

private theorem box27686_15_gram501_run : box27686_15_gram500_left.bind (run row27686Orientation.signs 19 0xa84184a08490984084a58493807385a29832873282a154714371a0838273a0734372a3717031) = box27686_15_gram501_run0 :=
  box27686_15_gram501_run0_eq

def box27686_15_gram501 : Tree 12 := .close 19 0xa84184a08490984084a58493807385a29832873282a154714371a0838273a0734372a3717031
private theorem box27686_15_gram501_checked : box27686_15_gram501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram500_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram501_run (by decide +kernel)

private def box27686_15_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram500_right.bind (run row27686Orientation.signs 15 0x987387a2983282a1a281a25192319740213082a782739173327187317031))).map Grid.toRows)
private def box27686_15_gram502_run0 : Option (Grid 12) := box27686_15_gram502_run0Rows.map Grid.ofRows
private theorem box27686_15_gram502_run0_eq : (box27686_15_gram500_right.bind (run row27686Orientation.signs 15 0x987387a2983282a1a281a25192319740213082a782739173327187317031)) = box27686_15_gram502_run0 := by decide +kernel

private theorem box27686_15_gram502_run : box27686_15_gram500_right.bind (run row27686Orientation.signs 15 0x987387a2983282a1a281a25192319740213082a782739173327187317031) = box27686_15_gram502_run0 :=
  box27686_15_gram502_run0_eq

def box27686_15_gram502 : Tree 12 := .close 15 0x987387a2983282a1a281a25192319740213082a782739173327187317031
private theorem box27686_15_gram502_checked : box27686_15_gram502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram500_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram502_run (by decide +kernel)

def box27686_15_gram500 : Tree 12 := .split 5 0xa32175a142a1a471a271 3 7 (51371721832347) box27686_15_gram501 box27686_15_gram502
private theorem box27686_15_gram500_checked : box27686_15_gram500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram498_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram500_run box27686_15_gram500_left_eq box27686_15_gram500_right_eq box27686_15_gram501_checked box27686_15_gram502_checked

def box27686_15_gram498 : Tree 12 := .split 1 0xa251 1 7 (-133823909161827) box27686_15_gram499 box27686_15_gram500
private theorem box27686_15_gram498_checked : box27686_15_gram498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram497_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram498_run box27686_15_gram498_left_eq box27686_15_gram498_right_eq box27686_15_gram499_checked box27686_15_gram500_checked

private theorem box27686_15_gram503_run : box27686_15_gram497_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram497_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram497_right

private def box27686_15_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram497_right 0 0 1 7 (-133823909161827) false).map Grid.toRows)
private def box27686_15_gram503_left : Option (Grid 12) := box27686_15_gram503_leftRows.map Grid.ofRows
private theorem box27686_15_gram503_left_eq : splitChild? row27686Orientation.signs box27686_15_gram497_right 0 0 1 7 (-133823909161827) false = box27686_15_gram503_left := by decide +kernel

private def box27686_15_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram497_right 0 0 1 7 (-133823909161827) true).map Grid.toRows)
private def box27686_15_gram503_right : Option (Grid 12) := box27686_15_gram503_rightRows.map Grid.ofRows
private theorem box27686_15_gram503_right_eq : splitChild? row27686Orientation.signs box27686_15_gram497_right 0 0 1 7 (-133823909161827) true = box27686_15_gram503_right := by decide +kernel

private def box27686_15_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram503_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_15_gram504_run0 : Option (Grid 12) := box27686_15_gram504_run0Rows.map Grid.ofRows
private theorem box27686_15_gram504_run0_eq : (box27686_15_gram503_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_15_gram504_run0 := by decide +kernel

private theorem box27686_15_gram504_run : box27686_15_gram503_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_15_gram504_run0 :=
  box27686_15_gram504_run0_eq

def box27686_15_gram504 : Tree 12 := .close 2 0x31203271
private theorem box27686_15_gram504_checked : box27686_15_gram504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram503_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram504_run (by decide +kernel)

private def box27686_15_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram503_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_15_gram505_run0 : Option (Grid 12) := box27686_15_gram505_run0Rows.map Grid.ofRows
private theorem box27686_15_gram505_run0_eq : (box27686_15_gram503_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_15_gram505_run0 := by decide +kernel

private theorem box27686_15_gram505_run : box27686_15_gram503_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_15_gram505_run0 :=
  box27686_15_gram505_run0_eq

private def box27686_15_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram505_run0 0 0 3 7 (51371721832347) false).map Grid.toRows)
private def box27686_15_gram505_left : Option (Grid 12) := box27686_15_gram505_leftRows.map Grid.ofRows
private theorem box27686_15_gram505_left_eq : splitChild? row27686Orientation.signs box27686_15_gram505_run0 0 0 3 7 (51371721832347) false = box27686_15_gram505_left := by decide +kernel

private def box27686_15_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram505_run0 0 0 3 7 (51371721832347) true).map Grid.toRows)
private def box27686_15_gram505_right : Option (Grid 12) := box27686_15_gram505_rightRows.map Grid.ofRows
private theorem box27686_15_gram505_right_eq : splitChild? row27686Orientation.signs box27686_15_gram505_run0 0 0 3 7 (51371721832347) true = box27686_15_gram505_right := by decide +kernel

private def box27686_15_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram505_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_15_gram506_run0 : Option (Grid 12) := box27686_15_gram506_run0Rows.map Grid.ofRows
private theorem box27686_15_gram506_run0_eq : (box27686_15_gram505_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_15_gram506_run0 := by decide +kernel

private theorem box27686_15_gram506_run : box27686_15_gram505_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_15_gram506_run0 :=
  box27686_15_gram506_run0_eq

def box27686_15_gram506 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_15_gram506_checked : box27686_15_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram505_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram506_run (by decide +kernel)

private def box27686_15_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram505_right.bind (run row27686Orientation.signs 18 0x90a8a983a083a07380739832873282a1a271a9419231a3212130a2738273917332717031))).map Grid.toRows)
private def box27686_15_gram507_run0 : Option (Grid 12) := box27686_15_gram507_run0Rows.map Grid.ofRows
private theorem box27686_15_gram507_run0_eq : (box27686_15_gram505_right.bind (run row27686Orientation.signs 18 0x90a8a983a083a07380739832873282a1a271a9419231a3212130a2738273917332717031)) = box27686_15_gram507_run0 := by decide +kernel

private theorem box27686_15_gram507_run : box27686_15_gram505_right.bind (run row27686Orientation.signs 18 0x90a8a983a083a07380739832873282a1a271a9419231a3212130a2738273917332717031) = box27686_15_gram507_run0 :=
  box27686_15_gram507_run0_eq

def box27686_15_gram507 : Tree 12 := .close 18 0x90a8a983a083a07380739832873282a1a271a9419231a3212130a2738273917332717031
private theorem box27686_15_gram507_checked : box27686_15_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram505_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram507_run (by decide +kernel)

def box27686_15_gram505 : Tree 12 := .split 4 0xa341435154a1a471 3 7 (51371721832347) box27686_15_gram506 box27686_15_gram507
private theorem box27686_15_gram505_checked : box27686_15_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram503_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram505_run box27686_15_gram505_left_eq box27686_15_gram505_right_eq box27686_15_gram506_checked box27686_15_gram507_checked

def box27686_15_gram503 : Tree 12 := .split 0 0x0 1 7 (-133823909161827) box27686_15_gram504 box27686_15_gram505
private theorem box27686_15_gram503_checked : box27686_15_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram497_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram503_run box27686_15_gram503_left_eq box27686_15_gram503_right_eq box27686_15_gram504_checked box27686_15_gram505_checked

def box27686_15_gram497 : Tree 12 := .split 9 0x321082739231213032109230213091733271 1 10 (44820424855727) box27686_15_gram498 box27686_15_gram503
private theorem box27686_15_gram497_checked : box27686_15_gram497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram489_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram497_run box27686_15_gram497_left_eq box27686_15_gram497_right_eq box27686_15_gram498_checked box27686_15_gram503_checked

def box27686_15_gram489 : Tree 12 := .split 1 0x9741 3 7 (39420056558376) box27686_15_gram490 box27686_15_gram497
private theorem box27686_15_gram489_checked : box27686_15_gram489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram487_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram489_run box27686_15_gram489_left_eq box27686_15_gram489_right_eq box27686_15_gram490_checked box27686_15_gram497_checked

def box27686_15_gram487 : Tree 12 := .split 4 0x3210217332102173 1 7 (-153431845380105) box27686_15_gram488 box27686_15_gram489
private theorem box27686_15_gram487_checked : box27686_15_gram487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram486_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram487_run box27686_15_gram487_left_eq box27686_15_gram487_right_eq box27686_15_gram488_checked box27686_15_gram489_checked

private def box27686_15_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram486_right.bind (run row27686Orientation.signs 2 0x321021a7))).map Grid.toRows)
private def box27686_15_gram508_run0 : Option (Grid 12) := box27686_15_gram508_run0Rows.map Grid.ofRows
private theorem box27686_15_gram508_run0_eq : (box27686_15_gram486_right.bind (run row27686Orientation.signs 2 0x321021a7)) = box27686_15_gram508_run0 := by decide +kernel

private theorem box27686_15_gram508_run : box27686_15_gram486_right.bind (run row27686Orientation.signs 2 0x321021a7) = box27686_15_gram508_run0 :=
  box27686_15_gram508_run0_eq

private def box27686_15_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram508_run0 0 0 1 7 (-153431845380105) false).map Grid.toRows)
private def box27686_15_gram508_left : Option (Grid 12) := box27686_15_gram508_leftRows.map Grid.ofRows
private theorem box27686_15_gram508_left_eq : splitChild? row27686Orientation.signs box27686_15_gram508_run0 0 0 1 7 (-153431845380105) false = box27686_15_gram508_left := by decide +kernel

private def box27686_15_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram508_run0 0 0 1 7 (-153431845380105) true).map Grid.toRows)
private def box27686_15_gram508_right : Option (Grid 12) := box27686_15_gram508_rightRows.map Grid.ofRows
private theorem box27686_15_gram508_right_eq : splitChild? row27686Orientation.signs box27686_15_gram508_run0 0 0 1 7 (-153431845380105) true = box27686_15_gram508_right := by decide +kernel

private def box27686_15_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram508_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_15_gram509_run0 : Option (Grid 12) := box27686_15_gram509_run0Rows.map Grid.ofRows
private theorem box27686_15_gram509_run0_eq : (box27686_15_gram508_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_15_gram509_run0 := by decide +kernel

private theorem box27686_15_gram509_run : box27686_15_gram508_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_15_gram509_run0 :=
  box27686_15_gram509_run0_eq

def box27686_15_gram509 : Tree 12 := .close 3 0x321021733271
private theorem box27686_15_gram509_checked : box27686_15_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram508_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram509_run (by decide +kernel)

private def box27686_15_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram508_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_15_gram510_run0 : Option (Grid 12) := box27686_15_gram510_run0Rows.map Grid.ofRows
private theorem box27686_15_gram510_run0_eq : (box27686_15_gram508_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_15_gram510_run0 := by decide +kernel

private theorem box27686_15_gram510_run : box27686_15_gram508_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_15_gram510_run0 :=
  box27686_15_gram510_run0_eq

private def box27686_15_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram510_run0 0 0 3 7 (39420056558376) false).map Grid.toRows)
private def box27686_15_gram510_left : Option (Grid 12) := box27686_15_gram510_leftRows.map Grid.ofRows
private theorem box27686_15_gram510_left_eq : splitChild? row27686Orientation.signs box27686_15_gram510_run0 0 0 3 7 (39420056558376) false = box27686_15_gram510_left := by decide +kernel

private def box27686_15_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram510_run0 0 0 3 7 (39420056558376) true).map Grid.toRows)
private def box27686_15_gram510_right : Option (Grid 12) := box27686_15_gram510_rightRows.map Grid.ofRows
private theorem box27686_15_gram510_right_eq : splitChild? row27686Orientation.signs box27686_15_gram510_run0 0 0 3 7 (39420056558376) true = box27686_15_gram510_right := by decide +kernel

private def box27686_15_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram510_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_15_gram511_run0 : Option (Grid 12) := box27686_15_gram511_run0Rows.map Grid.ofRows
private theorem box27686_15_gram511_run0_eq : (box27686_15_gram510_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_15_gram511_run0 := by decide +kernel

private theorem box27686_15_gram511_run : box27686_15_gram510_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_15_gram511_run0 :=
  box27686_15_gram511_run0_eq

private def box27686_15_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram511_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram511_left : Option (Grid 12) := box27686_15_gram511_leftRows.map Grid.ofRows
private theorem box27686_15_gram511_left_eq : splitChild? row27686Orientation.signs box27686_15_gram511_run0 0 0 1 10 (91084123580941) false = box27686_15_gram511_left := by decide +kernel

private def box27686_15_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram511_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram511_right : Option (Grid 12) := box27686_15_gram511_rightRows.map Grid.ofRows
private theorem box27686_15_gram511_right_eq : splitChild? row27686Orientation.signs box27686_15_gram511_run0 0 0 1 10 (91084123580941) true = box27686_15_gram511_right := by decide +kernel

private def box27686_15_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram511_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_15_gram512_run0 : Option (Grid 12) := box27686_15_gram512_run0Rows.map Grid.ofRows
private theorem box27686_15_gram512_run0_eq : (box27686_15_gram511_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_15_gram512_run0 := by decide +kernel

private theorem box27686_15_gram512_run : box27686_15_gram511_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_15_gram512_run0 :=
  box27686_15_gram512_run0_eq

private def box27686_15_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram512_run0 0 0 1 7 (-133823909161827) false).map Grid.toRows)
private def box27686_15_gram512_left : Option (Grid 12) := box27686_15_gram512_leftRows.map Grid.ofRows
private theorem box27686_15_gram512_left_eq : splitChild? row27686Orientation.signs box27686_15_gram512_run0 0 0 1 7 (-133823909161827) false = box27686_15_gram512_left := by decide +kernel

private def box27686_15_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram512_run0 0 0 1 7 (-133823909161827) true).map Grid.toRows)
private def box27686_15_gram512_right : Option (Grid 12) := box27686_15_gram512_rightRows.map Grid.ofRows
private theorem box27686_15_gram512_right_eq : splitChild? row27686Orientation.signs box27686_15_gram512_run0 0 0 1 7 (-133823909161827) true = box27686_15_gram512_right := by decide +kernel

private def box27686_15_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram512_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414371435154a1a4717031))).map Grid.toRows)
private def box27686_15_gram513_run0 : Option (Grid 12) := box27686_15_gram513_run0Rows.map Grid.ofRows
private theorem box27686_15_gram513_run0_eq : (box27686_15_gram512_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414371435154a1a4717031)) = box27686_15_gram513_run0 := by decide +kernel

private theorem box27686_15_gram513_run : box27686_15_gram512_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414371435154a1a4717031) = box27686_15_gram513_run0 :=
  box27686_15_gram513_run0_eq

def box27686_15_gram513 : Tree 12 := .close 13 0x987387a19870974087a380a3a073a3414371435154a1a4717031
private theorem box27686_15_gram513_checked : box27686_15_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram512_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram513_run (by decide +kernel)

private def box27686_15_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram512_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341403143717031))).map Grid.toRows)
private def box27686_15_gram514_run0 : Option (Grid 12) := box27686_15_gram514_run0Rows.map Grid.ofRows
private theorem box27686_15_gram514_run0_eq : (box27686_15_gram512_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341403143717031)) = box27686_15_gram514_run0 := by decide +kernel

private theorem box27686_15_gram514_run : box27686_15_gram512_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341403143717031) = box27686_15_gram514_run0 :=
  box27686_15_gram514_run0_eq

def box27686_15_gram514 : Tree 12 := .close 9 0x987387a19871974087a3a341403143717031
private theorem box27686_15_gram514_checked : box27686_15_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram512_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram514_run (by decide +kernel)

def box27686_15_gram512 : Tree 12 := .split 3 0x435154a1a471 1 7 (-133823909161827) box27686_15_gram513 box27686_15_gram514
private theorem box27686_15_gram512_checked : box27686_15_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram511_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram512_run box27686_15_gram512_left_eq box27686_15_gram512_right_eq box27686_15_gram513_checked box27686_15_gram514_checked

private def box27686_15_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram511_right.bind (run row27686Orientation.signs 4 0x435154a1a471a941))).map Grid.toRows)
private def box27686_15_gram515_run0 : Option (Grid 12) := box27686_15_gram515_run0Rows.map Grid.ofRows
private theorem box27686_15_gram515_run0_eq : (box27686_15_gram511_right.bind (run row27686Orientation.signs 4 0x435154a1a471a941)) = box27686_15_gram515_run0 := by decide +kernel

private theorem box27686_15_gram515_run : box27686_15_gram511_right.bind (run row27686Orientation.signs 4 0x435154a1a471a941) = box27686_15_gram515_run0 :=
  box27686_15_gram515_run0_eq

private def box27686_15_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram515_run0 0 0 1 7 (-133823909161827) false).map Grid.toRows)
private def box27686_15_gram515_left : Option (Grid 12) := box27686_15_gram515_leftRows.map Grid.ofRows
private theorem box27686_15_gram515_left_eq : splitChild? row27686Orientation.signs box27686_15_gram515_run0 0 0 1 7 (-133823909161827) false = box27686_15_gram515_left := by decide +kernel

private def box27686_15_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram515_run0 0 0 1 7 (-133823909161827) true).map Grid.toRows)
private def box27686_15_gram515_right : Option (Grid 12) := box27686_15_gram515_rightRows.map Grid.ofRows
private theorem box27686_15_gram515_right_eq : splitChild? row27686Orientation.signs box27686_15_gram515_run0 0 0 1 7 (-133823909161827) true = box27686_15_gram515_right := by decide +kernel

private def box27686_15_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram515_left.bind (run row27686Orientation.signs 32 0xa094a983a073a341a4909870a940974087a3a983a073907380734031a321987097402130321087a3a27390738073a2714351a341403197402130321087a354714351a051a3414031213032102173507375a154a1a471437132717031))).map Grid.toRows)
private def box27686_15_gram516_run0 : Option (Grid 12) := box27686_15_gram516_run0Rows.map Grid.ofRows
private theorem box27686_15_gram516_run0_eq : (box27686_15_gram515_left.bind (run row27686Orientation.signs 32 0xa094a983a073a341a4909870a940974087a3a983a073907380734031a321987097402130321087a3a27390738073a2714351a341403197402130321087a354714351a051a3414031213032102173507375a154a1a471437132717031)) = box27686_15_gram516_run0 := by decide +kernel

private def box27686_15_gram516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram516_run0.bind (run row27686Orientation.signs 14 0xa094a983a073a341a4909870a940974087a3a983a073907380734031))).map Grid.toRows)
private def box27686_15_gram516_run32 : Option (Grid 12) := box27686_15_gram516_run32Rows.map Grid.ofRows
private theorem box27686_15_gram516_run32_eq : (box27686_15_gram516_run0.bind (run row27686Orientation.signs 14 0xa094a983a073a341a4909870a940974087a3a983a073907380734031)) = box27686_15_gram516_run32 := by decide +kernel

private theorem box27686_15_gram516_run : box27686_15_gram515_left.bind (run row27686Orientation.signs 46 0xa094a983a073a341a4909870a940974087a3a983a073907380734031a321987097402130321087a3a27390738073a2714351a341403197402130321087a354714351a051a3414031213032102173507375a154a1a471437132717031) = box27686_15_gram516_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xa094a983a073a341a4909870a940974087a3a983a073907380734031a321987097402130321087a3a27390738073a2714351a341403197402130321087a354714351a051a3414031213032102173507375a154a1a471437132717031 box27686_15_gram516_run0_eq (box27686_15_gram516_run32_eq)

def box27686_15_gram516 : Tree 12 := .close 46 0xa094a983a073a341a4909870a940974087a3a983a073907380734031a321987097402130321087a3a27390738073a2714351a341403197402130321087a354714351a051a3414031213032102173507375a154a1a471437132717031
private theorem box27686_15_gram516_checked : box27686_15_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram515_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram516_run (by decide +kernel)

private def box27686_15_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram515_right.bind (run row27686Orientation.signs 16 0x91749783987387a19870974087a380a3a073a051a34150414031a47143717031))).map Grid.toRows)
private def box27686_15_gram517_run0 : Option (Grid 12) := box27686_15_gram517_run0Rows.map Grid.ofRows
private theorem box27686_15_gram517_run0_eq : (box27686_15_gram515_right.bind (run row27686Orientation.signs 16 0x91749783987387a19870974087a380a3a073a051a34150414031a47143717031)) = box27686_15_gram517_run0 := by decide +kernel

private theorem box27686_15_gram517_run : box27686_15_gram515_right.bind (run row27686Orientation.signs 16 0x91749783987387a19870974087a380a3a073a051a34150414031a47143717031) = box27686_15_gram517_run0 :=
  box27686_15_gram517_run0_eq

def box27686_15_gram517 : Tree 12 := .close 16 0x91749783987387a19870974087a380a3a073a051a34150414031a47143717031
private theorem box27686_15_gram517_checked : box27686_15_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram515_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram517_run (by decide +kernel)

def box27686_15_gram515 : Tree 12 := .split 4 0x435154a1a471a941 1 7 (-133823909161827) box27686_15_gram516 box27686_15_gram517
private theorem box27686_15_gram515_checked : box27686_15_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram511_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram515_run box27686_15_gram515_left_eq box27686_15_gram515_right_eq box27686_15_gram516_checked box27686_15_gram517_checked

def box27686_15_gram511 : Tree 12 := .split 1 0x9173 1 10 (91084123580941) box27686_15_gram512 box27686_15_gram515
private theorem box27686_15_gram511_checked : box27686_15_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram510_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram511_run box27686_15_gram511_left_eq box27686_15_gram511_right_eq box27686_15_gram512_checked box27686_15_gram515_checked

private def box27686_15_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram510_right.bind (run row27686Orientation.signs 5 0x21303210217332717031))).map Grid.toRows)
private def box27686_15_gram518_run0 : Option (Grid 12) := box27686_15_gram518_run0Rows.map Grid.ofRows
private theorem box27686_15_gram518_run0_eq : (box27686_15_gram510_right.bind (run row27686Orientation.signs 5 0x21303210217332717031)) = box27686_15_gram518_run0 := by decide +kernel

private theorem box27686_15_gram518_run : box27686_15_gram510_right.bind (run row27686Orientation.signs 5 0x21303210217332717031) = box27686_15_gram518_run0 :=
  box27686_15_gram518_run0_eq

private def box27686_15_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram518_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram518_left : Option (Grid 12) := box27686_15_gram518_leftRows.map Grid.ofRows
private theorem box27686_15_gram518_left_eq : splitChild? row27686Orientation.signs box27686_15_gram518_run0 0 0 1 10 (91084123580941) false = box27686_15_gram518_left := by decide +kernel

private def box27686_15_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram518_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram518_right : Option (Grid 12) := box27686_15_gram518_rightRows.map Grid.ofRows
private theorem box27686_15_gram518_right_eq : splitChild? row27686Orientation.signs box27686_15_gram518_run0 0 0 1 10 (91084123580941) true = box27686_15_gram518_right := by decide +kernel

private def box27686_15_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram518_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_15_gram519_run0 : Option (Grid 12) := box27686_15_gram519_run0Rows.map Grid.ofRows
private theorem box27686_15_gram519_run0_eq : (box27686_15_gram518_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_15_gram519_run0 := by decide +kernel

private theorem box27686_15_gram519_run : box27686_15_gram518_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_15_gram519_run0 :=
  box27686_15_gram519_run0_eq

private def box27686_15_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram519_run0 0 0 1 7 (-133823909161827) false).map Grid.toRows)
private def box27686_15_gram519_left : Option (Grid 12) := box27686_15_gram519_leftRows.map Grid.ofRows
private theorem box27686_15_gram519_left_eq : splitChild? row27686Orientation.signs box27686_15_gram519_run0 0 0 1 7 (-133823909161827) false = box27686_15_gram519_left := by decide +kernel

private def box27686_15_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram519_run0 0 0 1 7 (-133823909161827) true).map Grid.toRows)
private def box27686_15_gram519_right : Option (Grid 12) := box27686_15_gram519_rightRows.map Grid.ofRows
private theorem box27686_15_gram519_right_eq : splitChild? row27686Orientation.signs box27686_15_gram519_run0 0 0 1 7 (-133823909161827) true = box27686_15_gram519_right := by decide +kernel

private def box27686_15_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram519_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_15_gram520_run0 : Option (Grid 12) := box27686_15_gram520_run0Rows.map Grid.ofRows
private theorem box27686_15_gram520_run0_eq : (box27686_15_gram519_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_15_gram520_run0 := by decide +kernel

private theorem box27686_15_gram520_run : box27686_15_gram519_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_15_gram520_run0 :=
  box27686_15_gram520_run0_eq

def box27686_15_gram520 : Tree 12 := .close 2 0x31203271
private theorem box27686_15_gram520_checked : box27686_15_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram519_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram520_run (by decide +kernel)

private def box27686_15_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram519_right.bind (run row27686Orientation.signs 8 0xa051a941a3414031507375a1a4714371))).map Grid.toRows)
private def box27686_15_gram521_run0 : Option (Grid 12) := box27686_15_gram521_run0Rows.map Grid.ofRows
private theorem box27686_15_gram521_run0_eq : (box27686_15_gram519_right.bind (run row27686Orientation.signs 8 0xa051a941a3414031507375a1a4714371)) = box27686_15_gram521_run0 := by decide +kernel

private theorem box27686_15_gram521_run : box27686_15_gram519_right.bind (run row27686Orientation.signs 8 0xa051a941a3414031507375a1a4714371) = box27686_15_gram521_run0 :=
  box27686_15_gram521_run0_eq

private def box27686_15_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram521_run0 0 0 3 7 (51371721832347) false).map Grid.toRows)
private def box27686_15_gram521_left : Option (Grid 12) := box27686_15_gram521_leftRows.map Grid.ofRows
private theorem box27686_15_gram521_left_eq : splitChild? row27686Orientation.signs box27686_15_gram521_run0 0 0 3 7 (51371721832347) false = box27686_15_gram521_left := by decide +kernel

private def box27686_15_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram521_run0 0 0 3 7 (51371721832347) true).map Grid.toRows)
private def box27686_15_gram521_right : Option (Grid 12) := box27686_15_gram521_rightRows.map Grid.ofRows
private theorem box27686_15_gram521_right_eq : splitChild? row27686Orientation.signs box27686_15_gram521_run0 0 0 3 7 (51371721832347) true = box27686_15_gram521_right := by decide +kernel

private def box27686_15_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram521_left.bind (run row27686Orientation.signs 9 0x987387a19870974087a380a3a073a3717031))).map Grid.toRows)
private def box27686_15_gram522_run0 : Option (Grid 12) := box27686_15_gram522_run0Rows.map Grid.ofRows
private theorem box27686_15_gram522_run0_eq : (box27686_15_gram521_left.bind (run row27686Orientation.signs 9 0x987387a19870974087a380a3a073a3717031)) = box27686_15_gram522_run0 := by decide +kernel

private theorem box27686_15_gram522_run : box27686_15_gram521_left.bind (run row27686Orientation.signs 9 0x987387a19870974087a380a3a073a3717031) = box27686_15_gram522_run0 :=
  box27686_15_gram522_run0_eq

def box27686_15_gram522 : Tree 12 := .close 9 0x987387a19870974087a380a3a073a3717031
private theorem box27686_15_gram522_checked : box27686_15_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram521_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram522_run (by decide +kernel)

private def box27686_15_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram521_right.bind (run row27686Orientation.signs 14 0xa094a9839871a32187a0974021303210a2739173a073807332717031))).map Grid.toRows)
private def box27686_15_gram523_run0 : Option (Grid 12) := box27686_15_gram523_run0Rows.map Grid.ofRows
private theorem box27686_15_gram523_run0_eq : (box27686_15_gram521_right.bind (run row27686Orientation.signs 14 0xa094a9839871a32187a0974021303210a2739173a073807332717031)) = box27686_15_gram523_run0 := by decide +kernel

private theorem box27686_15_gram523_run : box27686_15_gram521_right.bind (run row27686Orientation.signs 14 0xa094a9839871a32187a0974021303210a2739173a073807332717031) = box27686_15_gram523_run0 :=
  box27686_15_gram523_run0_eq

def box27686_15_gram523 : Tree 12 := .close 14 0xa094a9839871a32187a0974021303210a2739173a073807332717031
private theorem box27686_15_gram523_checked : box27686_15_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram521_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram523_run (by decide +kernel)

def box27686_15_gram521 : Tree 12 := .split 8 0xa051a941a3414031507375a1a4714371 3 7 (51371721832347) box27686_15_gram522 box27686_15_gram523
private theorem box27686_15_gram521_checked : box27686_15_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram519_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram521_run box27686_15_gram521_left_eq box27686_15_gram521_right_eq box27686_15_gram522_checked box27686_15_gram523_checked

def box27686_15_gram519 : Tree 12 := .split 3 0x435154a1a471 1 7 (-133823909161827) box27686_15_gram520 box27686_15_gram521
private theorem box27686_15_gram519_checked : box27686_15_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram518_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram519_run box27686_15_gram519_left_eq box27686_15_gram519_right_eq box27686_15_gram520_checked box27686_15_gram521_checked

private def box27686_15_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram518_right.bind (run row27686Orientation.signs 4 0xa051507375a1a941))).map Grid.toRows)
private def box27686_15_gram524_run0 : Option (Grid 12) := box27686_15_gram524_run0Rows.map Grid.ofRows
private theorem box27686_15_gram524_run0_eq : (box27686_15_gram518_right.bind (run row27686Orientation.signs 4 0xa051507375a1a941)) = box27686_15_gram524_run0 := by decide +kernel

private theorem box27686_15_gram524_run : box27686_15_gram518_right.bind (run row27686Orientation.signs 4 0xa051507375a1a941) = box27686_15_gram524_run0 :=
  box27686_15_gram524_run0_eq

private def box27686_15_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram524_run0 0 0 1 7 (-133823909161827) false).map Grid.toRows)
private def box27686_15_gram524_left : Option (Grid 12) := box27686_15_gram524_leftRows.map Grid.ofRows
private theorem box27686_15_gram524_left_eq : splitChild? row27686Orientation.signs box27686_15_gram524_run0 0 0 1 7 (-133823909161827) false = box27686_15_gram524_left := by decide +kernel

private def box27686_15_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram524_run0 0 0 1 7 (-133823909161827) true).map Grid.toRows)
private def box27686_15_gram524_right : Option (Grid 12) := box27686_15_gram524_rightRows.map Grid.ofRows
private theorem box27686_15_gram524_right_eq : splitChild? row27686Orientation.signs box27686_15_gram524_run0 0 0 1 7 (-133823909161827) true = box27686_15_gram524_right := by decide +kernel

private def box27686_15_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram524_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_15_gram525_run0 : Option (Grid 12) := box27686_15_gram525_run0Rows.map Grid.ofRows
private theorem box27686_15_gram525_run0_eq : (box27686_15_gram524_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_15_gram525_run0 := by decide +kernel

private theorem box27686_15_gram525_run : box27686_15_gram524_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_15_gram525_run0 :=
  box27686_15_gram525_run0_eq

def box27686_15_gram525 : Tree 12 := .close 2 0x31203271
private theorem box27686_15_gram525_checked : box27686_15_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram524_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram525_run (by decide +kernel)

private def box27686_15_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram524_right.bind (run row27686Orientation.signs 9 0x87a3a34140314351705175a154a1a4714371))).map Grid.toRows)
private def box27686_15_gram526_run0 : Option (Grid 12) := box27686_15_gram526_run0Rows.map Grid.ofRows
private theorem box27686_15_gram526_run0_eq : (box27686_15_gram524_right.bind (run row27686Orientation.signs 9 0x87a3a34140314351705175a154a1a4714371)) = box27686_15_gram526_run0 := by decide +kernel

private theorem box27686_15_gram526_run : box27686_15_gram524_right.bind (run row27686Orientation.signs 9 0x87a3a34140314351705175a154a1a4714371) = box27686_15_gram526_run0 :=
  box27686_15_gram526_run0_eq

private def box27686_15_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram526_run0 0 0 3 7 (51371721832347) false).map Grid.toRows)
private def box27686_15_gram526_left : Option (Grid 12) := box27686_15_gram526_leftRows.map Grid.ofRows
private theorem box27686_15_gram526_left_eq : splitChild? row27686Orientation.signs box27686_15_gram526_run0 0 0 3 7 (51371721832347) false = box27686_15_gram526_left := by decide +kernel

private def box27686_15_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram526_run0 0 0 3 7 (51371721832347) true).map Grid.toRows)
private def box27686_15_gram526_right : Option (Grid 12) := box27686_15_gram526_rightRows.map Grid.ofRows
private theorem box27686_15_gram526_right_eq : splitChild? row27686Orientation.signs box27686_15_gram526_run0 0 0 3 7 (51371721832347) true = box27686_15_gram526_right := by decide +kernel

private def box27686_15_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram526_left.bind (run row27686Orientation.signs 13 0xa094a9839073a3419870a940974087a3a0738073a37143717031))).map Grid.toRows)
private def box27686_15_gram527_run0 : Option (Grid 12) := box27686_15_gram527_run0Rows.map Grid.ofRows
private theorem box27686_15_gram527_run0_eq : (box27686_15_gram526_left.bind (run row27686Orientation.signs 13 0xa094a9839073a3419870a940974087a3a0738073a37143717031)) = box27686_15_gram527_run0 := by decide +kernel

private theorem box27686_15_gram527_run : box27686_15_gram526_left.bind (run row27686Orientation.signs 13 0xa094a9839073a3419870a940974087a3a0738073a37143717031) = box27686_15_gram527_run0 :=
  box27686_15_gram527_run0_eq

def box27686_15_gram527 : Tree 12 := .close 13 0xa094a9839073a3419870a940974087a3a0738073a37143717031
private theorem box27686_15_gram527_checked : box27686_15_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram526_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram527_run (by decide +kernel)

private def box27686_15_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram526_right.bind (run row27686Orientation.signs 14 0xa983984184a09870a370a940974084a784939173a073807387317031))).map Grid.toRows)
private def box27686_15_gram528_run0 : Option (Grid 12) := box27686_15_gram528_run0Rows.map Grid.ofRows
private theorem box27686_15_gram528_run0_eq : (box27686_15_gram526_right.bind (run row27686Orientation.signs 14 0xa983984184a09870a370a940974084a784939173a073807387317031)) = box27686_15_gram528_run0 := by decide +kernel

private theorem box27686_15_gram528_run : box27686_15_gram526_right.bind (run row27686Orientation.signs 14 0xa983984184a09870a370a940974084a784939173a073807387317031) = box27686_15_gram528_run0 :=
  box27686_15_gram528_run0_eq

def box27686_15_gram528 : Tree 12 := .close 14 0xa983984184a09870a370a940974084a784939173a073807387317031
private theorem box27686_15_gram528_checked : box27686_15_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram526_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram528_run (by decide +kernel)

def box27686_15_gram526 : Tree 12 := .split 9 0x87a3a34140314351705175a154a1a4714371 3 7 (51371721832347) box27686_15_gram527 box27686_15_gram528
private theorem box27686_15_gram526_checked : box27686_15_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram524_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram526_run box27686_15_gram526_left_eq box27686_15_gram526_right_eq box27686_15_gram527_checked box27686_15_gram528_checked

def box27686_15_gram524 : Tree 12 := .split 4 0xa051507375a1a941 1 7 (-133823909161827) box27686_15_gram525 box27686_15_gram526
private theorem box27686_15_gram524_checked : box27686_15_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram518_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram524_run box27686_15_gram524_left_eq box27686_15_gram524_right_eq box27686_15_gram525_checked box27686_15_gram526_checked

def box27686_15_gram518 : Tree 12 := .split 5 0x21303210217332717031 1 10 (91084123580941) box27686_15_gram519 box27686_15_gram524
private theorem box27686_15_gram518_checked : box27686_15_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram510_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram518_run box27686_15_gram518_left_eq box27686_15_gram518_right_eq box27686_15_gram519_checked box27686_15_gram524_checked

def box27686_15_gram510 : Tree 12 := .split 1 0x9741 3 7 (39420056558376) box27686_15_gram511 box27686_15_gram518
private theorem box27686_15_gram510_checked : box27686_15_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram508_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram510_run box27686_15_gram510_left_eq box27686_15_gram510_right_eq box27686_15_gram511_checked box27686_15_gram518_checked

def box27686_15_gram508 : Tree 12 := .split 2 0x321021a7 1 7 (-153431845380105) box27686_15_gram509 box27686_15_gram510
private theorem box27686_15_gram508_checked : box27686_15_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram486_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram508_run box27686_15_gram508_left_eq box27686_15_gram508_right_eq box27686_15_gram509_checked box27686_15_gram510_checked

def box27686_15_gram486 : Tree 12 := .split 1 0x9173 1 10 (67952274218334) box27686_15_gram487 box27686_15_gram508
private theorem box27686_15_gram486_checked : box27686_15_gram486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram485_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram486_run box27686_15_gram486_left_eq box27686_15_gram486_right_eq box27686_15_gram487_checked box27686_15_gram508_checked

private def box27686_15_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram485_right.bind (run row27686Orientation.signs 24 0x73a88793a372a27197417321987097402130321091738073713270328731732121303210713021303210217332717031))).map Grid.toRows)
private def box27686_15_gram529_run0 : Option (Grid 12) := box27686_15_gram529_run0Rows.map Grid.ofRows
private theorem box27686_15_gram529_run0_eq : (box27686_15_gram485_right.bind (run row27686Orientation.signs 24 0x73a88793a372a27197417321987097402130321091738073713270328731732121303210713021303210217332717031)) = box27686_15_gram529_run0 := by decide +kernel

private theorem box27686_15_gram529_run : box27686_15_gram485_right.bind (run row27686Orientation.signs 24 0x73a88793a372a27197417321987097402130321091738073713270328731732121303210713021303210217332717031) = box27686_15_gram529_run0 :=
  box27686_15_gram529_run0_eq

def box27686_15_gram529 : Tree 12 := .close 24 0x73a88793a372a27197417321987097402130321091738073713270328731732121303210713021303210217332717031
private theorem box27686_15_gram529_checked : box27686_15_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram485_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram529_run (by decide +kernel)

def box27686_15_gram485 : Tree 12 := .split 2 0x321021a7 3 7 (63323387106319) box27686_15_gram486 box27686_15_gram529
theorem box27686_15_gram485_checked : box27686_15_gram485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram484_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram485_run box27686_15_gram485_left_eq box27686_15_gram485_right_eq box27686_15_gram486_checked box27686_15_gram529_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
