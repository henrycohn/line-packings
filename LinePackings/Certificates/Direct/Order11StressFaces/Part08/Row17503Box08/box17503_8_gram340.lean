module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram339_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_8_gram340_run0 : Option (Grid 11) := box17503_8_gram340_run0Rows.map Grid.ofRows
private theorem box17503_8_gram340_run0_eq : (box17503_8_gram339_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_8_gram340_run0 := by decide +kernel

private theorem box17503_8_gram340_run : box17503_8_gram339_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_8_gram340_run0 :=
  box17503_8_gram340_run0_eq

private def box17503_8_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram340_run0 0 0 8 10 (-46612339976207) false).map Grid.toRows)
private def box17503_8_gram340_left : Option (Grid 11) := box17503_8_gram340_leftRows.map Grid.ofRows
private theorem box17503_8_gram340_left_eq : splitChild? row17503Orientation.signs box17503_8_gram340_run0 0 0 8 10 (-46612339976207) false = box17503_8_gram340_left := by decide +kernel

private def box17503_8_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram340_run0 0 0 8 10 (-46612339976207) true).map Grid.toRows)
private def box17503_8_gram340_right : Option (Grid 11) := box17503_8_gram340_rightRows.map Grid.ofRows
private theorem box17503_8_gram340_right_eq : splitChild? row17503Orientation.signs box17503_8_gram340_run0 0 0 8 10 (-46612339976207) true = box17503_8_gram340_right := by decide +kernel

private theorem box17503_8_gram341_run : box17503_8_gram340_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram340_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram340_left

private def box17503_8_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram340_left 0 0 1 8 (149137040706825) false).map Grid.toRows)
private def box17503_8_gram341_left : Option (Grid 11) := box17503_8_gram341_leftRows.map Grid.ofRows
private theorem box17503_8_gram341_left_eq : splitChild? row17503Orientation.signs box17503_8_gram340_left 0 0 1 8 (149137040706825) false = box17503_8_gram341_left := by decide +kernel

private def box17503_8_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram340_left 0 0 1 8 (149137040706825) true).map Grid.toRows)
private def box17503_8_gram341_right : Option (Grid 11) := box17503_8_gram341_rightRows.map Grid.ofRows
private theorem box17503_8_gram341_right_eq : splitChild? row17503Orientation.signs box17503_8_gram340_left 0 0 1 8 (149137040706825) true = box17503_8_gram341_right := by decide +kernel

private def box17503_8_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram341_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_8_gram342_run0 : Option (Grid 11) := box17503_8_gram342_run0Rows.map Grid.ofRows
private theorem box17503_8_gram342_run0_eq : (box17503_8_gram341_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_8_gram342_run0 := by decide +kernel

private theorem box17503_8_gram342_run : box17503_8_gram341_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_8_gram342_run0 :=
  box17503_8_gram342_run0_eq

def box17503_8_gram342 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_8_gram342_checked : box17503_8_gram342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram341_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram342_run (by decide +kernel)

private theorem box17503_8_gram343_run : box17503_8_gram341_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram341_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram341_right

private def box17503_8_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram341_right 0 0 1 10 (21366643384856) false).map Grid.toRows)
private def box17503_8_gram343_left : Option (Grid 11) := box17503_8_gram343_leftRows.map Grid.ofRows
private theorem box17503_8_gram343_left_eq : splitChild? row17503Orientation.signs box17503_8_gram341_right 0 0 1 10 (21366643384856) false = box17503_8_gram343_left := by decide +kernel

private def box17503_8_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram341_right 0 0 1 10 (21366643384856) true).map Grid.toRows)
private def box17503_8_gram343_right : Option (Grid 11) := box17503_8_gram343_rightRows.map Grid.ofRows
private theorem box17503_8_gram343_right_eq : splitChild? row17503Orientation.signs box17503_8_gram341_right 0 0 1 10 (21366643384856) true = box17503_8_gram343_right := by decide +kernel

private def box17503_8_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram343_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_8_gram344_run0 : Option (Grid 11) := box17503_8_gram344_run0Rows.map Grid.ofRows
private theorem box17503_8_gram344_run0_eq : (box17503_8_gram343_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_8_gram344_run0 := by decide +kernel

private theorem box17503_8_gram344_run : box17503_8_gram343_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_8_gram344_run0 :=
  box17503_8_gram344_run0_eq

def box17503_8_gram344 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_8_gram344_checked : box17503_8_gram344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram343_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram344_run (by decide +kernel)

private theorem box17503_8_gram345_run : box17503_8_gram343_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram343_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram343_right

private def box17503_8_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram343_right 0 0 8 10 (-71858036567558) false).map Grid.toRows)
private def box17503_8_gram345_left : Option (Grid 11) := box17503_8_gram345_leftRows.map Grid.ofRows
private theorem box17503_8_gram345_left_eq : splitChild? row17503Orientation.signs box17503_8_gram343_right 0 0 8 10 (-71858036567558) false = box17503_8_gram345_left := by decide +kernel

private def box17503_8_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram343_right 0 0 8 10 (-71858036567558) true).map Grid.toRows)
private def box17503_8_gram345_right : Option (Grid 11) := box17503_8_gram345_rightRows.map Grid.ofRows
private theorem box17503_8_gram345_right_eq : splitChild? row17503Orientation.signs box17503_8_gram343_right 0 0 8 10 (-71858036567558) true = box17503_8_gram345_right := by decide +kernel

private def box17503_8_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram345_left.bind (run row17503Orientation.signs 8 0x87a575a1518375a853a851a887a3a381))).map Grid.toRows)
private def box17503_8_gram346_run0 : Option (Grid 11) := box17503_8_gram346_run0Rows.map Grid.ofRows
private theorem box17503_8_gram346_run0_eq : (box17503_8_gram345_left.bind (run row17503Orientation.signs 8 0x87a575a1518375a853a851a887a3a381)) = box17503_8_gram346_run0 := by decide +kernel

private theorem box17503_8_gram346_run : box17503_8_gram345_left.bind (run row17503Orientation.signs 8 0x87a575a1518375a853a851a887a3a381) = box17503_8_gram346_run0 :=
  box17503_8_gram346_run0_eq

private def box17503_8_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram346_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram346_left : Option (Grid 11) := box17503_8_gram346_leftRows.map Grid.ofRows
private theorem box17503_8_gram346_left_eq : splitChild? row17503Orientation.signs box17503_8_gram346_run0 0 0 1 8 (173611780115567) false = box17503_8_gram346_left := by decide +kernel

private def box17503_8_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram346_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram346_right : Option (Grid 11) := box17503_8_gram346_rightRows.map Grid.ofRows
private theorem box17503_8_gram346_right_eq : splitChild? row17503Orientation.signs box17503_8_gram346_run0 0 0 1 8 (173611780115567) true = box17503_8_gram346_right := by decide +kernel

private def box17503_8_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram346_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_8_gram347_run0 : Option (Grid 11) := box17503_8_gram347_run0Rows.map Grid.ofRows
private theorem box17503_8_gram347_run0_eq : (box17503_8_gram346_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_8_gram347_run0 := by decide +kernel

private theorem box17503_8_gram347_run : box17503_8_gram346_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_8_gram347_run0 :=
  box17503_8_gram347_run0_eq

def box17503_8_gram347 : Tree 11 := .close 2 0x817387a1
private theorem box17503_8_gram347_checked : box17503_8_gram347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram346_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram347_run (by decide +kernel)

private def box17503_8_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram346_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a09276a974a07374a172a197817451a25121a05187a0879183708387a175a154a19381a25171a851a887a39183a381))).map Grid.toRows)
private def box17503_8_gram348_run0 : Option (Grid 11) := box17503_8_gram348_run0Rows.map Grid.ofRows
private theorem box17503_8_gram348_run0_eq : (box17503_8_gram346_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a09276a974a07374a172a197817451a25121a05187a0879183708387a175a154a19381a25171a851a887a39183a381)) = box17503_8_gram348_run0 := by decide +kernel

private def box17503_8_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram348_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a09276a974a07374a172a197817451a25121a05187a0879183708387a175a1))).map Grid.toRows)
private def box17503_8_gram348_run8 : Option (Grid 11) := box17503_8_gram348_run8Rows.map Grid.ofRows
private theorem box17503_8_gram348_run8_eq : (box17503_8_gram348_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a09276a974a07374a172a197817451a25121a05187a0879183708387a175a1)) = box17503_8_gram348_run8 := by decide +kernel

private def box17503_8_gram348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram348_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a09276a974a07374a172a197817451))).map Grid.toRows)
private def box17503_8_gram348_run16 : Option (Grid 11) := box17503_8_gram348_run16Rows.map Grid.ofRows
private theorem box17503_8_gram348_run16_eq : (box17503_8_gram348_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a09276a974a07374a172a197817451)) = box17503_8_gram348_run16 := by decide +kernel

private def box17503_8_gram348_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram348_run16.bind (run row17503Orientation.signs 6 0xa94292a142a1a2514251a921))).map Grid.toRows)
private def box17503_8_gram348_run24 : Option (Grid 11) := box17503_8_gram348_run24Rows.map Grid.ofRows
private theorem box17503_8_gram348_run24_eq : (box17503_8_gram348_run16.bind (run row17503Orientation.signs 6 0xa94292a142a1a2514251a921)) = box17503_8_gram348_run24 := by decide +kernel

private theorem box17503_8_gram348_run : box17503_8_gram346_right.bind (run row17503Orientation.signs 30 0xa94292a142a1a2514251a92121a09276a974a07374a172a197817451a25121a05187a0879183708387a175a154a19381a25171a851a887a39183a381) = box17503_8_gram348_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa94292a142a1a2514251a92121a09276a974a07374a172a197817451a25121a05187a0879183708387a175a154a19381a25171a851a887a39183a381 box17503_8_gram348_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa94292a142a1a2514251a92121a09276a974a07374a172a197817451a25121a05187a0879183708387a175a1 box17503_8_gram348_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa94292a142a1a2514251a92121a09276a974a07374a172a197817451 box17503_8_gram348_run16_eq (box17503_8_gram348_run24_eq)))

def box17503_8_gram348 : Tree 11 := .close 30 0xa94292a142a1a2514251a92121a09276a974a07374a172a197817451a25121a05187a0879183708387a175a154a19381a25171a851a887a39183a381
private theorem box17503_8_gram348_checked : box17503_8_gram348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram346_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram348_run (by decide +kernel)

def box17503_8_gram346 : Tree 11 := .split 8 0x87a575a1518375a853a851a887a3a381 1 8 (173611780115567) box17503_8_gram347 box17503_8_gram348
private theorem box17503_8_gram346_checked : box17503_8_gram346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram345_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram346_run box17503_8_gram346_left_eq box17503_8_gram346_right_eq box17503_8_gram347_checked box17503_8_gram348_checked

private def box17503_8_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram345_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_8_gram349_run0 : Option (Grid 11) := box17503_8_gram349_run0Rows.map Grid.ofRows
private theorem box17503_8_gram349_run0_eq : (box17503_8_gram345_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_8_gram349_run0 := by decide +kernel

private theorem box17503_8_gram349_run : box17503_8_gram345_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_8_gram349_run0 :=
  box17503_8_gram349_run0_eq

def box17503_8_gram349 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_8_gram349_checked : box17503_8_gram349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram345_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram349_run (by decide +kernel)

def box17503_8_gram345 : Tree 11 := .split 0 0x0 8 10 (-71858036567558) box17503_8_gram346 box17503_8_gram349
private theorem box17503_8_gram345_checked : box17503_8_gram345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram343_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram345_run box17503_8_gram345_left_eq box17503_8_gram345_right_eq box17503_8_gram346_checked box17503_8_gram349_checked

def box17503_8_gram343 : Tree 11 := .split 0 0x0 1 10 (21366643384856) box17503_8_gram344 box17503_8_gram345
private theorem box17503_8_gram343_checked : box17503_8_gram343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram341_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram343_run box17503_8_gram343_left_eq box17503_8_gram343_right_eq box17503_8_gram344_checked box17503_8_gram345_checked

def box17503_8_gram341 : Tree 11 := .split 0 0x0 1 8 (149137040706825) box17503_8_gram342 box17503_8_gram343
private theorem box17503_8_gram341_checked : box17503_8_gram341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram340_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram341_run box17503_8_gram341_left_eq box17503_8_gram341_right_eq box17503_8_gram342_checked box17503_8_gram343_checked

private def box17503_8_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram340_right.bind (run row17503Orientation.signs 5 0xa831a387a87387a1a381))).map Grid.toRows)
private def box17503_8_gram350_run0 : Option (Grid 11) := box17503_8_gram350_run0Rows.map Grid.ofRows
private theorem box17503_8_gram350_run0_eq : (box17503_8_gram340_right.bind (run row17503Orientation.signs 5 0xa831a387a87387a1a381)) = box17503_8_gram350_run0 := by decide +kernel

private theorem box17503_8_gram350_run : box17503_8_gram340_right.bind (run row17503Orientation.signs 5 0xa831a387a87387a1a381) = box17503_8_gram350_run0 :=
  box17503_8_gram350_run0_eq

def box17503_8_gram350 : Tree 11 := .close 5 0xa831a387a87387a1a381
private theorem box17503_8_gram350_checked : box17503_8_gram350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram340_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram350_run (by decide +kernel)

def box17503_8_gram340 : Tree 11 := .split 1 0xa371 8 10 (-46612339976207) box17503_8_gram341 box17503_8_gram350
theorem box17503_8_gram340_checked : box17503_8_gram340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram339_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram340_run box17503_8_gram340_left_eq box17503_8_gram340_right_eq box17503_8_gram341_checked box17503_8_gram350_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
