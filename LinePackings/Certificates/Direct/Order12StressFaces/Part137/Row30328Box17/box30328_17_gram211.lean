module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_17_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram210_left.bind (run row30328Orientation.signs 4 0x6120b052a0512150))).map Grid.toRows)
private def box30328_17_gram211_run0 : Option (Grid 12) := box30328_17_gram211_run0Rows.map Grid.ofRows
private theorem box30328_17_gram211_run0_eq : (box30328_17_gram210_left.bind (run row30328Orientation.signs 4 0x6120b052a0512150)) = box30328_17_gram211_run0 := by decide +kernel

private theorem box30328_17_gram211_run : box30328_17_gram210_left.bind (run row30328Orientation.signs 4 0x6120b052a0512150) = box30328_17_gram211_run0 :=
  box30328_17_gram211_run0_eq

private def box30328_17_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram211_run0 0 0 0 7 (45816331701842) false).map Grid.toRows)
private def box30328_17_gram211_left : Option (Grid 12) := box30328_17_gram211_leftRows.map Grid.ofRows
private theorem box30328_17_gram211_left_eq : splitChild? row30328Orientation.signs box30328_17_gram211_run0 0 0 0 7 (45816331701842) false = box30328_17_gram211_left := by decide +kernel

private def box30328_17_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram211_run0 0 0 0 7 (45816331701842) true).map Grid.toRows)
private def box30328_17_gram211_right : Option (Grid 12) := box30328_17_gram211_rightRows.map Grid.ofRows
private theorem box30328_17_gram211_right_eq : splitChild? row30328Orientation.signs box30328_17_gram211_run0 0 0 0 7 (45816331701842) true = box30328_17_gram211_right := by decide +kernel

private def box30328_17_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram211_left.bind (run row30328Orientation.signs 3 0x72a0a07272a0))).map Grid.toRows)
private def box30328_17_gram212_run0 : Option (Grid 12) := box30328_17_gram212_run0Rows.map Grid.ofRows
private theorem box30328_17_gram212_run0_eq : (box30328_17_gram211_left.bind (run row30328Orientation.signs 3 0x72a0a07272a0)) = box30328_17_gram212_run0 := by decide +kernel

private theorem box30328_17_gram212_run : box30328_17_gram211_left.bind (run row30328Orientation.signs 3 0x72a0a07272a0) = box30328_17_gram212_run0 :=
  box30328_17_gram212_run0_eq

private def box30328_17_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram212_run0 0 0 5 7 (-185622415560506) false).map Grid.toRows)
private def box30328_17_gram212_left : Option (Grid 12) := box30328_17_gram212_leftRows.map Grid.ofRows
private theorem box30328_17_gram212_left_eq : splitChild? row30328Orientation.signs box30328_17_gram212_run0 0 0 5 7 (-185622415560506) false = box30328_17_gram212_left := by decide +kernel

private def box30328_17_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram212_run0 0 0 5 7 (-185622415560506) true).map Grid.toRows)
private def box30328_17_gram212_right : Option (Grid 12) := box30328_17_gram212_rightRows.map Grid.ofRows
private theorem box30328_17_gram212_right_eq : splitChild? row30328Orientation.signs box30328_17_gram212_run0 0 0 5 7 (-185622415560506) true = box30328_17_gram212_right := by decide +kernel

private def box30328_17_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram212_left.bind (run row30328Orientation.signs 32 0x10b77196917697a2b0a291726172a2b172b1a0b176b0a1b071b061b097a0b2a072a0ba70a270b170217092a672b590a2a672a0726072b052b271b071a051a1b071b072a0a670b170217072b571a5a172a0726072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_17_gram213_run0 : Option (Grid 12) := box30328_17_gram213_run0Rows.map Grid.ofRows
private theorem box30328_17_gram213_run0_eq : (box30328_17_gram212_left.bind (run row30328Orientation.signs 32 0x10b77196917697a2b0a291726172a2b172b1a0b176b0a1b071b061b097a0b2a072a0ba70a270b170217092a672b590a2a672a0726072b052b271b071a051a1b071b072a0a670b170217072b571a5a172a0726072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75)) = box30328_17_gram213_run0 := by decide +kernel

private def box30328_17_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram213_run0.bind (run row30328Orientation.signs 21 0x10b77196917697a2b0a291726172a2b172b1a0b176b0a1b071b061b097a0b2a072a0ba70a270b1702170))).map Grid.toRows)
private def box30328_17_gram213_run32 : Option (Grid 12) := box30328_17_gram213_run32Rows.map Grid.ofRows
private theorem box30328_17_gram213_run32_eq : (box30328_17_gram213_run0.bind (run row30328Orientation.signs 21 0x10b77196917697a2b0a291726172a2b172b1a0b176b0a1b071b061b097a0b2a072a0ba70a270b1702170)) = box30328_17_gram213_run32 := by decide +kernel

private theorem box30328_17_gram213_run : box30328_17_gram212_left.bind (run row30328Orientation.signs 53 0x10b77196917697a2b0a291726172a2b172b1a0b176b0a1b071b061b097a0b2a072a0ba70a270b170217092a672b590a2a672a0726072b052b271b071a051a1b071b072a0a670b170217072b571a5a172a0726072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75) = box30328_17_gram213_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x10b77196917697a2b0a291726172a2b172b1a0b176b0a1b071b061b097a0b2a072a0ba70a270b170217092a672b590a2a672a0726072b052b271b071a051a1b071b072a0a670b170217072b571a5a172a0726072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75 box30328_17_gram213_run0_eq (box30328_17_gram213_run32_eq)

def box30328_17_gram213 : Tree 12 := .close 53 0x10b77196917697a2b0a291726172a2b172b1a0b176b0a1b071b061b097a0b2a072a0ba70a270b170217092a672b590a2a672a0726072b052b271b071a051a1b071b072a0a670b170217072b571a5a172a0726072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75
private theorem box30328_17_gram213_checked : box30328_17_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram212_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram213_run (by decide +kernel)

private def box30328_17_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram212_right.bind (run row30328Orientation.signs 18 0xb052b271b07171b0b1702170721072b571a5a172b052b271712072b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_17_gram214_run0 : Option (Grid 12) := box30328_17_gram214_run0Rows.map Grid.ofRows
private theorem box30328_17_gram214_run0_eq : (box30328_17_gram212_right.bind (run row30328Orientation.signs 18 0xb052b271b07171b0b1702170721072b571a5a172b052b271712072b5b2a571a5b0a5ba75)) = box30328_17_gram214_run0 := by decide +kernel

private theorem box30328_17_gram214_run : box30328_17_gram212_right.bind (run row30328Orientation.signs 18 0xb052b271b07171b0b1702170721072b571a5a172b052b271712072b5b2a571a5b0a5ba75) = box30328_17_gram214_run0 :=
  box30328_17_gram214_run0_eq

def box30328_17_gram214 : Tree 12 := .close 18 0xb052b271b07171b0b1702170721072b571a5a172b052b271712072b5b2a571a5b0a5ba75
private theorem box30328_17_gram214_checked : box30328_17_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram212_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram214_run (by decide +kernel)

def box30328_17_gram212 : Tree 12 := .split 3 0x72a0a07272a0 5 7 (-185622415560506) box30328_17_gram213 box30328_17_gram214
private theorem box30328_17_gram212_checked : box30328_17_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram211_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram212_run box30328_17_gram212_left_eq box30328_17_gram212_right_eq box30328_17_gram213_checked box30328_17_gram214_checked

private theorem box30328_17_gram215_run : box30328_17_gram211_right.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram211_right :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram211_right

private def box30328_17_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram211_right 0 0 5 7 (-185622415560506) false).map Grid.toRows)
private def box30328_17_gram215_left : Option (Grid 12) := box30328_17_gram215_leftRows.map Grid.ofRows
private theorem box30328_17_gram215_left_eq : splitChild? row30328Orientation.signs box30328_17_gram211_right 0 0 5 7 (-185622415560506) false = box30328_17_gram215_left := by decide +kernel

private def box30328_17_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram211_right 0 0 5 7 (-185622415560506) true).map Grid.toRows)
private def box30328_17_gram215_right : Option (Grid 12) := box30328_17_gram215_rightRows.map Grid.ofRows
private theorem box30328_17_gram215_right_eq : splitChild? row30328Orientation.signs box30328_17_gram211_right 0 0 5 7 (-185622415560506) true = box30328_17_gram215_right := by decide +kernel

private def box30328_17_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram215_left.bind (run row30328Orientation.signs 32 0xa072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a072b571a5a072b052b071a051a1b071b0b2a072a071a5b0a5b0a2a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram216_run0 : Option (Grid 12) := box30328_17_gram216_run0Rows.map Grid.ofRows
private theorem box30328_17_gram216_run0_eq : (box30328_17_gram215_left.bind (run row30328Orientation.signs 32 0xa072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a072b571a5a072b052b071a051a1b071b0b2a072a071a5b0a5b0a2a072a05172b5a1b5b2a5ba75)) = box30328_17_gram216_run0 := by decide +kernel

private def box30328_17_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram216_run0.bind (run row30328Orientation.signs 3 0xa072b052b071))).map Grid.toRows)
private def box30328_17_gram216_run32 : Option (Grid 12) := box30328_17_gram216_run32Rows.map Grid.ofRows
private theorem box30328_17_gram216_run32_eq : (box30328_17_gram216_run0.bind (run row30328Orientation.signs 3 0xa072b052b071)) = box30328_17_gram216_run32 := by decide +kernel

private theorem box30328_17_gram216_run : box30328_17_gram215_left.bind (run row30328Orientation.signs 35 0xa072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a072b571a5a072b052b071a051a1b071b0b2a072a071a5b0a5b0a2a072a05172b5a1b5b2a5ba75) = box30328_17_gram216_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0xa072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a072b571a5a072b052b071a051a1b071b0b2a072a071a5b0a5b0a2a072a05172b5a1b5b2a5ba75 box30328_17_gram216_run0_eq (box30328_17_gram216_run32_eq)

private def box30328_17_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram216_run32 0 0 0 5 (172549276029679) false).map Grid.toRows)
private def box30328_17_gram216_left : Option (Grid 12) := box30328_17_gram216_leftRows.map Grid.ofRows
private theorem box30328_17_gram216_left_eq : splitChild? row30328Orientation.signs box30328_17_gram216_run32 0 0 0 5 (172549276029679) false = box30328_17_gram216_left := by decide +kernel

private def box30328_17_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram216_run32 0 0 0 5 (172549276029679) true).map Grid.toRows)
private def box30328_17_gram216_right : Option (Grid 12) := box30328_17_gram216_rightRows.map Grid.ofRows
private theorem box30328_17_gram216_right_eq : splitChild? row30328Orientation.signs box30328_17_gram216_run32 0 0 0 5 (172549276029679) true = box30328_17_gram216_right := by decide +kernel

private def box30328_17_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram216_left.bind (run row30328Orientation.signs 32 0x762176b072a0a27061a991762176b0a597a271a2a672a1726172a0726072b052a2b1b2617261a0517621a6b076b0a1b071b0b2a072a0ba7061a9a0b5b0a5b1a2a672917261726072b052a2b1b271a051a6b076b0a1b071b097a072a0ba7092a6a0b5b0a5b1a290a2a172a0726072b052a2b1b271a051ba21a6b076b0a1b071b072a0ba70a270b17092a6a672a0726072b052b071a051ba21a1b071b0b2a072a02150))).map Grid.toRows)
private def box30328_17_gram217_run0 : Option (Grid 12) := box30328_17_gram217_run0Rows.map Grid.ofRows
private theorem box30328_17_gram217_run0_eq : (box30328_17_gram216_left.bind (run row30328Orientation.signs 32 0x762176b072a0a27061a991762176b0a597a271a2a672a1726172a0726072b052a2b1b2617261a0517621a6b076b0a1b071b0b2a072a0ba7061a9a0b5b0a5b1a2a672917261726072b052a2b1b271a051a6b076b0a1b071b097a072a0ba7092a6a0b5b0a5b1a290a2a172a0726072b052a2b1b271a051ba21a6b076b0a1b071b072a0ba70a270b17092a6a672a0726072b052b071a051ba21a1b071b0b2a072a02150)) = box30328_17_gram217_run0 := by decide +kernel

private def box30328_17_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram217_run0.bind (run row30328Orientation.signs 32 0x762176b072a0a27061a991762176b0a597a271a2a672a1726172a0726072b052a2b1b2617261a0517621a6b076b0a1b071b0b2a072a0ba7061a9a0b5b0a5b1a2a672917261726072b052a2b1b271a051a6b076b0a1b071b097a072a0ba7092a6a0b5))).map Grid.toRows)
private def box30328_17_gram217_run32 : Option (Grid 12) := box30328_17_gram217_run32Rows.map Grid.ofRows
private theorem box30328_17_gram217_run32_eq : (box30328_17_gram217_run0.bind (run row30328Orientation.signs 32 0x762176b072a0a27061a991762176b0a597a271a2a672a1726172a0726072b052a2b1b2617261a0517621a6b076b0a1b071b0b2a072a0ba7061a9a0b5b0a5b1a2a672917261726072b052a2b1b271a051a6b076b0a1b071b097a072a0ba7092a6a0b5)) = box30328_17_gram217_run32 := by decide +kernel

private def box30328_17_gram217_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram217_run32.bind (run row30328Orientation.signs 17 0x762176b072a0a27061a991762176b0a597a271a2a672a1726172a0726072b052a2b1))).map Grid.toRows)
private def box30328_17_gram217_run64 : Option (Grid 12) := box30328_17_gram217_run64Rows.map Grid.ofRows
private theorem box30328_17_gram217_run64_eq : (box30328_17_gram217_run32.bind (run row30328Orientation.signs 17 0x762176b072a0a27061a991762176b0a597a271a2a672a1726172a0726072b052a2b1)) = box30328_17_gram217_run64 := by decide +kernel

private theorem box30328_17_gram217_run : box30328_17_gram216_left.bind (run row30328Orientation.signs 81 0x762176b072a0a27061a991762176b0a597a271a2a672a1726172a0726072b052a2b1b2617261a0517621a6b076b0a1b071b0b2a072a0ba7061a9a0b5b0a5b1a2a672917261726072b052a2b1b271a051a6b076b0a1b071b097a072a0ba7092a6a0b5b0a5b1a290a2a172a0726072b052a2b1b271a051ba21a6b076b0a1b071b072a0ba70a270b17092a6a672a0726072b052b071a051ba21a1b071b0b2a072a02150) = box30328_17_gram217_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x762176b072a0a27061a991762176b0a597a271a2a672a1726172a0726072b052a2b1b2617261a0517621a6b076b0a1b071b0b2a072a0ba7061a9a0b5b0a5b1a2a672917261726072b052a2b1b271a051a6b076b0a1b071b097a072a0ba7092a6a0b5b0a5b1a290a2a172a0726072b052a2b1b271a051ba21a6b076b0a1b071b072a0ba70a270b17092a6a672a0726072b052b071a051ba21a1b071b0b2a072a02150 box30328_17_gram217_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x762176b072a0a27061a991762176b0a597a271a2a672a1726172a0726072b052a2b1b2617261a0517621a6b076b0a1b071b0b2a072a0ba7061a9a0b5b0a5b1a2a672917261726072b052a2b1b271a051a6b076b0a1b071b097a072a0ba7092a6a0b5 box30328_17_gram217_run32_eq (box30328_17_gram217_run64_eq))

def box30328_17_gram217 : Tree 12 := .close 81 0x762176b072a0a27061a991762176b0a597a271a2a672a1726172a0726072b052a2b1b2617261a0517621a6b076b0a1b071b0b2a072a0ba7061a9a0b5b0a5b1a2a672917261726072b052a2b1b271a051a6b076b0a1b071b097a072a0ba7092a6a0b5b0a5b1a290a2a172a0726072b052a2b1b271a051ba21a6b076b0a1b071b072a0ba70a270b17092a6a672a0726072b052b071a051ba21a1b071b0b2a072a02150
private theorem box30328_17_gram217_checked : box30328_17_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram216_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram217_run (by decide +kernel)

private def box30328_17_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram216_right.bind (run row30328Orientation.signs 32 0xa0727052a2b1b2617261a05176b0a1b072a061a9b1a271a2a672a172a07260727152b052a2b1b2617261a0517621a6b0a1b0b2a072a061a9b1a5b0a571a291726172607272b1a051ba21a6b0a1b071b0a2b5a0b5b1a5b0a597a271a26072b05272b1a051ba21a1b071b0b2a072a092a6a2b5a0b5b1a5b0a5b052a051ba21a6b0a1b0b2a0a0b5b0a5b1a2b052a2b1b271a051ba21a1b071b072a02150))).map Grid.toRows)
private def box30328_17_gram218_run0 : Option (Grid 12) := box30328_17_gram218_run0Rows.map Grid.ofRows
private theorem box30328_17_gram218_run0_eq : (box30328_17_gram216_right.bind (run row30328Orientation.signs 32 0xa0727052a2b1b2617261a05176b0a1b072a061a9b1a271a2a672a172a07260727152b052a2b1b2617261a0517621a6b0a1b0b2a072a061a9b1a5b0a571a291726172607272b1a051ba21a6b0a1b071b0a2b5a0b5b1a5b0a597a271a26072b05272b1a051ba21a1b071b0b2a072a092a6a2b5a0b5b1a5b0a5b052a051ba21a6b0a1b0b2a0a0b5b0a5b1a2b052a2b1b271a051ba21a1b071b072a02150)) = box30328_17_gram218_run0 := by decide +kernel

private def box30328_17_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram218_run0.bind (run row30328Orientation.signs 32 0xa0727052a2b1b2617261a05176b0a1b072a061a9b1a271a2a672a172a07260727152b052a2b1b2617261a0517621a6b0a1b0b2a072a061a9b1a5b0a571a291726172607272b1a051ba21a6b0a1b071b0a2b5a0b5b1a5b0a597a271a2))).map Grid.toRows)
private def box30328_17_gram218_run32 : Option (Grid 12) := box30328_17_gram218_run32Rows.map Grid.ofRows
private theorem box30328_17_gram218_run32_eq : (box30328_17_gram218_run0.bind (run row30328Orientation.signs 32 0xa0727052a2b1b2617261a05176b0a1b072a061a9b1a271a2a672a172a07260727152b052a2b1b2617261a0517621a6b0a1b0b2a072a061a9b1a5b0a571a291726172607272b1a051ba21a6b0a1b071b0a2b5a0b5b1a5b0a597a271a2)) = box30328_17_gram218_run32 := by decide +kernel

private def box30328_17_gram218_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram218_run32.bind (run row30328Orientation.signs 14 0xa0727052a2b1b2617261a05176b0a1b072a061a9b1a271a2a672a172))).map Grid.toRows)
private def box30328_17_gram218_run64 : Option (Grid 12) := box30328_17_gram218_run64Rows.map Grid.ofRows
private theorem box30328_17_gram218_run64_eq : (box30328_17_gram218_run32.bind (run row30328Orientation.signs 14 0xa0727052a2b1b2617261a05176b0a1b072a061a9b1a271a2a672a172)) = box30328_17_gram218_run64 := by decide +kernel

private theorem box30328_17_gram218_run : box30328_17_gram216_right.bind (run row30328Orientation.signs 78 0xa0727052a2b1b2617261a05176b0a1b072a061a9b1a271a2a672a172a07260727152b052a2b1b2617261a0517621a6b0a1b0b2a072a061a9b1a5b0a571a291726172607272b1a051ba21a6b0a1b071b0a2b5a0b5b1a5b0a597a271a26072b05272b1a051ba21a1b071b0b2a072a092a6a2b5a0b5b1a5b0a5b052a051ba21a6b0a1b0b2a0a0b5b0a5b1a2b052a2b1b271a051ba21a1b071b072a02150) = box30328_17_gram218_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0xa0727052a2b1b2617261a05176b0a1b072a061a9b1a271a2a672a172a07260727152b052a2b1b2617261a0517621a6b0a1b0b2a072a061a9b1a5b0a571a291726172607272b1a051ba21a6b0a1b071b0a2b5a0b5b1a5b0a597a271a26072b05272b1a051ba21a1b071b0b2a072a092a6a2b5a0b5b1a5b0a5b052a051ba21a6b0a1b0b2a0a0b5b0a5b1a2b052a2b1b271a051ba21a1b071b072a02150 box30328_17_gram218_run0_eq (run_from_eq row30328Orientation.signs 32 14 0xa0727052a2b1b2617261a05176b0a1b072a061a9b1a271a2a672a172a07260727152b052a2b1b2617261a0517621a6b0a1b0b2a072a061a9b1a5b0a571a291726172607272b1a051ba21a6b0a1b071b0a2b5a0b5b1a5b0a597a271a2 box30328_17_gram218_run32_eq (box30328_17_gram218_run64_eq))

def box30328_17_gram218 : Tree 12 := .close 78 0xa0727052a2b1b2617261a05176b0a1b072a061a9b1a271a2a672a172a07260727152b052a2b1b2617261a0517621a6b0a1b0b2a072a061a9b1a5b0a571a291726172607272b1a051ba21a6b0a1b071b0a2b5a0b5b1a5b0a597a271a26072b05272b1a051ba21a1b071b0b2a072a092a6a2b5a0b5b1a5b0a5b052a051ba21a6b0a1b0b2a0a0b5b0a5b1a2b052a2b1b271a051ba21a1b071b072a02150
private theorem box30328_17_gram218_checked : box30328_17_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram216_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram218_run (by decide +kernel)

def box30328_17_gram216 : Tree 12 := .split 35 0xa072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a072b571a5a072b052b071a051a1b071b0b2a072a071a5b0a5b0a2a072a05172b5a1b5b2a5ba75 0 5 (172549276029679) box30328_17_gram217 box30328_17_gram218
private theorem box30328_17_gram216_checked : box30328_17_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram215_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram216_run box30328_17_gram216_left_eq box30328_17_gram216_right_eq box30328_17_gram217_checked box30328_17_gram218_checked

private def box30328_17_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram215_right.bind (run row30328Orientation.signs 32 0x43616431316064a961a963b843b831b786736372917261726072a451a6b076b0a1b097a072a032a0ba70b3706370a270b170b31031b792a68765b3a290a2a6726572a372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70b370a370a270b170a0726072b052b071a051a1b071b0b2a072a0a270b170217072b571a5a072b052b271b071a051a1b071b072a02170652072b571a5a0726072b052b271b071a051a1b072a071a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram219_run0 : Option (Grid 12) := box30328_17_gram219_run0Rows.map Grid.ofRows
private theorem box30328_17_gram219_run0_eq : (box30328_17_gram215_right.bind (run row30328Orientation.signs 32 0x43616431316064a961a963b843b831b786736372917261726072a451a6b076b0a1b097a072a032a0ba70b3706370a270b170b31031b792a68765b3a290a2a6726572a372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70b370a370a270b170a0726072b052b071a051a1b071b0b2a072a0a270b170217072b571a5a072b052b271b071a051a1b071b072a02170652072b571a5a0726072b052b271b071a051a1b072a071a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75)) = box30328_17_gram219_run0 := by decide +kernel

private def box30328_17_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram219_run0.bind (run row30328Orientation.signs 32 0x43616431316064a961a963b843b831b786736372917261726072a451a6b076b0a1b097a072a032a0ba70b3706370a270b170b31031b792a68765b3a290a2a6726572a372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70b370a370a270b170a0726072b052b071a051a1b071b0b2a072a0a270b170217072b571a5))).map Grid.toRows)
private def box30328_17_gram219_run32 : Option (Grid 12) := box30328_17_gram219_run32Rows.map Grid.ofRows
private theorem box30328_17_gram219_run32_eq : (box30328_17_gram219_run0.bind (run row30328Orientation.signs 32 0x43616431316064a961a963b843b831b786736372917261726072a451a6b076b0a1b097a072a032a0ba70b3706370a270b170b31031b792a68765b3a290a2a6726572a372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70b370a370a270b170a0726072b052b071a051a1b071b0b2a072a0a270b170217072b571a5)) = box30328_17_gram219_run32 := by decide +kernel

private def box30328_17_gram219_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram219_run32.bind (run row30328Orientation.signs 32 0x43616431316064a961a963b843b831b786736372917261726072a451a6b076b0a1b097a072a032a0ba70b3706370a270b170b31031b792a68765b3a290a2a6726572))).map Grid.toRows)
private def box30328_17_gram219_run64 : Option (Grid 12) := box30328_17_gram219_run64Rows.map Grid.ofRows
private theorem box30328_17_gram219_run64_eq : (box30328_17_gram219_run32.bind (run row30328Orientation.signs 32 0x43616431316064a961a963b843b831b786736372917261726072a451a6b076b0a1b097a072a032a0ba70b3706370a270b170b31031b792a68765b3a290a2a6726572)) = box30328_17_gram219_run64 := by decide +kernel

private def box30328_17_gram219_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram219_run64.bind (run row30328Orientation.signs 1 0x4361))).map Grid.toRows)
private def box30328_17_gram219_run96 : Option (Grid 12) := box30328_17_gram219_run96Rows.map Grid.ofRows
private theorem box30328_17_gram219_run96_eq : (box30328_17_gram219_run64.bind (run row30328Orientation.signs 1 0x4361)) = box30328_17_gram219_run96 := by decide +kernel

private theorem box30328_17_gram219_run : box30328_17_gram215_right.bind (run row30328Orientation.signs 97 0x43616431316064a961a963b843b831b786736372917261726072a451a6b076b0a1b097a072a032a0ba70b3706370a270b170b31031b792a68765b3a290a2a6726572a372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70b370a370a270b170a0726072b052b071a051a1b071b0b2a072a0a270b170217072b571a5a072b052b271b071a051a1b071b072a02170652072b571a5a0726072b052b271b071a051a1b072a071a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75) = box30328_17_gram219_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0x43616431316064a961a963b843b831b786736372917261726072a451a6b076b0a1b097a072a032a0ba70b3706370a270b170b31031b792a68765b3a290a2a6726572a372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70b370a370a270b170a0726072b052b071a051a1b071b0b2a072a0a270b170217072b571a5a072b052b271b071a051a1b071b072a02170652072b571a5a0726072b052b271b071a051a1b072a071a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75 box30328_17_gram219_run0_eq (run_from_eq row30328Orientation.signs 32 33 0x43616431316064a961a963b843b831b786736372917261726072a451a6b076b0a1b097a072a032a0ba70b3706370a270b170b31031b792a68765b3a290a2a6726572a372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70b370a370a270b170a0726072b052b071a051a1b071b0b2a072a0a270b170217072b571a5 box30328_17_gram219_run32_eq (run_from_eq row30328Orientation.signs 32 1 0x43616431316064a961a963b843b831b786736372917261726072a451a6b076b0a1b097a072a032a0ba70b3706370a270b170b31031b792a68765b3a290a2a6726572 box30328_17_gram219_run64_eq (box30328_17_gram219_run96_eq)))

def box30328_17_gram219 : Tree 12 := .close 97 0x43616431316064a961a963b843b831b786736372917261726072a451a6b076b0a1b097a072a032a0ba70b3706370a270b170b31031b792a68765b3a290a2a6726572a372a0726072b052b071a051a6b076b0a1b071b0b2a072a032a0ba70b370a370a270b170a0726072b052b071a051a1b071b0b2a072a0a270b170217072b571a5a072b052b271b071a051a1b071b072a02170652072b571a5a0726072b052b271b071a051a1b072a071a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75
private theorem box30328_17_gram219_checked : box30328_17_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram215_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram219_run (by decide +kernel)

def box30328_17_gram215 : Tree 12 := .split 0 0x0 5 7 (-185622415560506) box30328_17_gram216 box30328_17_gram219
private theorem box30328_17_gram215_checked : box30328_17_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram211_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram215_run box30328_17_gram215_left_eq box30328_17_gram215_right_eq box30328_17_gram216_checked box30328_17_gram219_checked

def box30328_17_gram211 : Tree 12 := .split 4 0x6120b052a0512150 0 7 (45816331701842) box30328_17_gram212 box30328_17_gram215
theorem box30328_17_gram211_checked : box30328_17_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram210_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram211_run box30328_17_gram211_left_eq box30328_17_gram211_right_eq box30328_17_gram212_checked box30328_17_gram215_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
