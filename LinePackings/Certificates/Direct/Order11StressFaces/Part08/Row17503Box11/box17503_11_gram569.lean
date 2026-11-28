module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram569_run : box17503_11_gram473_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram473_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram473_right

private def box17503_11_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram473_right 0 0 1 8 (150940375035785) false).map Grid.toRows)
private def box17503_11_gram569_left : Option (Grid 11) := box17503_11_gram569_leftRows.map Grid.ofRows
private theorem box17503_11_gram569_left_eq : splitChild? row17503Orientation.signs box17503_11_gram473_right 0 0 1 8 (150940375035785) false = box17503_11_gram569_left := by decide +kernel

private def box17503_11_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram473_right 0 0 1 8 (150940375035785) true).map Grid.toRows)
private def box17503_11_gram569_right : Option (Grid 11) := box17503_11_gram569_rightRows.map Grid.ofRows
private theorem box17503_11_gram569_right_eq : splitChild? row17503Orientation.signs box17503_11_gram473_right 0 0 1 8 (150940375035785) true = box17503_11_gram569_right := by decide +kernel

private theorem box17503_11_gram570_run : box17503_11_gram569_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram569_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram569_left

private def box17503_11_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram569_left 0 0 1 10 (74612961007904) false).map Grid.toRows)
private def box17503_11_gram570_left : Option (Grid 11) := box17503_11_gram570_leftRows.map Grid.ofRows
private theorem box17503_11_gram570_left_eq : splitChild? row17503Orientation.signs box17503_11_gram569_left 0 0 1 10 (74612961007904) false = box17503_11_gram570_left := by decide +kernel

private def box17503_11_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram569_left 0 0 1 10 (74612961007904) true).map Grid.toRows)
private def box17503_11_gram570_right : Option (Grid 11) := box17503_11_gram570_rightRows.map Grid.ofRows
private theorem box17503_11_gram570_right_eq : splitChild? row17503Orientation.signs box17503_11_gram569_left 0 0 1 10 (74612961007904) true = box17503_11_gram570_right := by decide +kernel

private def box17503_11_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram570_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_11_gram571_run0 : Option (Grid 11) := box17503_11_gram571_run0Rows.map Grid.ofRows
private theorem box17503_11_gram571_run0_eq : (box17503_11_gram570_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_11_gram571_run0 := by decide +kernel

private theorem box17503_11_gram571_run : box17503_11_gram570_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_11_gram571_run0 :=
  box17503_11_gram571_run0_eq

def box17503_11_gram571 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_11_gram571_checked : box17503_11_gram571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram570_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram571_run (by decide +kernel)

private def box17503_11_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram570_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_11_gram572_run0 : Option (Grid 11) := box17503_11_gram572_run0Rows.map Grid.ofRows
private theorem box17503_11_gram572_run0_eq : (box17503_11_gram570_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_11_gram572_run0 := by decide +kernel

private theorem box17503_11_gram572_run : box17503_11_gram570_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_11_gram572_run0 :=
  box17503_11_gram572_run0_eq

def box17503_11_gram572 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_11_gram572_checked : box17503_11_gram572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram570_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram572_run (by decide +kernel)

def box17503_11_gram570 : Tree 11 := .split 0 0x0 1 10 (74612961007904) box17503_11_gram571 box17503_11_gram572
private theorem box17503_11_gram570_checked : box17503_11_gram570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram569_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram570_run box17503_11_gram570_left_eq box17503_11_gram570_right_eq box17503_11_gram571_checked box17503_11_gram572_checked

private theorem box17503_11_gram573_run : box17503_11_gram569_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram569_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram569_right

private def box17503_11_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram569_right 0 0 1 10 (74612961007904) false).map Grid.toRows)
private def box17503_11_gram573_left : Option (Grid 11) := box17503_11_gram573_leftRows.map Grid.ofRows
private theorem box17503_11_gram573_left_eq : splitChild? row17503Orientation.signs box17503_11_gram569_right 0 0 1 10 (74612961007904) false = box17503_11_gram573_left := by decide +kernel

private def box17503_11_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram569_right 0 0 1 10 (74612961007904) true).map Grid.toRows)
private def box17503_11_gram573_right : Option (Grid 11) := box17503_11_gram573_rightRows.map Grid.ofRows
private theorem box17503_11_gram573_right_eq : splitChild? row17503Orientation.signs box17503_11_gram569_right 0 0 1 10 (74612961007904) true = box17503_11_gram573_right := by decide +kernel

private theorem box17503_11_gram574_run : box17503_11_gram573_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram573_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram573_left

private def box17503_11_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram573_left 0 0 8 10 (-24707699522149) false).map Grid.toRows)
private def box17503_11_gram574_left : Option (Grid 11) := box17503_11_gram574_leftRows.map Grid.ofRows
private theorem box17503_11_gram574_left_eq : splitChild? row17503Orientation.signs box17503_11_gram573_left 0 0 8 10 (-24707699522149) false = box17503_11_gram574_left := by decide +kernel

private def box17503_11_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram573_left 0 0 8 10 (-24707699522149) true).map Grid.toRows)
private def box17503_11_gram574_right : Option (Grid 11) := box17503_11_gram574_rightRows.map Grid.ofRows
private theorem box17503_11_gram574_right_eq : splitChild? row17503Orientation.signs box17503_11_gram573_left 0 0 8 10 (-24707699522149) true = box17503_11_gram574_right := by decide +kernel

private def box17503_11_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram574_left.bind (run row17503Orientation.signs 3 0xa38787a3a381))).map Grid.toRows)
private def box17503_11_gram575_run0 : Option (Grid 11) := box17503_11_gram575_run0Rows.map Grid.ofRows
private theorem box17503_11_gram575_run0_eq : (box17503_11_gram574_left.bind (run row17503Orientation.signs 3 0xa38787a3a381)) = box17503_11_gram575_run0 := by decide +kernel

private theorem box17503_11_gram575_run : box17503_11_gram574_left.bind (run row17503Orientation.signs 3 0xa38787a3a381) = box17503_11_gram575_run0 :=
  box17503_11_gram575_run0_eq

private def box17503_11_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram575_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram575_left : Option (Grid 11) := box17503_11_gram575_leftRows.map Grid.ofRows
private theorem box17503_11_gram575_left_eq : splitChild? row17503Orientation.signs box17503_11_gram575_run0 0 0 1 8 (175158244879040) false = box17503_11_gram575_left := by decide +kernel

private def box17503_11_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram575_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram575_right : Option (Grid 11) := box17503_11_gram575_rightRows.map Grid.ofRows
private theorem box17503_11_gram575_right_eq : splitChild? row17503Orientation.signs box17503_11_gram575_run0 0 0 1 8 (175158244879040) true = box17503_11_gram575_right := by decide +kernel

private def box17503_11_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram575_left.bind (run row17503Orientation.signs 2 0xa87387a1))).map Grid.toRows)
private def box17503_11_gram576_run0 : Option (Grid 11) := box17503_11_gram576_run0Rows.map Grid.ofRows
private theorem box17503_11_gram576_run0_eq : (box17503_11_gram575_left.bind (run row17503Orientation.signs 2 0xa87387a1)) = box17503_11_gram576_run0 := by decide +kernel

private theorem box17503_11_gram576_run : box17503_11_gram575_left.bind (run row17503Orientation.signs 2 0xa87387a1) = box17503_11_gram576_run0 :=
  box17503_11_gram576_run0_eq

def box17503_11_gram576 : Tree 11 := .close 2 0xa87387a1
private theorem box17503_11_gram576_checked : box17503_11_gram576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram575_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram576_run (by decide +kernel)

private def box17503_11_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram575_right.bind (run row17503Orientation.signs 8 0xa21021a9927697859184a974957475a184a174a154a197817481a2517251215075a871a851a850a881a7a187a08791835183708387a1a871873153a871a887a3a38184318031))).map Grid.toRows)
private def box17503_11_gram577_run0 : Option (Grid 11) := box17503_11_gram577_run0Rows.map Grid.ofRows
private theorem box17503_11_gram577_run0_eq : (box17503_11_gram575_right.bind (run row17503Orientation.signs 8 0xa21021a9927697859184a974957475a184a174a154a197817481a2517251215075a871a851a850a881a7a187a08791835183708387a1a871873153a871a887a3a38184318031)) = box17503_11_gram577_run0 := by decide +kernel

private def box17503_11_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram577_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697859184a974957475a184a174a154a197817481a2517251215075a871a851a850a881a7a187a08791835183708387a1))).map Grid.toRows)
private def box17503_11_gram577_run8 : Option (Grid 11) := box17503_11_gram577_run8Rows.map Grid.ofRows
private theorem box17503_11_gram577_run8_eq : (box17503_11_gram577_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697859184a974957475a184a174a154a197817481a2517251215075a871a851a850a881a7a187a08791835183708387a1)) = box17503_11_gram577_run8 := by decide +kernel

private def box17503_11_gram577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram577_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697859184a974957475a184a174a154a197817481a2517251215075a871a851a8))).map Grid.toRows)
private def box17503_11_gram577_run16 : Option (Grid 11) := box17503_11_gram577_run16Rows.map Grid.ofRows
private theorem box17503_11_gram577_run16_eq : (box17503_11_gram577_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697859184a974957475a184a174a154a197817481a2517251215075a871a851a8)) = box17503_11_gram577_run16 := by decide +kernel

private def box17503_11_gram577_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram577_run16.bind (run row17503Orientation.signs 8 0xa21021a9927697859184a974957475a184a174a154a1))).map Grid.toRows)
private def box17503_11_gram577_run24 : Option (Grid 11) := box17503_11_gram577_run24Rows.map Grid.ofRows
private theorem box17503_11_gram577_run24_eq : (box17503_11_gram577_run16.bind (run row17503Orientation.signs 8 0xa21021a9927697859184a974957475a184a174a154a1)) = box17503_11_gram577_run24 := by decide +kernel

private def box17503_11_gram577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram577_run24.bind (run row17503Orientation.signs 3 0xa21021a99276))).map Grid.toRows)
private def box17503_11_gram577_run32 : Option (Grid 11) := box17503_11_gram577_run32Rows.map Grid.ofRows
private theorem box17503_11_gram577_run32_eq : (box17503_11_gram577_run24.bind (run row17503Orientation.signs 3 0xa21021a99276)) = box17503_11_gram577_run32 := by decide +kernel

private theorem box17503_11_gram577_run : box17503_11_gram575_right.bind (run row17503Orientation.signs 35 0xa21021a9927697859184a974957475a184a174a154a197817481a2517251215075a871a851a850a881a7a187a08791835183708387a1a871873153a871a887a3a38184318031) = box17503_11_gram577_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa21021a9927697859184a974957475a184a174a154a197817481a2517251215075a871a851a850a881a7a187a08791835183708387a1a871873153a871a887a3a38184318031 box17503_11_gram577_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa21021a9927697859184a974957475a184a174a154a197817481a2517251215075a871a851a850a881a7a187a08791835183708387a1 box17503_11_gram577_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa21021a9927697859184a974957475a184a174a154a197817481a2517251215075a871a851a8 box17503_11_gram577_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a9927697859184a974957475a184a174a154a1 box17503_11_gram577_run24_eq (box17503_11_gram577_run32_eq))))

def box17503_11_gram577 : Tree 11 := .close 35 0xa21021a9927697859184a974957475a184a174a154a197817481a2517251215075a871a851a850a881a7a187a08791835183708387a1a871873153a871a887a3a38184318031
private theorem box17503_11_gram577_checked : box17503_11_gram577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram575_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram577_run (by decide +kernel)

def box17503_11_gram575 : Tree 11 := .split 3 0xa38787a3a381 1 8 (175158244879040) box17503_11_gram576 box17503_11_gram577
private theorem box17503_11_gram575_checked : box17503_11_gram575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram574_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram575_run box17503_11_gram575_left_eq box17503_11_gram575_right_eq box17503_11_gram576_checked box17503_11_gram577_checked

private def box17503_11_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram574_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_11_gram578_run0 : Option (Grid 11) := box17503_11_gram578_run0Rows.map Grid.ofRows
private theorem box17503_11_gram578_run0_eq : (box17503_11_gram574_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_11_gram578_run0 := by decide +kernel

private theorem box17503_11_gram578_run : box17503_11_gram574_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_11_gram578_run0 :=
  box17503_11_gram578_run0_eq

def box17503_11_gram578 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_11_gram578_checked : box17503_11_gram578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram574_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram578_run (by decide +kernel)

def box17503_11_gram574 : Tree 11 := .split 0 0x0 8 10 (-24707699522149) box17503_11_gram575 box17503_11_gram578
private theorem box17503_11_gram574_checked : box17503_11_gram574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram573_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram574_run box17503_11_gram574_left_eq box17503_11_gram574_right_eq box17503_11_gram575_checked box17503_11_gram578_checked

private def box17503_11_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram573_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_11_gram579_run0 : Option (Grid 11) := box17503_11_gram579_run0Rows.map Grid.ofRows
private theorem box17503_11_gram579_run0_eq : (box17503_11_gram573_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_11_gram579_run0 := by decide +kernel

private theorem box17503_11_gram579_run : box17503_11_gram573_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_11_gram579_run0 :=
  box17503_11_gram579_run0_eq

private def box17503_11_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram579_run0 0 0 8 10 (-24707699522149) false).map Grid.toRows)
private def box17503_11_gram579_left : Option (Grid 11) := box17503_11_gram579_leftRows.map Grid.ofRows
private theorem box17503_11_gram579_left_eq : splitChild? row17503Orientation.signs box17503_11_gram579_run0 0 0 8 10 (-24707699522149) false = box17503_11_gram579_left := by decide +kernel

private def box17503_11_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram579_run0 0 0 8 10 (-24707699522149) true).map Grid.toRows)
private def box17503_11_gram579_right : Option (Grid 11) := box17503_11_gram579_rightRows.map Grid.ofRows
private theorem box17503_11_gram579_right_eq : splitChild? row17503Orientation.signs box17503_11_gram579_run0 0 0 8 10 (-24707699522149) true = box17503_11_gram579_right := by decide +kernel

private theorem box17503_11_gram580_run : box17503_11_gram579_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram579_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram579_left

private def box17503_11_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram579_left 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram580_left : Option (Grid 11) := box17503_11_gram580_leftRows.map Grid.ofRows
private theorem box17503_11_gram580_left_eq : splitChild? row17503Orientation.signs box17503_11_gram579_left 0 0 1 8 (175158244879040) false = box17503_11_gram580_left := by decide +kernel

private def box17503_11_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram579_left 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram580_right : Option (Grid 11) := box17503_11_gram580_rightRows.map Grid.ofRows
private theorem box17503_11_gram580_right_eq : splitChild? row17503Orientation.signs box17503_11_gram579_left 0 0 1 8 (175158244879040) true = box17503_11_gram580_right := by decide +kernel

private def box17503_11_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram580_left.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a071a884a781a7a1875187a0879183708387a175a174a140a193817451a25175a871a85187a08787a5918475a184a154a184a075a871a851a887a39183518340a1a08153a8a083a3818031))).map Grid.toRows)
private def box17503_11_gram581_run0 : Option (Grid 11) := box17503_11_gram581_run0Rows.map Grid.ofRows
private theorem box17503_11_gram581_run0_eq : (box17503_11_gram580_left.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a071a884a781a7a1875187a0879183708387a175a174a140a193817451a25175a871a85187a08787a5918475a184a154a184a075a871a851a887a39183518340a1a08153a8a083a3818031)) = box17503_11_gram581_run0 := by decide +kernel

private def box17503_11_gram581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram581_run0.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a071a884a781a7a1875187a0879183708387a175a174a140a193817451a25175a871a85187a08787a5918475a184a154a184a075a871a851a887a3))).map Grid.toRows)
private def box17503_11_gram581_run8 : Option (Grid 11) := box17503_11_gram581_run8Rows.map Grid.ofRows
private theorem box17503_11_gram581_run8_eq : (box17503_11_gram581_run0.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a071a884a781a7a1875187a0879183708387a175a174a140a193817451a25175a871a85187a08787a5918475a184a154a184a075a871a851a887a3)) = box17503_11_gram581_run8 := by decide +kernel

private def box17503_11_gram581_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram581_run8.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a071a884a781a7a1875187a0879183708387a175a174a140a193817451a25175a871a85187a08787a59184))).map Grid.toRows)
private def box17503_11_gram581_run16 : Option (Grid 11) := box17503_11_gram581_run16Rows.map Grid.ofRows
private theorem box17503_11_gram581_run16_eq : (box17503_11_gram581_run8.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a071a884a781a7a1875187a0879183708387a175a174a140a193817451a25175a871a85187a08787a59184)) = box17503_11_gram581_run16 := by decide +kernel

private def box17503_11_gram581_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram581_run16.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a071a884a781a7a1875187a0879183708387a175a174a140a19381))).map Grid.toRows)
private def box17503_11_gram581_run24 : Option (Grid 11) := box17503_11_gram581_run24Rows.map Grid.ofRows
private theorem box17503_11_gram581_run24_eq : (box17503_11_gram581_run16.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a071a884a781a7a1875187a0879183708387a175a174a140a19381)) = box17503_11_gram581_run24 := by decide +kernel

private def box17503_11_gram581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram581_run24.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a071a884a781a7a1875187))).map Grid.toRows)
private def box17503_11_gram581_run32 : Option (Grid 11) := box17503_11_gram581_run32Rows.map Grid.ofRows
private theorem box17503_11_gram581_run32_eq : (box17503_11_gram581_run24.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a071a884a781a7a1875187)) = box17503_11_gram581_run32 := by decide +kernel

private def box17503_11_gram581_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram581_run32.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381))).map Grid.toRows)
private def box17503_11_gram581_run40 : Option (Grid 11) := box17503_11_gram581_run40Rows.map Grid.ofRows
private theorem box17503_11_gram581_run40_eq : (box17503_11_gram581_run32.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a974918375a174a197819381)) = box17503_11_gram581_run40 := by decide +kernel

private def box17503_11_gram581_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram581_run40.bind (run row17503Orientation.signs 5 0x93212130321021a99276))).map Grid.toRows)
private def box17503_11_gram581_run48 : Option (Grid 11) := box17503_11_gram581_run48Rows.map Grid.ofRows
private theorem box17503_11_gram581_run48_eq : (box17503_11_gram581_run40.bind (run row17503Orientation.signs 5 0x93212130321021a99276)) = box17503_11_gram581_run48 := by decide +kernel

private theorem box17503_11_gram581_run : box17503_11_gram580_left.bind (run row17503Orientation.signs 53 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a071a884a781a7a1875187a0879183708387a175a174a140a193817451a25175a871a85187a08787a5918475a184a154a184a075a871a851a887a39183518340a1a08153a8a083a3818031) = box17503_11_gram581_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a071a884a781a7a1875187a0879183708387a175a174a140a193817451a25175a871a85187a08787a5918475a184a154a184a075a871a851a887a39183518340a1a08153a8a083a3818031 box17503_11_gram581_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a071a884a781a7a1875187a0879183708387a175a174a140a193817451a25175a871a85187a08787a5918475a184a154a184a075a871a851a887a3 box17503_11_gram581_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a071a884a781a7a1875187a0879183708387a175a174a140a193817451a25175a871a85187a08787a59184 box17503_11_gram581_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a071a884a781a7a1875187a0879183708387a175a174a140a19381 box17503_11_gram581_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a071a884a781a7a1875187 box17503_11_gram581_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x93212130321021a9927672859184a974918375a174a197819381 box17503_11_gram581_run40_eq (box17503_11_gram581_run48_eq))))))

def box17503_11_gram581 : Tree 11 := .close 53 0x93212130321021a9927672859184a974918375a174a197819381a25184a082a071a884a781a7a1875187a0879183708387a175a174a140a193817451a25175a871a85187a08787a5918475a184a154a184a075a871a851a887a39183518340a1a08153a8a083a3818031
private theorem box17503_11_gram581_checked : box17503_11_gram581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram580_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram581_run (by decide +kernel)

private def box17503_11_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram580_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_11_gram582_run0 : Option (Grid 11) := box17503_11_gram582_run0Rows.map Grid.ofRows
private theorem box17503_11_gram582_run0_eq : (box17503_11_gram580_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_11_gram582_run0 := by decide +kernel

private theorem box17503_11_gram582_run : box17503_11_gram580_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_11_gram582_run0 :=
  box17503_11_gram582_run0_eq

private def box17503_11_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram582_run0 0 0 1 10 (87089276379343) false).map Grid.toRows)
private def box17503_11_gram582_left : Option (Grid 11) := box17503_11_gram582_leftRows.map Grid.ofRows
private theorem box17503_11_gram582_left_eq : splitChild? row17503Orientation.signs box17503_11_gram582_run0 0 0 1 10 (87089276379343) false = box17503_11_gram582_left := by decide +kernel

private def box17503_11_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram582_run0 0 0 1 10 (87089276379343) true).map Grid.toRows)
private def box17503_11_gram582_right : Option (Grid 11) := box17503_11_gram582_rightRows.map Grid.ofRows
private theorem box17503_11_gram582_right_eq : splitChild? row17503Orientation.signs box17503_11_gram582_run0 0 0 1 10 (87089276379343) true = box17503_11_gram582_right := by decide +kernel

private def box17503_11_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram582_left.bind (run row17503Orientation.signs 8 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a974918375a19381a25182a021a05187918375a154a197819381a25121a05187918375a19381a2515187918475a184a743a75187a0879183a08375a174a174819381a371703175a871a851a85187708387a175a175a851a8918487a3918384a1a381a371))).map Grid.toRows)
private def box17503_11_gram583_run0 : Option (Grid 11) := box17503_11_gram583_run0Rows.map Grid.ofRows
private theorem box17503_11_gram583_run0_eq : (box17503_11_gram582_left.bind (run row17503Orientation.signs 8 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a974918375a19381a25182a021a05187918375a154a197819381a25121a05187918375a19381a2515187918475a184a743a75187a0879183a08375a174a174819381a371703175a871a851a85187708387a175a175a851a8918487a3918384a1a381a371)) = box17503_11_gram583_run0 := by decide +kernel

private def box17503_11_gram583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram583_run0.bind (run row17503Orientation.signs 8 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a974918375a19381a25182a021a05187918375a154a197819381a25121a05187918375a19381a2515187918475a184a743a75187a0879183a08375a174a174819381a371703175a871a851a85187708387a175a1))).map Grid.toRows)
private def box17503_11_gram583_run8 : Option (Grid 11) := box17503_11_gram583_run8Rows.map Grid.ofRows
private theorem box17503_11_gram583_run8_eq : (box17503_11_gram583_run0.bind (run row17503Orientation.signs 8 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a974918375a19381a25182a021a05187918375a154a197819381a25121a05187918375a19381a2515187918475a184a743a75187a0879183a08375a174a174819381a371703175a871a851a85187708387a175a1)) = box17503_11_gram583_run8 := by decide +kernel

private def box17503_11_gram583_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram583_run8.bind (run row17503Orientation.signs 8 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a974918375a19381a25182a021a05187918375a154a197819381a25121a05187918375a19381a2515187918475a184a743a75187a0879183a08375a174a174819381a371))).map Grid.toRows)
private def box17503_11_gram583_run16 : Option (Grid 11) := box17503_11_gram583_run16Rows.map Grid.ofRows
private theorem box17503_11_gram583_run16_eq : (box17503_11_gram583_run8.bind (run row17503Orientation.signs 8 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a974918375a19381a25182a021a05187918375a154a197819381a25121a05187918375a19381a2515187918475a184a743a75187a0879183a08375a174a174819381a371)) = box17503_11_gram583_run16 := by decide +kernel

private def box17503_11_gram583_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram583_run16.bind (run row17503Orientation.signs 8 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a974918375a19381a25182a021a05187918375a154a197819381a25121a05187918375a19381a2515187918475a184a743a75187))).map Grid.toRows)
private def box17503_11_gram583_run24 : Option (Grid 11) := box17503_11_gram583_run24Rows.map Grid.ofRows
private theorem box17503_11_gram583_run24_eq : (box17503_11_gram583_run16.bind (run row17503Orientation.signs 8 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a974918375a19381a25182a021a05187918375a154a197819381a25121a05187918375a19381a2515187918475a184a743a75187)) = box17503_11_gram583_run24 := by decide +kernel

private def box17503_11_gram583_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram583_run24.bind (run row17503Orientation.signs 8 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a974918375a19381a25182a021a05187918375a154a197819381a25121a05187918375a1))).map Grid.toRows)
private def box17503_11_gram583_run32 : Option (Grid 11) := box17503_11_gram583_run32Rows.map Grid.ofRows
private theorem box17503_11_gram583_run32_eq : (box17503_11_gram583_run24.bind (run row17503Orientation.signs 8 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a974918375a19381a25182a021a05187918375a154a197819381a25121a05187918375a1)) = box17503_11_gram583_run32 := by decide +kernel

private def box17503_11_gram583_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram583_run32.bind (run row17503Orientation.signs 8 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a974918375a19381a25182a021a05187918375a1))).map Grid.toRows)
private def box17503_11_gram583_run40 : Option (Grid 11) := box17503_11_gram583_run40Rows.map Grid.ofRows
private theorem box17503_11_gram583_run40_eq : (box17503_11_gram583_run32.bind (run row17503Orientation.signs 8 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a974918375a19381a25182a021a05187918375a1)) = box17503_11_gram583_run40 := by decide +kernel

private def box17503_11_gram583_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram583_run40.bind (run row17503Orientation.signs 8 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a9749183))).map Grid.toRows)
private def box17503_11_gram583_run48 : Option (Grid 11) := box17503_11_gram583_run48Rows.map Grid.ofRows
private theorem box17503_11_gram583_run48_eq : (box17503_11_gram583_run40.bind (run row17503Orientation.signs 8 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a9749183)) = box17503_11_gram583_run48 := by decide +kernel

private def box17503_11_gram583_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram583_run48.bind (run row17503Orientation.signs 8 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251))).map Grid.toRows)
private def box17503_11_gram583_run56 : Option (Grid 11) := box17503_11_gram583_run56Rows.map Grid.ofRows
private theorem box17503_11_gram583_run56_eq : (box17503_11_gram583_run48.bind (run row17503Orientation.signs 8 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251)) = box17503_11_gram583_run56 := by decide +kernel

private def box17503_11_gram583_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram583_run56.bind (run row17503Orientation.signs 8 0x9183934242a19381a25121a0321021a9))).map Grid.toRows)
private def box17503_11_gram583_run64 : Option (Grid 11) := box17503_11_gram583_run64Rows.map Grid.ofRows
private theorem box17503_11_gram583_run64_eq : (box17503_11_gram583_run56.bind (run row17503Orientation.signs 8 0x9183934242a19381a25121a0321021a9)) = box17503_11_gram583_run64 := by decide +kernel

private theorem box17503_11_gram583_run : box17503_11_gram582_left.bind (run row17503Orientation.signs 72 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a974918375a19381a25182a021a05187918375a154a197819381a25121a05187918375a19381a2515187918475a184a743a75187a0879183a08375a174a174819381a371703175a871a851a85187708387a175a175a851a8918487a3918384a1a381a371) = box17503_11_gram583_run64 :=
  run_from_eq row17503Orientation.signs 8 64 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a974918375a19381a25182a021a05187918375a154a197819381a25121a05187918375a19381a2515187918475a184a743a75187a0879183a08375a174a174819381a371703175a871a851a85187708387a175a175a851a8918487a3918384a1a381a371 box17503_11_gram583_run0_eq (run_from_eq row17503Orientation.signs 8 56 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a974918375a19381a25182a021a05187918375a154a197819381a25121a05187918375a19381a2515187918475a184a743a75187a0879183a08375a174a174819381a371703175a871a851a85187708387a175a1 box17503_11_gram583_run8_eq (run_from_eq row17503Orientation.signs 8 48 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a974918375a19381a25182a021a05187918375a154a197819381a25121a05187918375a19381a2515187918475a184a743a75187a0879183a08375a174a174819381a371 box17503_11_gram583_run16_eq (run_from_eq row17503Orientation.signs 8 40 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a974918375a19381a25182a021a05187918375a154a197819381a25121a05187918375a19381a2515187918475a184a743a75187 box17503_11_gram583_run24_eq (run_from_eq row17503Orientation.signs 8 32 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a974918375a19381a25182a021a05187918375a154a197819381a25121a05187918375a1 box17503_11_gram583_run32_eq (run_from_eq row17503Orientation.signs 8 24 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a974918375a19381a25182a021a05187918375a1 box17503_11_gram583_run40_eq (run_from_eq row17503Orientation.signs 8 16 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a9749183 box17503_11_gram583_run48_eq (run_from_eq row17503Orientation.signs 8 8 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251 box17503_11_gram583_run56_eq (box17503_11_gram583_run64_eq))))))))

def box17503_11_gram583 : Tree 11 := .close 72 0x9183934242a19381a25121a0321021a9429692767285a97491a275a19781a251425182a021a0518792767285a974918375a19381a25182a021a05187918375a154a197819381a25121a05187918375a19381a2515187918475a184a743a75187a0879183a08375a174a174819381a371703175a871a851a85187708387a175a175a851a8918487a3918384a1a381a371
private theorem box17503_11_gram583_checked : box17503_11_gram583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram582_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram583_run (by decide +kernel)

private def box17503_11_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram582_right.bind (run row17503Orientation.signs 2 0x84a1a371))).map Grid.toRows)
private def box17503_11_gram584_run0 : Option (Grid 11) := box17503_11_gram584_run0Rows.map Grid.ofRows
private theorem box17503_11_gram584_run0_eq : (box17503_11_gram582_right.bind (run row17503Orientation.signs 2 0x84a1a371)) = box17503_11_gram584_run0 := by decide +kernel

private theorem box17503_11_gram584_run : box17503_11_gram582_right.bind (run row17503Orientation.signs 2 0x84a1a371) = box17503_11_gram584_run0 :=
  box17503_11_gram584_run0_eq

private def box17503_11_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram584_run0 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram584_left : Option (Grid 11) := box17503_11_gram584_leftRows.map Grid.ofRows
private theorem box17503_11_gram584_left_eq : splitChild? row17503Orientation.signs box17503_11_gram584_run0 0 0 8 10 (-37184014893588) false = box17503_11_gram584_left := by decide +kernel

private def box17503_11_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram584_run0 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram584_right : Option (Grid 11) := box17503_11_gram584_rightRows.map Grid.ofRows
private theorem box17503_11_gram584_right_eq : splitChild? row17503Orientation.signs box17503_11_gram584_run0 0 0 8 10 (-37184014893588) true = box17503_11_gram584_right := by decide +kernel

private def box17503_11_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram584_left.bind (run row17503Orientation.signs 8 0x918393819183938191839381904191839381918440a175a8a087708387a187a39183a381))).map Grid.toRows)
private def box17503_11_gram585_run0 : Option (Grid 11) := box17503_11_gram585_run0Rows.map Grid.ofRows
private theorem box17503_11_gram585_run0_eq : (box17503_11_gram584_left.bind (run row17503Orientation.signs 8 0x918393819183938191839381904191839381918440a175a8a087708387a187a39183a381)) = box17503_11_gram585_run0 := by decide +kernel

private def box17503_11_gram585_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram585_run0.bind (run row17503Orientation.signs 8 0x9183938191839381918393819041918393819184))).map Grid.toRows)
private def box17503_11_gram585_run8 : Option (Grid 11) := box17503_11_gram585_run8Rows.map Grid.ofRows
private theorem box17503_11_gram585_run8_eq : (box17503_11_gram585_run0.bind (run row17503Orientation.signs 8 0x9183938191839381918393819041918393819184)) = box17503_11_gram585_run8 := by decide +kernel

private def box17503_11_gram585_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram585_run8.bind (run row17503Orientation.signs 2 0x91839381))).map Grid.toRows)
private def box17503_11_gram585_run16 : Option (Grid 11) := box17503_11_gram585_run16Rows.map Grid.ofRows
private theorem box17503_11_gram585_run16_eq : (box17503_11_gram585_run8.bind (run row17503Orientation.signs 2 0x91839381)) = box17503_11_gram585_run16 := by decide +kernel

private theorem box17503_11_gram585_run : box17503_11_gram584_left.bind (run row17503Orientation.signs 18 0x918393819183938191839381904191839381918440a175a8a087708387a187a39183a381) = box17503_11_gram585_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x918393819183938191839381904191839381918440a175a8a087708387a187a39183a381 box17503_11_gram585_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9183938191839381918393819041918393819184 box17503_11_gram585_run8_eq (box17503_11_gram585_run16_eq))

private def box17503_11_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram585_run16 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram585_left : Option (Grid 11) := box17503_11_gram585_leftRows.map Grid.ofRows
private theorem box17503_11_gram585_left_eq : splitChild? row17503Orientation.signs box17503_11_gram585_run16 0 0 1 8 (187267179800668) false = box17503_11_gram585_left := by decide +kernel

private def box17503_11_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram585_run16 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram585_right : Option (Grid 11) := box17503_11_gram585_rightRows.map Grid.ofRows
private theorem box17503_11_gram585_right_eq : splitChild? row17503Orientation.signs box17503_11_gram585_run16 0 0 1 8 (187267179800668) true = box17503_11_gram585_right := by decide +kernel

private def box17503_11_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram585_left.bind (run row17503Orientation.signs 8 0x312021a9927691849781a2517251a94184a0215075a871a851a850a85187a0879184918387a184a140a19381a0818031))).map Grid.toRows)
private def box17503_11_gram586_run0 : Option (Grid 11) := box17503_11_gram586_run0Rows.map Grid.ofRows
private theorem box17503_11_gram586_run0_eq : (box17503_11_gram585_left.bind (run row17503Orientation.signs 8 0x312021a9927691849781a2517251a94184a0215075a871a851a850a85187a0879184918387a184a140a19381a0818031)) = box17503_11_gram586_run0 := by decide +kernel

private def box17503_11_gram586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram586_run0.bind (run row17503Orientation.signs 8 0x312021a9927691849781a2517251a94184a0215075a871a851a850a85187a087))).map Grid.toRows)
private def box17503_11_gram586_run8 : Option (Grid 11) := box17503_11_gram586_run8Rows.map Grid.ofRows
private theorem box17503_11_gram586_run8_eq : (box17503_11_gram586_run0.bind (run row17503Orientation.signs 8 0x312021a9927691849781a2517251a94184a0215075a871a851a850a85187a087)) = box17503_11_gram586_run8 := by decide +kernel

private def box17503_11_gram586_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram586_run8.bind (run row17503Orientation.signs 8 0x312021a9927691849781a2517251a941))).map Grid.toRows)
private def box17503_11_gram586_run16 : Option (Grid 11) := box17503_11_gram586_run16Rows.map Grid.ofRows
private theorem box17503_11_gram586_run16_eq : (box17503_11_gram586_run8.bind (run row17503Orientation.signs 8 0x312021a9927691849781a2517251a941)) = box17503_11_gram586_run16 := by decide +kernel

private theorem box17503_11_gram586_run : box17503_11_gram585_left.bind (run row17503Orientation.signs 24 0x312021a9927691849781a2517251a94184a0215075a871a851a850a85187a0879184918387a184a140a19381a0818031) = box17503_11_gram586_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312021a9927691849781a2517251a94184a0215075a871a851a850a85187a0879184918387a184a140a19381a0818031 box17503_11_gram586_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312021a9927691849781a2517251a94184a0215075a871a851a850a85187a087 box17503_11_gram586_run8_eq (box17503_11_gram586_run16_eq))

def box17503_11_gram586 : Tree 11 := .close 24 0x312021a9927691849781a2517251a94184a0215075a871a851a850a85187a0879184918387a184a140a19381a0818031
private theorem box17503_11_gram586_checked : box17503_11_gram586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram585_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram586_run (by decide +kernel)

private def box17503_11_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram585_right.bind (run row17503Orientation.signs 8 0x8094905292a19276a2857285954397a140a19381a94182a053a850a8a087918375a154a193814381a371a251215071a851a870a850a851879184918384a19381a0818031))).map Grid.toRows)
private def box17503_11_gram587_run0 : Option (Grid 11) := box17503_11_gram587_run0Rows.map Grid.ofRows
private theorem box17503_11_gram587_run0_eq : (box17503_11_gram585_right.bind (run row17503Orientation.signs 8 0x8094905292a19276a2857285954397a140a19381a94182a053a850a8a087918375a154a193814381a371a251215071a851a870a850a851879184918384a19381a0818031)) = box17503_11_gram587_run0 := by decide +kernel

private def box17503_11_gram587_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram587_run0.bind (run row17503Orientation.signs 8 0x8094905292a19276a2857285954397a140a19381a94182a053a850a8a087918375a154a193814381a371a251215071a851a870a8))).map Grid.toRows)
private def box17503_11_gram587_run8 : Option (Grid 11) := box17503_11_gram587_run8Rows.map Grid.ofRows
private theorem box17503_11_gram587_run8_eq : (box17503_11_gram587_run0.bind (run row17503Orientation.signs 8 0x8094905292a19276a2857285954397a140a19381a94182a053a850a8a087918375a154a193814381a371a251215071a851a870a8)) = box17503_11_gram587_run8 := by decide +kernel

private def box17503_11_gram587_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram587_run8.bind (run row17503Orientation.signs 8 0x8094905292a19276a2857285954397a140a19381a94182a053a850a8a087918375a154a1))).map Grid.toRows)
private def box17503_11_gram587_run16 : Option (Grid 11) := box17503_11_gram587_run16Rows.map Grid.ofRows
private theorem box17503_11_gram587_run16_eq : (box17503_11_gram587_run8.bind (run row17503Orientation.signs 8 0x8094905292a19276a2857285954397a140a19381a94182a053a850a8a087918375a154a1)) = box17503_11_gram587_run16 := by decide +kernel

private def box17503_11_gram587_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram587_run16.bind (run row17503Orientation.signs 8 0x8094905292a19276a2857285954397a140a19381))).map Grid.toRows)
private def box17503_11_gram587_run24 : Option (Grid 11) := box17503_11_gram587_run24Rows.map Grid.ofRows
private theorem box17503_11_gram587_run24_eq : (box17503_11_gram587_run16.bind (run row17503Orientation.signs 8 0x8094905292a19276a2857285954397a140a19381)) = box17503_11_gram587_run24 := by decide +kernel

private def box17503_11_gram587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram587_run24.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_11_gram587_run32 : Option (Grid 11) := box17503_11_gram587_run32Rows.map Grid.ofRows
private theorem box17503_11_gram587_run32_eq : (box17503_11_gram587_run24.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_11_gram587_run32 := by decide +kernel

private theorem box17503_11_gram587_run : box17503_11_gram585_right.bind (run row17503Orientation.signs 34 0x8094905292a19276a2857285954397a140a19381a94182a053a850a8a087918375a154a193814381a371a251215071a851a870a850a851879184918384a19381a0818031) = box17503_11_gram587_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x8094905292a19276a2857285954397a140a19381a94182a053a850a8a087918375a154a193814381a371a251215071a851a870a850a851879184918384a19381a0818031 box17503_11_gram587_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x8094905292a19276a2857285954397a140a19381a94182a053a850a8a087918375a154a193814381a371a251215071a851a870a8 box17503_11_gram587_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x8094905292a19276a2857285954397a140a19381a94182a053a850a8a087918375a154a1 box17503_11_gram587_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905292a19276a2857285954397a140a19381 box17503_11_gram587_run24_eq (box17503_11_gram587_run32_eq))))

def box17503_11_gram587 : Tree 11 := .close 34 0x8094905292a19276a2857285954397a140a19381a94182a053a850a8a087918375a154a193814381a371a251215071a851a870a850a851879184918384a19381a0818031
private theorem box17503_11_gram587_checked : box17503_11_gram587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram585_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram587_run (by decide +kernel)

def box17503_11_gram585 : Tree 11 := .split 18 0x918393819183938191839381904191839381918440a175a8a087708387a187a39183a381 1 8 (187267179800668) box17503_11_gram586 box17503_11_gram587
private theorem box17503_11_gram585_checked : box17503_11_gram585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram584_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram585_run box17503_11_gram585_left_eq box17503_11_gram585_right_eq box17503_11_gram586_checked box17503_11_gram587_checked

private def box17503_11_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram584_right.bind (run row17503Orientation.signs 8 0x91839381903175a853a8a387a0879183708387a19381918487a3918384a1a381))).map Grid.toRows)
private def box17503_11_gram588_run0 : Option (Grid 11) := box17503_11_gram588_run0Rows.map Grid.ofRows
private theorem box17503_11_gram588_run0_eq : (box17503_11_gram584_right.bind (run row17503Orientation.signs 8 0x91839381903175a853a8a387a0879183708387a19381918487a3918384a1a381)) = box17503_11_gram588_run0 := by decide +kernel

private def box17503_11_gram588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram588_run0.bind (run row17503Orientation.signs 8 0x91839381903175a853a8a387a0879183))).map Grid.toRows)
private def box17503_11_gram588_run8 : Option (Grid 11) := box17503_11_gram588_run8Rows.map Grid.ofRows
private theorem box17503_11_gram588_run8_eq : (box17503_11_gram588_run0.bind (run row17503Orientation.signs 8 0x91839381903175a853a8a387a0879183)) = box17503_11_gram588_run8 := by decide +kernel

private theorem box17503_11_gram588_run : box17503_11_gram584_right.bind (run row17503Orientation.signs 16 0x91839381903175a853a8a387a0879183708387a19381918487a3918384a1a381) = box17503_11_gram588_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x91839381903175a853a8a387a0879183708387a19381918487a3918384a1a381 box17503_11_gram588_run0_eq (box17503_11_gram588_run8_eq)

private def box17503_11_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram588_run8 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram588_left : Option (Grid 11) := box17503_11_gram588_leftRows.map Grid.ofRows
private theorem box17503_11_gram588_left_eq : splitChild? row17503Orientation.signs box17503_11_gram588_run8 0 0 1 8 (187267179800668) false = box17503_11_gram588_left := by decide +kernel

private def box17503_11_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram588_run8 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram588_right : Option (Grid 11) := box17503_11_gram588_rightRows.map Grid.ofRows
private theorem box17503_11_gram588_right_eq : splitChild? row17503Orientation.signs box17503_11_gram588_run8 0 0 1 8 (187267179800668) true = box17503_11_gram588_right := by decide +kernel

private def box17503_11_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram588_left.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941215075a871a851a850a85187a0879184918387a184a19381a0818031))).map Grid.toRows)
private def box17503_11_gram589_run0 : Option (Grid 11) := box17503_11_gram589_run0Rows.map Grid.ofRows
private theorem box17503_11_gram589_run0_eq : (box17503_11_gram588_left.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941215075a871a851a850a85187a0879184918387a184a19381a0818031)) = box17503_11_gram589_run0 := by decide +kernel

private def box17503_11_gram589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram589_run0.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941215075a871a851a850a85187))).map Grid.toRows)
private def box17503_11_gram589_run8 : Option (Grid 11) := box17503_11_gram589_run8Rows.map Grid.ofRows
private theorem box17503_11_gram589_run8_eq : (box17503_11_gram589_run0.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941215075a871a851a850a85187)) = box17503_11_gram589_run8 := by decide +kernel

private def box17503_11_gram589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram589_run8.bind (run row17503Orientation.signs 4 0x927692a19781a251))).map Grid.toRows)
private def box17503_11_gram589_run16 : Option (Grid 11) := box17503_11_gram589_run16Rows.map Grid.ofRows
private theorem box17503_11_gram589_run16_eq : (box17503_11_gram589_run8.bind (run row17503Orientation.signs 4 0x927692a19781a251)) = box17503_11_gram589_run16 := by decide +kernel

private theorem box17503_11_gram589_run : box17503_11_gram588_left.bind (run row17503Orientation.signs 20 0x927692a19781a2517251a941215075a871a851a850a85187a0879184918387a184a19381a0818031) = box17503_11_gram589_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x927692a19781a2517251a941215075a871a851a850a85187a0879184918387a184a19381a0818031 box17503_11_gram589_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x927692a19781a2517251a941215075a871a851a850a85187 box17503_11_gram589_run8_eq (box17503_11_gram589_run16_eq))

def box17503_11_gram589 : Tree 11 := .close 20 0x927692a19781a2517251a941215075a871a851a850a85187a0879184918387a184a19381a0818031
private theorem box17503_11_gram589_checked : box17503_11_gram589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram588_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram589_run (by decide +kernel)

private def box17503_11_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram588_right.bind (run row17503Orientation.signs 8 0x4098905292a140a1a251a94192769183954354a1978193817251215071a851a850a8439851879184918384a193814381a0818031))).map Grid.toRows)
private def box17503_11_gram590_run0 : Option (Grid 11) := box17503_11_gram590_run0Rows.map Grid.ofRows
private theorem box17503_11_gram590_run0_eq : (box17503_11_gram588_right.bind (run row17503Orientation.signs 8 0x4098905292a140a1a251a94192769183954354a1978193817251215071a851a850a8439851879184918384a193814381a0818031)) = box17503_11_gram590_run0 := by decide +kernel

private def box17503_11_gram590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram590_run0.bind (run row17503Orientation.signs 8 0x4098905292a140a1a251a94192769183954354a1978193817251215071a851a850a84398))).map Grid.toRows)
private def box17503_11_gram590_run8 : Option (Grid 11) := box17503_11_gram590_run8Rows.map Grid.ofRows
private theorem box17503_11_gram590_run8_eq : (box17503_11_gram590_run0.bind (run row17503Orientation.signs 8 0x4098905292a140a1a251a94192769183954354a1978193817251215071a851a850a84398)) = box17503_11_gram590_run8 := by decide +kernel

private def box17503_11_gram590_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram590_run8.bind (run row17503Orientation.signs 8 0x4098905292a140a1a251a94192769183954354a1))).map Grid.toRows)
private def box17503_11_gram590_run16 : Option (Grid 11) := box17503_11_gram590_run16Rows.map Grid.ofRows
private theorem box17503_11_gram590_run16_eq : (box17503_11_gram590_run8.bind (run row17503Orientation.signs 8 0x4098905292a140a1a251a94192769183954354a1)) = box17503_11_gram590_run16 := by decide +kernel

private def box17503_11_gram590_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram590_run16.bind (run row17503Orientation.signs 2 0x40989052))).map Grid.toRows)
private def box17503_11_gram590_run24 : Option (Grid 11) := box17503_11_gram590_run24Rows.map Grid.ofRows
private theorem box17503_11_gram590_run24_eq : (box17503_11_gram590_run16.bind (run row17503Orientation.signs 2 0x40989052)) = box17503_11_gram590_run24 := by decide +kernel

private theorem box17503_11_gram590_run : box17503_11_gram588_right.bind (run row17503Orientation.signs 26 0x4098905292a140a1a251a94192769183954354a1978193817251215071a851a850a8439851879184918384a193814381a0818031) = box17503_11_gram590_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x4098905292a140a1a251a94192769183954354a1978193817251215071a851a850a8439851879184918384a193814381a0818031 box17503_11_gram590_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x4098905292a140a1a251a94192769183954354a1978193817251215071a851a850a84398 box17503_11_gram590_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x4098905292a140a1a251a94192769183954354a1 box17503_11_gram590_run16_eq (box17503_11_gram590_run24_eq)))

def box17503_11_gram590 : Tree 11 := .close 26 0x4098905292a140a1a251a94192769183954354a1978193817251215071a851a850a8439851879184918384a193814381a0818031
private theorem box17503_11_gram590_checked : box17503_11_gram590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram588_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram590_run (by decide +kernel)

def box17503_11_gram588 : Tree 11 := .split 16 0x91839381903175a853a8a387a0879183708387a19381918487a3918384a1a381 1 8 (187267179800668) box17503_11_gram589 box17503_11_gram590
private theorem box17503_11_gram588_checked : box17503_11_gram588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram584_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram588_run box17503_11_gram588_left_eq box17503_11_gram588_right_eq box17503_11_gram589_checked box17503_11_gram590_checked

def box17503_11_gram584 : Tree 11 := .split 2 0x84a1a371 8 10 (-37184014893588) box17503_11_gram585 box17503_11_gram588
private theorem box17503_11_gram584_checked : box17503_11_gram584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram582_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram584_run box17503_11_gram584_left_eq box17503_11_gram584_right_eq box17503_11_gram585_checked box17503_11_gram588_checked

def box17503_11_gram582 : Tree 11 := .split 1 0x8431 1 10 (87089276379343) box17503_11_gram583 box17503_11_gram584
private theorem box17503_11_gram582_checked : box17503_11_gram582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram580_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram582_run box17503_11_gram582_left_eq box17503_11_gram582_right_eq box17503_11_gram583_checked box17503_11_gram584_checked

def box17503_11_gram580 : Tree 11 := .split 0 0x0 1 8 (175158244879040) box17503_11_gram581 box17503_11_gram582
private theorem box17503_11_gram580_checked : box17503_11_gram580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram579_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram580_run box17503_11_gram580_left_eq box17503_11_gram580_right_eq box17503_11_gram581_checked box17503_11_gram582_checked

private def box17503_11_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram579_right.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_11_gram591_run0 : Option (Grid 11) := box17503_11_gram591_run0Rows.map Grid.ofRows
private theorem box17503_11_gram591_run0_eq : (box17503_11_gram579_right.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_11_gram591_run0 := by decide +kernel

private theorem box17503_11_gram591_run : box17503_11_gram579_right.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_11_gram591_run0 :=
  box17503_11_gram591_run0_eq

private def box17503_11_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram591_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram591_left : Option (Grid 11) := box17503_11_gram591_leftRows.map Grid.ofRows
private theorem box17503_11_gram591_left_eq : splitChild? row17503Orientation.signs box17503_11_gram591_run0 0 0 1 8 (175158244879040) false = box17503_11_gram591_left := by decide +kernel

private def box17503_11_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram591_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram591_right : Option (Grid 11) := box17503_11_gram591_rightRows.map Grid.ofRows
private theorem box17503_11_gram591_right_eq : splitChild? row17503Orientation.signs box17503_11_gram591_run0 0 0 1 8 (175158244879040) true = box17503_11_gram591_right := by decide +kernel

private def box17503_11_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram591_left.bind (run row17503Orientation.signs 2 0xa87387a1))).map Grid.toRows)
private def box17503_11_gram592_run0 : Option (Grid 11) := box17503_11_gram592_run0Rows.map Grid.ofRows
private theorem box17503_11_gram592_run0_eq : (box17503_11_gram591_left.bind (run row17503Orientation.signs 2 0xa87387a1)) = box17503_11_gram592_run0 := by decide +kernel

private theorem box17503_11_gram592_run : box17503_11_gram591_left.bind (run row17503Orientation.signs 2 0xa87387a1) = box17503_11_gram592_run0 :=
  box17503_11_gram592_run0_eq

def box17503_11_gram592 : Tree 11 := .close 2 0xa87387a1
private theorem box17503_11_gram592_checked : box17503_11_gram592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram591_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram592_run (by decide +kernel)

private def box17503_11_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram591_right.bind (run row17503Orientation.signs 8 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a19381703184a03270723097a875a871a872859184a9749183a08387a184a174a140a1978174819381a871a371a0719041703175a871a881a7a187a08791849183708387a184a1938184a071a8a08787a370a8a38787a3918340a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram593_run0 : Option (Grid 11) := box17503_11_gram593_run0Rows.map Grid.ofRows
private theorem box17503_11_gram593_run0_eq : (box17503_11_gram591_right.bind (run row17503Orientation.signs 8 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a19381703184a03270723097a875a871a872859184a9749183a08387a184a174a140a1978174819381a871a371a0719041703175a871a881a7a187a08791849183708387a184a1938184a071a8a08787a370a8a38787a3918340a1a381a0818031)) = box17503_11_gram593_run0 := by decide +kernel

private def box17503_11_gram593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram593_run0.bind (run row17503Orientation.signs 8 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a19381703184a03270723097a875a871a872859184a9749183a08387a184a174a140a1978174819381a871a371a0719041703175a871a881a7a187a08791849183708387a184a1938184a071a8a08787a3))).map Grid.toRows)
private def box17503_11_gram593_run8 : Option (Grid 11) := box17503_11_gram593_run8Rows.map Grid.ofRows
private theorem box17503_11_gram593_run8_eq : (box17503_11_gram593_run0.bind (run row17503Orientation.signs 8 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a19381703184a03270723097a875a871a872859184a9749183a08387a184a174a140a1978174819381a871a371a0719041703175a871a881a7a187a08791849183708387a184a1938184a071a8a08787a3)) = box17503_11_gram593_run8 := by decide +kernel

private def box17503_11_gram593_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram593_run8.bind (run row17503Orientation.signs 8 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a19381703184a03270723097a875a871a872859184a9749183a08387a184a174a140a1978174819381a871a371a0719041703175a871a881a7a187a08791849183))).map Grid.toRows)
private def box17503_11_gram593_run16 : Option (Grid 11) := box17503_11_gram593_run16Rows.map Grid.ofRows
private theorem box17503_11_gram593_run16_eq : (box17503_11_gram593_run8.bind (run row17503Orientation.signs 8 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a19381703184a03270723097a875a871a872859184a9749183a08387a184a174a140a1978174819381a871a371a0719041703175a871a881a7a187a08791849183)) = box17503_11_gram593_run16 := by decide +kernel

private def box17503_11_gram593_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram593_run16.bind (run row17503Orientation.signs 8 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a19381703184a03270723097a875a871a872859184a9749183a08387a184a174a140a1978174819381a871a371a0719041))).map Grid.toRows)
private def box17503_11_gram593_run24 : Option (Grid 11) := box17503_11_gram593_run24Rows.map Grid.ofRows
private theorem box17503_11_gram593_run24_eq : (box17503_11_gram593_run16.bind (run row17503Orientation.signs 8 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a19381703184a03270723097a875a871a872859184a9749183a08387a184a174a140a1978174819381a871a371a0719041)) = box17503_11_gram593_run24 := by decide +kernel

private def box17503_11_gram593_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram593_run24.bind (run row17503Orientation.signs 8 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a19381703184a03270723097a875a871a872859184a9749183a08387a184a174a1))).map Grid.toRows)
private def box17503_11_gram593_run32 : Option (Grid 11) := box17503_11_gram593_run32Rows.map Grid.ofRows
private theorem box17503_11_gram593_run32_eq : (box17503_11_gram593_run24.bind (run row17503Orientation.signs 8 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a19381703184a03270723097a875a871a872859184a9749183a08387a184a174a1)) = box17503_11_gram593_run32 := by decide +kernel

private def box17503_11_gram593_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram593_run32.bind (run row17503Orientation.signs 8 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a19381703184a03270723097a875a871a8))).map Grid.toRows)
private def box17503_11_gram593_run40 : Option (Grid 11) := box17503_11_gram593_run40Rows.map Grid.ofRows
private theorem box17503_11_gram593_run40_eq : (box17503_11_gram593_run32.bind (run row17503Orientation.signs 8 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a19381703184a03270723097a875a871a8)) = box17503_11_gram593_run40 := by decide +kernel

private def box17503_11_gram593_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram593_run40.bind (run row17503Orientation.signs 8 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a1))).map Grid.toRows)
private def box17503_11_gram593_run48 : Option (Grid 11) := box17503_11_gram593_run48Rows.map Grid.ofRows
private theorem box17503_11_gram593_run48_eq : (box17503_11_gram593_run40.bind (run row17503Orientation.signs 8 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a1)) = box17503_11_gram593_run48 := by decide +kernel

private def box17503_11_gram593_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram593_run48.bind (run row17503Orientation.signs 8 0x431043984098906240a19231803184a032707230213093a8))).map Grid.toRows)
private def box17503_11_gram593_run56 : Option (Grid 11) := box17503_11_gram593_run56Rows.map Grid.ofRows
private theorem box17503_11_gram593_run56_eq : (box17503_11_gram593_run48.bind (run row17503Orientation.signs 8 0x431043984098906240a19231803184a032707230213093a8)) = box17503_11_gram593_run56 := by decide +kernel

private def box17503_11_gram593_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram593_run56.bind (run row17503Orientation.signs 4 0x4310439840989062))).map Grid.toRows)
private def box17503_11_gram593_run64 : Option (Grid 11) := box17503_11_gram593_run64Rows.map Grid.ofRows
private theorem box17503_11_gram593_run64_eq : (box17503_11_gram593_run56.bind (run row17503Orientation.signs 4 0x4310439840989062)) = box17503_11_gram593_run64 := by decide +kernel

private theorem box17503_11_gram593_run : box17503_11_gram591_right.bind (run row17503Orientation.signs 68 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a19381703184a03270723097a875a871a872859184a9749183a08387a184a174a140a1978174819381a871a371a0719041703175a871a881a7a187a08791849183708387a184a1938184a071a8a08787a370a8a38787a3918340a1a381a0818031) = box17503_11_gram593_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a19381703184a03270723097a875a871a872859184a9749183a08387a184a174a140a1978174819381a871a371a0719041703175a871a881a7a187a08791849183708387a184a1938184a071a8a08787a370a8a38787a3918340a1a381a0818031 box17503_11_gram593_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a19381703184a03270723097a875a871a872859184a9749183a08387a184a174a140a1978174819381a871a371a0719041703175a871a881a7a187a08791849183708387a184a1938184a071a8a08787a3 box17503_11_gram593_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a19381703184a03270723097a875a871a872859184a9749183a08387a184a174a140a1978174819381a871a371a0719041703175a871a881a7a187a08791849183 box17503_11_gram593_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a19381703184a03270723097a875a871a872859184a9749183a08387a184a174a140a1978174819381a871a371a0719041 box17503_11_gram593_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a19381703184a03270723097a875a871a872859184a9749183a08387a184a174a1 box17503_11_gram593_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a19381703184a03270723097a875a871a8 box17503_11_gram593_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a1 box17503_11_gram593_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x431043984098906240a19231803184a032707230213093a8 box17503_11_gram593_run56_eq (box17503_11_gram593_run64_eq))))))))

def box17503_11_gram593 : Tree 11 := .close 68 0x431043984098906240a19231803184a032707230213093a881a7a387a087927672859184607340a19381703184a03270723097a875a871a872859184a9749183a08387a184a174a140a1978174819381a871a371a0719041703175a871a881a7a187a08791849183708387a184a1938184a071a8a08787a370a8a38787a3918340a1a381a0818031
private theorem box17503_11_gram593_checked : box17503_11_gram593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram591_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram593_run (by decide +kernel)

def box17503_11_gram591 : Tree 11 := .split 2 0xa083a381 1 8 (175158244879040) box17503_11_gram592 box17503_11_gram593
private theorem box17503_11_gram591_checked : box17503_11_gram591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram579_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram591_run box17503_11_gram591_left_eq box17503_11_gram591_right_eq box17503_11_gram592_checked box17503_11_gram593_checked

def box17503_11_gram579 : Tree 11 := .split 2 0x51a4a041 8 10 (-24707699522149) box17503_11_gram580 box17503_11_gram591
private theorem box17503_11_gram579_checked : box17503_11_gram579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram573_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram579_run box17503_11_gram579_left_eq box17503_11_gram579_right_eq box17503_11_gram580_checked box17503_11_gram591_checked

def box17503_11_gram573 : Tree 11 := .split 0 0x0 1 10 (74612961007904) box17503_11_gram574 box17503_11_gram579
private theorem box17503_11_gram573_checked : box17503_11_gram573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram569_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram573_run box17503_11_gram573_left_eq box17503_11_gram573_right_eq box17503_11_gram574_checked box17503_11_gram579_checked

def box17503_11_gram569 : Tree 11 := .split 0 0x0 1 8 (150940375035785) box17503_11_gram570 box17503_11_gram573
theorem box17503_11_gram569_checked : box17503_11_gram569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram473_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram569_run box17503_11_gram569_left_eq box17503_11_gram569_right_eq box17503_11_gram570_checked box17503_11_gram573_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
