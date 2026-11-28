module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box02.Bounds

/-! # Gram checks for row 11439 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_2_gram39_run : box11439_2_gram1_right.bind (run row11439Orientation.signs 0 0x0) = box11439_2_gram1_right :=
  run_from_zero row11439Orientation.signs 0 box11439_2_gram1_right

private def box11439_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram1_right 0 0 3 5 (-103993731781297) false).map Grid.toRows)
private def box11439_2_gram39_left : Option (Grid 12) := box11439_2_gram39_leftRows.map Grid.ofRows
private theorem box11439_2_gram39_left_eq : splitChild? row11439Orientation.signs box11439_2_gram1_right 0 0 3 5 (-103993731781297) false = box11439_2_gram39_left := by decide +kernel

private def box11439_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram1_right 0 0 3 5 (-103993731781297) true).map Grid.toRows)
private def box11439_2_gram39_right : Option (Grid 12) := box11439_2_gram39_rightRows.map Grid.ofRows
private theorem box11439_2_gram39_right_eq : splitChild? row11439Orientation.signs box11439_2_gram1_right 0 0 3 5 (-103993731781297) true = box11439_2_gram39_right := by decide +kernel

private def box11439_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram39_left.bind (run row11439Orientation.signs 15 0xa24332412130324121303241213032412130324121303241403143a54253))).map Grid.toRows)
private def box11439_2_gram40_run0 : Option (Grid 12) := box11439_2_gram40_run0Rows.map Grid.ofRows
private theorem box11439_2_gram40_run0_eq : (box11439_2_gram39_left.bind (run row11439Orientation.signs 15 0xa24332412130324121303241213032412130324121303241403143a54253)) = box11439_2_gram40_run0 := by decide +kernel

private theorem box11439_2_gram40_run : box11439_2_gram39_left.bind (run row11439Orientation.signs 15 0xa24332412130324121303241213032412130324121303241403143a54253) = box11439_2_gram40_run0 :=
  box11439_2_gram40_run0_eq

private def box11439_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram40_run0 0 0 0 5 (63039195157742) false).map Grid.toRows)
private def box11439_2_gram40_left : Option (Grid 12) := box11439_2_gram40_leftRows.map Grid.ofRows
private theorem box11439_2_gram40_left_eq : splitChild? row11439Orientation.signs box11439_2_gram40_run0 0 0 0 5 (63039195157742) false = box11439_2_gram40_left := by decide +kernel

private def box11439_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram40_run0 0 0 0 5 (63039195157742) true).map Grid.toRows)
private def box11439_2_gram40_right : Option (Grid 12) := box11439_2_gram40_rightRows.map Grid.ofRows
private theorem box11439_2_gram40_right_eq : splitChild? row11439Orientation.signs box11439_2_gram40_run0 0 0 0 5 (63039195157742) true = box11439_2_gram40_right := by decide +kernel

private def box11439_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram40_left.bind (run row11439Orientation.signs 32 0x42a3a243a043a062a1526052a43240314021a34043205120421042a3a243a04365a2a43240314021a3404320421042a3a243a43240314021a34043204210321042a3a243a43240314021a34021304320421042a3a24340314021a34043204210321042a340314021a3402130432042a3a243a0434031a34043204210321042a3a24340314021a340213043204210321042a3a073a243705140314021213043205120321042a3a24321304210321021303210a753a0527032215021305310))).map Grid.toRows)
private def box11439_2_gram41_run0 : Option (Grid 12) := box11439_2_gram41_run0Rows.map Grid.ofRows
private theorem box11439_2_gram41_run0_eq : (box11439_2_gram40_left.bind (run row11439Orientation.signs 32 0x42a3a243a043a062a1526052a43240314021a34043205120421042a3a243a04365a2a43240314021a3404320421042a3a243a43240314021a34043204210321042a3a243a43240314021a34021304320421042a3a24340314021a34043204210321042a340314021a3402130432042a3a243a0434031a34043204210321042a3a24340314021a340213043204210321042a3a073a243705140314021213043205120321042a3a24321304210321021303210a753a0527032215021305310)) = box11439_2_gram41_run0 := by decide +kernel

private def box11439_2_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram41_run0.bind (run row11439Orientation.signs 32 0x42a3a243a043a062a1526052a43240314021a34043205120421042a3a243a04365a2a43240314021a3404320421042a3a243a43240314021a34043204210321042a3a243a43240314021a34021304320421042a3a24340314021a34043204210321042a340314021a3402130432042a3a243a0434031a340432042103210))).map Grid.toRows)
private def box11439_2_gram41_run32 : Option (Grid 12) := box11439_2_gram41_run32Rows.map Grid.ofRows
private theorem box11439_2_gram41_run32_eq : (box11439_2_gram41_run0.bind (run row11439Orientation.signs 32 0x42a3a243a043a062a1526052a43240314021a34043205120421042a3a243a04365a2a43240314021a3404320421042a3a243a43240314021a34043204210321042a3a243a43240314021a34021304320421042a3a24340314021a34043204210321042a340314021a3402130432042a3a243a0434031a340432042103210)) = box11439_2_gram41_run32 := by decide +kernel

private def box11439_2_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram41_run32.bind (run row11439Orientation.signs 31 0x42a3a243a043a062a1526052a43240314021a34043205120421042a3a243a04365a2a43240314021a3404320421042a3a243a43240314021a34043204210))).map Grid.toRows)
private def box11439_2_gram41_run64 : Option (Grid 12) := box11439_2_gram41_run64Rows.map Grid.ofRows
private theorem box11439_2_gram41_run64_eq : (box11439_2_gram41_run32.bind (run row11439Orientation.signs 31 0x42a3a243a043a062a1526052a43240314021a34043205120421042a3a243a04365a2a43240314021a3404320421042a3a243a43240314021a34043204210)) = box11439_2_gram41_run64 := by decide +kernel

private theorem box11439_2_gram41_run : box11439_2_gram40_left.bind (run row11439Orientation.signs 95 0x42a3a243a043a062a1526052a43240314021a34043205120421042a3a243a04365a2a43240314021a3404320421042a3a243a43240314021a34043204210321042a3a243a43240314021a34021304320421042a3a24340314021a34043204210321042a340314021a3402130432042a3a243a0434031a34043204210321042a3a24340314021a340213043204210321042a3a073a243705140314021213043205120321042a3a24321304210321021303210a753a0527032215021305310) = box11439_2_gram41_run64 :=
  run_from_eq row11439Orientation.signs 32 63 0x42a3a243a043a062a1526052a43240314021a34043205120421042a3a243a04365a2a43240314021a3404320421042a3a243a43240314021a34043204210321042a3a243a43240314021a34021304320421042a3a24340314021a34043204210321042a340314021a3402130432042a3a243a0434031a34043204210321042a3a24340314021a340213043204210321042a3a073a243705140314021213043205120321042a3a24321304210321021303210a753a0527032215021305310 box11439_2_gram41_run0_eq (run_from_eq row11439Orientation.signs 32 31 0x42a3a243a043a062a1526052a43240314021a34043205120421042a3a243a04365a2a43240314021a3404320421042a3a243a43240314021a34043204210321042a3a243a43240314021a34021304320421042a3a24340314021a34043204210321042a340314021a3402130432042a3a243a0434031a340432042103210 box11439_2_gram41_run32_eq (box11439_2_gram41_run64_eq))

private def box11439_2_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram41_run64 0 0 3 5 (-140793578988716) false).map Grid.toRows)
private def box11439_2_gram41_left : Option (Grid 12) := box11439_2_gram41_leftRows.map Grid.ofRows
private theorem box11439_2_gram41_left_eq : splitChild? row11439Orientation.signs box11439_2_gram41_run64 0 0 3 5 (-140793578988716) false = box11439_2_gram41_left := by decide +kernel

private def box11439_2_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram41_run64 0 0 3 5 (-140793578988716) true).map Grid.toRows)
private def box11439_2_gram41_right : Option (Grid 12) := box11439_2_gram41_rightRows.map Grid.ofRows
private theorem box11439_2_gram41_right_eq : splitChild? row11439Orientation.signs box11439_2_gram41_run64 0 0 3 5 (-140793578988716) true = box11439_2_gram41_right := by decide +kernel

private def box11439_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram41_left.bind (run row11439Orientation.signs 7 0x204140312130321043a542532153))).map Grid.toRows)
private def box11439_2_gram42_run0 : Option (Grid 12) := box11439_2_gram42_run0Rows.map Grid.ofRows
private theorem box11439_2_gram42_run0_eq : (box11439_2_gram41_left.bind (run row11439Orientation.signs 7 0x204140312130321043a542532153)) = box11439_2_gram42_run0 := by decide +kernel

private theorem box11439_2_gram42_run : box11439_2_gram41_left.bind (run row11439Orientation.signs 7 0x204140312130321043a542532153) = box11439_2_gram42_run0 :=
  box11439_2_gram42_run0_eq

def box11439_2_gram42 : Tree 12 := .close 7 0x204140312130321043a542532153
private theorem box11439_2_gram42_checked : box11439_2_gram42.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram41_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram42_run (by decide +kernel)

private def box11439_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram41_right.bind (run row11439Orientation.signs 11 0x312021a732a5a183a7538143a152a75184a0a3404320))).map Grid.toRows)
private def box11439_2_gram43_run0 : Option (Grid 12) := box11439_2_gram43_run0Rows.map Grid.ofRows
private theorem box11439_2_gram43_run0_eq : (box11439_2_gram41_right.bind (run row11439Orientation.signs 11 0x312021a732a5a183a7538143a152a75184a0a3404320)) = box11439_2_gram43_run0 := by decide +kernel

private theorem box11439_2_gram43_run : box11439_2_gram41_right.bind (run row11439Orientation.signs 11 0x312021a732a5a183a7538143a152a75184a0a3404320) = box11439_2_gram43_run0 :=
  box11439_2_gram43_run0_eq

def box11439_2_gram43 : Tree 12 := .close 11 0x312021a732a5a183a7538143a152a75184a0a3404320
private theorem box11439_2_gram43_checked : box11439_2_gram43.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram41_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram43_run (by decide +kernel)

def box11439_2_gram41 : Tree 12 := .split 95 0x42a3a243a043a062a1526052a43240314021a34043205120421042a3a243a04365a2a43240314021a3404320421042a3a243a43240314021a34043204210321042a3a243a43240314021a34021304320421042a3a24340314021a34043204210321042a340314021a3402130432042a3a243a0434031a34043204210321042a3a24340314021a340213043204210321042a3a073a243705140314021213043205120321042a3a24321304210321021303210a753a0527032215021305310 3 5 (-140793578988716) box11439_2_gram42 box11439_2_gram43
private theorem box11439_2_gram41_checked : box11439_2_gram41.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram40_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram41_run box11439_2_gram41_left_eq box11439_2_gram41_right_eq box11439_2_gram42_checked box11439_2_gram43_checked

private def box11439_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram40_right.bind (run row11439Orientation.signs 6 0xa4304310a0534053a0525310))).map Grid.toRows)
private def box11439_2_gram44_run0 : Option (Grid 12) := box11439_2_gram44_run0Rows.map Grid.ofRows
private theorem box11439_2_gram44_run0_eq : (box11439_2_gram40_right.bind (run row11439Orientation.signs 6 0xa4304310a0534053a0525310)) = box11439_2_gram44_run0 := by decide +kernel

private theorem box11439_2_gram44_run : box11439_2_gram40_right.bind (run row11439Orientation.signs 6 0xa4304310a0534053a0525310) = box11439_2_gram44_run0 :=
  box11439_2_gram44_run0_eq

def box11439_2_gram44 : Tree 12 := .close 6 0xa4304310a0534053a0525310
private theorem box11439_2_gram44_checked : box11439_2_gram44.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram40_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram44_run (by decide +kernel)

def box11439_2_gram40 : Tree 12 := .split 15 0xa24332412130324121303241213032412130324121303241403143a54253 0 5 (63039195157742) box11439_2_gram41 box11439_2_gram44
private theorem box11439_2_gram40_checked : box11439_2_gram40.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram39_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram40_run box11439_2_gram40_left_eq box11439_2_gram40_right_eq box11439_2_gram41_checked box11439_2_gram44_checked

private theorem box11439_2_gram45_run : box11439_2_gram39_right.bind (run row11439Orientation.signs 0 0x0) = box11439_2_gram39_right :=
  run_from_zero row11439Orientation.signs 0 box11439_2_gram39_right

private def box11439_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram39_right 0 0 0 5 (63039195157742) false).map Grid.toRows)
private def box11439_2_gram45_left : Option (Grid 12) := box11439_2_gram45_leftRows.map Grid.ofRows
private theorem box11439_2_gram45_left_eq : splitChild? row11439Orientation.signs box11439_2_gram39_right 0 0 0 5 (63039195157742) false = box11439_2_gram45_left := by decide +kernel

private def box11439_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram39_right 0 0 0 5 (63039195157742) true).map Grid.toRows)
private def box11439_2_gram45_right : Option (Grid 12) := box11439_2_gram45_rightRows.map Grid.ofRows
private theorem box11439_2_gram45_right_eq : splitChild? row11439Orientation.signs box11439_2_gram39_right 0 0 0 5 (63039195157742) true = box11439_2_gram45_right := by decide +kernel

private def box11439_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram45_left.bind (run row11439Orientation.signs 9 0x321032a5a273a75321305320321021505130))).map Grid.toRows)
private def box11439_2_gram46_run0 : Option (Grid 12) := box11439_2_gram46_run0Rows.map Grid.ofRows
private theorem box11439_2_gram46_run0_eq : (box11439_2_gram45_left.bind (run row11439Orientation.signs 9 0x321032a5a273a75321305320321021505130)) = box11439_2_gram46_run0 := by decide +kernel

private theorem box11439_2_gram46_run : box11439_2_gram45_left.bind (run row11439Orientation.signs 9 0x321032a5a273a75321305320321021505130) = box11439_2_gram46_run0 :=
  box11439_2_gram46_run0_eq

def box11439_2_gram46 : Tree 12 := .close 9 0x321032a5a273a75321305320321021505130
private theorem box11439_2_gram46_checked : box11439_2_gram46.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram45_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram46_run (by decide +kernel)

private theorem box11439_2_gram47_run : box11439_2_gram45_right.bind (run row11439Orientation.signs 0 0x0) = box11439_2_gram45_right :=
  run_from_zero row11439Orientation.signs 0 box11439_2_gram45_right

private def box11439_2_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram45_right 0 0 3 10 (-63039195157743) false).map Grid.toRows)
private def box11439_2_gram47_left : Option (Grid 12) := box11439_2_gram47_leftRows.map Grid.ofRows
private theorem box11439_2_gram47_left_eq : splitChild? row11439Orientation.signs box11439_2_gram45_right 0 0 3 10 (-63039195157743) false = box11439_2_gram47_left := by decide +kernel

private def box11439_2_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram45_right 0 0 3 10 (-63039195157743) true).map Grid.toRows)
private def box11439_2_gram47_right : Option (Grid 12) := box11439_2_gram47_rightRows.map Grid.ofRows
private theorem box11439_2_gram47_right_eq : splitChild? row11439Orientation.signs box11439_2_gram45_right 0 0 3 10 (-63039195157743) true = box11439_2_gram47_right := by decide +kernel

private theorem box11439_2_gram48_run : box11439_2_gram47_left.bind (run row11439Orientation.signs 0 0x0) = box11439_2_gram47_left :=
  run_from_zero row11439Orientation.signs 0 box11439_2_gram47_left

private def box11439_2_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram47_left 0 0 3 5 (-59873630852592) false).map Grid.toRows)
private def box11439_2_gram48_left : Option (Grid 12) := box11439_2_gram48_leftRows.map Grid.ofRows
private theorem box11439_2_gram48_left_eq : splitChild? row11439Orientation.signs box11439_2_gram47_left 0 0 3 5 (-59873630852592) false = box11439_2_gram48_left := by decide +kernel

private def box11439_2_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram47_left 0 0 3 5 (-59873630852592) true).map Grid.toRows)
private def box11439_2_gram48_right : Option (Grid 12) := box11439_2_gram48_rightRows.map Grid.ofRows
private theorem box11439_2_gram48_right_eq : splitChild? row11439Orientation.signs box11439_2_gram47_left 0 0 3 5 (-59873630852592) true = box11439_2_gram48_right := by decide +kernel

private def box11439_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram48_left.bind (run row11439Orientation.signs 4 0xa073a27585a3a753))).map Grid.toRows)
private def box11439_2_gram49_run0 : Option (Grid 12) := box11439_2_gram49_run0Rows.map Grid.ofRows
private theorem box11439_2_gram49_run0_eq : (box11439_2_gram48_left.bind (run row11439Orientation.signs 4 0xa073a27585a3a753)) = box11439_2_gram49_run0 := by decide +kernel

private theorem box11439_2_gram49_run : box11439_2_gram48_left.bind (run row11439Orientation.signs 4 0xa073a27585a3a753) = box11439_2_gram49_run0 :=
  box11439_2_gram49_run0_eq

private def box11439_2_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram49_run0 0 0 0 5 (86682027774670) false).map Grid.toRows)
private def box11439_2_gram49_left : Option (Grid 12) := box11439_2_gram49_leftRows.map Grid.ofRows
private theorem box11439_2_gram49_left_eq : splitChild? row11439Orientation.signs box11439_2_gram49_run0 0 0 0 5 (86682027774670) false = box11439_2_gram49_left := by decide +kernel

private def box11439_2_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram49_run0 0 0 0 5 (86682027774670) true).map Grid.toRows)
private def box11439_2_gram49_right : Option (Grid 12) := box11439_2_gram49_rightRows.map Grid.ofRows
private theorem box11439_2_gram49_right_eq : splitChild? row11439Orientation.signs box11439_2_gram49_run0 0 0 0 5 (86682027774670) true = box11439_2_gram49_right := by decide +kernel

private def box11439_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram49_left.bind (run row11439Orientation.signs 6 0x312032a5a273321021505130))).map Grid.toRows)
private def box11439_2_gram50_run0 : Option (Grid 12) := box11439_2_gram50_run0Rows.map Grid.ofRows
private theorem box11439_2_gram50_run0_eq : (box11439_2_gram49_left.bind (run row11439Orientation.signs 6 0x312032a5a273321021505130)) = box11439_2_gram50_run0 := by decide +kernel

private theorem box11439_2_gram50_run : box11439_2_gram49_left.bind (run row11439Orientation.signs 6 0x312032a5a273321021505130) = box11439_2_gram50_run0 :=
  box11439_2_gram50_run0_eq

def box11439_2_gram50 : Tree 12 := .close 6 0x312032a5a273321021505130
private theorem box11439_2_gram50_checked : box11439_2_gram50.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram49_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram50_run (by decide +kernel)

private def box11439_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram49_right.bind (run row11439Orientation.signs 18 0x21a551a4a172a152a271a170a130213032a570a3a052a271a154a1837053815021505130))).map Grid.toRows)
private def box11439_2_gram51_run0 : Option (Grid 12) := box11439_2_gram51_run0Rows.map Grid.ofRows
private theorem box11439_2_gram51_run0_eq : (box11439_2_gram49_right.bind (run row11439Orientation.signs 18 0x21a551a4a172a152a271a170a130213032a570a3a052a271a154a1837053815021505130)) = box11439_2_gram51_run0 := by decide +kernel

private theorem box11439_2_gram51_run : box11439_2_gram49_right.bind (run row11439Orientation.signs 18 0x21a551a4a172a152a271a170a130213032a570a3a052a271a154a1837053815021505130) = box11439_2_gram51_run0 :=
  box11439_2_gram51_run0_eq

def box11439_2_gram51 : Tree 12 := .close 18 0x21a551a4a172a152a271a170a130213032a570a3a052a271a154a1837053815021505130
private theorem box11439_2_gram51_checked : box11439_2_gram51.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram49_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram51_run (by decide +kernel)

def box11439_2_gram49 : Tree 12 := .split 4 0xa073a27585a3a753 0 5 (86682027774670) box11439_2_gram50 box11439_2_gram51
private theorem box11439_2_gram49_checked : box11439_2_gram49.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram48_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram49_run box11439_2_gram49_left_eq box11439_2_gram49_right_eq box11439_2_gram50_checked box11439_2_gram51_checked

private def box11439_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram48_right.bind (run row11439Orientation.signs 7 0x312032a5a2733210a75321505130))).map Grid.toRows)
private def box11439_2_gram52_run0 : Option (Grid 12) := box11439_2_gram52_run0Rows.map Grid.ofRows
private theorem box11439_2_gram52_run0_eq : (box11439_2_gram48_right.bind (run row11439Orientation.signs 7 0x312032a5a2733210a75321505130)) = box11439_2_gram52_run0 := by decide +kernel

private theorem box11439_2_gram52_run : box11439_2_gram48_right.bind (run row11439Orientation.signs 7 0x312032a5a2733210a75321505130) = box11439_2_gram52_run0 :=
  box11439_2_gram52_run0_eq

def box11439_2_gram52 : Tree 12 := .close 7 0x312032a5a2733210a75321505130
private theorem box11439_2_gram52_checked : box11439_2_gram52.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram48_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram52_run (by decide +kernel)

def box11439_2_gram48 : Tree 12 := .split 0 0x0 3 5 (-59873630852592) box11439_2_gram49 box11439_2_gram52
private theorem box11439_2_gram48_checked : box11439_2_gram48.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram47_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram48_run box11439_2_gram48_left_eq box11439_2_gram48_right_eq box11439_2_gram49_checked box11439_2_gram52_checked

private def box11439_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram47_right.bind (run row11439Orientation.signs 1 0xa083))).map Grid.toRows)
private def box11439_2_gram53_run0 : Option (Grid 12) := box11439_2_gram53_run0Rows.map Grid.ofRows
private theorem box11439_2_gram53_run0_eq : (box11439_2_gram47_right.bind (run row11439Orientation.signs 1 0xa083)) = box11439_2_gram53_run0 := by decide +kernel

private theorem box11439_2_gram53_run : box11439_2_gram47_right.bind (run row11439Orientation.signs 1 0xa083) = box11439_2_gram53_run0 :=
  box11439_2_gram53_run0_eq

private def box11439_2_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram53_run0 0 0 3 5 (-59873630852592) false).map Grid.toRows)
private def box11439_2_gram53_left : Option (Grid 12) := box11439_2_gram53_leftRows.map Grid.ofRows
private theorem box11439_2_gram53_left_eq : splitChild? row11439Orientation.signs box11439_2_gram53_run0 0 0 3 5 (-59873630852592) false = box11439_2_gram53_left := by decide +kernel

private def box11439_2_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram53_run0 0 0 3 5 (-59873630852592) true).map Grid.toRows)
private def box11439_2_gram53_right : Option (Grid 12) := box11439_2_gram53_rightRows.map Grid.ofRows
private theorem box11439_2_gram53_right_eq : splitChild? row11439Orientation.signs box11439_2_gram53_run0 0 0 3 5 (-59873630852592) true = box11439_2_gram53_right := by decide +kernel

private def box11439_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram53_left.bind (run row11439Orientation.signs 7 0x40a3a043a052403143a5a275a753))).map Grid.toRows)
private def box11439_2_gram54_run0 : Option (Grid 12) := box11439_2_gram54_run0Rows.map Grid.ofRows
private theorem box11439_2_gram54_run0_eq : (box11439_2_gram53_left.bind (run row11439Orientation.signs 7 0x40a3a043a052403143a5a275a753)) = box11439_2_gram54_run0 := by decide +kernel

private theorem box11439_2_gram54_run : box11439_2_gram53_left.bind (run row11439Orientation.signs 7 0x40a3a043a052403143a5a275a753) = box11439_2_gram54_run0 :=
  box11439_2_gram54_run0_eq

def box11439_2_gram54 : Tree 12 := .close 7 0x40a3a043a052403143a5a275a753
private theorem box11439_2_gram54_checked : box11439_2_gram54.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram53_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram54_run (by decide +kernel)

private def box11439_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram53_right.bind (run row11439Orientation.signs 6 0x215442a3a253321021505130))).map Grid.toRows)
private def box11439_2_gram55_run0 : Option (Grid 12) := box11439_2_gram55_run0Rows.map Grid.ofRows
private theorem box11439_2_gram55_run0_eq : (box11439_2_gram53_right.bind (run row11439Orientation.signs 6 0x215442a3a253321021505130)) = box11439_2_gram55_run0 := by decide +kernel

private theorem box11439_2_gram55_run : box11439_2_gram53_right.bind (run row11439Orientation.signs 6 0x215442a3a253321021505130) = box11439_2_gram55_run0 :=
  box11439_2_gram55_run0_eq

def box11439_2_gram55 : Tree 12 := .close 6 0x215442a3a253321021505130
private theorem box11439_2_gram55_checked : box11439_2_gram55.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram53_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram55_run (by decide +kernel)

def box11439_2_gram53 : Tree 12 := .split 1 0xa083 3 5 (-59873630852592) box11439_2_gram54 box11439_2_gram55
private theorem box11439_2_gram53_checked : box11439_2_gram53.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram47_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram53_run box11439_2_gram53_left_eq box11439_2_gram53_right_eq box11439_2_gram54_checked box11439_2_gram55_checked

def box11439_2_gram47 : Tree 12 := .split 0 0x0 3 10 (-63039195157743) box11439_2_gram48 box11439_2_gram53
private theorem box11439_2_gram47_checked : box11439_2_gram47.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram45_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram47_run box11439_2_gram47_left_eq box11439_2_gram47_right_eq box11439_2_gram48_checked box11439_2_gram53_checked

def box11439_2_gram45 : Tree 12 := .split 0 0x0 0 5 (63039195157742) box11439_2_gram46 box11439_2_gram47
private theorem box11439_2_gram45_checked : box11439_2_gram45.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram39_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram45_run box11439_2_gram45_left_eq box11439_2_gram45_right_eq box11439_2_gram46_checked box11439_2_gram47_checked

def box11439_2_gram39 : Tree 12 := .split 0 0x0 3 5 (-103993731781297) box11439_2_gram40 box11439_2_gram45
theorem box11439_2_gram39_checked : box11439_2_gram39.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram39_run box11439_2_gram39_left_eq box11439_2_gram39_right_eq box11439_2_gram40_checked box11439_2_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
