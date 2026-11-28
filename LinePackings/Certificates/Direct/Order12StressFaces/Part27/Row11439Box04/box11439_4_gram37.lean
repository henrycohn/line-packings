module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box04.Bounds

/-! # Gram checks for row 11439 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram1_right.bind (run row11439Orientation.signs 1 0xa083))).map Grid.toRows)
private def box11439_4_gram37_run0 : Option (Grid 12) := box11439_4_gram37_run0Rows.map Grid.ofRows
private theorem box11439_4_gram37_run0_eq : (box11439_4_gram1_right.bind (run row11439Orientation.signs 1 0xa083)) = box11439_4_gram37_run0 := by decide +kernel

private theorem box11439_4_gram37_run : box11439_4_gram1_right.bind (run row11439Orientation.signs 1 0xa083) = box11439_4_gram37_run0 :=
  box11439_4_gram37_run0_eq

private def box11439_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram37_run0 0 0 3 5 (-103692110081250) false).map Grid.toRows)
private def box11439_4_gram37_left : Option (Grid 12) := box11439_4_gram37_leftRows.map Grid.ofRows
private theorem box11439_4_gram37_left_eq : splitChild? row11439Orientation.signs box11439_4_gram37_run0 0 0 3 5 (-103692110081250) false = box11439_4_gram37_left := by decide +kernel

private def box11439_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram37_run0 0 0 3 5 (-103692110081250) true).map Grid.toRows)
private def box11439_4_gram37_right : Option (Grid 12) := box11439_4_gram37_rightRows.map Grid.ofRows
private theorem box11439_4_gram37_right_eq : splitChild? row11439Orientation.signs box11439_4_gram37_run0 0 0 3 5 (-103692110081250) true = box11439_4_gram37_right := by decide +kernel

private def box11439_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram37_left.bind (run row11439Orientation.signs 11 0x32412130324121303241213032412130324143a54253))).map Grid.toRows)
private def box11439_4_gram38_run0 : Option (Grid 12) := box11439_4_gram38_run0Rows.map Grid.ofRows
private theorem box11439_4_gram38_run0_eq : (box11439_4_gram37_left.bind (run row11439Orientation.signs 11 0x32412130324121303241213032412130324143a54253)) = box11439_4_gram38_run0 := by decide +kernel

private theorem box11439_4_gram38_run : box11439_4_gram37_left.bind (run row11439Orientation.signs 11 0x32412130324121303241213032412130324143a54253) = box11439_4_gram38_run0 :=
  box11439_4_gram38_run0_eq

private def box11439_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram38_run0 0 0 3 10 (-64837470614227) false).map Grid.toRows)
private def box11439_4_gram38_left : Option (Grid 12) := box11439_4_gram38_leftRows.map Grid.ofRows
private theorem box11439_4_gram38_left_eq : splitChild? row11439Orientation.signs box11439_4_gram38_run0 0 0 3 10 (-64837470614227) false = box11439_4_gram38_left := by decide +kernel

private def box11439_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram38_run0 0 0 3 10 (-64837470614227) true).map Grid.toRows)
private def box11439_4_gram38_right : Option (Grid 12) := box11439_4_gram38_rightRows.map Grid.ofRows
private theorem box11439_4_gram38_right_eq : splitChild? row11439Orientation.signs box11439_4_gram38_run0 0 0 3 10 (-64837470614227) true = box11439_4_gram38_right := by decide +kernel

private def box11439_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram38_left.bind (run row11439Orientation.signs 1 0xa243))).map Grid.toRows)
private def box11439_4_gram39_run0 : Option (Grid 12) := box11439_4_gram39_run0Rows.map Grid.ofRows
private theorem box11439_4_gram39_run0_eq : (box11439_4_gram38_left.bind (run row11439Orientation.signs 1 0xa243)) = box11439_4_gram39_run0 := by decide +kernel

private theorem box11439_4_gram39_run : box11439_4_gram38_left.bind (run row11439Orientation.signs 1 0xa243) = box11439_4_gram39_run0 :=
  box11439_4_gram39_run0_eq

private def box11439_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram39_run0 0 0 0 5 (64837470614226) false).map Grid.toRows)
private def box11439_4_gram39_left : Option (Grid 12) := box11439_4_gram39_leftRows.map Grid.ofRows
private theorem box11439_4_gram39_left_eq : splitChild? row11439Orientation.signs box11439_4_gram39_run0 0 0 0 5 (64837470614226) false = box11439_4_gram39_left := by decide +kernel

private def box11439_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram39_run0 0 0 0 5 (64837470614226) true).map Grid.toRows)
private def box11439_4_gram39_right : Option (Grid 12) := box11439_4_gram39_rightRows.map Grid.ofRows
private theorem box11439_4_gram39_right_eq : splitChild? row11439Orientation.signs box11439_4_gram39_run0 0 0 0 5 (64837470614226) true = box11439_4_gram39_right := by decide +kernel

private def box11439_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram39_left.bind (run row11439Orientation.signs 32 0x42a3a152a432a231a031403140214320421042a3a152a23140312130432042a3a152a231403143205120321042a3a183a152a23140318170213043205120321042a3a183a1527032a23140318170213043205120321042a3a183a1527032a231403181702130432032105120a183a1728172a1525132703282302130321082a587a385a3a753a243a05232414031215021305310))).map Grid.toRows)
private def box11439_4_gram40_run0 : Option (Grid 12) := box11439_4_gram40_run0Rows.map Grid.ofRows
private theorem box11439_4_gram40_run0_eq : (box11439_4_gram39_left.bind (run row11439Orientation.signs 32 0x42a3a152a432a231a031403140214320421042a3a152a23140312130432042a3a152a231403143205120321042a3a183a152a23140318170213043205120321042a3a183a1527032a23140318170213043205120321042a3a183a1527032a231403181702130432032105120a183a1728172a1525132703282302130321082a587a385a3a753a243a05232414031215021305310)) = box11439_4_gram40_run0 := by decide +kernel

private def box11439_4_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram40_run0.bind (run row11439Orientation.signs 32 0x42a3a152a432a231a031403140214320421042a3a152a23140312130432042a3a152a231403143205120321042a3a183a152a23140318170213043205120321042a3a183a1527032a23140318170213043205120))).map Grid.toRows)
private def box11439_4_gram40_run32 : Option (Grid 12) := box11439_4_gram40_run32Rows.map Grid.ofRows
private theorem box11439_4_gram40_run32_eq : (box11439_4_gram40_run0.bind (run row11439Orientation.signs 32 0x42a3a152a432a231a031403140214320421042a3a152a23140312130432042a3a152a231403143205120321042a3a183a152a23140318170213043205120321042a3a183a1527032a23140318170213043205120)) = box11439_4_gram40_run32 := by decide +kernel

private def box11439_4_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram40_run32.bind (run row11439Orientation.signs 10 0x42a3a152a432a231a031403140214320421042a3))).map Grid.toRows)
private def box11439_4_gram40_run64 : Option (Grid 12) := box11439_4_gram40_run64Rows.map Grid.ofRows
private theorem box11439_4_gram40_run64_eq : (box11439_4_gram40_run32.bind (run row11439Orientation.signs 10 0x42a3a152a432a231a031403140214320421042a3)) = box11439_4_gram40_run64 := by decide +kernel

private theorem box11439_4_gram40_run : box11439_4_gram39_left.bind (run row11439Orientation.signs 74 0x42a3a152a432a231a031403140214320421042a3a152a23140312130432042a3a152a231403143205120321042a3a183a152a23140318170213043205120321042a3a183a1527032a23140318170213043205120321042a3a183a1527032a231403181702130432032105120a183a1728172a1525132703282302130321082a587a385a3a753a243a05232414031215021305310) = box11439_4_gram40_run64 :=
  run_from_eq row11439Orientation.signs 32 42 0x42a3a152a432a231a031403140214320421042a3a152a23140312130432042a3a152a231403143205120321042a3a183a152a23140318170213043205120321042a3a183a1527032a23140318170213043205120321042a3a183a1527032a231403181702130432032105120a183a1728172a1525132703282302130321082a587a385a3a753a243a05232414031215021305310 box11439_4_gram40_run0_eq (run_from_eq row11439Orientation.signs 32 10 0x42a3a152a432a231a031403140214320421042a3a152a23140312130432042a3a152a231403143205120321042a3a183a152a23140318170213043205120321042a3a183a1527032a23140318170213043205120 box11439_4_gram40_run32_eq (box11439_4_gram40_run64_eq))

private def box11439_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram40_run64 0 0 3 5 (-139278035364633) false).map Grid.toRows)
private def box11439_4_gram40_left : Option (Grid 12) := box11439_4_gram40_leftRows.map Grid.ofRows
private theorem box11439_4_gram40_left_eq : splitChild? row11439Orientation.signs box11439_4_gram40_run64 0 0 3 5 (-139278035364633) false = box11439_4_gram40_left := by decide +kernel

private def box11439_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram40_run64 0 0 3 5 (-139278035364633) true).map Grid.toRows)
private def box11439_4_gram40_right : Option (Grid 12) := box11439_4_gram40_rightRows.map Grid.ofRows
private theorem box11439_4_gram40_right_eq : splitChild? row11439Orientation.signs box11439_4_gram40_run64 0 0 3 5 (-139278035364633) true = box11439_4_gram40_right := by decide +kernel

private def box11439_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram40_left.bind (run row11439Orientation.signs 15 0xa3212130321021a5a183a24381434352a152a4325132a23184a043504210))).map Grid.toRows)
private def box11439_4_gram41_run0 : Option (Grid 12) := box11439_4_gram41_run0Rows.map Grid.ofRows
private theorem box11439_4_gram41_run0_eq : (box11439_4_gram40_left.bind (run row11439Orientation.signs 15 0xa3212130321021a5a183a24381434352a152a4325132a23184a043504210)) = box11439_4_gram41_run0 := by decide +kernel

private theorem box11439_4_gram41_run : box11439_4_gram40_left.bind (run row11439Orientation.signs 15 0xa3212130321021a5a183a24381434352a152a4325132a23184a043504210) = box11439_4_gram41_run0 :=
  box11439_4_gram41_run0_eq

def box11439_4_gram41 : Tree 12 := .close 15 0xa3212130321021a5a183a24381434352a152a4325132a23184a043504210
private theorem box11439_4_gram41_checked : box11439_4_gram41.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram40_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram41_run (by decide +kernel)

private def box11439_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram40_right.bind (run row11439Orientation.signs 4 0x312021a732a5a753))).map Grid.toRows)
private def box11439_4_gram42_run0 : Option (Grid 12) := box11439_4_gram42_run0Rows.map Grid.ofRows
private theorem box11439_4_gram42_run0_eq : (box11439_4_gram40_right.bind (run row11439Orientation.signs 4 0x312021a732a5a753)) = box11439_4_gram42_run0 := by decide +kernel

private theorem box11439_4_gram42_run : box11439_4_gram40_right.bind (run row11439Orientation.signs 4 0x312021a732a5a753) = box11439_4_gram42_run0 :=
  box11439_4_gram42_run0_eq

def box11439_4_gram42 : Tree 12 := .close 4 0x312021a732a5a753
private theorem box11439_4_gram42_checked : box11439_4_gram42.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram40_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram42_run (by decide +kernel)

def box11439_4_gram40 : Tree 12 := .split 74 0x42a3a152a432a231a031403140214320421042a3a152a23140312130432042a3a152a231403143205120321042a3a183a152a23140318170213043205120321042a3a183a1527032a23140318170213043205120321042a3a183a1527032a231403181702130432032105120a183a1728172a1525132703282302130321082a587a385a3a753a243a05232414031215021305310 3 5 (-139278035364633) box11439_4_gram41 box11439_4_gram42
private theorem box11439_4_gram40_checked : box11439_4_gram40.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram39_left = true :=
  Tree.checkToFrom_split_eq box11439_4_gram40_run box11439_4_gram40_left_eq box11439_4_gram40_right_eq box11439_4_gram41_checked box11439_4_gram42_checked

private def box11439_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram39_right.bind (run row11439Orientation.signs 9 0x50a880a585a3a043a0524052403185305310))).map Grid.toRows)
private def box11439_4_gram43_run0 : Option (Grid 12) := box11439_4_gram43_run0Rows.map Grid.ofRows
private theorem box11439_4_gram43_run0_eq : (box11439_4_gram39_right.bind (run row11439Orientation.signs 9 0x50a880a585a3a043a0524052403185305310)) = box11439_4_gram43_run0 := by decide +kernel

private theorem box11439_4_gram43_run : box11439_4_gram39_right.bind (run row11439Orientation.signs 9 0x50a880a585a3a043a0524052403185305310) = box11439_4_gram43_run0 :=
  box11439_4_gram43_run0_eq

def box11439_4_gram43 : Tree 12 := .close 9 0x50a880a585a3a043a0524052403185305310
private theorem box11439_4_gram43_checked : box11439_4_gram43.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram39_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram43_run (by decide +kernel)

def box11439_4_gram39 : Tree 12 := .split 1 0xa243 0 5 (64837470614226) box11439_4_gram40 box11439_4_gram43
private theorem box11439_4_gram39_checked : box11439_4_gram39.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram38_left = true :=
  Tree.checkToFrom_split_eq box11439_4_gram39_run box11439_4_gram39_left_eq box11439_4_gram39_right_eq box11439_4_gram40_checked box11439_4_gram43_checked

private def box11439_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram38_right.bind (run row11439Orientation.signs 16 0xa354a43232412130421042a3a453a2433241403143a553a442a3a24332412130))).map Grid.toRows)
private def box11439_4_gram44_run0 : Option (Grid 12) := box11439_4_gram44_run0Rows.map Grid.ofRows
private theorem box11439_4_gram44_run0_eq : (box11439_4_gram38_right.bind (run row11439Orientation.signs 16 0xa354a43232412130421042a3a453a2433241403143a553a442a3a24332412130)) = box11439_4_gram44_run0 := by decide +kernel

private theorem box11439_4_gram44_run : box11439_4_gram38_right.bind (run row11439Orientation.signs 16 0xa354a43232412130421042a3a453a2433241403143a553a442a3a24332412130) = box11439_4_gram44_run0 :=
  box11439_4_gram44_run0_eq

def box11439_4_gram44 : Tree 12 := .close 16 0xa354a43232412130421042a3a453a2433241403143a553a442a3a24332412130
private theorem box11439_4_gram44_checked : box11439_4_gram44.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram44_run (by decide +kernel)

def box11439_4_gram38 : Tree 12 := .split 11 0x32412130324121303241213032412130324143a54253 3 10 (-64837470614227) box11439_4_gram39 box11439_4_gram44
private theorem box11439_4_gram38_checked : box11439_4_gram38.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram37_left = true :=
  Tree.checkToFrom_split_eq box11439_4_gram38_run box11439_4_gram38_left_eq box11439_4_gram38_right_eq box11439_4_gram39_checked box11439_4_gram44_checked

private theorem box11439_4_gram45_run : box11439_4_gram37_right.bind (run row11439Orientation.signs 0 0x0) = box11439_4_gram37_right :=
  run_from_zero row11439Orientation.signs 0 box11439_4_gram37_right

private def box11439_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram37_right 0 0 3 10 (-64837470614227) false).map Grid.toRows)
private def box11439_4_gram45_left : Option (Grid 12) := box11439_4_gram45_leftRows.map Grid.ofRows
private theorem box11439_4_gram45_left_eq : splitChild? row11439Orientation.signs box11439_4_gram37_right 0 0 3 10 (-64837470614227) false = box11439_4_gram45_left := by decide +kernel

private def box11439_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram37_right 0 0 3 10 (-64837470614227) true).map Grid.toRows)
private def box11439_4_gram45_right : Option (Grid 12) := box11439_4_gram45_rightRows.map Grid.ofRows
private theorem box11439_4_gram45_right_eq : splitChild? row11439Orientation.signs box11439_4_gram37_right 0 0 3 10 (-64837470614227) true = box11439_4_gram45_right := by decide +kernel

private theorem box11439_4_gram46_run : box11439_4_gram45_left.bind (run row11439Orientation.signs 0 0x0) = box11439_4_gram45_left :=
  run_from_zero row11439Orientation.signs 0 box11439_4_gram45_left

private def box11439_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram45_left 0 0 0 5 (64837470614226) false).map Grid.toRows)
private def box11439_4_gram46_left : Option (Grid 12) := box11439_4_gram46_leftRows.map Grid.ofRows
private theorem box11439_4_gram46_left_eq : splitChild? row11439Orientation.signs box11439_4_gram45_left 0 0 0 5 (64837470614226) false = box11439_4_gram46_left := by decide +kernel

private def box11439_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram45_left 0 0 0 5 (64837470614226) true).map Grid.toRows)
private def box11439_4_gram46_right : Option (Grid 12) := box11439_4_gram46_rightRows.map Grid.ofRows
private theorem box11439_4_gram46_right_eq : splitChild? row11439Orientation.signs box11439_4_gram45_left 0 0 0 5 (64837470614226) true = box11439_4_gram46_right := by decide +kernel

private def box11439_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram46_left.bind (run row11439Orientation.signs 9 0x321032a5a273a75321305320321021505130))).map Grid.toRows)
private def box11439_4_gram47_run0 : Option (Grid 12) := box11439_4_gram47_run0Rows.map Grid.ofRows
private theorem box11439_4_gram47_run0_eq : (box11439_4_gram46_left.bind (run row11439Orientation.signs 9 0x321032a5a273a75321305320321021505130)) = box11439_4_gram47_run0 := by decide +kernel

private theorem box11439_4_gram47_run : box11439_4_gram46_left.bind (run row11439Orientation.signs 9 0x321032a5a273a75321305320321021505130) = box11439_4_gram47_run0 :=
  box11439_4_gram47_run0_eq

def box11439_4_gram47 : Tree 12 := .close 9 0x321032a5a273a75321305320321021505130
private theorem box11439_4_gram47_checked : box11439_4_gram47.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram46_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram47_run (by decide +kernel)

private theorem box11439_4_gram48_run : box11439_4_gram46_right.bind (run row11439Orientation.signs 0 0x0) = box11439_4_gram46_right :=
  run_from_zero row11439Orientation.signs 0 box11439_4_gram46_right

private def box11439_4_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram46_right 0 0 3 5 (-60798525004580) false).map Grid.toRows)
private def box11439_4_gram48_left : Option (Grid 12) := box11439_4_gram48_leftRows.map Grid.ofRows
private theorem box11439_4_gram48_left_eq : splitChild? row11439Orientation.signs box11439_4_gram46_right 0 0 3 5 (-60798525004580) false = box11439_4_gram48_left := by decide +kernel

private def box11439_4_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram46_right 0 0 3 5 (-60798525004580) true).map Grid.toRows)
private def box11439_4_gram48_right : Option (Grid 12) := box11439_4_gram48_rightRows.map Grid.ofRows
private theorem box11439_4_gram48_right_eq : splitChild? row11439Orientation.signs box11439_4_gram46_right 0 0 3 5 (-60798525004580) true = box11439_4_gram48_right := by decide +kernel

private def box11439_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram48_left.bind (run row11439Orientation.signs 5 0xa27587a385a3a7534253))).map Grid.toRows)
private def box11439_4_gram49_run0 : Option (Grid 12) := box11439_4_gram49_run0Rows.map Grid.ofRows
private theorem box11439_4_gram49_run0_eq : (box11439_4_gram48_left.bind (run row11439Orientation.signs 5 0xa27587a385a3a7534253)) = box11439_4_gram49_run0 := by decide +kernel

private theorem box11439_4_gram49_run : box11439_4_gram48_left.bind (run row11439Orientation.signs 5 0xa27587a385a3a7534253) = box11439_4_gram49_run0 :=
  box11439_4_gram49_run0_eq

private def box11439_4_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram49_run0 0 0 0 5 (88303735957384) false).map Grid.toRows)
private def box11439_4_gram49_left : Option (Grid 12) := box11439_4_gram49_leftRows.map Grid.ofRows
private theorem box11439_4_gram49_left_eq : splitChild? row11439Orientation.signs box11439_4_gram49_run0 0 0 0 5 (88303735957384) false = box11439_4_gram49_left := by decide +kernel

private def box11439_4_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram49_run0 0 0 0 5 (88303735957384) true).map Grid.toRows)
private def box11439_4_gram49_right : Option (Grid 12) := box11439_4_gram49_rightRows.map Grid.ofRows
private theorem box11439_4_gram49_right_eq : splitChild? row11439Orientation.signs box11439_4_gram49_run0 0 0 0 5 (88303735957384) true = box11439_4_gram49_right := by decide +kernel

private def box11439_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram49_left.bind (run row11439Orientation.signs 16 0xa152a132513232414321213032a5a183a2734350815032102130321021505130))).map Grid.toRows)
private def box11439_4_gram50_run0 : Option (Grid 12) := box11439_4_gram50_run0Rows.map Grid.ofRows
private theorem box11439_4_gram50_run0_eq : (box11439_4_gram49_left.bind (run row11439Orientation.signs 16 0xa152a132513232414321213032a5a183a2734350815032102130321021505130)) = box11439_4_gram50_run0 := by decide +kernel

private theorem box11439_4_gram50_run : box11439_4_gram49_left.bind (run row11439Orientation.signs 16 0xa152a132513232414321213032a5a183a2734350815032102130321021505130) = box11439_4_gram50_run0 :=
  box11439_4_gram50_run0_eq

def box11439_4_gram50 : Tree 12 := .close 16 0xa152a132513232414321213032a5a183a2734350815032102130321021505130
private theorem box11439_4_gram50_checked : box11439_4_gram50.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram49_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram50_run (by decide +kernel)

private def box11439_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram49_right.bind (run row11439Orientation.signs 22 0x21a551a4a172a152a271a170a130213032a570a3a183a052a271817070a5a154a183a053a052815021505130))).map Grid.toRows)
private def box11439_4_gram51_run0 : Option (Grid 12) := box11439_4_gram51_run0Rows.map Grid.ofRows
private theorem box11439_4_gram51_run0_eq : (box11439_4_gram49_right.bind (run row11439Orientation.signs 22 0x21a551a4a172a152a271a170a130213032a570a3a183a052a271817070a5a154a183a053a052815021505130)) = box11439_4_gram51_run0 := by decide +kernel

private theorem box11439_4_gram51_run : box11439_4_gram49_right.bind (run row11439Orientation.signs 22 0x21a551a4a172a152a271a170a130213032a570a3a183a052a271817070a5a154a183a053a052815021505130) = box11439_4_gram51_run0 :=
  box11439_4_gram51_run0_eq

def box11439_4_gram51 : Tree 12 := .close 22 0x21a551a4a172a152a271a170a130213032a570a3a183a052a271817070a5a154a183a053a052815021505130
private theorem box11439_4_gram51_checked : box11439_4_gram51.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram49_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram51_run (by decide +kernel)

def box11439_4_gram49 : Tree 12 := .split 5 0xa27587a385a3a7534253 0 5 (88303735957384) box11439_4_gram50 box11439_4_gram51
private theorem box11439_4_gram49_checked : box11439_4_gram49.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram48_left = true :=
  Tree.checkToFrom_split_eq box11439_4_gram49_run box11439_4_gram49_left_eq box11439_4_gram49_right_eq box11439_4_gram50_checked box11439_4_gram51_checked

private def box11439_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram48_right.bind (run row11439Orientation.signs 9 0x312032a5a273a75332102130321021505130))).map Grid.toRows)
private def box11439_4_gram52_run0 : Option (Grid 12) := box11439_4_gram52_run0Rows.map Grid.ofRows
private theorem box11439_4_gram52_run0_eq : (box11439_4_gram48_right.bind (run row11439Orientation.signs 9 0x312032a5a273a75332102130321021505130)) = box11439_4_gram52_run0 := by decide +kernel

private theorem box11439_4_gram52_run : box11439_4_gram48_right.bind (run row11439Orientation.signs 9 0x312032a5a273a75332102130321021505130) = box11439_4_gram52_run0 :=
  box11439_4_gram52_run0_eq

def box11439_4_gram52 : Tree 12 := .close 9 0x312032a5a273a75332102130321021505130
private theorem box11439_4_gram52_checked : box11439_4_gram52.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram48_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram52_run (by decide +kernel)

def box11439_4_gram48 : Tree 12 := .split 0 0x0 3 5 (-60798525004580) box11439_4_gram49 box11439_4_gram52
private theorem box11439_4_gram48_checked : box11439_4_gram48.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram46_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram48_run box11439_4_gram48_left_eq box11439_4_gram48_right_eq box11439_4_gram49_checked box11439_4_gram52_checked

def box11439_4_gram46 : Tree 12 := .split 0 0x0 0 5 (64837470614226) box11439_4_gram47 box11439_4_gram48
private theorem box11439_4_gram46_checked : box11439_4_gram46.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram45_left = true :=
  Tree.checkToFrom_split_eq box11439_4_gram46_run box11439_4_gram46_left_eq box11439_4_gram46_right_eq box11439_4_gram47_checked box11439_4_gram48_checked

private def box11439_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram45_right.bind (run row11439Orientation.signs 1 0xa083))).map Grid.toRows)
private def box11439_4_gram53_run0 : Option (Grid 12) := box11439_4_gram53_run0Rows.map Grid.ofRows
private theorem box11439_4_gram53_run0_eq : (box11439_4_gram45_right.bind (run row11439Orientation.signs 1 0xa083)) = box11439_4_gram53_run0 := by decide +kernel

private theorem box11439_4_gram53_run : box11439_4_gram45_right.bind (run row11439Orientation.signs 1 0xa083) = box11439_4_gram53_run0 :=
  box11439_4_gram53_run0_eq

private def box11439_4_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram53_run0 0 0 0 5 (64837470614226) false).map Grid.toRows)
private def box11439_4_gram53_left : Option (Grid 12) := box11439_4_gram53_leftRows.map Grid.ofRows
private theorem box11439_4_gram53_left_eq : splitChild? row11439Orientation.signs box11439_4_gram53_run0 0 0 0 5 (64837470614226) false = box11439_4_gram53_left := by decide +kernel

private def box11439_4_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram53_run0 0 0 0 5 (64837470614226) true).map Grid.toRows)
private def box11439_4_gram53_right : Option (Grid 12) := box11439_4_gram53_rightRows.map Grid.ofRows
private theorem box11439_4_gram53_right_eq : splitChild? row11439Orientation.signs box11439_4_gram53_run0 0 0 0 5 (64837470614226) true = box11439_4_gram53_right := by decide +kernel

private def box11439_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram53_left.bind (run row11439Orientation.signs 7 0xa273a753a2535320321021505130))).map Grid.toRows)
private def box11439_4_gram54_run0 : Option (Grid 12) := box11439_4_gram54_run0Rows.map Grid.ofRows
private theorem box11439_4_gram54_run0_eq : (box11439_4_gram53_left.bind (run row11439Orientation.signs 7 0xa273a753a2535320321021505130)) = box11439_4_gram54_run0 := by decide +kernel

private theorem box11439_4_gram54_run : box11439_4_gram53_left.bind (run row11439Orientation.signs 7 0xa273a753a2535320321021505130) = box11439_4_gram54_run0 :=
  box11439_4_gram54_run0_eq

def box11439_4_gram54 : Tree 12 := .close 7 0xa273a753a2535320321021505130
private theorem box11439_4_gram54_checked : box11439_4_gram54.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram53_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram54_run (by decide +kernel)

private theorem box11439_4_gram55_run : box11439_4_gram53_right.bind (run row11439Orientation.signs 0 0x0) = box11439_4_gram53_right :=
  run_from_zero row11439Orientation.signs 0 box11439_4_gram53_right

private def box11439_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram53_right 0 0 3 5 (-60798525004580) false).map Grid.toRows)
private def box11439_4_gram55_left : Option (Grid 12) := box11439_4_gram55_leftRows.map Grid.ofRows
private theorem box11439_4_gram55_left_eq : splitChild? row11439Orientation.signs box11439_4_gram53_right 0 0 3 5 (-60798525004580) false = box11439_4_gram55_left := by decide +kernel

private def box11439_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram53_right 0 0 3 5 (-60798525004580) true).map Grid.toRows)
private def box11439_4_gram55_right : Option (Grid 12) := box11439_4_gram55_rightRows.map Grid.ofRows
private theorem box11439_4_gram55_right_eq : splitChild? row11439Orientation.signs box11439_4_gram53_right 0 0 3 5 (-60798525004580) true = box11439_4_gram55_right := by decide +kernel

private def box11439_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram55_left.bind (run row11439Orientation.signs 7 0x40a3a043a052403143a5a275a753))).map Grid.toRows)
private def box11439_4_gram56_run0 : Option (Grid 12) := box11439_4_gram56_run0Rows.map Grid.ofRows
private theorem box11439_4_gram56_run0_eq : (box11439_4_gram55_left.bind (run row11439Orientation.signs 7 0x40a3a043a052403143a5a275a753)) = box11439_4_gram56_run0 := by decide +kernel

private theorem box11439_4_gram56_run : box11439_4_gram55_left.bind (run row11439Orientation.signs 7 0x40a3a043a052403143a5a275a753) = box11439_4_gram56_run0 :=
  box11439_4_gram56_run0_eq

def box11439_4_gram56 : Tree 12 := .close 7 0x40a3a043a052403143a5a275a753
private theorem box11439_4_gram56_checked : box11439_4_gram56.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram55_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram56_run (by decide +kernel)

private def box11439_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram55_right.bind (run row11439Orientation.signs 12 0xa273a753a2535320321032a5a27321303210a75321505130))).map Grid.toRows)
private def box11439_4_gram57_run0 : Option (Grid 12) := box11439_4_gram57_run0Rows.map Grid.ofRows
private theorem box11439_4_gram57_run0_eq : (box11439_4_gram55_right.bind (run row11439Orientation.signs 12 0xa273a753a2535320321032a5a27321303210a75321505130)) = box11439_4_gram57_run0 := by decide +kernel

private theorem box11439_4_gram57_run : box11439_4_gram55_right.bind (run row11439Orientation.signs 12 0xa273a753a2535320321032a5a27321303210a75321505130) = box11439_4_gram57_run0 :=
  box11439_4_gram57_run0_eq

def box11439_4_gram57 : Tree 12 := .close 12 0xa273a753a2535320321032a5a27321303210a75321505130
private theorem box11439_4_gram57_checked : box11439_4_gram57.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram55_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram57_run (by decide +kernel)

def box11439_4_gram55 : Tree 12 := .split 0 0x0 3 5 (-60798525004580) box11439_4_gram56 box11439_4_gram57
private theorem box11439_4_gram55_checked : box11439_4_gram55.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram53_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram55_run box11439_4_gram55_left_eq box11439_4_gram55_right_eq box11439_4_gram56_checked box11439_4_gram57_checked

def box11439_4_gram53 : Tree 12 := .split 1 0xa083 0 5 (64837470614226) box11439_4_gram54 box11439_4_gram55
private theorem box11439_4_gram53_checked : box11439_4_gram53.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram45_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram53_run box11439_4_gram53_left_eq box11439_4_gram53_right_eq box11439_4_gram54_checked box11439_4_gram55_checked

def box11439_4_gram45 : Tree 12 := .split 0 0x0 3 10 (-64837470614227) box11439_4_gram46 box11439_4_gram53
private theorem box11439_4_gram45_checked : box11439_4_gram45.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram37_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram45_run box11439_4_gram45_left_eq box11439_4_gram45_right_eq box11439_4_gram46_checked box11439_4_gram53_checked

def box11439_4_gram37 : Tree 12 := .split 1 0xa083 3 5 (-103692110081250) box11439_4_gram38 box11439_4_gram45
theorem box11439_4_gram37_checked : box11439_4_gram37.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram37_run box11439_4_gram37_left_eq box11439_4_gram37_right_eq box11439_4_gram38_checked box11439_4_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
