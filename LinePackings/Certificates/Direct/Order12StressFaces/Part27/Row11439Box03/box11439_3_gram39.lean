module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box03.Bounds

/-! # Gram checks for row 11439 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram1_right.bind (run row11439Orientation.signs 1 0xa083))).map Grid.toRows)
private def box11439_3_gram39_run0 : Option (Grid 12) := box11439_3_gram39_run0Rows.map Grid.ofRows
private theorem box11439_3_gram39_run0_eq : (box11439_3_gram1_right.bind (run row11439Orientation.signs 1 0xa083)) = box11439_3_gram39_run0 := by decide +kernel

private theorem box11439_3_gram39_run : box11439_3_gram1_right.bind (run row11439Orientation.signs 1 0xa083) = box11439_3_gram39_run0 :=
  box11439_3_gram39_run0_eq

private def box11439_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram39_run0 0 0 3 5 (-103844435703002) false).map Grid.toRows)
private def box11439_3_gram39_left : Option (Grid 12) := box11439_3_gram39_leftRows.map Grid.ofRows
private theorem box11439_3_gram39_left_eq : splitChild? row11439Orientation.signs box11439_3_gram39_run0 0 0 3 5 (-103844435703002) false = box11439_3_gram39_left := by decide +kernel

private def box11439_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram39_run0 0 0 3 5 (-103844435703002) true).map Grid.toRows)
private def box11439_3_gram39_right : Option (Grid 12) := box11439_3_gram39_rightRows.map Grid.ofRows
private theorem box11439_3_gram39_right_eq : splitChild? row11439Orientation.signs box11439_3_gram39_run0 0 0 3 5 (-103844435703002) true = box11439_3_gram39_right := by decide +kernel

private def box11439_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram39_left.bind (run row11439Orientation.signs 13 0x3241213032412130324121303241213032412130324143a54253))).map Grid.toRows)
private def box11439_3_gram40_run0 : Option (Grid 12) := box11439_3_gram40_run0Rows.map Grid.ofRows
private theorem box11439_3_gram40_run0_eq : (box11439_3_gram39_left.bind (run row11439Orientation.signs 13 0x3241213032412130324121303241213032412130324143a54253)) = box11439_3_gram40_run0 := by decide +kernel

private theorem box11439_3_gram40_run : box11439_3_gram39_left.bind (run row11439Orientation.signs 13 0x3241213032412130324121303241213032412130324143a54253) = box11439_3_gram40_run0 :=
  box11439_3_gram40_run0_eq

private def box11439_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram40_run0 0 0 3 10 (-63937605559043) false).map Grid.toRows)
private def box11439_3_gram40_left : Option (Grid 12) := box11439_3_gram40_leftRows.map Grid.ofRows
private theorem box11439_3_gram40_left_eq : splitChild? row11439Orientation.signs box11439_3_gram40_run0 0 0 3 10 (-63937605559043) false = box11439_3_gram40_left := by decide +kernel

private def box11439_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram40_run0 0 0 3 10 (-63937605559043) true).map Grid.toRows)
private def box11439_3_gram40_right : Option (Grid 12) := box11439_3_gram40_rightRows.map Grid.ofRows
private theorem box11439_3_gram40_right_eq : splitChild? row11439Orientation.signs box11439_3_gram40_run0 0 0 3 10 (-63937605559043) true = box11439_3_gram40_right := by decide +kernel

private def box11439_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram40_left.bind (run row11439Orientation.signs 12 0x32412130a243324121303241213032412130a18332412130))).map Grid.toRows)
private def box11439_3_gram41_run0 : Option (Grid 12) := box11439_3_gram41_run0Rows.map Grid.ofRows
private theorem box11439_3_gram41_run0_eq : (box11439_3_gram40_left.bind (run row11439Orientation.signs 12 0x32412130a243324121303241213032412130a18332412130)) = box11439_3_gram41_run0 := by decide +kernel

private theorem box11439_3_gram41_run : box11439_3_gram40_left.bind (run row11439Orientation.signs 12 0x32412130a243324121303241213032412130a18332412130) = box11439_3_gram41_run0 :=
  box11439_3_gram41_run0_eq

private def box11439_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram41_run0 0 0 0 5 (63937605559042) false).map Grid.toRows)
private def box11439_3_gram41_left : Option (Grid 12) := box11439_3_gram41_leftRows.map Grid.ofRows
private theorem box11439_3_gram41_left_eq : splitChild? row11439Orientation.signs box11439_3_gram41_run0 0 0 0 5 (63937605559042) false = box11439_3_gram41_left := by decide +kernel

private def box11439_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram41_run0 0 0 0 5 (63937605559042) true).map Grid.toRows)
private def box11439_3_gram41_right : Option (Grid 12) := box11439_3_gram41_rightRows.map Grid.ofRows
private theorem box11439_3_gram41_right_eq : splitChild? row11439Orientation.signs box11439_3_gram41_run0 0 0 0 5 (63937605559042) true = box11439_3_gram41_right := by decide +kernel

private def box11439_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram41_left.bind (run row11439Orientation.signs 32 0xa372a73272a132a1a231a721a3212130321021a3a1838143a132a23184a021304320321042a321a3a1838143a043a062a1526052a432a2314031402184a043204210321042a3a1838143a04365a2a152a432a2314031402184a02130432051204210321042a3a183a152a231a031403140218170213043205120321042a3a183a15270327051a23140318170213043205120321042a3a183a1527032a23140318170213043205120321042a3a1838172a1527032a231403121305120321082a5a183a1728172a152a27182302130321082a587a385a3a753a152a0522150213051205310))).map Grid.toRows)
private def box11439_3_gram42_run0 : Option (Grid 12) := box11439_3_gram42_run0Rows.map Grid.ofRows
private theorem box11439_3_gram42_run0_eq : (box11439_3_gram41_left.bind (run row11439Orientation.signs 32 0xa372a73272a132a1a231a721a3212130321021a3a1838143a132a23184a021304320321042a321a3a1838143a043a062a1526052a432a2314031402184a043204210321042a3a1838143a04365a2a152a432a2314031402184a02130432051204210321042a3a183a152a231a031403140218170213043205120321042a3a183a15270327051a23140318170213043205120321042a3a183a1527032a23140318170213043205120321042a3a1838172a1527032a231403121305120321082a5a183a1728172a152a27182302130321082a587a385a3a753a152a0522150213051205310)) = box11439_3_gram42_run0 := by decide +kernel

private def box11439_3_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram42_run0.bind (run row11439Orientation.signs 32 0xa372a73272a132a1a231a721a3212130321021a3a1838143a132a23184a021304320321042a321a3a1838143a043a062a1526052a432a2314031402184a043204210321042a3a1838143a04365a2a152a432a2314031402184a02130432051204210321042a3a183a152a231a031403140218170213043205120321042a3a183a15270327051a23140318170213043205120321042a3a183a1527032a231403181702130))).map Grid.toRows)
private def box11439_3_gram42_run32 : Option (Grid 12) := box11439_3_gram42_run32Rows.map Grid.ofRows
private theorem box11439_3_gram42_run32_eq : (box11439_3_gram42_run0.bind (run row11439Orientation.signs 32 0xa372a73272a132a1a231a721a3212130321021a3a1838143a132a23184a021304320321042a321a3a1838143a043a062a1526052a432a2314031402184a043204210321042a3a1838143a04365a2a152a432a2314031402184a02130432051204210321042a3a183a152a231a031403140218170213043205120321042a3a183a15270327051a23140318170213043205120321042a3a183a1527032a231403181702130)) = box11439_3_gram42_run32 := by decide +kernel

private def box11439_3_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram42_run32.bind (run row11439Orientation.signs 32 0xa372a73272a132a1a231a721a3212130321021a3a1838143a132a23184a021304320321042a321a3a1838143a043a062a1526052a432a2314031402184a043204210321042a3a1838143a04365a2a152a432a2314031402184a021304320512042103210))).map Grid.toRows)
private def box11439_3_gram42_run64 : Option (Grid 12) := box11439_3_gram42_run64Rows.map Grid.ofRows
private theorem box11439_3_gram42_run64_eq : (box11439_3_gram42_run32.bind (run row11439Orientation.signs 32 0xa372a73272a132a1a231a721a3212130321021a3a1838143a132a23184a021304320321042a321a3a1838143a043a062a1526052a432a2314031402184a043204210321042a3a1838143a04365a2a152a432a2314031402184a021304320512042103210)) = box11439_3_gram42_run64 := by decide +kernel

private def box11439_3_gram42_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram42_run64.bind (run row11439Orientation.signs 18 0xa372a73272a132a1a231a721a3212130321021a3a1838143a132a23184a0213043203210))).map Grid.toRows)
private def box11439_3_gram42_run96 : Option (Grid 12) := box11439_3_gram42_run96Rows.map Grid.ofRows
private theorem box11439_3_gram42_run96_eq : (box11439_3_gram42_run64.bind (run row11439Orientation.signs 18 0xa372a73272a132a1a231a721a3212130321021a3a1838143a132a23184a0213043203210)) = box11439_3_gram42_run96 := by decide +kernel

private theorem box11439_3_gram42_run : box11439_3_gram41_left.bind (run row11439Orientation.signs 114 0xa372a73272a132a1a231a721a3212130321021a3a1838143a132a23184a021304320321042a321a3a1838143a043a062a1526052a432a2314031402184a043204210321042a3a1838143a04365a2a152a432a2314031402184a02130432051204210321042a3a183a152a231a031403140218170213043205120321042a3a183a15270327051a23140318170213043205120321042a3a183a1527032a23140318170213043205120321042a3a1838172a1527032a231403121305120321082a5a183a1728172a152a27182302130321082a587a385a3a753a152a0522150213051205310) = box11439_3_gram42_run96 :=
  run_from_eq row11439Orientation.signs 32 82 0xa372a73272a132a1a231a721a3212130321021a3a1838143a132a23184a021304320321042a321a3a1838143a043a062a1526052a432a2314031402184a043204210321042a3a1838143a04365a2a152a432a2314031402184a02130432051204210321042a3a183a152a231a031403140218170213043205120321042a3a183a15270327051a23140318170213043205120321042a3a183a1527032a23140318170213043205120321042a3a1838172a1527032a231403121305120321082a5a183a1728172a152a27182302130321082a587a385a3a753a152a0522150213051205310 box11439_3_gram42_run0_eq (run_from_eq row11439Orientation.signs 32 50 0xa372a73272a132a1a231a721a3212130321021a3a1838143a132a23184a021304320321042a321a3a1838143a043a062a1526052a432a2314031402184a043204210321042a3a1838143a04365a2a152a432a2314031402184a02130432051204210321042a3a183a152a231a031403140218170213043205120321042a3a183a15270327051a23140318170213043205120321042a3a183a1527032a231403181702130 box11439_3_gram42_run32_eq (run_from_eq row11439Orientation.signs 32 18 0xa372a73272a132a1a231a721a3212130321021a3a1838143a132a23184a021304320321042a321a3a1838143a043a062a1526052a432a2314031402184a043204210321042a3a1838143a04365a2a152a432a2314031402184a021304320512042103210 box11439_3_gram42_run64_eq (box11439_3_gram42_run96_eq)))

def box11439_3_gram42 : Tree 12 := .close 114 0xa372a73272a132a1a231a721a3212130321021a3a1838143a132a23184a021304320321042a321a3a1838143a043a062a1526052a432a2314031402184a043204210321042a3a1838143a04365a2a152a432a2314031402184a02130432051204210321042a3a183a152a231a031403140218170213043205120321042a3a183a15270327051a23140318170213043205120321042a3a183a1527032a23140318170213043205120321042a3a1838172a1527032a231403121305120321082a5a183a1728172a152a27182302130321082a587a385a3a753a152a0522150213051205310
private theorem box11439_3_gram42_checked : box11439_3_gram42.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram41_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram42_run (by decide +kernel)

private def box11439_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram41_right.bind (run row11439Orientation.signs 9 0x50a880a585a3a043a0524052403185305310))).map Grid.toRows)
private def box11439_3_gram43_run0 : Option (Grid 12) := box11439_3_gram43_run0Rows.map Grid.ofRows
private theorem box11439_3_gram43_run0_eq : (box11439_3_gram41_right.bind (run row11439Orientation.signs 9 0x50a880a585a3a043a0524052403185305310)) = box11439_3_gram43_run0 := by decide +kernel

private theorem box11439_3_gram43_run : box11439_3_gram41_right.bind (run row11439Orientation.signs 9 0x50a880a585a3a043a0524052403185305310) = box11439_3_gram43_run0 :=
  box11439_3_gram43_run0_eq

def box11439_3_gram43 : Tree 12 := .close 9 0x50a880a585a3a043a0524052403185305310
private theorem box11439_3_gram43_checked : box11439_3_gram43.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram41_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram43_run (by decide +kernel)

def box11439_3_gram41 : Tree 12 := .split 12 0x32412130a243324121303241213032412130a18332412130 0 5 (63937605559042) box11439_3_gram42 box11439_3_gram43
private theorem box11439_3_gram41_checked : box11439_3_gram41.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram40_left = true :=
  Tree.checkToFrom_split_eq box11439_3_gram41_run box11439_3_gram41_left_eq box11439_3_gram41_right_eq box11439_3_gram42_checked box11439_3_gram43_checked

private def box11439_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram40_right.bind (run row11439Orientation.signs 20 0x32a553a4a354a243a43232412130421042a3a453a24332414031213043a553a442a3a24332412130))).map Grid.toRows)
private def box11439_3_gram44_run0 : Option (Grid 12) := box11439_3_gram44_run0Rows.map Grid.ofRows
private theorem box11439_3_gram44_run0_eq : (box11439_3_gram40_right.bind (run row11439Orientation.signs 20 0x32a553a4a354a243a43232412130421042a3a453a24332414031213043a553a442a3a24332412130)) = box11439_3_gram44_run0 := by decide +kernel

private theorem box11439_3_gram44_run : box11439_3_gram40_right.bind (run row11439Orientation.signs 20 0x32a553a4a354a243a43232412130421042a3a453a24332414031213043a553a442a3a24332412130) = box11439_3_gram44_run0 :=
  box11439_3_gram44_run0_eq

def box11439_3_gram44 : Tree 12 := .close 20 0x32a553a4a354a243a43232412130421042a3a453a24332414031213043a553a442a3a24332412130
private theorem box11439_3_gram44_checked : box11439_3_gram44.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram40_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram44_run (by decide +kernel)

def box11439_3_gram40 : Tree 12 := .split 13 0x3241213032412130324121303241213032412130324143a54253 3 10 (-63937605559043) box11439_3_gram41 box11439_3_gram44
private theorem box11439_3_gram40_checked : box11439_3_gram40.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram39_left = true :=
  Tree.checkToFrom_split_eq box11439_3_gram40_run box11439_3_gram40_left_eq box11439_3_gram40_right_eq box11439_3_gram41_checked box11439_3_gram44_checked

private theorem box11439_3_gram45_run : box11439_3_gram39_right.bind (run row11439Orientation.signs 0 0x0) = box11439_3_gram39_right :=
  run_from_zero row11439Orientation.signs 0 box11439_3_gram39_right

private def box11439_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram39_right 0 0 3 10 (-63937605559043) false).map Grid.toRows)
private def box11439_3_gram45_left : Option (Grid 12) := box11439_3_gram45_leftRows.map Grid.ofRows
private theorem box11439_3_gram45_left_eq : splitChild? row11439Orientation.signs box11439_3_gram39_right 0 0 3 10 (-63937605559043) false = box11439_3_gram45_left := by decide +kernel

private def box11439_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram39_right 0 0 3 10 (-63937605559043) true).map Grid.toRows)
private def box11439_3_gram45_right : Option (Grid 12) := box11439_3_gram45_rightRows.map Grid.ofRows
private theorem box11439_3_gram45_right_eq : splitChild? row11439Orientation.signs box11439_3_gram39_right 0 0 3 10 (-63937605559043) true = box11439_3_gram45_right := by decide +kernel

private theorem box11439_3_gram46_run : box11439_3_gram45_left.bind (run row11439Orientation.signs 0 0x0) = box11439_3_gram45_left :=
  run_from_zero row11439Orientation.signs 0 box11439_3_gram45_left

private def box11439_3_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram45_left 0 0 0 5 (63937605559042) false).map Grid.toRows)
private def box11439_3_gram46_left : Option (Grid 12) := box11439_3_gram46_leftRows.map Grid.ofRows
private theorem box11439_3_gram46_left_eq : splitChild? row11439Orientation.signs box11439_3_gram45_left 0 0 0 5 (63937605559042) false = box11439_3_gram46_left := by decide +kernel

private def box11439_3_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram45_left 0 0 0 5 (63937605559042) true).map Grid.toRows)
private def box11439_3_gram46_right : Option (Grid 12) := box11439_3_gram46_rightRows.map Grid.ofRows
private theorem box11439_3_gram46_right_eq : splitChild? row11439Orientation.signs box11439_3_gram45_left 0 0 0 5 (63937605559042) true = box11439_3_gram46_right := by decide +kernel

private def box11439_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram46_left.bind (run row11439Orientation.signs 9 0x321032a5a273a75321305320321021505130))).map Grid.toRows)
private def box11439_3_gram47_run0 : Option (Grid 12) := box11439_3_gram47_run0Rows.map Grid.ofRows
private theorem box11439_3_gram47_run0_eq : (box11439_3_gram46_left.bind (run row11439Orientation.signs 9 0x321032a5a273a75321305320321021505130)) = box11439_3_gram47_run0 := by decide +kernel

private theorem box11439_3_gram47_run : box11439_3_gram46_left.bind (run row11439Orientation.signs 9 0x321032a5a273a75321305320321021505130) = box11439_3_gram47_run0 :=
  box11439_3_gram47_run0_eq

def box11439_3_gram47 : Tree 12 := .close 9 0x321032a5a273a75321305320321021505130
private theorem box11439_3_gram47_checked : box11439_3_gram47.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram46_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram47_run (by decide +kernel)

private theorem box11439_3_gram48_run : box11439_3_gram46_right.bind (run row11439Orientation.signs 0 0x0) = box11439_3_gram46_right :=
  run_from_zero row11439Orientation.signs 0 box11439_3_gram46_right

private def box11439_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram46_right 0 0 3 5 (-60336350429822) false).map Grid.toRows)
private def box11439_3_gram48_left : Option (Grid 12) := box11439_3_gram48_leftRows.map Grid.ofRows
private theorem box11439_3_gram48_left_eq : splitChild? row11439Orientation.signs box11439_3_gram46_right 0 0 3 5 (-60336350429822) false = box11439_3_gram48_left := by decide +kernel

private def box11439_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram46_right 0 0 3 5 (-60336350429822) true).map Grid.toRows)
private def box11439_3_gram48_right : Option (Grid 12) := box11439_3_gram48_rightRows.map Grid.ofRows
private theorem box11439_3_gram48_right_eq : splitChild? row11439Orientation.signs box11439_3_gram46_right 0 0 3 5 (-60336350429822) true = box11439_3_gram48_right := by decide +kernel

private def box11439_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram48_left.bind (run row11439Orientation.signs 3 0xa27585a3a753))).map Grid.toRows)
private def box11439_3_gram49_run0 : Option (Grid 12) := box11439_3_gram49_run0Rows.map Grid.ofRows
private theorem box11439_3_gram49_run0_eq : (box11439_3_gram48_left.bind (run row11439Orientation.signs 3 0xa27585a3a753)) = box11439_3_gram49_run0 := by decide +kernel

private theorem box11439_3_gram49_run : box11439_3_gram48_left.bind (run row11439Orientation.signs 3 0xa27585a3a753) = box11439_3_gram49_run0 :=
  box11439_3_gram49_run0_eq

private def box11439_3_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram49_run0 0 0 0 5 (87492275760242) false).map Grid.toRows)
private def box11439_3_gram49_left : Option (Grid 12) := box11439_3_gram49_leftRows.map Grid.ofRows
private theorem box11439_3_gram49_left_eq : splitChild? row11439Orientation.signs box11439_3_gram49_run0 0 0 0 5 (87492275760242) false = box11439_3_gram49_left := by decide +kernel

private def box11439_3_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram49_run0 0 0 0 5 (87492275760242) true).map Grid.toRows)
private def box11439_3_gram49_right : Option (Grid 12) := box11439_3_gram49_rightRows.map Grid.ofRows
private theorem box11439_3_gram49_right_eq : splitChild? row11439Orientation.signs box11439_3_gram49_run0 0 0 0 5 (87492275760242) true = box11439_3_gram49_right := by decide +kernel

private def box11439_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram49_left.bind (run row11439Orientation.signs 13 0x10a3a183a172a152a05251328150213032a5a273321021505130))).map Grid.toRows)
private def box11439_3_gram50_run0 : Option (Grid 12) := box11439_3_gram50_run0Rows.map Grid.ofRows
private theorem box11439_3_gram50_run0_eq : (box11439_3_gram49_left.bind (run row11439Orientation.signs 13 0x10a3a183a172a152a05251328150213032a5a273321021505130)) = box11439_3_gram50_run0 := by decide +kernel

private theorem box11439_3_gram50_run : box11439_3_gram49_left.bind (run row11439Orientation.signs 13 0x10a3a183a172a152a05251328150213032a5a273321021505130) = box11439_3_gram50_run0 :=
  box11439_3_gram50_run0_eq

def box11439_3_gram50 : Tree 12 := .close 13 0x10a3a183a172a152a05251328150213032a5a273321021505130
private theorem box11439_3_gram50_checked : box11439_3_gram50.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram49_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram50_run (by decide +kernel)

private def box11439_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram49_right.bind (run row11439Orientation.signs 18 0x21a551a4a172a152a271a170a130213032a570a3a052a271a154a1837053815021505130))).map Grid.toRows)
private def box11439_3_gram51_run0 : Option (Grid 12) := box11439_3_gram51_run0Rows.map Grid.ofRows
private theorem box11439_3_gram51_run0_eq : (box11439_3_gram49_right.bind (run row11439Orientation.signs 18 0x21a551a4a172a152a271a170a130213032a570a3a052a271a154a1837053815021505130)) = box11439_3_gram51_run0 := by decide +kernel

private theorem box11439_3_gram51_run : box11439_3_gram49_right.bind (run row11439Orientation.signs 18 0x21a551a4a172a152a271a170a130213032a570a3a052a271a154a1837053815021505130) = box11439_3_gram51_run0 :=
  box11439_3_gram51_run0_eq

def box11439_3_gram51 : Tree 12 := .close 18 0x21a551a4a172a152a271a170a130213032a570a3a052a271a154a1837053815021505130
private theorem box11439_3_gram51_checked : box11439_3_gram51.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram49_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram51_run (by decide +kernel)

def box11439_3_gram49 : Tree 12 := .split 3 0xa27585a3a753 0 5 (87492275760242) box11439_3_gram50 box11439_3_gram51
private theorem box11439_3_gram49_checked : box11439_3_gram49.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram48_left = true :=
  Tree.checkToFrom_split_eq box11439_3_gram49_run box11439_3_gram49_left_eq box11439_3_gram49_right_eq box11439_3_gram50_checked box11439_3_gram51_checked

private def box11439_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram48_right.bind (run row11439Orientation.signs 24 0x10a3a183a1538172a352a152a052513221305320321032a5a27382302130321082a585a3a073a7538753705321505130))).map Grid.toRows)
private def box11439_3_gram52_run0 : Option (Grid 12) := box11439_3_gram52_run0Rows.map Grid.ofRows
private theorem box11439_3_gram52_run0_eq : (box11439_3_gram48_right.bind (run row11439Orientation.signs 24 0x10a3a183a1538172a352a152a052513221305320321032a5a27382302130321082a585a3a073a7538753705321505130)) = box11439_3_gram52_run0 := by decide +kernel

private theorem box11439_3_gram52_run : box11439_3_gram48_right.bind (run row11439Orientation.signs 24 0x10a3a183a1538172a352a152a052513221305320321032a5a27382302130321082a585a3a073a7538753705321505130) = box11439_3_gram52_run0 :=
  box11439_3_gram52_run0_eq

def box11439_3_gram52 : Tree 12 := .close 24 0x10a3a183a1538172a352a152a052513221305320321032a5a27382302130321082a585a3a073a7538753705321505130
private theorem box11439_3_gram52_checked : box11439_3_gram52.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram48_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram52_run (by decide +kernel)

def box11439_3_gram48 : Tree 12 := .split 0 0x0 3 5 (-60336350429822) box11439_3_gram49 box11439_3_gram52
private theorem box11439_3_gram48_checked : box11439_3_gram48.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram46_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram48_run box11439_3_gram48_left_eq box11439_3_gram48_right_eq box11439_3_gram49_checked box11439_3_gram52_checked

def box11439_3_gram46 : Tree 12 := .split 0 0x0 0 5 (63937605559042) box11439_3_gram47 box11439_3_gram48
private theorem box11439_3_gram46_checked : box11439_3_gram46.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram45_left = true :=
  Tree.checkToFrom_split_eq box11439_3_gram46_run box11439_3_gram46_left_eq box11439_3_gram46_right_eq box11439_3_gram47_checked box11439_3_gram48_checked

private def box11439_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram45_right.bind (run row11439Orientation.signs 1 0xa083))).map Grid.toRows)
private def box11439_3_gram53_run0 : Option (Grid 12) := box11439_3_gram53_run0Rows.map Grid.ofRows
private theorem box11439_3_gram53_run0_eq : (box11439_3_gram45_right.bind (run row11439Orientation.signs 1 0xa083)) = box11439_3_gram53_run0 := by decide +kernel

private theorem box11439_3_gram53_run : box11439_3_gram45_right.bind (run row11439Orientation.signs 1 0xa083) = box11439_3_gram53_run0 :=
  box11439_3_gram53_run0_eq

private def box11439_3_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram53_run0 0 0 0 5 (63937605559042) false).map Grid.toRows)
private def box11439_3_gram53_left : Option (Grid 12) := box11439_3_gram53_leftRows.map Grid.ofRows
private theorem box11439_3_gram53_left_eq : splitChild? row11439Orientation.signs box11439_3_gram53_run0 0 0 0 5 (63937605559042) false = box11439_3_gram53_left := by decide +kernel

private def box11439_3_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram53_run0 0 0 0 5 (63937605559042) true).map Grid.toRows)
private def box11439_3_gram53_right : Option (Grid 12) := box11439_3_gram53_rightRows.map Grid.ofRows
private theorem box11439_3_gram53_right_eq : splitChild? row11439Orientation.signs box11439_3_gram53_run0 0 0 0 5 (63937605559042) true = box11439_3_gram53_right := by decide +kernel

private def box11439_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram53_left.bind (run row11439Orientation.signs 7 0xa273a753a2535320321021505130))).map Grid.toRows)
private def box11439_3_gram54_run0 : Option (Grid 12) := box11439_3_gram54_run0Rows.map Grid.ofRows
private theorem box11439_3_gram54_run0_eq : (box11439_3_gram53_left.bind (run row11439Orientation.signs 7 0xa273a753a2535320321021505130)) = box11439_3_gram54_run0 := by decide +kernel

private theorem box11439_3_gram54_run : box11439_3_gram53_left.bind (run row11439Orientation.signs 7 0xa273a753a2535320321021505130) = box11439_3_gram54_run0 :=
  box11439_3_gram54_run0_eq

def box11439_3_gram54 : Tree 12 := .close 7 0xa273a753a2535320321021505130
private theorem box11439_3_gram54_checked : box11439_3_gram54.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram53_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram54_run (by decide +kernel)

private theorem box11439_3_gram55_run : box11439_3_gram53_right.bind (run row11439Orientation.signs 0 0x0) = box11439_3_gram53_right :=
  run_from_zero row11439Orientation.signs 0 box11439_3_gram53_right

private def box11439_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram53_right 0 0 3 5 (-60336350429822) false).map Grid.toRows)
private def box11439_3_gram55_left : Option (Grid 12) := box11439_3_gram55_leftRows.map Grid.ofRows
private theorem box11439_3_gram55_left_eq : splitChild? row11439Orientation.signs box11439_3_gram53_right 0 0 3 5 (-60336350429822) false = box11439_3_gram55_left := by decide +kernel

private def box11439_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram53_right 0 0 3 5 (-60336350429822) true).map Grid.toRows)
private def box11439_3_gram55_right : Option (Grid 12) := box11439_3_gram55_rightRows.map Grid.ofRows
private theorem box11439_3_gram55_right_eq : splitChild? row11439Orientation.signs box11439_3_gram53_right 0 0 3 5 (-60336350429822) true = box11439_3_gram55_right := by decide +kernel

private def box11439_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram55_left.bind (run row11439Orientation.signs 7 0x40a3a043a052403143a5a275a753))).map Grid.toRows)
private def box11439_3_gram56_run0 : Option (Grid 12) := box11439_3_gram56_run0Rows.map Grid.ofRows
private theorem box11439_3_gram56_run0_eq : (box11439_3_gram55_left.bind (run row11439Orientation.signs 7 0x40a3a043a052403143a5a275a753)) = box11439_3_gram56_run0 := by decide +kernel

private theorem box11439_3_gram56_run : box11439_3_gram55_left.bind (run row11439Orientation.signs 7 0x40a3a043a052403143a5a275a753) = box11439_3_gram56_run0 :=
  box11439_3_gram56_run0_eq

def box11439_3_gram56 : Tree 12 := .close 7 0x40a3a043a052403143a5a275a753
private theorem box11439_3_gram56_checked : box11439_3_gram56.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram55_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram56_run (by decide +kernel)

private def box11439_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram55_right.bind (run row11439Orientation.signs 7 0x215442a3a2532130321021505130))).map Grid.toRows)
private def box11439_3_gram57_run0 : Option (Grid 12) := box11439_3_gram57_run0Rows.map Grid.ofRows
private theorem box11439_3_gram57_run0_eq : (box11439_3_gram55_right.bind (run row11439Orientation.signs 7 0x215442a3a2532130321021505130)) = box11439_3_gram57_run0 := by decide +kernel

private theorem box11439_3_gram57_run : box11439_3_gram55_right.bind (run row11439Orientation.signs 7 0x215442a3a2532130321021505130) = box11439_3_gram57_run0 :=
  box11439_3_gram57_run0_eq

def box11439_3_gram57 : Tree 12 := .close 7 0x215442a3a2532130321021505130
private theorem box11439_3_gram57_checked : box11439_3_gram57.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram55_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram57_run (by decide +kernel)

def box11439_3_gram55 : Tree 12 := .split 0 0x0 3 5 (-60336350429822) box11439_3_gram56 box11439_3_gram57
private theorem box11439_3_gram55_checked : box11439_3_gram55.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram53_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram55_run box11439_3_gram55_left_eq box11439_3_gram55_right_eq box11439_3_gram56_checked box11439_3_gram57_checked

def box11439_3_gram53 : Tree 12 := .split 1 0xa083 0 5 (63937605559042) box11439_3_gram54 box11439_3_gram55
private theorem box11439_3_gram53_checked : box11439_3_gram53.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram45_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram53_run box11439_3_gram53_left_eq box11439_3_gram53_right_eq box11439_3_gram54_checked box11439_3_gram55_checked

def box11439_3_gram45 : Tree 12 := .split 0 0x0 3 10 (-63937605559043) box11439_3_gram46 box11439_3_gram53
private theorem box11439_3_gram45_checked : box11439_3_gram45.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram39_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram45_run box11439_3_gram45_left_eq box11439_3_gram45_right_eq box11439_3_gram46_checked box11439_3_gram53_checked

def box11439_3_gram39 : Tree 12 := .split 1 0xa083 3 5 (-103844435703002) box11439_3_gram40 box11439_3_gram45
theorem box11439_3_gram39_checked : box11439_3_gram39.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram39_run box11439_3_gram39_left_eq box11439_3_gram39_right_eq box11439_3_gram40_checked box11439_3_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
