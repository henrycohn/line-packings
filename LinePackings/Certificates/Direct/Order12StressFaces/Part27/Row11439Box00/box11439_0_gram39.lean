module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box00.Bounds

/-! # Gram checks for row 11439 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_0_gram39_run : box11439_0_gram1_right.bind (run row11439Orientation.signs 0 0x0) = box11439_0_gram1_right :=
  run_from_zero row11439Orientation.signs 0 box11439_0_gram1_right

private def box11439_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram1_right 0 0 3 5 (-104283252478444) false).map Grid.toRows)
private def box11439_0_gram39_left : Option (Grid 12) := box11439_0_gram39_leftRows.map Grid.ofRows
private theorem box11439_0_gram39_left_eq : splitChild? row11439Orientation.signs box11439_0_gram1_right 0 0 3 5 (-104283252478444) false = box11439_0_gram39_left := by decide +kernel

private def box11439_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram1_right 0 0 3 5 (-104283252478444) true).map Grid.toRows)
private def box11439_0_gram39_right : Option (Grid 12) := box11439_0_gram39_rightRows.map Grid.ofRows
private theorem box11439_0_gram39_right_eq : splitChild? row11439Orientation.signs box11439_0_gram1_right 0 0 3 5 (-104283252478444) true = box11439_0_gram39_right := by decide +kernel

private def box11439_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram39_left.bind (run row11439Orientation.signs 11 0x32412130a24332412130324121303241403143a54253))).map Grid.toRows)
private def box11439_0_gram40_run0 : Option (Grid 12) := box11439_0_gram40_run0Rows.map Grid.ofRows
private theorem box11439_0_gram40_run0_eq : (box11439_0_gram39_left.bind (run row11439Orientation.signs 11 0x32412130a24332412130324121303241403143a54253)) = box11439_0_gram40_run0 := by decide +kernel

private theorem box11439_0_gram40_run : box11439_0_gram39_left.bind (run row11439Orientation.signs 11 0x32412130a24332412130324121303241403143a54253) = box11439_0_gram40_run0 :=
  box11439_0_gram40_run0_eq

private def box11439_0_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram40_run0 0 0 0 5 (61246738316794) false).map Grid.toRows)
private def box11439_0_gram40_left : Option (Grid 12) := box11439_0_gram40_leftRows.map Grid.ofRows
private theorem box11439_0_gram40_left_eq : splitChild? row11439Orientation.signs box11439_0_gram40_run0 0 0 0 5 (61246738316794) false = box11439_0_gram40_left := by decide +kernel

private def box11439_0_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram40_run0 0 0 0 5 (61246738316794) true).map Grid.toRows)
private def box11439_0_gram40_right : Option (Grid 12) := box11439_0_gram40_rightRows.map Grid.ofRows
private theorem box11439_0_gram40_right_eq : splitChild? row11439Orientation.signs box11439_0_gram40_run0 0 0 0 5 (61246738316794) true = box11439_0_gram40_right := by decide +kernel

private def box11439_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram40_left.bind (run row11439Orientation.signs 32 0x103232a12130321021a442a321a3a183a2438143a152a432a23184a0a34043204210321042a3a183a2438143a043a062a1526052a432a2314031402184a0a3404320421042a3a183a2438143a04365a2a152a4324031402184a0a340213043205120421042a3a243a043a43240314021a34043204210321042a3a243a04340314021a340213043204210321042a3a073a24370327051403140212130432051204210321042a3a2434031213043204210321042a3a24321303210a753a052215021305310))).map Grid.toRows)
private def box11439_0_gram41_run0 : Option (Grid 12) := box11439_0_gram41_run0Rows.map Grid.ofRows
private theorem box11439_0_gram41_run0_eq : (box11439_0_gram40_left.bind (run row11439Orientation.signs 32 0x103232a12130321021a442a321a3a183a2438143a152a432a23184a0a34043204210321042a3a183a2438143a043a062a1526052a432a2314031402184a0a3404320421042a3a183a2438143a04365a2a152a4324031402184a0a340213043205120421042a3a243a043a43240314021a34043204210321042a3a243a04340314021a340213043204210321042a3a073a24370327051403140212130432051204210321042a3a2434031213043204210321042a3a24321303210a753a052215021305310)) = box11439_0_gram41_run0 := by decide +kernel

private def box11439_0_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram41_run0.bind (run row11439Orientation.signs 32 0x103232a12130321021a442a321a3a183a2438143a152a432a23184a0a34043204210321042a3a183a2438143a043a062a1526052a432a2314031402184a0a3404320421042a3a183a2438143a04365a2a152a4324031402184a0a340213043205120421042a3a243a043a43240314021a34043204210321042a3a243a04340314021a340))).map Grid.toRows)
private def box11439_0_gram41_run32 : Option (Grid 12) := box11439_0_gram41_run32Rows.map Grid.ofRows
private theorem box11439_0_gram41_run32_eq : (box11439_0_gram41_run0.bind (run row11439Orientation.signs 32 0x103232a12130321021a442a321a3a183a2438143a152a432a23184a0a34043204210321042a3a183a2438143a043a062a1526052a432a2314031402184a0a3404320421042a3a183a2438143a04365a2a152a4324031402184a0a340213043205120421042a3a243a043a43240314021a34043204210321042a3a243a04340314021a340)) = box11439_0_gram41_run32 := by decide +kernel

private def box11439_0_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram41_run32.bind (run row11439Orientation.signs 32 0x103232a12130321021a442a321a3a183a2438143a152a432a23184a0a34043204210321042a3a183a2438143a043a062a1526052a432a2314031402184a0a34043204210))).map Grid.toRows)
private def box11439_0_gram41_run64 : Option (Grid 12) := box11439_0_gram41_run64Rows.map Grid.ofRows
private theorem box11439_0_gram41_run64_eq : (box11439_0_gram41_run32.bind (run row11439Orientation.signs 32 0x103232a12130321021a442a321a3a183a2438143a152a432a23184a0a34043204210321042a3a183a2438143a043a062a1526052a432a2314031402184a0a34043204210)) = box11439_0_gram41_run64 := by decide +kernel

private def box11439_0_gram41_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram41_run64.bind (run row11439Orientation.signs 2 0x103232a1))).map Grid.toRows)
private def box11439_0_gram41_run96 : Option (Grid 12) := box11439_0_gram41_run96Rows.map Grid.ofRows
private theorem box11439_0_gram41_run96_eq : (box11439_0_gram41_run64.bind (run row11439Orientation.signs 2 0x103232a1)) = box11439_0_gram41_run96 := by decide +kernel

private theorem box11439_0_gram41_run : box11439_0_gram40_left.bind (run row11439Orientation.signs 98 0x103232a12130321021a442a321a3a183a2438143a152a432a23184a0a34043204210321042a3a183a2438143a043a062a1526052a432a2314031402184a0a3404320421042a3a183a2438143a04365a2a152a4324031402184a0a340213043205120421042a3a243a043a43240314021a34043204210321042a3a243a04340314021a340213043204210321042a3a073a24370327051403140212130432051204210321042a3a2434031213043204210321042a3a24321303210a753a052215021305310) = box11439_0_gram41_run96 :=
  run_from_eq row11439Orientation.signs 32 66 0x103232a12130321021a442a321a3a183a2438143a152a432a23184a0a34043204210321042a3a183a2438143a043a062a1526052a432a2314031402184a0a3404320421042a3a183a2438143a04365a2a152a4324031402184a0a340213043205120421042a3a243a043a43240314021a34043204210321042a3a243a04340314021a340213043204210321042a3a073a24370327051403140212130432051204210321042a3a2434031213043204210321042a3a24321303210a753a052215021305310 box11439_0_gram41_run0_eq (run_from_eq row11439Orientation.signs 32 34 0x103232a12130321021a442a321a3a183a2438143a152a432a23184a0a34043204210321042a3a183a2438143a043a062a1526052a432a2314031402184a0a3404320421042a3a183a2438143a04365a2a152a4324031402184a0a340213043205120421042a3a243a043a43240314021a34043204210321042a3a243a04340314021a340 box11439_0_gram41_run32_eq (run_from_eq row11439Orientation.signs 32 2 0x103232a12130321021a442a321a3a183a2438143a152a432a23184a0a34043204210321042a3a183a2438143a043a062a1526052a432a2314031402184a0a34043204210 box11439_0_gram41_run64_eq (box11439_0_gram41_run96_eq)))

def box11439_0_gram41 : Tree 12 := .close 98 0x103232a12130321021a442a321a3a183a2438143a152a432a23184a0a34043204210321042a3a183a2438143a043a062a1526052a432a2314031402184a0a3404320421042a3a183a2438143a04365a2a152a4324031402184a0a340213043205120421042a3a243a043a43240314021a34043204210321042a3a243a04340314021a340213043204210321042a3a073a24370327051403140212130432051204210321042a3a2434031213043204210321042a3a24321303210a753a052215021305310
private theorem box11439_0_gram41_checked : box11439_0_gram41.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram40_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram41_run (by decide +kernel)

private def box11439_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram40_right.bind (run row11439Orientation.signs 7 0xa430431040a3a0534053a0525310))).map Grid.toRows)
private def box11439_0_gram42_run0 : Option (Grid 12) := box11439_0_gram42_run0Rows.map Grid.ofRows
private theorem box11439_0_gram42_run0_eq : (box11439_0_gram40_right.bind (run row11439Orientation.signs 7 0xa430431040a3a0534053a0525310)) = box11439_0_gram42_run0 := by decide +kernel

private theorem box11439_0_gram42_run : box11439_0_gram40_right.bind (run row11439Orientation.signs 7 0xa430431040a3a0534053a0525310) = box11439_0_gram42_run0 :=
  box11439_0_gram42_run0_eq

def box11439_0_gram42 : Tree 12 := .close 7 0xa430431040a3a0534053a0525310
private theorem box11439_0_gram42_checked : box11439_0_gram42.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram40_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram42_run (by decide +kernel)

def box11439_0_gram40 : Tree 12 := .split 11 0x32412130a24332412130324121303241403143a54253 0 5 (61246738316794) box11439_0_gram41 box11439_0_gram42
private theorem box11439_0_gram40_checked : box11439_0_gram40.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram39_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram40_run box11439_0_gram40_left_eq box11439_0_gram40_right_eq box11439_0_gram41_checked box11439_0_gram42_checked

private theorem box11439_0_gram43_run : box11439_0_gram39_right.bind (run row11439Orientation.signs 0 0x0) = box11439_0_gram39_right :=
  run_from_zero row11439Orientation.signs 0 box11439_0_gram39_right

private def box11439_0_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram39_right 0 0 0 5 (61246738316794) false).map Grid.toRows)
private def box11439_0_gram43_left : Option (Grid 12) := box11439_0_gram43_leftRows.map Grid.ofRows
private theorem box11439_0_gram43_left_eq : splitChild? row11439Orientation.signs box11439_0_gram39_right 0 0 0 5 (61246738316794) false = box11439_0_gram43_left := by decide +kernel

private def box11439_0_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram39_right 0 0 0 5 (61246738316794) true).map Grid.toRows)
private def box11439_0_gram43_right : Option (Grid 12) := box11439_0_gram43_rightRows.map Grid.ofRows
private theorem box11439_0_gram43_right_eq : splitChild? row11439Orientation.signs box11439_0_gram39_right 0 0 0 5 (61246738316794) true = box11439_0_gram43_right := by decide +kernel

private def box11439_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram43_left.bind (run row11439Orientation.signs 7 0x32a5a273a7535320321021505130))).map Grid.toRows)
private def box11439_0_gram44_run0 : Option (Grid 12) := box11439_0_gram44_run0Rows.map Grid.ofRows
private theorem box11439_0_gram44_run0_eq : (box11439_0_gram43_left.bind (run row11439Orientation.signs 7 0x32a5a273a7535320321021505130)) = box11439_0_gram44_run0 := by decide +kernel

private theorem box11439_0_gram44_run : box11439_0_gram43_left.bind (run row11439Orientation.signs 7 0x32a5a273a7535320321021505130) = box11439_0_gram44_run0 :=
  box11439_0_gram44_run0_eq

def box11439_0_gram44 : Tree 12 := .close 7 0x32a5a273a7535320321021505130
private theorem box11439_0_gram44_checked : box11439_0_gram44.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram43_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram44_run (by decide +kernel)

private theorem box11439_0_gram45_run : box11439_0_gram43_right.bind (run row11439Orientation.signs 0 0x0) = box11439_0_gram43_right :=
  run_from_zero row11439Orientation.signs 0 box11439_0_gram43_right

private def box11439_0_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram43_right 0 0 3 10 (-61246738316794) false).map Grid.toRows)
private def box11439_0_gram45_left : Option (Grid 12) := box11439_0_gram45_leftRows.map Grid.ofRows
private theorem box11439_0_gram45_left_eq : splitChild? row11439Orientation.signs box11439_0_gram43_right 0 0 3 10 (-61246738316794) false = box11439_0_gram45_left := by decide +kernel

private def box11439_0_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram43_right 0 0 3 10 (-61246738316794) true).map Grid.toRows)
private def box11439_0_gram45_right : Option (Grid 12) := box11439_0_gram45_rightRows.map Grid.ofRows
private theorem box11439_0_gram45_right_eq : splitChild? row11439Orientation.signs box11439_0_gram43_right 0 0 3 10 (-61246738316794) true = box11439_0_gram45_right := by decide +kernel

private theorem box11439_0_gram46_run : box11439_0_gram45_left.bind (run row11439Orientation.signs 0 0x0) = box11439_0_gram45_left :=
  run_from_zero row11439Orientation.signs 0 box11439_0_gram45_left

private def box11439_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram45_left 0 0 3 5 (-58946565276177) false).map Grid.toRows)
private def box11439_0_gram46_left : Option (Grid 12) := box11439_0_gram46_leftRows.map Grid.ofRows
private theorem box11439_0_gram46_left_eq : splitChild? row11439Orientation.signs box11439_0_gram45_left 0 0 3 5 (-58946565276177) false = box11439_0_gram46_left := by decide +kernel

private def box11439_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram45_left 0 0 3 5 (-58946565276177) true).map Grid.toRows)
private def box11439_0_gram46_right : Option (Grid 12) := box11439_0_gram46_rightRows.map Grid.ofRows
private theorem box11439_0_gram46_right_eq : splitChild? row11439Orientation.signs box11439_0_gram45_left 0 0 3 5 (-58946565276177) true = box11439_0_gram46_right := by decide +kernel

private def box11439_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram46_left.bind (run row11439Orientation.signs 8 0xa0737083403143a5a27587a3a7534253))).map Grid.toRows)
private def box11439_0_gram47_run0 : Option (Grid 12) := box11439_0_gram47_run0Rows.map Grid.ofRows
private theorem box11439_0_gram47_run0_eq : (box11439_0_gram46_left.bind (run row11439Orientation.signs 8 0xa0737083403143a5a27587a3a7534253)) = box11439_0_gram47_run0 := by decide +kernel

private theorem box11439_0_gram47_run : box11439_0_gram46_left.bind (run row11439Orientation.signs 8 0xa0737083403143a5a27587a3a7534253) = box11439_0_gram47_run0 :=
  box11439_0_gram47_run0_eq

private def box11439_0_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram47_run0 0 0 0 5 (85065168438236) false).map Grid.toRows)
private def box11439_0_gram47_left : Option (Grid 12) := box11439_0_gram47_leftRows.map Grid.ofRows
private theorem box11439_0_gram47_left_eq : splitChild? row11439Orientation.signs box11439_0_gram47_run0 0 0 0 5 (85065168438236) false = box11439_0_gram47_left := by decide +kernel

private def box11439_0_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram47_run0 0 0 0 5 (85065168438236) true).map Grid.toRows)
private def box11439_0_gram47_right : Option (Grid 12) := box11439_0_gram47_rightRows.map Grid.ofRows
private theorem box11439_0_gram47_right_eq : splitChild? row11439Orientation.signs box11439_0_gram47_run0 0 0 0 5 (85065168438236) true = box11439_0_gram47_right := by decide +kernel

private def box11439_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram47_left.bind (run row11439Orientation.signs 6 0x312032a5a273321021505130))).map Grid.toRows)
private def box11439_0_gram48_run0 : Option (Grid 12) := box11439_0_gram48_run0Rows.map Grid.ofRows
private theorem box11439_0_gram48_run0_eq : (box11439_0_gram47_left.bind (run row11439Orientation.signs 6 0x312032a5a273321021505130)) = box11439_0_gram48_run0 := by decide +kernel

private theorem box11439_0_gram48_run : box11439_0_gram47_left.bind (run row11439Orientation.signs 6 0x312032a5a273321021505130) = box11439_0_gram48_run0 :=
  box11439_0_gram48_run0_eq

def box11439_0_gram48 : Tree 12 := .close 6 0x312032a5a273321021505130
private theorem box11439_0_gram48_checked : box11439_0_gram48.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram47_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram48_run (by decide +kernel)

private def box11439_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram47_right.bind (run row11439Orientation.signs 31 0xa1525132a2713241a180a1708170a130213032a570a3a052a271a24343504250a1834031327081702170435070a34031435070a5a154a052403143505130))).map Grid.toRows)
private def box11439_0_gram49_run0 : Option (Grid 12) := box11439_0_gram49_run0Rows.map Grid.ofRows
private theorem box11439_0_gram49_run0_eq : (box11439_0_gram47_right.bind (run row11439Orientation.signs 31 0xa1525132a2713241a180a1708170a130213032a570a3a052a271a24343504250a1834031327081702170435070a34031435070a5a154a052403143505130)) = box11439_0_gram49_run0 := by decide +kernel

private theorem box11439_0_gram49_run : box11439_0_gram47_right.bind (run row11439Orientation.signs 31 0xa1525132a2713241a180a1708170a130213032a570a3a052a271a24343504250a1834031327081702170435070a34031435070a5a154a052403143505130) = box11439_0_gram49_run0 :=
  box11439_0_gram49_run0_eq

def box11439_0_gram49 : Tree 12 := .close 31 0xa1525132a2713241a180a1708170a130213032a570a3a052a271a24343504250a1834031327081702170435070a34031435070a5a154a052403143505130
private theorem box11439_0_gram49_checked : box11439_0_gram49.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram47_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram49_run (by decide +kernel)

def box11439_0_gram47 : Tree 12 := .split 8 0xa0737083403143a5a27587a3a7534253 0 5 (85065168438236) box11439_0_gram48 box11439_0_gram49
private theorem box11439_0_gram47_checked : box11439_0_gram47.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram46_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram47_run box11439_0_gram47_left_eq box11439_0_gram47_right_eq box11439_0_gram48_checked box11439_0_gram49_checked

private def box11439_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram46_right.bind (run row11439Orientation.signs 7 0x312032a5a2733210a75321505130))).map Grid.toRows)
private def box11439_0_gram50_run0 : Option (Grid 12) := box11439_0_gram50_run0Rows.map Grid.ofRows
private theorem box11439_0_gram50_run0_eq : (box11439_0_gram46_right.bind (run row11439Orientation.signs 7 0x312032a5a2733210a75321505130)) = box11439_0_gram50_run0 := by decide +kernel

private theorem box11439_0_gram50_run : box11439_0_gram46_right.bind (run row11439Orientation.signs 7 0x312032a5a2733210a75321505130) = box11439_0_gram50_run0 :=
  box11439_0_gram50_run0_eq

def box11439_0_gram50 : Tree 12 := .close 7 0x312032a5a2733210a75321505130
private theorem box11439_0_gram50_checked : box11439_0_gram50.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram46_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram50_run (by decide +kernel)

def box11439_0_gram46 : Tree 12 := .split 0 0x0 3 5 (-58946565276177) box11439_0_gram47 box11439_0_gram50
private theorem box11439_0_gram46_checked : box11439_0_gram46.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram45_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram46_run box11439_0_gram46_left_eq box11439_0_gram46_right_eq box11439_0_gram47_checked box11439_0_gram50_checked

private def box11439_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram45_right.bind (run row11439Orientation.signs 1 0xa083))).map Grid.toRows)
private def box11439_0_gram51_run0 : Option (Grid 12) := box11439_0_gram51_run0Rows.map Grid.ofRows
private theorem box11439_0_gram51_run0_eq : (box11439_0_gram45_right.bind (run row11439Orientation.signs 1 0xa083)) = box11439_0_gram51_run0 := by decide +kernel

private theorem box11439_0_gram51_run : box11439_0_gram45_right.bind (run row11439Orientation.signs 1 0xa083) = box11439_0_gram51_run0 :=
  box11439_0_gram51_run0_eq

private def box11439_0_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram51_run0 0 0 3 5 (-58946565276177) false).map Grid.toRows)
private def box11439_0_gram51_left : Option (Grid 12) := box11439_0_gram51_leftRows.map Grid.ofRows
private theorem box11439_0_gram51_left_eq : splitChild? row11439Orientation.signs box11439_0_gram51_run0 0 0 3 5 (-58946565276177) false = box11439_0_gram51_left := by decide +kernel

private def box11439_0_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram51_run0 0 0 3 5 (-58946565276177) true).map Grid.toRows)
private def box11439_0_gram51_right : Option (Grid 12) := box11439_0_gram51_rightRows.map Grid.ofRows
private theorem box11439_0_gram51_right_eq : splitChild? row11439Orientation.signs box11439_0_gram51_run0 0 0 3 5 (-58946565276177) true = box11439_0_gram51_right := by decide +kernel

private def box11439_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram51_left.bind (run row11439Orientation.signs 6 0x40a3a052403143a5a275a753))).map Grid.toRows)
private def box11439_0_gram52_run0 : Option (Grid 12) := box11439_0_gram52_run0Rows.map Grid.ofRows
private theorem box11439_0_gram52_run0_eq : (box11439_0_gram51_left.bind (run row11439Orientation.signs 6 0x40a3a052403143a5a275a753)) = box11439_0_gram52_run0 := by decide +kernel

private theorem box11439_0_gram52_run : box11439_0_gram51_left.bind (run row11439Orientation.signs 6 0x40a3a052403143a5a275a753) = box11439_0_gram52_run0 :=
  box11439_0_gram52_run0_eq

def box11439_0_gram52 : Tree 12 := .close 6 0x40a3a052403143a5a275a753
private theorem box11439_0_gram52_checked : box11439_0_gram52.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram51_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram52_run (by decide +kernel)

private def box11439_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram51_right.bind (run row11439Orientation.signs 6 0x215442a3a253321021505130))).map Grid.toRows)
private def box11439_0_gram53_run0 : Option (Grid 12) := box11439_0_gram53_run0Rows.map Grid.ofRows
private theorem box11439_0_gram53_run0_eq : (box11439_0_gram51_right.bind (run row11439Orientation.signs 6 0x215442a3a253321021505130)) = box11439_0_gram53_run0 := by decide +kernel

private theorem box11439_0_gram53_run : box11439_0_gram51_right.bind (run row11439Orientation.signs 6 0x215442a3a253321021505130) = box11439_0_gram53_run0 :=
  box11439_0_gram53_run0_eq

def box11439_0_gram53 : Tree 12 := .close 6 0x215442a3a253321021505130
private theorem box11439_0_gram53_checked : box11439_0_gram53.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram51_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram53_run (by decide +kernel)

def box11439_0_gram51 : Tree 12 := .split 1 0xa083 3 5 (-58946565276177) box11439_0_gram52 box11439_0_gram53
private theorem box11439_0_gram51_checked : box11439_0_gram51.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram45_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram51_run box11439_0_gram51_left_eq box11439_0_gram51_right_eq box11439_0_gram52_checked box11439_0_gram53_checked

def box11439_0_gram45 : Tree 12 := .split 0 0x0 3 10 (-61246738316794) box11439_0_gram46 box11439_0_gram51
private theorem box11439_0_gram45_checked : box11439_0_gram45.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram43_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram45_run box11439_0_gram45_left_eq box11439_0_gram45_right_eq box11439_0_gram46_checked box11439_0_gram51_checked

def box11439_0_gram43 : Tree 12 := .split 0 0x0 0 5 (61246738316794) box11439_0_gram44 box11439_0_gram45
private theorem box11439_0_gram43_checked : box11439_0_gram43.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram39_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram43_run box11439_0_gram43_left_eq box11439_0_gram43_right_eq box11439_0_gram44_checked box11439_0_gram45_checked

def box11439_0_gram39 : Tree 12 := .split 0 0x0 3 5 (-104283252478444) box11439_0_gram40 box11439_0_gram43
theorem box11439_0_gram39_checked : box11439_0_gram39.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram39_run box11439_0_gram39_left_eq box11439_0_gram39_right_eq box11439_0_gram40_checked box11439_0_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
