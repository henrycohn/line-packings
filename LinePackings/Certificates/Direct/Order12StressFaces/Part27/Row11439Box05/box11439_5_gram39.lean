module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box05.Bounds

/-! # Gram checks for row 11439 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram1_right.bind (run row11439Orientation.signs 1 0xa083))).map Grid.toRows)
private def box11439_5_gram39_run0 : Option (Grid 12) := box11439_5_gram39_run0Rows.map Grid.ofRows
private theorem box11439_5_gram39_run0_eq : (box11439_5_gram1_right.bind (run row11439Orientation.signs 1 0xa083)) = box11439_5_gram39_run0 := by decide +kernel

private theorem box11439_5_gram39_run : box11439_5_gram1_right.bind (run row11439Orientation.signs 1 0xa083) = box11439_5_gram39_run0 :=
  box11439_5_gram39_run0_eq

private def box11439_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram39_run0 0 0 3 5 (-103536750626720) false).map Grid.toRows)
private def box11439_5_gram39_left : Option (Grid 12) := box11439_5_gram39_leftRows.map Grid.ofRows
private theorem box11439_5_gram39_left_eq : splitChild? row11439Orientation.signs box11439_5_gram39_run0 0 0 3 5 (-103536750626720) false = box11439_5_gram39_left := by decide +kernel

private def box11439_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram39_run0 0 0 3 5 (-103536750626720) true).map Grid.toRows)
private def box11439_5_gram39_right : Option (Grid 12) := box11439_5_gram39_rightRows.map Grid.ofRows
private theorem box11439_5_gram39_right_eq : splitChild? row11439Orientation.signs box11439_5_gram39_run0 0 0 3 5 (-103536750626720) true = box11439_5_gram39_right := by decide +kernel

private def box11439_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram39_left.bind (run row11439Orientation.signs 7 0xa243324140312130324143a54253))).map Grid.toRows)
private def box11439_5_gram40_run0 : Option (Grid 12) := box11439_5_gram40_run0Rows.map Grid.ofRows
private theorem box11439_5_gram40_run0_eq : (box11439_5_gram39_left.bind (run row11439Orientation.signs 7 0xa243324140312130324143a54253)) = box11439_5_gram40_run0 := by decide +kernel

private theorem box11439_5_gram40_run : box11439_5_gram39_left.bind (run row11439Orientation.signs 7 0xa243324140312130324143a54253) = box11439_5_gram40_run0 :=
  box11439_5_gram40_run0_eq

private def box11439_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram40_run0 0 0 0 5 (65738790323292) false).map Grid.toRows)
private def box11439_5_gram40_left : Option (Grid 12) := box11439_5_gram40_leftRows.map Grid.ofRows
private theorem box11439_5_gram40_left_eq : splitChild? row11439Orientation.signs box11439_5_gram40_run0 0 0 0 5 (65738790323292) false = box11439_5_gram40_left := by decide +kernel

private def box11439_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram40_run0 0 0 0 5 (65738790323292) true).map Grid.toRows)
private def box11439_5_gram40_right : Option (Grid 12) := box11439_5_gram40_rightRows.map Grid.ofRows
private theorem box11439_5_gram40_right_eq : splitChild? row11439Orientation.signs box11439_5_gram40_run0 0 0 0 5 (65738790323292) true = box11439_5_gram40_right := by decide +kernel

private def box11439_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram40_left.bind (run row11439Orientation.signs 15 0x2130512032107032403121303210213043203210a0524031215043205310))).map Grid.toRows)
private def box11439_5_gram41_run0 : Option (Grid 12) := box11439_5_gram41_run0Rows.map Grid.ofRows
private theorem box11439_5_gram41_run0_eq : (box11439_5_gram40_left.bind (run row11439Orientation.signs 15 0x2130512032107032403121303210213043203210a0524031215043205310)) = box11439_5_gram41_run0 := by decide +kernel

private theorem box11439_5_gram41_run : box11439_5_gram40_left.bind (run row11439Orientation.signs 15 0x2130512032107032403121303210213043203210a0524031215043205310) = box11439_5_gram41_run0 :=
  box11439_5_gram41_run0_eq

private def box11439_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram41_run0 0 0 3 10 (-65738790323292) false).map Grid.toRows)
private def box11439_5_gram41_left : Option (Grid 12) := box11439_5_gram41_leftRows.map Grid.ofRows
private theorem box11439_5_gram41_left_eq : splitChild? row11439Orientation.signs box11439_5_gram41_run0 0 0 3 10 (-65738790323292) false = box11439_5_gram41_left := by decide +kernel

private def box11439_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram41_run0 0 0 3 10 (-65738790323292) true).map Grid.toRows)
private def box11439_5_gram41_right : Option (Grid 12) := box11439_5_gram41_rightRows.map Grid.ofRows
private theorem box11439_5_gram41_right_eq : splitChild? row11439Orientation.signs box11439_5_gram41_run0 0 0 3 10 (-65738790323292) true = box11439_5_gram41_right := by decide +kernel

private def box11439_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram41_left.bind (run row11439Orientation.signs 32 0xa03140314021432042a3a1524031432042a34031432042a34031432042a3a2314031432042a3a152a2314031432042a3a183a15240318170432087a342a3a753a24343204210))).map Grid.toRows)
private def box11439_5_gram42_run0 : Option (Grid 12) := box11439_5_gram42_run0Rows.map Grid.ofRows
private theorem box11439_5_gram42_run0_eq : (box11439_5_gram41_left.bind (run row11439Orientation.signs 32 0xa03140314021432042a3a1524031432042a34031432042a34031432042a3a2314031432042a3a152a2314031432042a3a183a15240318170432087a342a3a753a24343204210)) = box11439_5_gram42_run0 := by decide +kernel

private def box11439_5_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram42_run0.bind (run row11439Orientation.signs 3 0xa03140314021))).map Grid.toRows)
private def box11439_5_gram42_run32 : Option (Grid 12) := box11439_5_gram42_run32Rows.map Grid.ofRows
private theorem box11439_5_gram42_run32_eq : (box11439_5_gram42_run0.bind (run row11439Orientation.signs 3 0xa03140314021)) = box11439_5_gram42_run32 := by decide +kernel

private theorem box11439_5_gram42_run : box11439_5_gram41_left.bind (run row11439Orientation.signs 35 0xa03140314021432042a3a1524031432042a34031432042a34031432042a3a2314031432042a3a152a2314031432042a3a183a15240318170432087a342a3a753a24343204210) = box11439_5_gram42_run32 :=
  run_from_eq row11439Orientation.signs 32 3 0xa03140314021432042a3a1524031432042a34031432042a34031432042a3a2314031432042a3a152a2314031432042a3a183a15240318170432087a342a3a753a24343204210 box11439_5_gram42_run0_eq (box11439_5_gram42_run32_eq)

private def box11439_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram42_run32 0 0 3 5 (-138512305581273) false).map Grid.toRows)
private def box11439_5_gram42_left : Option (Grid 12) := box11439_5_gram42_leftRows.map Grid.ofRows
private theorem box11439_5_gram42_left_eq : splitChild? row11439Orientation.signs box11439_5_gram42_run32 0 0 3 5 (-138512305581273) false = box11439_5_gram42_left := by decide +kernel

private def box11439_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram42_run32 0 0 3 5 (-138512305581273) true).map Grid.toRows)
private def box11439_5_gram42_right : Option (Grid 12) := box11439_5_gram42_rightRows.map Grid.ofRows
private theorem box11439_5_gram42_right_eq : splitChild? row11439Orientation.signs box11439_5_gram42_run32 0 0 3 5 (-138512305581273) true = box11439_5_gram42_right := by decide +kernel

private def box11439_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram42_left.bind (run row11439Orientation.signs 15 0x4031402121304320321021a5a1834253814343525132403184a043504210))).map Grid.toRows)
private def box11439_5_gram43_run0 : Option (Grid 12) := box11439_5_gram43_run0Rows.map Grid.ofRows
private theorem box11439_5_gram43_run0_eq : (box11439_5_gram42_left.bind (run row11439Orientation.signs 15 0x4031402121304320321021a5a1834253814343525132403184a043504210)) = box11439_5_gram43_run0 := by decide +kernel

private theorem box11439_5_gram43_run : box11439_5_gram42_left.bind (run row11439Orientation.signs 15 0x4031402121304320321021a5a1834253814343525132403184a043504210) = box11439_5_gram43_run0 :=
  box11439_5_gram43_run0_eq

def box11439_5_gram43 : Tree 12 := .close 15 0x4031402121304320321021a5a1834253814343525132403184a043504210
private theorem box11439_5_gram43_checked : box11439_5_gram43.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram42_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram43_run (by decide +kernel)

private def box11439_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram42_right.bind (run row11439Orientation.signs 5 0x312021a732a571a3a753))).map Grid.toRows)
private def box11439_5_gram44_run0 : Option (Grid 12) := box11439_5_gram44_run0Rows.map Grid.ofRows
private theorem box11439_5_gram44_run0_eq : (box11439_5_gram42_right.bind (run row11439Orientation.signs 5 0x312021a732a571a3a753)) = box11439_5_gram44_run0 := by decide +kernel

private theorem box11439_5_gram44_run : box11439_5_gram42_right.bind (run row11439Orientation.signs 5 0x312021a732a571a3a753) = box11439_5_gram44_run0 :=
  box11439_5_gram44_run0_eq

def box11439_5_gram44 : Tree 12 := .close 5 0x312021a732a571a3a753
private theorem box11439_5_gram44_checked : box11439_5_gram44.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram44_run (by decide +kernel)

def box11439_5_gram42 : Tree 12 := .split 35 0xa03140314021432042a3a1524031432042a34031432042a34031432042a3a2314031432042a3a152a2314031432042a3a183a15240318170432087a342a3a753a24343204210 3 5 (-138512305581273) box11439_5_gram43 box11439_5_gram44
private theorem box11439_5_gram42_checked : box11439_5_gram42.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram41_left = true :=
  Tree.checkToFrom_split_eq box11439_5_gram42_run box11439_5_gram42_left_eq box11439_5_gram42_right_eq box11439_5_gram43_checked box11439_5_gram44_checked

private def box11439_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram41_right.bind (run row11439Orientation.signs 7 0x32a553a4a354a243a43243204210))).map Grid.toRows)
private def box11439_5_gram45_run0 : Option (Grid 12) := box11439_5_gram45_run0Rows.map Grid.ofRows
private theorem box11439_5_gram45_run0_eq : (box11439_5_gram41_right.bind (run row11439Orientation.signs 7 0x32a553a4a354a243a43243204210)) = box11439_5_gram45_run0 := by decide +kernel

private theorem box11439_5_gram45_run : box11439_5_gram41_right.bind (run row11439Orientation.signs 7 0x32a553a4a354a243a43243204210) = box11439_5_gram45_run0 :=
  box11439_5_gram45_run0_eq

def box11439_5_gram45 : Tree 12 := .close 7 0x32a553a4a354a243a43243204210
private theorem box11439_5_gram45_checked : box11439_5_gram45.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram41_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram45_run (by decide +kernel)

def box11439_5_gram41 : Tree 12 := .split 15 0x2130512032107032403121303210213043203210a0524031215043205310 3 10 (-65738790323292) box11439_5_gram42 box11439_5_gram45
private theorem box11439_5_gram41_checked : box11439_5_gram41.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram40_left = true :=
  Tree.checkToFrom_split_eq box11439_5_gram41_run box11439_5_gram41_left_eq box11439_5_gram41_right_eq box11439_5_gram42_checked box11439_5_gram45_checked

private def box11439_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram40_right.bind (run row11439Orientation.signs 8 0xa4304310a0534053a052403143505310))).map Grid.toRows)
private def box11439_5_gram46_run0 : Option (Grid 12) := box11439_5_gram46_run0Rows.map Grid.ofRows
private theorem box11439_5_gram46_run0_eq : (box11439_5_gram40_right.bind (run row11439Orientation.signs 8 0xa4304310a0534053a052403143505310)) = box11439_5_gram46_run0 := by decide +kernel

private theorem box11439_5_gram46_run : box11439_5_gram40_right.bind (run row11439Orientation.signs 8 0xa4304310a0534053a052403143505310) = box11439_5_gram46_run0 :=
  box11439_5_gram46_run0_eq

def box11439_5_gram46 : Tree 12 := .close 8 0xa4304310a0534053a052403143505310
private theorem box11439_5_gram46_checked : box11439_5_gram46.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram40_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram46_run (by decide +kernel)

def box11439_5_gram40 : Tree 12 := .split 7 0xa243324140312130324143a54253 0 5 (65738790323292) box11439_5_gram41 box11439_5_gram46
private theorem box11439_5_gram40_checked : box11439_5_gram40.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram39_left = true :=
  Tree.checkToFrom_split_eq box11439_5_gram40_run box11439_5_gram40_left_eq box11439_5_gram40_right_eq box11439_5_gram41_checked box11439_5_gram46_checked

private theorem box11439_5_gram47_run : box11439_5_gram39_right.bind (run row11439Orientation.signs 0 0x0) = box11439_5_gram39_right :=
  run_from_zero row11439Orientation.signs 0 box11439_5_gram39_right

private def box11439_5_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram39_right 0 0 0 5 (65738790323292) false).map Grid.toRows)
private def box11439_5_gram47_left : Option (Grid 12) := box11439_5_gram47_leftRows.map Grid.ofRows
private theorem box11439_5_gram47_left_eq : splitChild? row11439Orientation.signs box11439_5_gram39_right 0 0 0 5 (65738790323292) false = box11439_5_gram47_left := by decide +kernel

private def box11439_5_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram39_right 0 0 0 5 (65738790323292) true).map Grid.toRows)
private def box11439_5_gram47_right : Option (Grid 12) := box11439_5_gram47_rightRows.map Grid.ofRows
private theorem box11439_5_gram47_right_eq : splitChild? row11439Orientation.signs box11439_5_gram39_right 0 0 0 5 (65738790323292) true = box11439_5_gram47_right := by decide +kernel

private def box11439_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram47_left.bind (run row11439Orientation.signs 8 0x312032a5a273a7535320321021505130))).map Grid.toRows)
private def box11439_5_gram48_run0 : Option (Grid 12) := box11439_5_gram48_run0Rows.map Grid.ofRows
private theorem box11439_5_gram48_run0_eq : (box11439_5_gram47_left.bind (run row11439Orientation.signs 8 0x312032a5a273a7535320321021505130)) = box11439_5_gram48_run0 := by decide +kernel

private theorem box11439_5_gram48_run : box11439_5_gram47_left.bind (run row11439Orientation.signs 8 0x312032a5a273a7535320321021505130) = box11439_5_gram48_run0 :=
  box11439_5_gram48_run0_eq

def box11439_5_gram48 : Tree 12 := .close 8 0x312032a5a273a7535320321021505130
private theorem box11439_5_gram48_checked : box11439_5_gram48.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram47_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram48_run (by decide +kernel)

private theorem box11439_5_gram49_run : box11439_5_gram47_right.bind (run row11439Orientation.signs 0 0x0) = box11439_5_gram47_right :=
  run_from_zero row11439Orientation.signs 0 box11439_5_gram47_right

private def box11439_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram47_right 0 0 3 10 (-65738790323292) false).map Grid.toRows)
private def box11439_5_gram49_left : Option (Grid 12) := box11439_5_gram49_leftRows.map Grid.ofRows
private theorem box11439_5_gram49_left_eq : splitChild? row11439Orientation.signs box11439_5_gram47_right 0 0 3 10 (-65738790323292) false = box11439_5_gram49_left := by decide +kernel

private def box11439_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram47_right 0 0 3 10 (-65738790323292) true).map Grid.toRows)
private def box11439_5_gram49_right : Option (Grid 12) := box11439_5_gram49_rightRows.map Grid.ofRows
private theorem box11439_5_gram49_right_eq : splitChild? row11439Orientation.signs box11439_5_gram47_right 0 0 3 10 (-65738790323292) true = box11439_5_gram49_right := by decide +kernel

private theorem box11439_5_gram50_run : box11439_5_gram49_left.bind (run row11439Orientation.signs 0 0x0) = box11439_5_gram49_left :=
  run_from_zero row11439Orientation.signs 0 box11439_5_gram49_left

private def box11439_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram49_left 0 0 3 5 (-61260152432203) false).map Grid.toRows)
private def box11439_5_gram50_left : Option (Grid 12) := box11439_5_gram50_leftRows.map Grid.ofRows
private theorem box11439_5_gram50_left_eq : splitChild? row11439Orientation.signs box11439_5_gram49_left 0 0 3 5 (-61260152432203) false = box11439_5_gram50_left := by decide +kernel

private def box11439_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram49_left 0 0 3 5 (-61260152432203) true).map Grid.toRows)
private def box11439_5_gram50_right : Option (Grid 12) := box11439_5_gram50_rightRows.map Grid.ofRows
private theorem box11439_5_gram50_right_eq : splitChild? row11439Orientation.signs box11439_5_gram49_left 0 0 3 5 (-61260152432203) true = box11439_5_gram50_right := by decide +kernel

private def box11439_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram50_left.bind (run row11439Orientation.signs 6 0x8753403143a5a27585a3a753))).map Grid.toRows)
private def box11439_5_gram51_run0 : Option (Grid 12) := box11439_5_gram51_run0Rows.map Grid.ofRows
private theorem box11439_5_gram51_run0_eq : (box11439_5_gram50_left.bind (run row11439Orientation.signs 6 0x8753403143a5a27585a3a753)) = box11439_5_gram51_run0 := by decide +kernel

private theorem box11439_5_gram51_run : box11439_5_gram50_left.bind (run row11439Orientation.signs 6 0x8753403143a5a27585a3a753) = box11439_5_gram51_run0 :=
  box11439_5_gram51_run0_eq

private def box11439_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram51_run0 0 0 0 5 (89116408366095) false).map Grid.toRows)
private def box11439_5_gram51_left : Option (Grid 12) := box11439_5_gram51_leftRows.map Grid.ofRows
private theorem box11439_5_gram51_left_eq : splitChild? row11439Orientation.signs box11439_5_gram51_run0 0 0 0 5 (89116408366095) false = box11439_5_gram51_left := by decide +kernel

private def box11439_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram51_run0 0 0 0 5 (89116408366095) true).map Grid.toRows)
private def box11439_5_gram51_right : Option (Grid 12) := box11439_5_gram51_rightRows.map Grid.ofRows
private theorem box11439_5_gram51_right_eq : splitChild? row11439Orientation.signs box11439_5_gram51_run0 0 0 0 5 (89116408366095) true = box11439_5_gram51_right := by decide +kernel

private def box11439_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram51_left.bind (run row11439Orientation.signs 16 0x312032a5a2434321435042502130321040314350213032104031435021505130))).map Grid.toRows)
private def box11439_5_gram52_run0 : Option (Grid 12) := box11439_5_gram52_run0Rows.map Grid.ofRows
private theorem box11439_5_gram52_run0_eq : (box11439_5_gram51_left.bind (run row11439Orientation.signs 16 0x312032a5a2434321435042502130321040314350213032104031435021505130)) = box11439_5_gram52_run0 := by decide +kernel

private theorem box11439_5_gram52_run : box11439_5_gram51_left.bind (run row11439Orientation.signs 16 0x312032a5a2434321435042502130321040314350213032104031435021505130) = box11439_5_gram52_run0 :=
  box11439_5_gram52_run0_eq

def box11439_5_gram52 : Tree 12 := .close 16 0x312032a5a2434321435042502130321040314350213032104031435021505130
private theorem box11439_5_gram52_checked : box11439_5_gram52.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram51_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram52_run (by decide +kernel)

private def box11439_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram51_right.bind (run row11439Orientation.signs 32 0xa172a1525132a2713241a721a180a1708170a130213032a570a34253a052a271a180327081704350213032a570a3a183a052a2713270817070a5a154a183a052815021505130))).map Grid.toRows)
private def box11439_5_gram53_run0 : Option (Grid 12) := box11439_5_gram53_run0Rows.map Grid.ofRows
private theorem box11439_5_gram53_run0_eq : (box11439_5_gram51_right.bind (run row11439Orientation.signs 32 0xa172a1525132a2713241a721a180a1708170a130213032a570a34253a052a271a180327081704350213032a570a3a183a052a2713270817070a5a154a183a052815021505130)) = box11439_5_gram53_run0 := by decide +kernel

private def box11439_5_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram53_run0.bind (run row11439Orientation.signs 3 0xa172a1525132))).map Grid.toRows)
private def box11439_5_gram53_run32 : Option (Grid 12) := box11439_5_gram53_run32Rows.map Grid.ofRows
private theorem box11439_5_gram53_run32_eq : (box11439_5_gram53_run0.bind (run row11439Orientation.signs 3 0xa172a1525132)) = box11439_5_gram53_run32 := by decide +kernel

private theorem box11439_5_gram53_run : box11439_5_gram51_right.bind (run row11439Orientation.signs 35 0xa172a1525132a2713241a721a180a1708170a130213032a570a34253a052a271a180327081704350213032a570a3a183a052a2713270817070a5a154a183a052815021505130) = box11439_5_gram53_run32 :=
  run_from_eq row11439Orientation.signs 32 3 0xa172a1525132a2713241a721a180a1708170a130213032a570a34253a052a271a180327081704350213032a570a3a183a052a2713270817070a5a154a183a052815021505130 box11439_5_gram53_run0_eq (box11439_5_gram53_run32_eq)

def box11439_5_gram53 : Tree 12 := .close 35 0xa172a1525132a2713241a721a180a1708170a130213032a570a34253a052a271a180327081704350213032a570a3a183a052a2713270817070a5a154a183a052815021505130
private theorem box11439_5_gram53_checked : box11439_5_gram53.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram51_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram53_run (by decide +kernel)

def box11439_5_gram51 : Tree 12 := .split 6 0x8753403143a5a27585a3a753 0 5 (89116408366095) box11439_5_gram52 box11439_5_gram53
private theorem box11439_5_gram51_checked : box11439_5_gram51.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram50_left = true :=
  Tree.checkToFrom_split_eq box11439_5_gram51_run box11439_5_gram51_left_eq box11439_5_gram51_right_eq box11439_5_gram52_checked box11439_5_gram53_checked

private def box11439_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram50_right.bind (run row11439Orientation.signs 27 0x10a3a183a073a053a352a152a0525132703250218150213053205120321032a5a2732130321032a5a2732130321085a3a75321505130))).map Grid.toRows)
private def box11439_5_gram54_run0 : Option (Grid 12) := box11439_5_gram54_run0Rows.map Grid.ofRows
private theorem box11439_5_gram54_run0_eq : (box11439_5_gram50_right.bind (run row11439Orientation.signs 27 0x10a3a183a073a053a352a152a0525132703250218150213053205120321032a5a2732130321032a5a2732130321085a3a75321505130)) = box11439_5_gram54_run0 := by decide +kernel

private theorem box11439_5_gram54_run : box11439_5_gram50_right.bind (run row11439Orientation.signs 27 0x10a3a183a073a053a352a152a0525132703250218150213053205120321032a5a2732130321032a5a2732130321085a3a75321505130) = box11439_5_gram54_run0 :=
  box11439_5_gram54_run0_eq

def box11439_5_gram54 : Tree 12 := .close 27 0x10a3a183a073a053a352a152a0525132703250218150213053205120321032a5a2732130321032a5a2732130321085a3a75321505130
private theorem box11439_5_gram54_checked : box11439_5_gram54.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram50_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram54_run (by decide +kernel)

def box11439_5_gram50 : Tree 12 := .split 0 0x0 3 5 (-61260152432203) box11439_5_gram51 box11439_5_gram54
private theorem box11439_5_gram50_checked : box11439_5_gram50.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram49_left = true :=
  Tree.checkToFrom_split_eq box11439_5_gram50_run box11439_5_gram50_left_eq box11439_5_gram50_right_eq box11439_5_gram51_checked box11439_5_gram54_checked

private def box11439_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram49_right.bind (run row11439Orientation.signs 1 0xa083))).map Grid.toRows)
private def box11439_5_gram55_run0 : Option (Grid 12) := box11439_5_gram55_run0Rows.map Grid.ofRows
private theorem box11439_5_gram55_run0_eq : (box11439_5_gram49_right.bind (run row11439Orientation.signs 1 0xa083)) = box11439_5_gram55_run0 := by decide +kernel

private theorem box11439_5_gram55_run : box11439_5_gram49_right.bind (run row11439Orientation.signs 1 0xa083) = box11439_5_gram55_run0 :=
  box11439_5_gram55_run0_eq

private def box11439_5_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram55_run0 0 0 3 5 (-61260152432203) false).map Grid.toRows)
private def box11439_5_gram55_left : Option (Grid 12) := box11439_5_gram55_leftRows.map Grid.ofRows
private theorem box11439_5_gram55_left_eq : splitChild? row11439Orientation.signs box11439_5_gram55_run0 0 0 3 5 (-61260152432203) false = box11439_5_gram55_left := by decide +kernel

private def box11439_5_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram55_run0 0 0 3 5 (-61260152432203) true).map Grid.toRows)
private def box11439_5_gram55_right : Option (Grid 12) := box11439_5_gram55_rightRows.map Grid.ofRows
private theorem box11439_5_gram55_right_eq : splitChild? row11439Orientation.signs box11439_5_gram55_run0 0 0 3 5 (-61260152432203) true = box11439_5_gram55_right := by decide +kernel

private def box11439_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram55_left.bind (run row11439Orientation.signs 7 0x40a3a043a052403143a5a275a753))).map Grid.toRows)
private def box11439_5_gram56_run0 : Option (Grid 12) := box11439_5_gram56_run0Rows.map Grid.ofRows
private theorem box11439_5_gram56_run0_eq : (box11439_5_gram55_left.bind (run row11439Orientation.signs 7 0x40a3a043a052403143a5a275a753)) = box11439_5_gram56_run0 := by decide +kernel

private theorem box11439_5_gram56_run : box11439_5_gram55_left.bind (run row11439Orientation.signs 7 0x40a3a043a052403143a5a275a753) = box11439_5_gram56_run0 :=
  box11439_5_gram56_run0_eq

def box11439_5_gram56 : Tree 12 := .close 7 0x40a3a043a052403143a5a275a753
private theorem box11439_5_gram56_checked : box11439_5_gram56.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram55_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram56_run (by decide +kernel)

private def box11439_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram55_right.bind (run row11439Orientation.signs 8 0x215442a3a25332102130321021505130))).map Grid.toRows)
private def box11439_5_gram57_run0 : Option (Grid 12) := box11439_5_gram57_run0Rows.map Grid.ofRows
private theorem box11439_5_gram57_run0_eq : (box11439_5_gram55_right.bind (run row11439Orientation.signs 8 0x215442a3a25332102130321021505130)) = box11439_5_gram57_run0 := by decide +kernel

private theorem box11439_5_gram57_run : box11439_5_gram55_right.bind (run row11439Orientation.signs 8 0x215442a3a25332102130321021505130) = box11439_5_gram57_run0 :=
  box11439_5_gram57_run0_eq

def box11439_5_gram57 : Tree 12 := .close 8 0x215442a3a25332102130321021505130
private theorem box11439_5_gram57_checked : box11439_5_gram57.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram55_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram57_run (by decide +kernel)

def box11439_5_gram55 : Tree 12 := .split 1 0xa083 3 5 (-61260152432203) box11439_5_gram56 box11439_5_gram57
private theorem box11439_5_gram55_checked : box11439_5_gram55.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram49_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram55_run box11439_5_gram55_left_eq box11439_5_gram55_right_eq box11439_5_gram56_checked box11439_5_gram57_checked

def box11439_5_gram49 : Tree 12 := .split 0 0x0 3 10 (-65738790323292) box11439_5_gram50 box11439_5_gram55
private theorem box11439_5_gram49_checked : box11439_5_gram49.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram47_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram49_run box11439_5_gram49_left_eq box11439_5_gram49_right_eq box11439_5_gram50_checked box11439_5_gram55_checked

def box11439_5_gram47 : Tree 12 := .split 0 0x0 0 5 (65738790323292) box11439_5_gram48 box11439_5_gram49
private theorem box11439_5_gram47_checked : box11439_5_gram47.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram39_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram47_run box11439_5_gram47_left_eq box11439_5_gram47_right_eq box11439_5_gram48_checked box11439_5_gram49_checked

def box11439_5_gram39 : Tree 12 := .split 1 0xa083 3 5 (-103536750626720) box11439_5_gram40 box11439_5_gram47
theorem box11439_5_gram39_checked : box11439_5_gram39.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram39_run box11439_5_gram39_left_eq box11439_5_gram39_right_eq box11439_5_gram40_checked box11439_5_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
