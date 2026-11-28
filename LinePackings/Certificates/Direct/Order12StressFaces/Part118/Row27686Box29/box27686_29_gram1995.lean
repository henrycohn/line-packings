module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram1995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1971_right.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_29_gram1995_run0 : Option (Grid 12) := box27686_29_gram1995_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1995_run0_eq : (box27686_29_gram1971_right.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_29_gram1995_run0 := by decide +kernel

private theorem box27686_29_gram1995_run : box27686_29_gram1971_right.bind (run row27686Orientation.signs 1 0x54a1) = box27686_29_gram1995_run0 :=
  box27686_29_gram1995_run0_eq

private def box27686_29_gram1995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1995_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram1995_left : Option (Grid 12) := box27686_29_gram1995_leftRows.map Grid.ofRows
private theorem box27686_29_gram1995_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1995_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram1995_left := by decide +kernel

private def box27686_29_gram1995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1995_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram1995_right : Option (Grid 12) := box27686_29_gram1995_rightRows.map Grid.ofRows
private theorem box27686_29_gram1995_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1995_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram1995_right := by decide +kernel

private def box27686_29_gram1996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1995_left.bind (run row27686Orientation.signs 6 0x43a7507375a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram1996_run0 : Option (Grid 12) := box27686_29_gram1996_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1996_run0_eq : (box27686_29_gram1995_left.bind (run row27686Orientation.signs 6 0x43a7507375a1a471a3717031)) = box27686_29_gram1996_run0 := by decide +kernel

private theorem box27686_29_gram1996_run : box27686_29_gram1995_left.bind (run row27686Orientation.signs 6 0x43a7507375a1a471a3717031) = box27686_29_gram1996_run0 :=
  box27686_29_gram1996_run0_eq

private def box27686_29_gram1996_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1996_run0 0 0 3 7 (97735383607242) false).map Grid.toRows)
private def box27686_29_gram1996_left : Option (Grid 12) := box27686_29_gram1996_leftRows.map Grid.ofRows
private theorem box27686_29_gram1996_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1996_run0 0 0 3 7 (97735383607242) false = box27686_29_gram1996_left := by decide +kernel

private def box27686_29_gram1996_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1996_run0 0 0 3 7 (97735383607242) true).map Grid.toRows)
private def box27686_29_gram1996_right : Option (Grid 12) := box27686_29_gram1996_rightRows.map Grid.ofRows
private theorem box27686_29_gram1996_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1996_run0 0 0 3 7 (97735383607242) true = box27686_29_gram1996_right := by decide +kernel

private def box27686_29_gram1997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1996_left.bind (run row27686Orientation.signs 16 0x984084a080734031327087a384932173a0736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram1997_run0 : Option (Grid 12) := box27686_29_gram1997_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1997_run0_eq : (box27686_29_gram1996_left.bind (run row27686Orientation.signs 16 0x984084a080734031327087a384932173a0736372a072a3715371437170313270)) = box27686_29_gram1997_run0 := by decide +kernel

private theorem box27686_29_gram1997_run : box27686_29_gram1996_left.bind (run row27686Orientation.signs 16 0x984084a080734031327087a384932173a0736372a072a3715371437170313270) = box27686_29_gram1997_run0 :=
  box27686_29_gram1997_run0_eq

private def box27686_29_gram1997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1997_run0 0 0 1 10 (113703201419464) false).map Grid.toRows)
private def box27686_29_gram1997_left : Option (Grid 12) := box27686_29_gram1997_leftRows.map Grid.ofRows
private theorem box27686_29_gram1997_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1997_run0 0 0 1 10 (113703201419464) false = box27686_29_gram1997_left := by decide +kernel

private def box27686_29_gram1997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1997_run0 0 0 1 10 (113703201419464) true).map Grid.toRows)
private def box27686_29_gram1997_right : Option (Grid 12) := box27686_29_gram1997_rightRows.map Grid.ofRows
private theorem box27686_29_gram1997_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1997_run0 0 0 1 10 (113703201419464) true = box27686_29_gram1997_right := by decide +kernel

private def box27686_29_gram1998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1997_left.bind (run row27686Orientation.signs 21 0x61a59783a6537653635263725273765391436372537132a021a0a94087a3a273a073765375a1a471a371))).map Grid.toRows)
private def box27686_29_gram1998_run0 : Option (Grid 12) := box27686_29_gram1998_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1998_run0_eq : (box27686_29_gram1997_left.bind (run row27686Orientation.signs 21 0x61a59783a6537653635263725273765391436372537132a021a0a94087a3a273a073765375a1a471a371)) = box27686_29_gram1998_run0 := by decide +kernel

private theorem box27686_29_gram1998_run : box27686_29_gram1997_left.bind (run row27686Orientation.signs 21 0x61a59783a6537653635263725273765391436372537132a021a0a94087a3a273a073765375a1a471a371) = box27686_29_gram1998_run0 :=
  box27686_29_gram1998_run0_eq

private def box27686_29_gram1998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1998_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram1998_left : Option (Grid 12) := box27686_29_gram1998_leftRows.map Grid.ofRows
private theorem box27686_29_gram1998_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1998_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram1998_left := by decide +kernel

private def box27686_29_gram1998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1998_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram1998_right : Option (Grid 12) := box27686_29_gram1998_rightRows.map Grid.ofRows
private theorem box27686_29_gram1998_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1998_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram1998_right := by decide +kernel

private def box27686_29_gram1999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1998_left.bind (run row27686Orientation.signs 24 0x98b696759783984386719541762184a021a043a7617587a3a07380739143763275a154a1a471a3716371437132717031))).map Grid.toRows)
private def box27686_29_gram1999_run0 : Option (Grid 12) := box27686_29_gram1999_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1999_run0_eq : (box27686_29_gram1998_left.bind (run row27686Orientation.signs 24 0x98b696759783984386719541762184a021a043a7617587a3a07380739143763275a154a1a471a3716371437132717031)) = box27686_29_gram1999_run0 := by decide +kernel

private theorem box27686_29_gram1999_run : box27686_29_gram1998_left.bind (run row27686Orientation.signs 24 0x98b696759783984386719541762184a021a043a7617587a3a07380739143763275a154a1a471a3716371437132717031) = box27686_29_gram1999_run0 :=
  box27686_29_gram1999_run0_eq

def box27686_29_gram1999 : Tree 12 := .close 24 0x98b696759783984386719541762184a021a043a7617587a3a07380739143763275a154a1a471a3716371437132717031
private theorem box27686_29_gram1999_checked : box27686_29_gram1999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1998_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1999_run (by decide +kernel)

private def box27686_29_gram2000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1998_right.bind (run row27686Orientation.signs 32 0x60828072607276816081867182718261762186b996b882a796758675617598a387a3819386738573807397539543914375a154a19571a471a37163715371437170317621))).map Grid.toRows)
private def box27686_29_gram2000_run0 : Option (Grid 12) := box27686_29_gram2000_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2000_run0_eq : (box27686_29_gram1998_right.bind (run row27686Orientation.signs 32 0x60828072607276816081867182718261762186b996b882a796758675617598a387a3819386738573807397539543914375a154a19571a471a37163715371437170317621)) = box27686_29_gram2000_run0 := by decide +kernel

private def box27686_29_gram2000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2000_run0.bind (run row27686Orientation.signs 2 0x60828072))).map Grid.toRows)
private def box27686_29_gram2000_run32 : Option (Grid 12) := box27686_29_gram2000_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2000_run32_eq : (box27686_29_gram2000_run0.bind (run row27686Orientation.signs 2 0x60828072)) = box27686_29_gram2000_run32 := by decide +kernel

private theorem box27686_29_gram2000_run : box27686_29_gram1998_right.bind (run row27686Orientation.signs 34 0x60828072607276816081867182718261762186b996b882a796758675617598a387a3819386738573807397539543914375a154a19571a471a37163715371437170317621) = box27686_29_gram2000_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x60828072607276816081867182718261762186b996b882a796758675617598a387a3819386738573807397539543914375a154a19571a471a37163715371437170317621 box27686_29_gram2000_run0_eq (box27686_29_gram2000_run32_eq)

def box27686_29_gram2000 : Tree 12 := .close 34 0x60828072607276816081867182718261762186b996b882a796758675617598a387a3819386738573807397539543914375a154a19571a471a37163715371437170317621
private theorem box27686_29_gram2000_checked : box27686_29_gram2000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1998_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2000_run (by decide +kernel)

def box27686_29_gram1998 : Tree 12 := .split 21 0x61a59783a6537653635263725273765391436372537132a021a0a94087a3a273a073765375a1a471a371 1 7 (-45873244227345) box27686_29_gram1999 box27686_29_gram2000
private theorem box27686_29_gram1998_checked : box27686_29_gram1998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1997_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1998_run box27686_29_gram1998_left_eq box27686_29_gram1998_right_eq box27686_29_gram1999_checked box27686_29_gram2000_checked

private def box27686_29_gram2001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1997_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b69675617586717621617598a360729571762121a0a94061a59753a65376536352a0519541503181939783a273527391436372537143a732a787a3765375a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram2001_run0 : Option (Grid 12) := box27686_29_gram2001_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2001_run0_eq : (box27686_29_gram1997_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b69675617586717621617598a360729571762121a0a94061a59753a65376536352a0519541503181939783a273527391436372537143a732a787a3765375a154a1a471a371)) = box27686_29_gram2001_run0 := by decide +kernel

private def box27686_29_gram2001_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2001_run0.bind (run row27686Orientation.signs 8 0x70627681608186b996b898b696756175))).map Grid.toRows)
private def box27686_29_gram2001_run32 : Option (Grid 12) := box27686_29_gram2001_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2001_run32_eq : (box27686_29_gram2001_run0.bind (run row27686Orientation.signs 8 0x70627681608186b996b898b696756175)) = box27686_29_gram2001_run32 := by decide +kernel

private theorem box27686_29_gram2001_run : box27686_29_gram1997_right.bind (run row27686Orientation.signs 40 0x70627681608186b996b898b69675617586717621617598a360729571762121a0a94061a59753a65376536352a0519541503181939783a273527391436372537143a732a787a3765375a154a1a471a371) = box27686_29_gram2001_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x70627681608186b996b898b69675617586717621617598a360729571762121a0a94061a59753a65376536352a0519541503181939783a273527391436372537143a732a787a3765375a154a1a471a371 box27686_29_gram2001_run0_eq (box27686_29_gram2001_run32_eq)

def box27686_29_gram2001 : Tree 12 := .close 40 0x70627681608186b996b898b69675617586717621617598a360729571762121a0a94061a59753a65376536352a0519541503181939783a273527391436372537143a732a787a3765375a154a1a471a371
private theorem box27686_29_gram2001_checked : box27686_29_gram2001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1997_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2001_run (by decide +kernel)

def box27686_29_gram1997 : Tree 12 := .split 16 0x984084a080734031327087a384932173a0736372a072a3715371437170313270 1 10 (113703201419464) box27686_29_gram1998 box27686_29_gram2001
private theorem box27686_29_gram1997_checked : box27686_29_gram1997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1996_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1997_run box27686_29_gram1997_left_eq box27686_29_gram1997_right_eq box27686_29_gram1998_checked box27686_29_gram2001_checked

private def box27686_29_gram2002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1996_right.bind (run row27686Orientation.signs 9 0x765391436372327032a7a072a37153717031))).map Grid.toRows)
private def box27686_29_gram2002_run0 : Option (Grid 12) := box27686_29_gram2002_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2002_run0_eq : (box27686_29_gram1996_right.bind (run row27686Orientation.signs 9 0x765391436372327032a7a072a37153717031)) = box27686_29_gram2002_run0 := by decide +kernel

private theorem box27686_29_gram2002_run : box27686_29_gram1996_right.bind (run row27686Orientation.signs 9 0x765391436372327032a7a072a37153717031) = box27686_29_gram2002_run0 :=
  box27686_29_gram2002_run0_eq

private def box27686_29_gram2002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2002_run0 0 0 1 10 (113703201419464) false).map Grid.toRows)
private def box27686_29_gram2002_left : Option (Grid 12) := box27686_29_gram2002_leftRows.map Grid.ofRows
private theorem box27686_29_gram2002_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2002_run0 0 0 1 10 (113703201419464) false = box27686_29_gram2002_left := by decide +kernel

private def box27686_29_gram2002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2002_run0 0 0 1 10 (113703201419464) true).map Grid.toRows)
private def box27686_29_gram2002_right : Option (Grid 12) := box27686_29_gram2002_rightRows.map Grid.ofRows
private theorem box27686_29_gram2002_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2002_run0 0 0 1 10 (113703201419464) true = box27686_29_gram2002_right := by decide +kernel

private def box27686_29_gram2003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2002_left.bind (run row27686Orientation.signs 18 0x98406372503184a0849352738073765363725371403143a787a3a073765375a1a471a371))).map Grid.toRows)
private def box27686_29_gram2003_run0 : Option (Grid 12) := box27686_29_gram2003_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2003_run0_eq : (box27686_29_gram2002_left.bind (run row27686Orientation.signs 18 0x98406372503184a0849352738073765363725371403143a787a3a073765375a1a471a371)) = box27686_29_gram2003_run0 := by decide +kernel

private theorem box27686_29_gram2003_run : box27686_29_gram2002_left.bind (run row27686Orientation.signs 18 0x98406372503184a0849352738073765363725371403143a787a3a073765375a1a471a371) = box27686_29_gram2003_run0 :=
  box27686_29_gram2003_run0_eq

private def box27686_29_gram2003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2003_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram2003_left : Option (Grid 12) := box27686_29_gram2003_leftRows.map Grid.ofRows
private theorem box27686_29_gram2003_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2003_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram2003_left := by decide +kernel

private def box27686_29_gram2003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2003_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram2003_right : Option (Grid 12) := box27686_29_gram2003_rightRows.map Grid.ofRows
private theorem box27686_29_gram2003_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2003_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram2003_right := by decide +kernel

private def box27686_29_gram2004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2003_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637597838573984395718571537197419541762184a021a061a587a38193a2732173a0738073a6539143a072635275a1a4715471a3715371437132717031))).map Grid.toRows)
private def box27686_29_gram2004_run0 : Option (Grid 12) := box27686_29_gram2004_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2004_run0_eq : (box27686_29_gram2003_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637597838573984395718571537197419541762184a021a061a587a38193a2732173a0738073a6539143a072635275a1a4715471a3715371437132717031)) = box27686_29_gram2004_run0 := by decide +kernel

private def box27686_29_gram2004_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2004_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69675))).map Grid.toRows)
private def box27686_29_gram2004_run32 : Option (Grid 12) := box27686_29_gram2004_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2004_run32_eq : (box27686_29_gram2004_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69675)) = box27686_29_gram2004_run32 := by decide +kernel

private theorem box27686_29_gram2004_run : box27686_29_gram2003_left.bind (run row27686Orientation.signs 37 0x63b996b8b39898b696758675637597838573984395718571537197419541762184a021a061a587a38193a2732173a0738073a6539143a072635275a1a4715471a3715371437132717031) = box27686_29_gram2004_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b696758675637597838573984395718571537197419541762184a021a061a587a38193a2732173a0738073a6539143a072635275a1a4715471a3715371437132717031 box27686_29_gram2004_run0_eq (box27686_29_gram2004_run32_eq)

def box27686_29_gram2004 : Tree 12 := .close 37 0x63b996b8b39898b696758675637597838573984395718571537197419541762184a021a061a587a38193a2732173a0738073a6539143a072635275a1a4715471a3715371437132717031
private theorem box27686_29_gram2004_checked : box27686_29_gram2004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2003_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2004_run (by decide +kernel)

private def box27686_29_gram2005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2003_right.bind (run row27686Orientation.signs 32 0x862182a021a0618086b960a996b89675867561758193978386738573a273827380739843914376325371954184a063703270a94043a732a7a675607587a3a0738073765391439043a072607275a154a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram2005_run0 : Option (Grid 12) := box27686_29_gram2005_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2005_run0_eq : (box27686_29_gram2003_right.bind (run row27686Orientation.signs 32 0x862182a021a0618086b960a996b89675867561758193978386738573a273827380739843914376325371954184a063703270a94043a732a7a675607587a3a0738073765391439043a072607275a154a1a471a3716371537143717031)) = box27686_29_gram2005_run0 := by decide +kernel

private def box27686_29_gram2005_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2005_run0.bind (run row27686Orientation.signs 14 0x862182a021a0618086b960a996b89675867561758193978386738573))).map Grid.toRows)
private def box27686_29_gram2005_run32 : Option (Grid 12) := box27686_29_gram2005_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2005_run32_eq : (box27686_29_gram2005_run0.bind (run row27686Orientation.signs 14 0x862182a021a0618086b960a996b89675867561758193978386738573)) = box27686_29_gram2005_run32 := by decide +kernel

private theorem box27686_29_gram2005_run : box27686_29_gram2003_right.bind (run row27686Orientation.signs 46 0x862182a021a0618086b960a996b89675867561758193978386738573a273827380739843914376325371954184a063703270a94043a732a7a675607587a3a0738073765391439043a072607275a154a1a471a3716371537143717031) = box27686_29_gram2005_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x862182a021a0618086b960a996b89675867561758193978386738573a273827380739843914376325371954184a063703270a94043a732a7a675607587a3a0738073765391439043a072607275a154a1a471a3716371537143717031 box27686_29_gram2005_run0_eq (box27686_29_gram2005_run32_eq)

def box27686_29_gram2005 : Tree 12 := .close 46 0x862182a021a0618086b960a996b89675867561758193978386738573a273827380739843914376325371954184a063703270a94043a732a7a675607587a3a0738073765391439043a072607275a154a1a471a3716371537143717031
private theorem box27686_29_gram2005_checked : box27686_29_gram2005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2003_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2005_run (by decide +kernel)

def box27686_29_gram2003 : Tree 12 := .split 18 0x98406372503184a0849352738073765363725371403143a787a3a073765375a1a471a371 1 7 (-45873244227345) box27686_29_gram2004 box27686_29_gram2005
private theorem box27686_29_gram2003_checked : box27686_29_gram2003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2002_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2003_run box27686_29_gram2003_left_eq box27686_29_gram2003_right_eq box27686_29_gram2004_checked box27686_29_gram2005_checked

private def box27686_29_gram2006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2002_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758671762198406175762184a07653635261529571a0515031974084938273527380739753914352a1537195414031213043a732a787a3637275a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram2006_run0 : Option (Grid 12) := box27686_29_gram2006_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2006_run0_eq : (box27686_29_gram2002_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758671762198406175762184a07653635261529571a0515031974084938273527380739753914352a1537195414031213043a732a787a3637275a154a1a471a371)) = box27686_29_gram2006_run0 := by decide +kernel

private def box27686_29_gram2006_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2006_run0.bind (run row27686Orientation.signs 6 0x826186b996b898b696756175))).map Grid.toRows)
private def box27686_29_gram2006_run32 : Option (Grid 12) := box27686_29_gram2006_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2006_run32_eq : (box27686_29_gram2006_run0.bind (run row27686Orientation.signs 6 0x826186b996b898b696756175)) = box27686_29_gram2006_run32 := by decide +kernel

private theorem box27686_29_gram2006_run : box27686_29_gram2002_right.bind (run row27686Orientation.signs 38 0x826186b996b898b6967561758671762198406175762184a07653635261529571a0515031974084938273527380739753914352a1537195414031213043a732a787a3637275a154a1a471a371) = box27686_29_gram2006_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x826186b996b898b6967561758671762198406175762184a07653635261529571a0515031974084938273527380739753914352a1537195414031213043a732a787a3637275a154a1a471a371 box27686_29_gram2006_run0_eq (box27686_29_gram2006_run32_eq)

def box27686_29_gram2006 : Tree 12 := .close 38 0x826186b996b898b6967561758671762198406175762184a07653635261529571a0515031974084938273527380739753914352a1537195414031213043a732a787a3637275a154a1a471a371
private theorem box27686_29_gram2006_checked : box27686_29_gram2006.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2002_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2006_run (by decide +kernel)

def box27686_29_gram2002 : Tree 12 := .split 9 0x765391436372327032a7a072a37153717031 1 10 (113703201419464) box27686_29_gram2003 box27686_29_gram2006
private theorem box27686_29_gram2002_checked : box27686_29_gram2002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1996_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2002_run box27686_29_gram2002_left_eq box27686_29_gram2002_right_eq box27686_29_gram2003_checked box27686_29_gram2006_checked

def box27686_29_gram1996 : Tree 12 := .split 6 0x43a7507375a1a471a3717031 3 7 (97735383607242) box27686_29_gram1997 box27686_29_gram2002
private theorem box27686_29_gram1996_checked : box27686_29_gram1996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1995_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1996_run box27686_29_gram1996_left_eq box27686_29_gram1996_right_eq box27686_29_gram1997_checked box27686_29_gram2002_checked

private def box27686_29_gram2007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1995_right.bind (run row27686Orientation.signs 4 0x507375a184715471))).map Grid.toRows)
private def box27686_29_gram2007_run0 : Option (Grid 12) := box27686_29_gram2007_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2007_run0_eq : (box27686_29_gram1995_right.bind (run row27686Orientation.signs 4 0x507375a184715471)) = box27686_29_gram2007_run0 := by decide +kernel

private theorem box27686_29_gram2007_run : box27686_29_gram1995_right.bind (run row27686Orientation.signs 4 0x507375a184715471) = box27686_29_gram2007_run0 :=
  box27686_29_gram2007_run0_eq

private def box27686_29_gram2007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2007_run0 0 0 3 7 (97735383607242) false).map Grid.toRows)
private def box27686_29_gram2007_left : Option (Grid 12) := box27686_29_gram2007_leftRows.map Grid.ofRows
private theorem box27686_29_gram2007_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2007_run0 0 0 3 7 (97735383607242) false = box27686_29_gram2007_left := by decide +kernel

private def box27686_29_gram2007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2007_run0 0 0 3 7 (97735383607242) true).map Grid.toRows)
private def box27686_29_gram2007_right : Option (Grid 12) := box27686_29_gram2007_rightRows.map Grid.ofRows
private theorem box27686_29_gram2007_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2007_run0 0 0 3 7 (97735383607242) true = box27686_29_gram2007_right := by decide +kernel

private def box27686_29_gram2008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2007_left.bind (run row27686Orientation.signs 11 0x6372217376536372327032a7a073a072a37153717031))).map Grid.toRows)
private def box27686_29_gram2008_run0 : Option (Grid 12) := box27686_29_gram2008_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2008_run0_eq : (box27686_29_gram2007_left.bind (run row27686Orientation.signs 11 0x6372217376536372327032a7a073a072a37153717031)) = box27686_29_gram2008_run0 := by decide +kernel

private theorem box27686_29_gram2008_run : box27686_29_gram2007_left.bind (run row27686Orientation.signs 11 0x6372217376536372327032a7a073a072a37153717031) = box27686_29_gram2008_run0 :=
  box27686_29_gram2008_run0_eq

private def box27686_29_gram2008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2008_run0 0 0 1 10 (113703201419464) false).map Grid.toRows)
private def box27686_29_gram2008_left : Option (Grid 12) := box27686_29_gram2008_leftRows.map Grid.ofRows
private theorem box27686_29_gram2008_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2008_run0 0 0 1 10 (113703201419464) false = box27686_29_gram2008_left := by decide +kernel

private def box27686_29_gram2008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2008_run0 0 0 1 10 (113703201419464) true).map Grid.toRows)
private def box27686_29_gram2008_right : Option (Grid 12) := box27686_29_gram2008_rightRows.map Grid.ofRows
private theorem box27686_29_gram2008_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2008_run0 0 0 1 10 (113703201419464) true = box27686_29_gram2008_right := by decide +kernel

private def box27686_29_gram2009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2008_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6617596718671762186b996b896756175867176219840974061758173975340519541762184a061a5827380735073a6537653914363525371405143a787a35273a07375a154a150a1a471a371))).map Grid.toRows)
private def box27686_29_gram2009_run0 : Option (Grid 12) := box27686_29_gram2009_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2009_run0_eq : (box27686_29_gram2008_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6617596718671762186b996b896756175867176219840974061758173975340519541762184a061a5827380735073a6537653914363525371405143a787a35273a07375a154a150a1a471a371)) = box27686_29_gram2009_run0 := by decide +kernel

private def box27686_29_gram2009_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2009_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b6617596718671762186b996b8))).map Grid.toRows)
private def box27686_29_gram2009_run32 : Option (Grid 12) := box27686_29_gram2009_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2009_run32_eq : (box27686_29_gram2009_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b6617596718671762186b996b8)) = box27686_29_gram2009_run32 := by decide +kernel

private theorem box27686_29_gram2009_run : box27686_29_gram2008_left.bind (run row27686Orientation.signs 42 0x826186b996b898b6617596718671762186b996b896756175867176219840974061758173975340519541762184a061a5827380735073a6537653914363525371405143a787a35273a07375a154a150a1a471a371) = box27686_29_gram2009_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x826186b996b898b6617596718671762186b996b896756175867176219840974061758173975340519541762184a061a5827380735073a6537653914363525371405143a787a35273a07375a154a150a1a471a371 box27686_29_gram2009_run0_eq (box27686_29_gram2009_run32_eq)

def box27686_29_gram2009 : Tree 12 := .close 42 0x826186b996b898b6617596718671762186b996b896756175867176219840974061758173975340519541762184a061a5827380735073a6537653914363525371405143a787a35273a07375a154a150a1a471a371
private theorem box27686_29_gram2009_checked : box27686_29_gram2009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2008_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2009_run (by decide +kernel)

private def box27686_29_gram2010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2008_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762198409740213021a76175a27381738073975387a1405195415031762184a032a081738073765391436352615287a152a153714051213043a732a721a787a3a2735273a07375a154a150a1a471a371))).map Grid.toRows)
private def box27686_29_gram2010_run0 : Option (Grid 12) := box27686_29_gram2010_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2010_run0_eq : (box27686_29_gram2008_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762198409740213021a76175a27381738073975387a1405195415031762184a032a081738073765391436352615287a152a153714051213043a732a721a787a3a2735273a07375a154a150a1a471a371)) = box27686_29_gram2010_run0 := by decide +kernel

private def box27686_29_gram2010_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2010_run0.bind (run row27686Orientation.signs 13 0x86b996b898b696758671762198409740213021a76175a2738173))).map Grid.toRows)
private def box27686_29_gram2010_run32 : Option (Grid 12) := box27686_29_gram2010_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2010_run32_eq : (box27686_29_gram2010_run0.bind (run row27686Orientation.signs 13 0x86b996b898b696758671762198409740213021a76175a2738173)) = box27686_29_gram2010_run32 := by decide +kernel

private theorem box27686_29_gram2010_run : box27686_29_gram2008_right.bind (run row27686Orientation.signs 45 0x86b996b898b696758671762198409740213021a76175a27381738073975387a1405195415031762184a032a081738073765391436352615287a152a153714051213043a732a721a787a3a2735273a07375a154a150a1a471a371) = box27686_29_gram2010_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x86b996b898b696758671762198409740213021a76175a27381738073975387a1405195415031762184a032a081738073765391436352615287a152a153714051213043a732a721a787a3a2735273a07375a154a150a1a471a371 box27686_29_gram2010_run0_eq (box27686_29_gram2010_run32_eq)

def box27686_29_gram2010 : Tree 12 := .close 45 0x86b996b898b696758671762198409740213021a76175a27381738073975387a1405195415031762184a032a081738073765391436352615287a152a153714051213043a732a721a787a3a2735273a07375a154a150a1a471a371
private theorem box27686_29_gram2010_checked : box27686_29_gram2010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2008_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2010_run (by decide +kernel)

def box27686_29_gram2008 : Tree 12 := .split 11 0x6372217376536372327032a7a073a072a37153717031 1 10 (113703201419464) box27686_29_gram2009 box27686_29_gram2010
private theorem box27686_29_gram2008_checked : box27686_29_gram2008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2007_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2008_run box27686_29_gram2008_left_eq box27686_29_gram2008_right_eq box27686_29_gram2009_checked box27686_29_gram2010_checked

private def box27686_29_gram2011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2007_right.bind (run row27686Orientation.signs 18 0x632060216152405121305273807350a15031327032a787a35073a0726072a37153717031))).map Grid.toRows)
private def box27686_29_gram2011_run0 : Option (Grid 12) := box27686_29_gram2011_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2011_run0_eq : (box27686_29_gram2007_right.bind (run row27686Orientation.signs 18 0x632060216152405121305273807350a15031327032a787a35073a0726072a37153717031)) = box27686_29_gram2011_run0 := by decide +kernel

private theorem box27686_29_gram2011_run : box27686_29_gram2007_right.bind (run row27686Orientation.signs 18 0x632060216152405121305273807350a15031327032a787a35073a0726072a37153717031) = box27686_29_gram2011_run0 :=
  box27686_29_gram2011_run0_eq

private def box27686_29_gram2011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2011_run0 0 0 1 10 (113703201419464) false).map Grid.toRows)
private def box27686_29_gram2011_left : Option (Grid 12) := box27686_29_gram2011_leftRows.map Grid.ofRows
private theorem box27686_29_gram2011_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2011_run0 0 0 1 10 (113703201419464) false = box27686_29_gram2011_left := by decide +kernel

private def box27686_29_gram2011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2011_run0 0 0 1 10 (113703201419464) true).map Grid.toRows)
private def box27686_29_gram2011_right : Option (Grid 12) := box27686_29_gram2011_rightRows.map Grid.ofRows
private theorem box27686_29_gram2011_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2011_run0 0 0 1 10 (113703201419464) true = box27686_29_gram2011_right := by decide +kernel

private def box27686_29_gram2012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2011_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6967561758273975386719541762198409740617581738073914353714051762184a043a721a761a587a3a273a073a6537653635275a154a152a150a1a471a371))).map Grid.toRows)
private def box27686_29_gram2012_run0 : Option (Grid 12) := box27686_29_gram2012_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2012_run0_eq : (box27686_29_gram2011_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6967561758273975386719541762198409740617581738073914353714051762184a043a721a761a587a3a273a073a6537653635275a154a152a150a1a471a371)) = box27686_29_gram2012_run0 := by decide +kernel

private def box27686_29_gram2012_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2012_run0.bind (run row27686Orientation.signs 6 0x81628132826186b996b898b6))).map Grid.toRows)
private def box27686_29_gram2012_run32 : Option (Grid 12) := box27686_29_gram2012_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2012_run32_eq : (box27686_29_gram2012_run0.bind (run row27686Orientation.signs 6 0x81628132826186b996b898b6)) = box27686_29_gram2012_run32 := by decide +kernel

private theorem box27686_29_gram2012_run : box27686_29_gram2011_left.bind (run row27686Orientation.signs 38 0x81628132826186b996b898b6967561758273975386719541762198409740617581738073914353714051762184a043a721a761a587a3a273a073a6537653635275a154a152a150a1a471a371) = box27686_29_gram2012_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x81628132826186b996b898b6967561758273975386719541762198409740617581738073914353714051762184a043a721a761a587a3a273a073a6537653635275a154a152a150a1a471a371 box27686_29_gram2012_run0_eq (box27686_29_gram2012_run32_eq)

def box27686_29_gram2012 : Tree 12 := .close 38 0x81628132826186b996b898b6967561758273975386719541762198409740617581738073914353714051762184a043a721a761a587a3a273a073a6537653635275a154a152a150a1a471a371
private theorem box27686_29_gram2012_checked : box27686_29_gram2012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2011_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2012_run (by decide +kernel)

private def box27686_29_gram2013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2011_right.bind (run row27686Orientation.signs 32 0xa382a27182612130321086b996b821a798b696758675617585738173975387a1a271954185418621762184a082a0984097402130321021a761a581738073a65376539143635252a15371a271405184a032a0213043a732a721a787a3a2735273a073807387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_29_gram2013_run0 : Option (Grid 12) := box27686_29_gram2013_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2013_run0_eq : (box27686_29_gram2011_right.bind (run row27686Orientation.signs 32 0xa382a27182612130321086b996b821a798b696758675617585738173975387a1a271954185418621762184a082a0984097402130321021a761a581738073a65376539143635252a15371a271405184a032a0213043a732a721a787a3a2735273a073807387a175a154a150a1a471a371)) = box27686_29_gram2013_run0 := by decide +kernel

private def box27686_29_gram2013_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2013_run0.bind (run row27686Orientation.signs 24 0xa382a27182612130321086b996b821a798b696758675617585738173975387a1a271954185418621762184a082a09840))).map Grid.toRows)
private def box27686_29_gram2013_run32 : Option (Grid 12) := box27686_29_gram2013_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2013_run32_eq : (box27686_29_gram2013_run0.bind (run row27686Orientation.signs 24 0xa382a27182612130321086b996b821a798b696758675617585738173975387a1a271954185418621762184a082a09840)) = box27686_29_gram2013_run32 := by decide +kernel

private theorem box27686_29_gram2013_run : box27686_29_gram2011_right.bind (run row27686Orientation.signs 56 0xa382a27182612130321086b996b821a798b696758675617585738173975387a1a271954185418621762184a082a0984097402130321021a761a581738073a65376539143635252a15371a271405184a032a0213043a732a721a787a3a2735273a073807387a175a154a150a1a471a371) = box27686_29_gram2013_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xa382a27182612130321086b996b821a798b696758675617585738173975387a1a271954185418621762184a082a0984097402130321021a761a581738073a65376539143635252a15371a271405184a032a0213043a732a721a787a3a2735273a073807387a175a154a150a1a471a371 box27686_29_gram2013_run0_eq (box27686_29_gram2013_run32_eq)

def box27686_29_gram2013 : Tree 12 := .close 56 0xa382a27182612130321086b996b821a798b696758675617585738173975387a1a271954185418621762184a082a0984097402130321021a761a581738073a65376539143635252a15371a271405184a032a0213043a732a721a787a3a2735273a073807387a175a154a150a1a471a371
private theorem box27686_29_gram2013_checked : box27686_29_gram2013.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2011_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2013_run (by decide +kernel)

def box27686_29_gram2011 : Tree 12 := .split 18 0x632060216152405121305273807350a15031327032a787a35073a0726072a37153717031 1 10 (113703201419464) box27686_29_gram2012 box27686_29_gram2013
private theorem box27686_29_gram2011_checked : box27686_29_gram2011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2007_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2011_run box27686_29_gram2011_left_eq box27686_29_gram2011_right_eq box27686_29_gram2012_checked box27686_29_gram2013_checked

def box27686_29_gram2007 : Tree 12 := .split 4 0x507375a184715471 3 7 (97735383607242) box27686_29_gram2008 box27686_29_gram2011
private theorem box27686_29_gram2007_checked : box27686_29_gram2007.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1995_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2007_run box27686_29_gram2007_left_eq box27686_29_gram2007_right_eq box27686_29_gram2008_checked box27686_29_gram2011_checked

def box27686_29_gram1995 : Tree 12 := .split 1 0x54a1 1 7 (-40357871039510) box27686_29_gram1996 box27686_29_gram2007
theorem box27686_29_gram1995_checked : box27686_29_gram1995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1971_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1995_run box27686_29_gram1995_left_eq box27686_29_gram1995_right_eq box27686_29_gram1996_checked box27686_29_gram2007_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
