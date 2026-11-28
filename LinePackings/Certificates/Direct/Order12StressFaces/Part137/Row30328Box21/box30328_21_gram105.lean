module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_21_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram81_right.bind (run row30328Orientation.signs 2 0x65a7ba75))).map Grid.toRows)
private def box30328_21_gram105_run0 : Option (Grid 12) := box30328_21_gram105_run0Rows.map Grid.ofRows
private theorem box30328_21_gram105_run0_eq : (box30328_21_gram81_right.bind (run row30328Orientation.signs 2 0x65a7ba75)) = box30328_21_gram105_run0 := by decide +kernel

private theorem box30328_21_gram105_run : box30328_21_gram81_right.bind (run row30328Orientation.signs 2 0x65a7ba75) = box30328_21_gram105_run0 :=
  box30328_21_gram105_run0_eq

private def box30328_21_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram105_run0 0 0 0 5 (93538505663265) false).map Grid.toRows)
private def box30328_21_gram105_left : Option (Grid 12) := box30328_21_gram105_leftRows.map Grid.ofRows
private theorem box30328_21_gram105_left_eq : splitChild? row30328Orientation.signs box30328_21_gram105_run0 0 0 0 5 (93538505663265) false = box30328_21_gram105_left := by decide +kernel

private def box30328_21_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram105_run0 0 0 0 5 (93538505663265) true).map Grid.toRows)
private def box30328_21_gram105_right : Option (Grid 12) := box30328_21_gram105_rightRows.map Grid.ofRows
private theorem box30328_21_gram105_right_eq : splitChild? row30328Orientation.signs box30328_21_gram105_run0 0 0 0 5 (93538505663265) true = box30328_21_gram105_right := by decide +kernel

private def box30328_21_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram105_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_21_gram106_run0 : Option (Grid 12) := box30328_21_gram106_run0Rows.map Grid.ofRows
private theorem box30328_21_gram106_run0_eq : (box30328_21_gram105_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_21_gram106_run0 := by decide +kernel

private theorem box30328_21_gram106_run : box30328_21_gram105_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_21_gram106_run0 :=
  box30328_21_gram106_run0_eq

private def box30328_21_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram106_run0 0 0 0 7 (139263774643868) false).map Grid.toRows)
private def box30328_21_gram106_left : Option (Grid 12) := box30328_21_gram106_leftRows.map Grid.ofRows
private theorem box30328_21_gram106_left_eq : splitChild? row30328Orientation.signs box30328_21_gram106_run0 0 0 0 7 (139263774643868) false = box30328_21_gram106_left := by decide +kernel

private def box30328_21_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram106_run0 0 0 0 7 (139263774643868) true).map Grid.toRows)
private def box30328_21_gram106_right : Option (Grid 12) := box30328_21_gram106_rightRows.map Grid.ofRows
private theorem box30328_21_gram106_right_eq : splitChild? row30328Orientation.signs box30328_21_gram106_run0 0 0 0 7 (139263774643868) true = box30328_21_gram106_right := by decide +kernel

private def box30328_21_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram106_left.bind (run row30328Orientation.signs 14 0x53a7a372a07272a03270a07272a0a07272a0a07272a0a07272a0a072))).map Grid.toRows)
private def box30328_21_gram107_run0 : Option (Grid 12) := box30328_21_gram107_run0Rows.map Grid.ofRows
private theorem box30328_21_gram107_run0_eq : (box30328_21_gram106_left.bind (run row30328Orientation.signs 14 0x53a7a372a07272a03270a07272a0a07272a0a07272a0a07272a0a072)) = box30328_21_gram107_run0 := by decide +kernel

private theorem box30328_21_gram107_run : box30328_21_gram106_left.bind (run row30328Orientation.signs 14 0x53a7a372a07272a03270a07272a0a07272a0a07272a0a07272a0a072) = box30328_21_gram107_run0 :=
  box30328_21_gram107_run0_eq

private def box30328_21_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram107_run0 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram107_left : Option (Grid 12) := box30328_21_gram107_leftRows.map Grid.ofRows
private theorem box30328_21_gram107_left_eq : splitChild? row30328Orientation.signs box30328_21_gram107_run0 0 0 5 7 (-144809477712410) false = box30328_21_gram107_left := by decide +kernel

private def box30328_21_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram107_run0 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram107_right : Option (Grid 12) := box30328_21_gram107_rightRows.map Grid.ofRows
private theorem box30328_21_gram107_right_eq : splitChild? row30328Orientation.signs box30328_21_gram107_run0 0 0 5 7 (-144809477712410) true = box30328_21_gram107_right := by decide +kernel

private def box30328_21_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram107_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_21_gram108_run0 : Option (Grid 12) := box30328_21_gram108_run0Rows.map Grid.ofRows
private theorem box30328_21_gram108_run0_eq : (box30328_21_gram107_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_21_gram108_run0 := by decide +kernel

private theorem box30328_21_gram108_run : box30328_21_gram107_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_21_gram108_run0 :=
  box30328_21_gram108_run0_eq

private def box30328_21_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram108_run0 0 0 0 5 (82107188418114) false).map Grid.toRows)
private def box30328_21_gram108_left : Option (Grid 12) := box30328_21_gram108_leftRows.map Grid.ofRows
private theorem box30328_21_gram108_left_eq : splitChild? row30328Orientation.signs box30328_21_gram108_run0 0 0 0 5 (82107188418114) false = box30328_21_gram108_left := by decide +kernel

private def box30328_21_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram108_run0 0 0 0 5 (82107188418114) true).map Grid.toRows)
private def box30328_21_gram108_right : Option (Grid 12) := box30328_21_gram108_rightRows.map Grid.ofRows
private theorem box30328_21_gram108_right_eq : splitChild? row30328Orientation.signs box30328_21_gram108_run0 0 0 0 5 (82107188418114) true = box30328_21_gram108_right := by decide +kernel

private def box30328_21_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram108_left.bind (run row30328Orientation.signs 4 0x71a5a1b7712071a5))).map Grid.toRows)
private def box30328_21_gram109_run0 : Option (Grid 12) := box30328_21_gram109_run0Rows.map Grid.ofRows
private theorem box30328_21_gram109_run0_eq : (box30328_21_gram108_left.bind (run row30328Orientation.signs 4 0x71a5a1b7712071a5)) = box30328_21_gram109_run0 := by decide +kernel

private theorem box30328_21_gram109_run : box30328_21_gram108_left.bind (run row30328Orientation.signs 4 0x71a5a1b7712071a5) = box30328_21_gram109_run0 :=
  box30328_21_gram109_run0_eq

private def box30328_21_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram109_run0 0 0 0 7 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram109_left : Option (Grid 12) := box30328_21_gram109_leftRows.map Grid.ofRows
private theorem box30328_21_gram109_left_eq : splitChild? row30328Orientation.signs box30328_21_gram109_run0 0 0 0 7 (127832457398717) false = box30328_21_gram109_left := by decide +kernel

private def box30328_21_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram109_run0 0 0 0 7 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram109_right : Option (Grid 12) := box30328_21_gram109_rightRows.map Grid.ofRows
private theorem box30328_21_gram109_right_eq : splitChild? row30328Orientation.signs box30328_21_gram109_run0 0 0 0 7 (127832457398717) true = box30328_21_gram109_right := by decide +kernel

private def box30328_21_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram109_left.bind (run row30328Orientation.signs 3 0x217072507210))).map Grid.toRows)
private def box30328_21_gram110_run0 : Option (Grid 12) := box30328_21_gram110_run0Rows.map Grid.ofRows
private theorem box30328_21_gram110_run0_eq : (box30328_21_gram109_left.bind (run row30328Orientation.signs 3 0x217072507210)) = box30328_21_gram110_run0 := by decide +kernel

private theorem box30328_21_gram110_run : box30328_21_gram109_left.bind (run row30328Orientation.signs 3 0x217072507210) = box30328_21_gram110_run0 :=
  box30328_21_gram110_run0_eq

def box30328_21_gram110 : Tree 12 := .close 3 0x217072507210
private theorem box30328_21_gram110_checked : box30328_21_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram109_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram110_run (by decide +kernel)

private def box30328_21_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram109_right.bind (run row30328Orientation.signs 5 0x70a5a075a073a0727230))).map Grid.toRows)
private def box30328_21_gram111_run0 : Option (Grid 12) := box30328_21_gram111_run0Rows.map Grid.ofRows
private theorem box30328_21_gram111_run0_eq : (box30328_21_gram109_right.bind (run row30328Orientation.signs 5 0x70a5a075a073a0727230)) = box30328_21_gram111_run0 := by decide +kernel

private theorem box30328_21_gram111_run : box30328_21_gram109_right.bind (run row30328Orientation.signs 5 0x70a5a075a073a0727230) = box30328_21_gram111_run0 :=
  box30328_21_gram111_run0_eq

def box30328_21_gram111 : Tree 12 := .close 5 0x70a5a075a073a0727230
private theorem box30328_21_gram111_checked : box30328_21_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram109_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram111_run (by decide +kernel)

def box30328_21_gram109 : Tree 12 := .split 4 0x71a5a1b7712071a5 0 7 (127832457398717) box30328_21_gram110 box30328_21_gram111
private theorem box30328_21_gram109_checked : box30328_21_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram108_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram109_run box30328_21_gram109_left_eq box30328_21_gram109_right_eq box30328_21_gram110_checked box30328_21_gram111_checked

private def box30328_21_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram108_right.bind (run row30328Orientation.signs 4 0x71a5a1b7712071a5))).map Grid.toRows)
private def box30328_21_gram112_run0 : Option (Grid 12) := box30328_21_gram112_run0Rows.map Grid.ofRows
private theorem box30328_21_gram112_run0_eq : (box30328_21_gram108_right.bind (run row30328Orientation.signs 4 0x71a5a1b7712071a5)) = box30328_21_gram112_run0 := by decide +kernel

private theorem box30328_21_gram112_run : box30328_21_gram108_right.bind (run row30328Orientation.signs 4 0x71a5a1b7712071a5) = box30328_21_gram112_run0 :=
  box30328_21_gram112_run0_eq

private def box30328_21_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram112_run0 0 0 0 7 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram112_left : Option (Grid 12) := box30328_21_gram112_leftRows.map Grid.ofRows
private theorem box30328_21_gram112_left_eq : splitChild? row30328Orientation.signs box30328_21_gram112_run0 0 0 0 7 (127832457398717) false = box30328_21_gram112_left := by decide +kernel

private def box30328_21_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram112_run0 0 0 0 7 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram112_right : Option (Grid 12) := box30328_21_gram112_rightRows.map Grid.ofRows
private theorem box30328_21_gram112_right_eq : splitChild? row30328Orientation.signs box30328_21_gram112_run0 0 0 0 7 (127832457398717) true = box30328_21_gram112_right := by decide +kernel

private def box30328_21_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram112_left.bind (run row30328Orientation.signs 3 0x217072507210))).map Grid.toRows)
private def box30328_21_gram113_run0 : Option (Grid 12) := box30328_21_gram113_run0Rows.map Grid.ofRows
private theorem box30328_21_gram113_run0_eq : (box30328_21_gram112_left.bind (run row30328Orientation.signs 3 0x217072507210)) = box30328_21_gram113_run0 := by decide +kernel

private theorem box30328_21_gram113_run : box30328_21_gram112_left.bind (run row30328Orientation.signs 3 0x217072507210) = box30328_21_gram113_run0 :=
  box30328_21_gram113_run0_eq

def box30328_21_gram113 : Tree 12 := .close 3 0x217072507210
private theorem box30328_21_gram113_checked : box30328_21_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram112_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram113_run (by decide +kernel)

private def box30328_21_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram112_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230))).map Grid.toRows)
private def box30328_21_gram114_run0 : Option (Grid 12) := box30328_21_gram114_run0Rows.map Grid.ofRows
private theorem box30328_21_gram114_run0_eq : (box30328_21_gram112_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230)) = box30328_21_gram114_run0 := by decide +kernel

private theorem box30328_21_gram114_run : box30328_21_gram112_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230) = box30328_21_gram114_run0 :=
  box30328_21_gram114_run0_eq

def box30328_21_gram114 : Tree 12 := .close 6 0x70a5a075a073a07272507230
private theorem box30328_21_gram114_checked : box30328_21_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram112_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram114_run (by decide +kernel)

def box30328_21_gram112 : Tree 12 := .split 4 0x71a5a1b7712071a5 0 7 (127832457398717) box30328_21_gram113 box30328_21_gram114
private theorem box30328_21_gram112_checked : box30328_21_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram108_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram112_run box30328_21_gram112_left_eq box30328_21_gram112_right_eq box30328_21_gram113_checked box30328_21_gram114_checked

def box30328_21_gram108 : Tree 12 := .split 2 0xa1b5ba75 0 5 (82107188418114) box30328_21_gram109 box30328_21_gram112
private theorem box30328_21_gram108_checked : box30328_21_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram107_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram108_run box30328_21_gram108_left_eq box30328_21_gram108_right_eq box30328_21_gram109_checked box30328_21_gram112_checked

private def box30328_21_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram107_right.bind (run row30328Orientation.signs 11 0xb0a5b075b073a0b7b3a7b3a5b0a5ba75a07272a05320))).map Grid.toRows)
private def box30328_21_gram115_run0 : Option (Grid 12) := box30328_21_gram115_run0Rows.map Grid.ofRows
private theorem box30328_21_gram115_run0_eq : (box30328_21_gram107_right.bind (run row30328Orientation.signs 11 0xb0a5b075b073a0b7b3a7b3a5b0a5ba75a07272a05320)) = box30328_21_gram115_run0 := by decide +kernel

private theorem box30328_21_gram115_run : box30328_21_gram107_right.bind (run row30328Orientation.signs 11 0xb0a5b075b073a0b7b3a7b3a5b0a5ba75a07272a05320) = box30328_21_gram115_run0 :=
  box30328_21_gram115_run0_eq

def box30328_21_gram115 : Tree 12 := .close 11 0xb0a5b075b073a0b7b3a7b3a5b0a5ba75a07272a05320
private theorem box30328_21_gram115_checked : box30328_21_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram107_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram115_run (by decide +kernel)

def box30328_21_gram107 : Tree 12 := .split 14 0x53a7a372a07272a03270a07272a0a07272a0a07272a0a07272a0a072 5 7 (-144809477712410) box30328_21_gram108 box30328_21_gram115
private theorem box30328_21_gram107_checked : box30328_21_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram106_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram107_run box30328_21_gram107_left_eq box30328_21_gram107_right_eq box30328_21_gram108_checked box30328_21_gram115_checked

private def box30328_21_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram106_right.bind (run row30328Orientation.signs 32 0x63b8b3a560738053a372a072607272a03270865076206520532063b853b7b3a560738053a372a072607272a06370327086506520532063b853b7b3a5607380536572a372a072607272a0327086506520532063b853b7b3a560738053a372a072607272a032708650532063b853b7b3a58053a372a072607272a032708650532053b7b3a580536572a372a072607272a03270532053b7b3a5a372a07272a032705320a07272a0327053a7a372a07272a0a07272a06372a07272a6a073a67232707230))).map Grid.toRows)
private def box30328_21_gram116_run0 : Option (Grid 12) := box30328_21_gram116_run0Rows.map Grid.ofRows
private theorem box30328_21_gram116_run0_eq : (box30328_21_gram106_right.bind (run row30328Orientation.signs 32 0x63b8b3a560738053a372a072607272a03270865076206520532063b853b7b3a560738053a372a072607272a06370327086506520532063b853b7b3a5607380536572a372a072607272a0327086506520532063b853b7b3a560738053a372a072607272a032708650532063b853b7b3a58053a372a072607272a032708650532053b7b3a580536572a372a072607272a03270532053b7b3a5a372a07272a032705320a07272a0327053a7a372a07272a0a07272a06372a07272a6a073a67232707230)) = box30328_21_gram116_run0 := by decide +kernel

private def box30328_21_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram116_run0.bind (run row30328Orientation.signs 32 0x63b8b3a560738053a372a072607272a03270865076206520532063b853b7b3a560738053a372a072607272a06370327086506520532063b853b7b3a5607380536572a372a072607272a0327086506520532063b853b7b3a560738053a372a072607272a032708650532063b853b7b3a58053a372a072607272a032708650532053b7))).map Grid.toRows)
private def box30328_21_gram116_run32 : Option (Grid 12) := box30328_21_gram116_run32Rows.map Grid.ofRows
private theorem box30328_21_gram116_run32_eq : (box30328_21_gram116_run0.bind (run row30328Orientation.signs 32 0x63b8b3a560738053a372a072607272a03270865076206520532063b853b7b3a560738053a372a072607272a06370327086506520532063b853b7b3a5607380536572a372a072607272a0327086506520532063b853b7b3a560738053a372a072607272a032708650532063b853b7b3a58053a372a072607272a032708650532053b7)) = box30328_21_gram116_run32 := by decide +kernel

private def box30328_21_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram116_run32.bind (run row30328Orientation.signs 32 0x63b8b3a560738053a372a072607272a03270865076206520532063b853b7b3a560738053a372a072607272a06370327086506520532063b853b7b3a5607380536572))).map Grid.toRows)
private def box30328_21_gram116_run64 : Option (Grid 12) := box30328_21_gram116_run64Rows.map Grid.ofRows
private theorem box30328_21_gram116_run64_eq : (box30328_21_gram116_run32.bind (run row30328Orientation.signs 32 0x63b8b3a560738053a372a072607272a03270865076206520532063b853b7b3a560738053a372a072607272a06370327086506520532063b853b7b3a5607380536572)) = box30328_21_gram116_run64 := by decide +kernel

private def box30328_21_gram116_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram116_run64.bind (run row30328Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30328_21_gram116_run96 : Option (Grid 12) := box30328_21_gram116_run96Rows.map Grid.ofRows
private theorem box30328_21_gram116_run96_eq : (box30328_21_gram116_run64.bind (run row30328Orientation.signs 1 0x63b8)) = box30328_21_gram116_run96 := by decide +kernel

private theorem box30328_21_gram116_run : box30328_21_gram106_right.bind (run row30328Orientation.signs 97 0x63b8b3a560738053a372a072607272a03270865076206520532063b853b7b3a560738053a372a072607272a06370327086506520532063b853b7b3a5607380536572a372a072607272a0327086506520532063b853b7b3a560738053a372a072607272a032708650532063b853b7b3a58053a372a072607272a032708650532053b7b3a580536572a372a072607272a03270532053b7b3a5a372a07272a032705320a07272a0327053a7a372a07272a0a07272a06372a07272a6a073a67232707230) = box30328_21_gram116_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0x63b8b3a560738053a372a072607272a03270865076206520532063b853b7b3a560738053a372a072607272a06370327086506520532063b853b7b3a5607380536572a372a072607272a0327086506520532063b853b7b3a560738053a372a072607272a032708650532063b853b7b3a58053a372a072607272a032708650532053b7b3a580536572a372a072607272a03270532053b7b3a5a372a07272a032705320a07272a0327053a7a372a07272a0a07272a06372a07272a6a073a67232707230 box30328_21_gram116_run0_eq (run_from_eq row30328Orientation.signs 32 33 0x63b8b3a560738053a372a072607272a03270865076206520532063b853b7b3a560738053a372a072607272a06370327086506520532063b853b7b3a5607380536572a372a072607272a0327086506520532063b853b7b3a560738053a372a072607272a032708650532063b853b7b3a58053a372a072607272a032708650532053b7 box30328_21_gram116_run32_eq (run_from_eq row30328Orientation.signs 32 1 0x63b8b3a560738053a372a072607272a03270865076206520532063b853b7b3a560738053a372a072607272a06370327086506520532063b853b7b3a5607380536572 box30328_21_gram116_run64_eq (box30328_21_gram116_run96_eq)))

private def box30328_21_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram116_run96 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram116_left : Option (Grid 12) := box30328_21_gram116_leftRows.map Grid.ofRows
private theorem box30328_21_gram116_left_eq : splitChild? row30328Orientation.signs box30328_21_gram116_run96 0 0 5 7 (-144809477712410) false = box30328_21_gram116_left := by decide +kernel

private def box30328_21_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram116_run96 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram116_right : Option (Grid 12) := box30328_21_gram116_rightRows.map Grid.ofRows
private theorem box30328_21_gram116_right_eq : splitChild? row30328Orientation.signs box30328_21_gram116_run96 0 0 5 7 (-144809477712410) true = box30328_21_gram116_right := by decide +kernel

private def box30328_21_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram116_left.bind (run row30328Orientation.signs 31 0x6075658370636372607232707260762065205320321063b853b73176b3a571a5ba756073a37261726072a13272a063708650762065205320712061203120))).map Grid.toRows)
private def box30328_21_gram117_run0 : Option (Grid 12) := box30328_21_gram117_run0Rows.map Grid.ofRows
private theorem box30328_21_gram117_run0_eq : (box30328_21_gram116_left.bind (run row30328Orientation.signs 31 0x6075658370636372607232707260762065205320321063b853b73176b3a571a5ba756073a37261726072a13272a063708650762065205320712061203120)) = box30328_21_gram117_run0 := by decide +kernel

private theorem box30328_21_gram117_run : box30328_21_gram116_left.bind (run row30328Orientation.signs 31 0x6075658370636372607232707260762065205320321063b853b73176b3a571a5ba756073a37261726072a13272a063708650762065205320712061203120) = box30328_21_gram117_run0 :=
  box30328_21_gram117_run0_eq

def box30328_21_gram117 : Tree 12 := .close 31 0x6075658370636372607232707260762065205320321063b853b73176b3a571a5ba756073a37261726072a13272a063708650762065205320712061203120
private theorem box30328_21_gram117_checked : box30328_21_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram116_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram117_run (by decide +kernel)

private def box30328_21_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram116_right.bind (run row30328Orientation.signs 19 0x653065205320321063b853b731b7b3a7b3a571a5ba756375607565736072a132762071203120))).map Grid.toRows)
private def box30328_21_gram118_run0 : Option (Grid 12) := box30328_21_gram118_run0Rows.map Grid.ofRows
private theorem box30328_21_gram118_run0_eq : (box30328_21_gram116_right.bind (run row30328Orientation.signs 19 0x653065205320321063b853b731b7b3a7b3a571a5ba756375607565736072a132762071203120)) = box30328_21_gram118_run0 := by decide +kernel

private theorem box30328_21_gram118_run : box30328_21_gram116_right.bind (run row30328Orientation.signs 19 0x653065205320321063b853b731b7b3a7b3a571a5ba756375607565736072a132762071203120) = box30328_21_gram118_run0 :=
  box30328_21_gram118_run0_eq

def box30328_21_gram118 : Tree 12 := .close 19 0x653065205320321063b853b731b7b3a7b3a571a5ba756375607565736072a132762071203120
private theorem box30328_21_gram118_checked : box30328_21_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram116_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram118_run (by decide +kernel)

def box30328_21_gram116 : Tree 12 := .split 97 0x63b8b3a560738053a372a072607272a03270865076206520532063b853b7b3a560738053a372a072607272a06370327086506520532063b853b7b3a5607380536572a372a072607272a0327086506520532063b853b7b3a560738053a372a072607272a032708650532063b853b7b3a58053a372a072607272a032708650532053b7b3a580536572a372a072607272a03270532053b7b3a5a372a07272a032705320a07272a0327053a7a372a07272a0a07272a06372a07272a6a073a67232707230 5 7 (-144809477712410) box30328_21_gram117 box30328_21_gram118
private theorem box30328_21_gram116_checked : box30328_21_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram106_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram116_run box30328_21_gram116_left_eq box30328_21_gram116_right_eq box30328_21_gram117_checked box30328_21_gram118_checked

def box30328_21_gram106 : Tree 12 := .split 1 0x2150 0 7 (139263774643868) box30328_21_gram107 box30328_21_gram116
private theorem box30328_21_gram106_checked : box30328_21_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram105_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram106_run box30328_21_gram106_left_eq box30328_21_gram106_right_eq box30328_21_gram107_checked box30328_21_gram116_checked

private def box30328_21_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram105_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_21_gram119_run0 : Option (Grid 12) := box30328_21_gram119_run0Rows.map Grid.ofRows
private theorem box30328_21_gram119_run0_eq : (box30328_21_gram105_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_21_gram119_run0 := by decide +kernel

private theorem box30328_21_gram119_run : box30328_21_gram105_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_21_gram119_run0 :=
  box30328_21_gram119_run0_eq

private def box30328_21_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram119_run0 0 0 0 7 (139263774643868) false).map Grid.toRows)
private def box30328_21_gram119_left : Option (Grid 12) := box30328_21_gram119_leftRows.map Grid.ofRows
private theorem box30328_21_gram119_left_eq : splitChild? row30328Orientation.signs box30328_21_gram119_run0 0 0 0 7 (139263774643868) false = box30328_21_gram119_left := by decide +kernel

private def box30328_21_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram119_run0 0 0 0 7 (139263774643868) true).map Grid.toRows)
private def box30328_21_gram119_right : Option (Grid 12) := box30328_21_gram119_rightRows.map Grid.ofRows
private theorem box30328_21_gram119_right_eq : splitChild? row30328Orientation.signs box30328_21_gram119_run0 0 0 0 7 (139263774643868) true = box30328_21_gram119_right := by decide +kernel

private def box30328_21_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram119_left.bind (run row30328Orientation.signs 13 0xa120a07272a0a07272a0a07272a0a07272a0a07272a0a0727120))).map Grid.toRows)
private def box30328_21_gram120_run0 : Option (Grid 12) := box30328_21_gram120_run0Rows.map Grid.ofRows
private theorem box30328_21_gram120_run0_eq : (box30328_21_gram119_left.bind (run row30328Orientation.signs 13 0xa120a07272a0a07272a0a07272a0a07272a0a07272a0a0727120)) = box30328_21_gram120_run0 := by decide +kernel

private theorem box30328_21_gram120_run : box30328_21_gram119_left.bind (run row30328Orientation.signs 13 0xa120a07272a0a07272a0a07272a0a07272a0a07272a0a0727120) = box30328_21_gram120_run0 :=
  box30328_21_gram120_run0_eq

private def box30328_21_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram120_run0 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram120_left : Option (Grid 12) := box30328_21_gram120_leftRows.map Grid.ofRows
private theorem box30328_21_gram120_left_eq : splitChild? row30328Orientation.signs box30328_21_gram120_run0 0 0 5 7 (-144809477712410) false = box30328_21_gram120_left := by decide +kernel

private def box30328_21_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram120_run0 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram120_right : Option (Grid 12) := box30328_21_gram120_rightRows.map Grid.ofRows
private theorem box30328_21_gram120_right_eq : splitChild? row30328Orientation.signs box30328_21_gram120_run0 0 0 5 7 (-144809477712410) true = box30328_21_gram120_right := by decide +kernel

private def box30328_21_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram120_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_21_gram121_run0 : Option (Grid 12) := box30328_21_gram121_run0Rows.map Grid.ofRows
private theorem box30328_21_gram121_run0_eq : (box30328_21_gram120_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_21_gram121_run0 := by decide +kernel

private theorem box30328_21_gram121_run : box30328_21_gram120_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_21_gram121_run0 :=
  box30328_21_gram121_run0_eq

private def box30328_21_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram121_run0 0 0 0 5 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram121_left : Option (Grid 12) := box30328_21_gram121_leftRows.map Grid.ofRows
private theorem box30328_21_gram121_left_eq : splitChild? row30328Orientation.signs box30328_21_gram121_run0 0 0 0 5 (104969822908416) false = box30328_21_gram121_left := by decide +kernel

private def box30328_21_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram121_run0 0 0 0 5 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram121_right : Option (Grid 12) := box30328_21_gram121_rightRows.map Grid.ofRows
private theorem box30328_21_gram121_right_eq : splitChild? row30328Orientation.signs box30328_21_gram121_run0 0 0 0 5 (104969822908416) true = box30328_21_gram121_right := by decide +kernel

private def box30328_21_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram121_left.bind (run row30328Orientation.signs 32 0x876286528732763272517150753082307130213053207210321063b853b782b671a5b375a175658380536372b352a1328650325031505320321053b731b7b3a580536572a37232505320b210321053b731b7b3a5b073a372325053207120321031726072b05232503120b210721053b7b3a571a5b073a3725320a1b7b3a5327053207120721053b771a5a1b7b3a7a37232707120721071a5a1b771202150))).map Grid.toRows)
private def box30328_21_gram122_run0 : Option (Grid 12) := box30328_21_gram122_run0Rows.map Grid.ofRows
private theorem box30328_21_gram122_run0_eq : (box30328_21_gram121_left.bind (run row30328Orientation.signs 32 0x876286528732763272517150753082307130213053207210321063b853b782b671a5b375a175658380536372b352a1328650325031505320321053b731b7b3a580536572a37232505320b210321053b731b7b3a5b073a372325053207120321031726072b05232503120b210721053b7b3a571a5b073a3725320a1b7b3a5327053207120721053b771a5a1b7b3a7a37232707120721071a5a1b771202150)) = box30328_21_gram122_run0 := by decide +kernel

private def box30328_21_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram122_run0.bind (run row30328Orientation.signs 32 0x876286528732763272517150753082307130213053207210321063b853b782b671a5b375a175658380536372b352a1328650325031505320321053b731b7b3a580536572a37232505320b210321053b731b7b3a5b073a372325053207120))).map Grid.toRows)
private def box30328_21_gram122_run32 : Option (Grid 12) := box30328_21_gram122_run32Rows.map Grid.ofRows
private theorem box30328_21_gram122_run32_eq : (box30328_21_gram122_run0.bind (run row30328Orientation.signs 32 0x876286528732763272517150753082307130213053207210321063b853b782b671a5b375a175658380536372b352a1328650325031505320321053b731b7b3a580536572a37232505320b210321053b731b7b3a5b073a372325053207120)) = box30328_21_gram122_run32 := by decide +kernel

private def box30328_21_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram122_run32.bind (run row30328Orientation.signs 15 0x876286528732763272517150753082307130213053207210321063b853b7))).map Grid.toRows)
private def box30328_21_gram122_run64 : Option (Grid 12) := box30328_21_gram122_run64Rows.map Grid.ofRows
private theorem box30328_21_gram122_run64_eq : (box30328_21_gram122_run32.bind (run row30328Orientation.signs 15 0x876286528732763272517150753082307130213053207210321063b853b7)) = box30328_21_gram122_run64 := by decide +kernel

private theorem box30328_21_gram122_run : box30328_21_gram121_left.bind (run row30328Orientation.signs 79 0x876286528732763272517150753082307130213053207210321063b853b782b671a5b375a175658380536372b352a1328650325031505320321053b731b7b3a580536572a37232505320b210321053b731b7b3a5b073a372325053207120321031726072b05232503120b210721053b7b3a571a5b073a3725320a1b7b3a5327053207120721053b771a5a1b7b3a7a37232707120721071a5a1b771202150) = box30328_21_gram122_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x876286528732763272517150753082307130213053207210321063b853b782b671a5b375a175658380536372b352a1328650325031505320321053b731b7b3a580536572a37232505320b210321053b731b7b3a5b073a372325053207120321031726072b05232503120b210721053b7b3a571a5b073a3725320a1b7b3a5327053207120721053b771a5a1b7b3a7a37232707120721071a5a1b771202150 box30328_21_gram122_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x876286528732763272517150753082307130213053207210321063b853b782b671a5b375a175658380536372b352a1328650325031505320321053b731b7b3a580536572a37232505320b210321053b731b7b3a5b073a372325053207120 box30328_21_gram122_run32_eq (box30328_21_gram122_run64_eq))

def box30328_21_gram122 : Tree 12 := .close 79 0x876286528732763272517150753082307130213053207210321063b853b782b671a5b375a175658380536372b352a1328650325031505320321053b731b7b3a580536572a37232505320b210321053b731b7b3a5b073a372325053207120321031726072b05232503120b210721053b7b3a571a5b073a3725320a1b7b3a5327053207120721053b771a5a1b7b3a7a37232707120721071a5a1b771202150
private theorem box30328_21_gram122_checked : box30328_21_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram121_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram122_run (by decide +kernel)

private def box30328_21_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram121_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150))).map Grid.toRows)
private def box30328_21_gram123_run0 : Option (Grid 12) := box30328_21_gram123_run0Rows.map Grid.ofRows
private theorem box30328_21_gram123_run0_eq : (box30328_21_gram121_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150)) = box30328_21_gram123_run0 := by decide +kernel

private theorem box30328_21_gram123_run : box30328_21_gram121_right.bind (run row30328Orientation.signs 4 0x71a5a1b771202150) = box30328_21_gram123_run0 :=
  box30328_21_gram123_run0_eq

private def box30328_21_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram123_run0 0 0 0 7 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram123_left : Option (Grid 12) := box30328_21_gram123_leftRows.map Grid.ofRows
private theorem box30328_21_gram123_left_eq : splitChild? row30328Orientation.signs box30328_21_gram123_run0 0 0 0 7 (127832457398717) false = box30328_21_gram123_left := by decide +kernel

private def box30328_21_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram123_run0 0 0 0 7 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram123_right : Option (Grid 12) := box30328_21_gram123_rightRows.map Grid.ofRows
private theorem box30328_21_gram123_right_eq : splitChild? row30328Orientation.signs box30328_21_gram123_run0 0 0 0 7 (127832457398717) true = box30328_21_gram123_right := by decide +kernel

private def box30328_21_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram123_left.bind (run row30328Orientation.signs 32 0x20b5b265b0656583b273b0738653657263726072b35276b1b27153708650725053207210321031b7b3a753a7b1a571a5a175a3726172607272513270715071207210))).map Grid.toRows)
private def box30328_21_gram124_run0 : Option (Grid 12) := box30328_21_gram124_run0Rows.map Grid.ofRows
private theorem box30328_21_gram124_run0_eq : (box30328_21_gram123_left.bind (run row30328Orientation.signs 32 0x20b5b265b0656583b273b0738653657263726072b35276b1b27153708650725053207210321031b7b3a753a7b1a571a5a175a3726172607272513270715071207210)) = box30328_21_gram124_run0 := by decide +kernel

private def box30328_21_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram124_run0.bind (run row30328Orientation.signs 1 0x20b5))).map Grid.toRows)
private def box30328_21_gram124_run32 : Option (Grid 12) := box30328_21_gram124_run32Rows.map Grid.ofRows
private theorem box30328_21_gram124_run32_eq : (box30328_21_gram124_run0.bind (run row30328Orientation.signs 1 0x20b5)) = box30328_21_gram124_run32 := by decide +kernel

private theorem box30328_21_gram124_run : box30328_21_gram123_left.bind (run row30328Orientation.signs 33 0x20b5b265b0656583b273b0738653657263726072b35276b1b27153708650725053207210321031b7b3a753a7b1a571a5a175a3726172607272513270715071207210) = box30328_21_gram124_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x20b5b265b0656583b273b0738653657263726072b35276b1b27153708650725053207210321031b7b3a753a7b1a571a5a175a3726172607272513270715071207210 box30328_21_gram124_run0_eq (box30328_21_gram124_run32_eq)

def box30328_21_gram124 : Tree 12 := .close 33 0x20b5b265b0656583b273b0738653657263726072b35276b1b27153708650725053207210321031b7b3a753a7b1a571a5a175a3726172607272513270715071207210
private theorem box30328_21_gram124_checked : box30328_21_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram123_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram124_run (by decide +kernel)

private def box30328_21_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram123_right.bind (run row30328Orientation.signs 32 0x6583856386536372653265b05310321063b853b7b073b3a086503150531053b731b7b3a5b1a571a5a1756572a372a172a0726072b05272a053207120b21053a7b0a7a0738073a372a07232707230))).map Grid.toRows)
private def box30328_21_gram125_run0 : Option (Grid 12) := box30328_21_gram125_run0Rows.map Grid.ofRows
private theorem box30328_21_gram125_run0_eq : (box30328_21_gram123_right.bind (run row30328Orientation.signs 32 0x6583856386536372653265b05310321063b853b7b073b3a086503150531053b731b7b3a5b1a571a5a1756572a372a172a0726072b05272a053207120b21053a7b0a7a0738073a372a07232707230)) = box30328_21_gram125_run0 := by decide +kernel

private def box30328_21_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram125_run0.bind (run row30328Orientation.signs 7 0x6583856386536372653265b05310))).map Grid.toRows)
private def box30328_21_gram125_run32 : Option (Grid 12) := box30328_21_gram125_run32Rows.map Grid.ofRows
private theorem box30328_21_gram125_run32_eq : (box30328_21_gram125_run0.bind (run row30328Orientation.signs 7 0x6583856386536372653265b05310)) = box30328_21_gram125_run32 := by decide +kernel

private theorem box30328_21_gram125_run : box30328_21_gram123_right.bind (run row30328Orientation.signs 39 0x6583856386536372653265b05310321063b853b7b073b3a086503150531053b731b7b3a5b1a571a5a1756572a372a172a0726072b05272a053207120b21053a7b0a7a0738073a372a07232707230) = box30328_21_gram125_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x6583856386536372653265b05310321063b853b7b073b3a086503150531053b731b7b3a5b1a571a5a1756572a372a172a0726072b05272a053207120b21053a7b0a7a0738073a372a07232707230 box30328_21_gram125_run0_eq (box30328_21_gram125_run32_eq)

def box30328_21_gram125 : Tree 12 := .close 39 0x6583856386536372653265b05310321063b853b7b073b3a086503150531053b731b7b3a5b1a571a5a1756572a372a172a0726072b05272a053207120b21053a7b0a7a0738073a372a07232707230
private theorem box30328_21_gram125_checked : box30328_21_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram123_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram125_run (by decide +kernel)

def box30328_21_gram123 : Tree 12 := .split 4 0x71a5a1b771202150 0 7 (127832457398717) box30328_21_gram124 box30328_21_gram125
private theorem box30328_21_gram123_checked : box30328_21_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram121_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram123_run box30328_21_gram123_left_eq box30328_21_gram123_right_eq box30328_21_gram124_checked box30328_21_gram125_checked

def box30328_21_gram121 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (104969822908416) box30328_21_gram122 box30328_21_gram123
private theorem box30328_21_gram121_checked : box30328_21_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram120_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram121_run box30328_21_gram121_left_eq box30328_21_gram121_right_eq box30328_21_gram122_checked box30328_21_gram123_checked

private def box30328_21_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram120_right.bind (run row30328Orientation.signs 27 0x537075305320321053b731b7b3a5a3725320321031b7b3a5b1a5a175a37232705320721053a771a5a3723270a1b7b3a771a5ba7572a0))).map Grid.toRows)
private def box30328_21_gram126_run0 : Option (Grid 12) := box30328_21_gram126_run0Rows.map Grid.ofRows
private theorem box30328_21_gram126_run0_eq : (box30328_21_gram120_right.bind (run row30328Orientation.signs 27 0x537075305320321053b731b7b3a5a3725320321031b7b3a5b1a5a175a37232705320721053a771a5a3723270a1b7b3a771a5ba7572a0)) = box30328_21_gram126_run0 := by decide +kernel

private theorem box30328_21_gram126_run : box30328_21_gram120_right.bind (run row30328Orientation.signs 27 0x537075305320321053b731b7b3a5a3725320321031b7b3a5b1a5a175a37232705320721053a771a5a3723270a1b7b3a771a5ba7572a0) = box30328_21_gram126_run0 :=
  box30328_21_gram126_run0_eq

def box30328_21_gram126 : Tree 12 := .close 27 0x537075305320321053b731b7b3a5a3725320321031b7b3a5b1a5a175a37232705320721053a771a5a3723270a1b7b3a771a5ba7572a0
private theorem box30328_21_gram126_checked : box30328_21_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram120_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram126_run (by decide +kernel)

def box30328_21_gram120 : Tree 12 := .split 13 0xa120a07272a0a07272a0a07272a0a07272a0a07272a0a0727120 5 7 (-144809477712410) box30328_21_gram121 box30328_21_gram126
private theorem box30328_21_gram120_checked : box30328_21_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram119_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram120_run box30328_21_gram120_left_eq box30328_21_gram120_right_eq box30328_21_gram121_checked box30328_21_gram126_checked

private def box30328_21_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram119_right.bind (run row30328Orientation.signs 21 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a06372a07272a0a0738073a07232707230))).map Grid.toRows)
private def box30328_21_gram127_run0 : Option (Grid 12) := box30328_21_gram127_run0Rows.map Grid.ofRows
private theorem box30328_21_gram127_run0_eq : (box30328_21_gram119_right.bind (run row30328Orientation.signs 21 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a06372a07272a0a0738073a07232707230)) = box30328_21_gram127_run0 := by decide +kernel

private theorem box30328_21_gram127_run : box30328_21_gram119_right.bind (run row30328Orientation.signs 21 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a06372a07272a0a0738073a07232707230) = box30328_21_gram127_run0 :=
  box30328_21_gram127_run0_eq

private def box30328_21_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram127_run0 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram127_left : Option (Grid 12) := box30328_21_gram127_leftRows.map Grid.ofRows
private theorem box30328_21_gram127_left_eq : splitChild? row30328Orientation.signs box30328_21_gram127_run0 0 0 5 7 (-144809477712410) false = box30328_21_gram127_left := by decide +kernel

private def box30328_21_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram127_run0 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram127_right : Option (Grid 12) := box30328_21_gram127_rightRows.map Grid.ofRows
private theorem box30328_21_gram127_right_eq : splitChild? row30328Orientation.signs box30328_21_gram127_run0 0 0 5 7 (-144809477712410) true = box30328_21_gram127_right := by decide +kernel

private def box30328_21_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram127_left.bind (run row30328Orientation.signs 32 0x763063b8b38786756072873232707260825087307620652082b66073805260528230b21063b882b6b073b3a06370865080536572b0525320b21053b7b073b3a2a372605272a03270b2a7b0a7ba756572a07272a0))).map Grid.toRows)
private def box30328_21_gram128_run0 : Option (Grid 12) := box30328_21_gram128_run0Rows.map Grid.ofRows
private theorem box30328_21_gram128_run0_eq : (box30328_21_gram127_left.bind (run row30328Orientation.signs 32 0x763063b8b38786756072873232707260825087307620652082b66073805260528230b21063b882b6b073b3a06370865080536572b0525320b21053b7b073b3a2a372605272a03270b2a7b0a7ba756572a07272a0)) = box30328_21_gram128_run0 := by decide +kernel

private def box30328_21_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram128_run0.bind (run row30328Orientation.signs 10 0x763063b8b3878675607287323270726082508730))).map Grid.toRows)
private def box30328_21_gram128_run32 : Option (Grid 12) := box30328_21_gram128_run32Rows.map Grid.ofRows
private theorem box30328_21_gram128_run32_eq : (box30328_21_gram128_run0.bind (run row30328Orientation.signs 10 0x763063b8b3878675607287323270726082508730)) = box30328_21_gram128_run32 := by decide +kernel

private theorem box30328_21_gram128_run : box30328_21_gram127_left.bind (run row30328Orientation.signs 42 0x763063b8b38786756072873232707260825087307620652082b66073805260528230b21063b882b6b073b3a06370865080536572b0525320b21053b7b073b3a2a372605272a03270b2a7b0a7ba756572a07272a0) = box30328_21_gram128_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x763063b8b38786756072873232707260825087307620652082b66073805260528230b21063b882b6b073b3a06370865080536572b0525320b21053b7b073b3a2a372605272a03270b2a7b0a7ba756572a07272a0 box30328_21_gram128_run0_eq (box30328_21_gram128_run32_eq)

def box30328_21_gram128 : Tree 12 := .close 42 0x763063b8b38786756072873232707260825087307620652082b66073805260528230b21063b882b6b073b3a06370865080536572b0525320b21053b7b073b3a2a372605272a03270b2a7b0a7ba756572a07272a0
private theorem box30328_21_gram128_checked : box30328_21_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram127_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram128_run (by decide +kernel)

private def box30328_21_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram127_right.bind (run row30328Orientation.signs 26 0x706363726072763272a0a230321063b8a3b731b7b3a571a586536370865063b8a3b753b7a1b765a7b3a7b3a5ba75865053207120))).map Grid.toRows)
private def box30328_21_gram129_run0 : Option (Grid 12) := box30328_21_gram129_run0Rows.map Grid.ofRows
private theorem box30328_21_gram129_run0_eq : (box30328_21_gram127_right.bind (run row30328Orientation.signs 26 0x706363726072763272a0a230321063b8a3b731b7b3a571a586536370865063b8a3b753b7a1b765a7b3a7b3a5ba75865053207120)) = box30328_21_gram129_run0 := by decide +kernel

private theorem box30328_21_gram129_run : box30328_21_gram127_right.bind (run row30328Orientation.signs 26 0x706363726072763272a0a230321063b8a3b731b7b3a571a586536370865063b8a3b753b7a1b765a7b3a7b3a5ba75865053207120) = box30328_21_gram129_run0 :=
  box30328_21_gram129_run0_eq

def box30328_21_gram129 : Tree 12 := .close 26 0x706363726072763272a0a230321063b8a3b731b7b3a571a586536370865063b8a3b753b7a1b765a7b3a7b3a5ba75865053207120
private theorem box30328_21_gram129_checked : box30328_21_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram127_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram129_run (by decide +kernel)

def box30328_21_gram127 : Tree 12 := .split 21 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a06372a07272a0a0738073a07232707230 5 7 (-144809477712410) box30328_21_gram128 box30328_21_gram129
private theorem box30328_21_gram127_checked : box30328_21_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram119_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram127_run box30328_21_gram127_left_eq box30328_21_gram127_right_eq box30328_21_gram128_checked box30328_21_gram129_checked

def box30328_21_gram119 : Tree 12 := .split 2 0x31202150 0 7 (139263774643868) box30328_21_gram120 box30328_21_gram127
private theorem box30328_21_gram119_checked : box30328_21_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram105_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram119_run box30328_21_gram119_left_eq box30328_21_gram119_right_eq box30328_21_gram120_checked box30328_21_gram127_checked

def box30328_21_gram105 : Tree 12 := .split 2 0x65a7ba75 0 5 (93538505663265) box30328_21_gram106 box30328_21_gram119
theorem box30328_21_gram105_checked : box30328_21_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram81_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram105_run box30328_21_gram105_left_eq box30328_21_gram105_right_eq box30328_21_gram106_checked box30328_21_gram119_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
