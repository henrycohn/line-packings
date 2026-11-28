module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_16_gram562_run : box27686_16_gram518_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram518_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram518_right

private def box27686_16_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram518_right 0 0 3 7 (63678530527681) false).map Grid.toRows)
private def box27686_16_gram562_left : Option (Grid 12) := box27686_16_gram562_leftRows.map Grid.ofRows
private theorem box27686_16_gram562_left_eq : splitChild? row27686Orientation.signs box27686_16_gram518_right 0 0 3 7 (63678530527681) false = box27686_16_gram562_left := by decide +kernel

private def box27686_16_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram518_right 0 0 3 7 (63678530527681) true).map Grid.toRows)
private def box27686_16_gram562_right : Option (Grid 12) := box27686_16_gram562_rightRows.map Grid.ofRows
private theorem box27686_16_gram562_right_eq : splitChild? row27686Orientation.signs box27686_16_gram518_right 0 0 3 7 (63678530527681) true = box27686_16_gram562_right := by decide +kernel

private def box27686_16_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram562_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_16_gram563_run0 : Option (Grid 12) := box27686_16_gram563_run0Rows.map Grid.ofRows
private theorem box27686_16_gram563_run0_eq : (box27686_16_gram562_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_16_gram563_run0 := by decide +kernel

private theorem box27686_16_gram563_run : box27686_16_gram562_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_16_gram563_run0 :=
  box27686_16_gram563_run0_eq

private def box27686_16_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram563_run0 0 0 1 10 (160753824860104) false).map Grid.toRows)
private def box27686_16_gram563_left : Option (Grid 12) := box27686_16_gram563_leftRows.map Grid.ofRows
private theorem box27686_16_gram563_left_eq : splitChild? row27686Orientation.signs box27686_16_gram563_run0 0 0 1 10 (160753824860104) false = box27686_16_gram563_left := by decide +kernel

private def box27686_16_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram563_run0 0 0 1 10 (160753824860104) true).map Grid.toRows)
private def box27686_16_gram563_right : Option (Grid 12) := box27686_16_gram563_rightRows.map Grid.ofRows
private theorem box27686_16_gram563_right_eq : splitChild? row27686Orientation.signs box27686_16_gram563_run0 0 0 1 10 (160753824860104) true = box27686_16_gram563_right := by decide +kernel

private theorem box27686_16_gram564_run : box27686_16_gram563_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram563_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram563_left

private def box27686_16_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram563_left 0 0 1 7 (-153037123871789) false).map Grid.toRows)
private def box27686_16_gram564_left : Option (Grid 12) := box27686_16_gram564_leftRows.map Grid.ofRows
private theorem box27686_16_gram564_left_eq : splitChild? row27686Orientation.signs box27686_16_gram563_left 0 0 1 7 (-153037123871789) false = box27686_16_gram564_left := by decide +kernel

private def box27686_16_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram563_left 0 0 1 7 (-153037123871789) true).map Grid.toRows)
private def box27686_16_gram564_right : Option (Grid 12) := box27686_16_gram564_rightRows.map Grid.ofRows
private theorem box27686_16_gram564_right_eq : splitChild? row27686Orientation.signs box27686_16_gram563_left 0 0 1 7 (-153037123871789) true = box27686_16_gram564_right := by decide +kernel

private def box27686_16_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram564_left.bind (run row27686Orientation.signs 6 0x321021a771a575a132717531))).map Grid.toRows)
private def box27686_16_gram565_run0 : Option (Grid 12) := box27686_16_gram565_run0Rows.map Grid.ofRows
private theorem box27686_16_gram565_run0_eq : (box27686_16_gram564_left.bind (run row27686Orientation.signs 6 0x321021a771a575a132717531)) = box27686_16_gram565_run0 := by decide +kernel

private theorem box27686_16_gram565_run : box27686_16_gram564_left.bind (run row27686Orientation.signs 6 0x321021a771a575a132717531) = box27686_16_gram565_run0 :=
  box27686_16_gram565_run0_eq

def box27686_16_gram565 : Tree 12 := .close 6 0x321021a771a575a132717531
private theorem box27686_16_gram565_checked : box27686_16_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram564_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram565_run (by decide +kernel)

private def box27686_16_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram564_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741))).map Grid.toRows)
private def box27686_16_gram566_run0 : Option (Grid 12) := box27686_16_gram566_run0Rows.map Grid.ofRows
private theorem box27686_16_gram566_run0_eq : (box27686_16_gram564_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741)) = box27686_16_gram566_run0 := by decide +kernel

private theorem box27686_16_gram566_run : box27686_16_gram564_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741) = box27686_16_gram566_run0 :=
  box27686_16_gram566_run0_eq

private def box27686_16_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram566_run0 0 0 3 7 (39803604224388) false).map Grid.toRows)
private def box27686_16_gram566_left : Option (Grid 12) := box27686_16_gram566_leftRows.map Grid.ofRows
private theorem box27686_16_gram566_left_eq : splitChild? row27686Orientation.signs box27686_16_gram566_run0 0 0 3 7 (39803604224388) false = box27686_16_gram566_left := by decide +kernel

private def box27686_16_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram566_run0 0 0 3 7 (39803604224388) true).map Grid.toRows)
private def box27686_16_gram566_right : Option (Grid 12) := box27686_16_gram566_rightRows.map Grid.ofRows
private theorem box27686_16_gram566_right_eq : splitChild? row27686Orientation.signs box27686_16_gram566_run0 0 0 3 7 (39803604224388) true = box27686_16_gram566_right := by decide +kernel

private def box27686_16_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram566_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_16_gram567_run0 : Option (Grid 12) := box27686_16_gram567_run0Rows.map Grid.ofRows
private theorem box27686_16_gram567_run0_eq : (box27686_16_gram566_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_16_gram567_run0 := by decide +kernel

private theorem box27686_16_gram567_run : box27686_16_gram566_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_16_gram567_run0 :=
  box27686_16_gram567_run0_eq

private def box27686_16_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram567_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
private def box27686_16_gram567_left : Option (Grid 12) := box27686_16_gram567_leftRows.map Grid.ofRows
private theorem box27686_16_gram567_left_eq : splitChild? row27686Orientation.signs box27686_16_gram567_run0 0 0 1 10 (137666693116435) false = box27686_16_gram567_left := by decide +kernel

private def box27686_16_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram567_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
private def box27686_16_gram567_right : Option (Grid 12) := box27686_16_gram567_rightRows.map Grid.ofRows
private theorem box27686_16_gram567_right_eq : splitChild? row27686Orientation.signs box27686_16_gram567_run0 0 0 1 10 (137666693116435) true = box27686_16_gram567_right := by decide +kernel

private def box27686_16_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram567_left.bind (run row27686Orientation.signs 6 0xa0514375507375a154a1a471))).map Grid.toRows)
private def box27686_16_gram568_run0 : Option (Grid 12) := box27686_16_gram568_run0Rows.map Grid.ofRows
private theorem box27686_16_gram568_run0_eq : (box27686_16_gram567_left.bind (run row27686Orientation.signs 6 0xa0514375507375a154a1a471)) = box27686_16_gram568_run0 := by decide +kernel

private theorem box27686_16_gram568_run : box27686_16_gram567_left.bind (run row27686Orientation.signs 6 0xa0514375507375a154a1a471) = box27686_16_gram568_run0 :=
  box27686_16_gram568_run0_eq

private def box27686_16_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram568_run0 0 0 1 7 (-133808342622278) false).map Grid.toRows)
private def box27686_16_gram568_left : Option (Grid 12) := box27686_16_gram568_leftRows.map Grid.ofRows
private theorem box27686_16_gram568_left_eq : splitChild? row27686Orientation.signs box27686_16_gram568_run0 0 0 1 7 (-133808342622278) false = box27686_16_gram568_left := by decide +kernel

private def box27686_16_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram568_run0 0 0 1 7 (-133808342622278) true).map Grid.toRows)
private def box27686_16_gram568_right : Option (Grid 12) := box27686_16_gram568_rightRows.map Grid.ofRows
private theorem box27686_16_gram568_right_eq : splitChild? row27686Orientation.signs box27686_16_gram568_run0 0 0 1 7 (-133808342622278) true = box27686_16_gram568_right := by decide +kernel

private def box27686_16_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram568_left.bind (run row27686Orientation.signs 31 0xa983a34198a0a4909870a940a983907380734351403198709740a37587a380a3a0739073547153714351a34140319740a37575a1a4715471437175317031))).map Grid.toRows)
private def box27686_16_gram569_run0 : Option (Grid 12) := box27686_16_gram569_run0Rows.map Grid.ofRows
private theorem box27686_16_gram569_run0_eq : (box27686_16_gram568_left.bind (run row27686Orientation.signs 31 0xa983a34198a0a4909870a940a983907380734351403198709740a37587a380a3a0739073547153714351a34140319740a37575a1a4715471437175317031)) = box27686_16_gram569_run0 := by decide +kernel

private theorem box27686_16_gram569_run : box27686_16_gram568_left.bind (run row27686Orientation.signs 31 0xa983a34198a0a4909870a940a983907380734351403198709740a37587a380a3a0739073547153714351a34140319740a37575a1a4715471437175317031) = box27686_16_gram569_run0 :=
  box27686_16_gram569_run0_eq

def box27686_16_gram569 : Tree 12 := .close 31 0xa983a34198a0a4909870a940a983907380734351403198709740a37587a380a3a0739073547153714351a34140319740a37575a1a4715471437175317031
private theorem box27686_16_gram569_checked : box27686_16_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram568_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram569_run (by decide +kernel)

private def box27686_16_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram568_right.bind (run row27686Orientation.signs 7 0x974087a3a3414031a47143717031))).map Grid.toRows)
private def box27686_16_gram570_run0 : Option (Grid 12) := box27686_16_gram570_run0Rows.map Grid.ofRows
private theorem box27686_16_gram570_run0_eq : (box27686_16_gram568_right.bind (run row27686Orientation.signs 7 0x974087a3a3414031a47143717031)) = box27686_16_gram570_run0 := by decide +kernel

private theorem box27686_16_gram570_run : box27686_16_gram568_right.bind (run row27686Orientation.signs 7 0x974087a3a3414031a47143717031) = box27686_16_gram570_run0 :=
  box27686_16_gram570_run0_eq

private def box27686_16_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram570_run0 0 0 3 7 (27866141072741) false).map Grid.toRows)
private def box27686_16_gram570_left : Option (Grid 12) := box27686_16_gram570_leftRows.map Grid.ofRows
private theorem box27686_16_gram570_left_eq : splitChild? row27686Orientation.signs box27686_16_gram570_run0 0 0 3 7 (27866141072741) false = box27686_16_gram570_left := by decide +kernel

private def box27686_16_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram570_run0 0 0 3 7 (27866141072741) true).map Grid.toRows)
private def box27686_16_gram570_right : Option (Grid 12) := box27686_16_gram570_rightRows.map Grid.ofRows
private theorem box27686_16_gram570_right_eq : splitChild? row27686Orientation.signs box27686_16_gram570_run0 0 0 3 7 (27866141072741) true = box27686_16_gram570_right := by decide +kernel

private def box27686_16_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram570_left.bind (run row27686Orientation.signs 23 0xa094a983a073a34198a0a490a940984084a787938493a983a073907380739871a3414031974087a3917343717031))).map Grid.toRows)
private def box27686_16_gram571_run0 : Option (Grid 12) := box27686_16_gram571_run0Rows.map Grid.ofRows
private theorem box27686_16_gram571_run0_eq : (box27686_16_gram570_left.bind (run row27686Orientation.signs 23 0xa094a983a073a34198a0a490a940984084a787938493a983a073907380739871a3414031974087a3917343717031)) = box27686_16_gram571_run0 := by decide +kernel

private theorem box27686_16_gram571_run : box27686_16_gram570_left.bind (run row27686Orientation.signs 23 0xa094a983a073a34198a0a490a940984084a787938493a983a073907380739871a3414031974087a3917343717031) = box27686_16_gram571_run0 :=
  box27686_16_gram571_run0_eq

def box27686_16_gram571 : Tree 12 := .close 23 0xa094a983a073a34198a0a490a940984084a787938493a983a073907380739871a3414031974087a3917343717031
private theorem box27686_16_gram571_checked : box27686_16_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram570_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram571_run (by decide +kernel)

private def box27686_16_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram570_right.bind (run row27686Orientation.signs 15 0xa983a34198a0a490a940a983a0739073a341403198709740807343717031))).map Grid.toRows)
private def box27686_16_gram572_run0 : Option (Grid 12) := box27686_16_gram572_run0Rows.map Grid.ofRows
private theorem box27686_16_gram572_run0_eq : (box27686_16_gram570_right.bind (run row27686Orientation.signs 15 0xa983a34198a0a490a940a983a0739073a341403198709740807343717031)) = box27686_16_gram572_run0 := by decide +kernel

private theorem box27686_16_gram572_run : box27686_16_gram570_right.bind (run row27686Orientation.signs 15 0xa983a34198a0a490a940a983a0739073a341403198709740807343717031) = box27686_16_gram572_run0 :=
  box27686_16_gram572_run0_eq

def box27686_16_gram572 : Tree 12 := .close 15 0xa983a34198a0a490a940a983a0739073a341403198709740807343717031
private theorem box27686_16_gram572_checked : box27686_16_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram570_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram572_run (by decide +kernel)

def box27686_16_gram570 : Tree 12 := .split 7 0x974087a3a3414031a47143717031 3 7 (27866141072741) box27686_16_gram571 box27686_16_gram572
private theorem box27686_16_gram570_checked : box27686_16_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram568_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram570_run box27686_16_gram570_left_eq box27686_16_gram570_right_eq box27686_16_gram571_checked box27686_16_gram572_checked

def box27686_16_gram568 : Tree 12 := .split 6 0xa0514375507375a154a1a471 1 7 (-133808342622278) box27686_16_gram569 box27686_16_gram570
private theorem box27686_16_gram568_checked : box27686_16_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram567_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram568_run box27686_16_gram568_left_eq box27686_16_gram568_right_eq box27686_16_gram569_checked box27686_16_gram570_checked

private def box27686_16_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram567_right.bind (run row27686Orientation.signs 4 0xa0514375507354a1))).map Grid.toRows)
private def box27686_16_gram573_run0 : Option (Grid 12) := box27686_16_gram573_run0Rows.map Grid.ofRows
private theorem box27686_16_gram573_run0_eq : (box27686_16_gram567_right.bind (run row27686Orientation.signs 4 0xa0514375507354a1)) = box27686_16_gram573_run0 := by decide +kernel

private theorem box27686_16_gram573_run : box27686_16_gram567_right.bind (run row27686Orientation.signs 4 0xa0514375507354a1) = box27686_16_gram573_run0 :=
  box27686_16_gram573_run0_eq

private def box27686_16_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram573_run0 0 0 1 7 (-133808342622278) false).map Grid.toRows)
private def box27686_16_gram573_left : Option (Grid 12) := box27686_16_gram573_leftRows.map Grid.ofRows
private theorem box27686_16_gram573_left_eq : splitChild? row27686Orientation.signs box27686_16_gram573_run0 0 0 1 7 (-133808342622278) false = box27686_16_gram573_left := by decide +kernel

private def box27686_16_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram573_run0 0 0 1 7 (-133808342622278) true).map Grid.toRows)
private def box27686_16_gram573_right : Option (Grid 12) := box27686_16_gram573_rightRows.map Grid.ofRows
private theorem box27686_16_gram573_right_eq : splitChild? row27686Orientation.signs box27686_16_gram573_run0 0 0 1 7 (-133808342622278) true = box27686_16_gram573_right := by decide +kernel

private def box27686_16_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram573_left.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_16_gram574_run0 : Option (Grid 12) := box27686_16_gram574_run0Rows.map Grid.ofRows
private theorem box27686_16_gram574_run0_eq : (box27686_16_gram573_left.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_16_gram574_run0 := by decide +kernel

private theorem box27686_16_gram574_run : box27686_16_gram573_left.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_16_gram574_run0 :=
  box27686_16_gram574_run0_eq

def box27686_16_gram574 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_16_gram574_checked : box27686_16_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram573_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram574_run (by decide +kernel)

private def box27686_16_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram573_right.bind (run row27686Orientation.signs 11 0x98a3a940974087a3a341a041403175a1a47143717031))).map Grid.toRows)
private def box27686_16_gram575_run0 : Option (Grid 12) := box27686_16_gram575_run0Rows.map Grid.ofRows
private theorem box27686_16_gram575_run0_eq : (box27686_16_gram573_right.bind (run row27686Orientation.signs 11 0x98a3a940974087a3a341a041403175a1a47143717031)) = box27686_16_gram575_run0 := by decide +kernel

private theorem box27686_16_gram575_run : box27686_16_gram573_right.bind (run row27686Orientation.signs 11 0x98a3a940974087a3a341a041403175a1a47143717031) = box27686_16_gram575_run0 :=
  box27686_16_gram575_run0_eq

private def box27686_16_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram575_run0 0 0 3 7 (27866141072741) false).map Grid.toRows)
private def box27686_16_gram575_left : Option (Grid 12) := box27686_16_gram575_leftRows.map Grid.ofRows
private theorem box27686_16_gram575_left_eq : splitChild? row27686Orientation.signs box27686_16_gram575_run0 0 0 3 7 (27866141072741) false = box27686_16_gram575_left := by decide +kernel

private def box27686_16_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram575_run0 0 0 3 7 (27866141072741) true).map Grid.toRows)
private def box27686_16_gram575_right : Option (Grid 12) := box27686_16_gram575_rightRows.map Grid.ofRows
private theorem box27686_16_gram575_right_eq : splitChild? row27686Orientation.signs box27686_16_gram575_run0 0 0 3 7 (27866141072741) true = box27686_16_gram575_right := by decide +kernel

private def box27686_16_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram575_left.bind (run row27686Orientation.signs 18 0x984084a78793849390738073503140319840974084a787a3849390738073537143717031))).map Grid.toRows)
private def box27686_16_gram576_run0 : Option (Grid 12) := box27686_16_gram576_run0Rows.map Grid.ofRows
private theorem box27686_16_gram576_run0_eq : (box27686_16_gram575_left.bind (run row27686Orientation.signs 18 0x984084a78793849390738073503140319840974084a787a3849390738073537143717031)) = box27686_16_gram576_run0 := by decide +kernel

private theorem box27686_16_gram576_run : box27686_16_gram575_left.bind (run row27686Orientation.signs 18 0x984084a78793849390738073503140319840974084a787a3849390738073537143717031) = box27686_16_gram576_run0 :=
  box27686_16_gram576_run0_eq

private def box27686_16_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram576_run0 0 0 1 10 (149210258988269) false).map Grid.toRows)
private def box27686_16_gram576_left : Option (Grid 12) := box27686_16_gram576_leftRows.map Grid.ofRows
private theorem box27686_16_gram576_left_eq : splitChild? row27686Orientation.signs box27686_16_gram576_run0 0 0 1 10 (149210258988269) false = box27686_16_gram576_left := by decide +kernel

private def box27686_16_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram576_run0 0 0 1 10 (149210258988269) true).map Grid.toRows)
private def box27686_16_gram576_right : Option (Grid 12) := box27686_16_gram576_rightRows.map Grid.ofRows
private theorem box27686_16_gram576_right_eq : splitChild? row27686Orientation.signs box27686_16_gram576_run0 0 0 1 10 (149210258988269) true = box27686_16_gram576_right := by decide +kernel

private def box27686_16_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram576_left.bind (run row27686Orientation.signs 12 0xa09490a3a983a073a341a490a940a983a073a471a051a341))).map Grid.toRows)
private def box27686_16_gram577_run0 : Option (Grid 12) := box27686_16_gram577_run0Rows.map Grid.ofRows
private theorem box27686_16_gram577_run0_eq : (box27686_16_gram576_left.bind (run row27686Orientation.signs 12 0xa09490a3a983a073a341a490a940a983a073a471a051a341)) = box27686_16_gram577_run0 := by decide +kernel

private theorem box27686_16_gram577_run : box27686_16_gram576_left.bind (run row27686Orientation.signs 12 0xa09490a3a983a073a341a490a940a983a073a471a051a341) = box27686_16_gram577_run0 :=
  box27686_16_gram577_run0_eq

def box27686_16_gram577 : Tree 12 := .close 12 0xa09490a3a983a073a341a490a940a983a073a471a051a341
private theorem box27686_16_gram577_checked : box27686_16_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram576_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram577_run (by decide +kernel)

private def box27686_16_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram576_right.bind (run row27686Orientation.signs 7 0x879398739740879387a3a051a341))).map Grid.toRows)
private def box27686_16_gram578_run0 : Option (Grid 12) := box27686_16_gram578_run0Rows.map Grid.ofRows
private theorem box27686_16_gram578_run0_eq : (box27686_16_gram576_right.bind (run row27686Orientation.signs 7 0x879398739740879387a3a051a341)) = box27686_16_gram578_run0 := by decide +kernel

private theorem box27686_16_gram578_run : box27686_16_gram576_right.bind (run row27686Orientation.signs 7 0x879398739740879387a3a051a341) = box27686_16_gram578_run0 :=
  box27686_16_gram578_run0_eq

private def box27686_16_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram578_run0 0 0 1 7 (-124193951997523) false).map Grid.toRows)
private def box27686_16_gram578_left : Option (Grid 12) := box27686_16_gram578_leftRows.map Grid.ofRows
private theorem box27686_16_gram578_left_eq : splitChild? row27686Orientation.signs box27686_16_gram578_run0 0 0 1 7 (-124193951997523) false = box27686_16_gram578_left := by decide +kernel

private def box27686_16_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram578_run0 0 0 1 7 (-124193951997523) true).map Grid.toRows)
private def box27686_16_gram578_right : Option (Grid 12) := box27686_16_gram578_rightRows.map Grid.ofRows
private theorem box27686_16_gram578_right_eq : splitChild? row27686Orientation.signs box27686_16_gram578_run0 0 0 1 7 (-124193951997523) true = box27686_16_gram578_right := by decide +kernel

private def box27686_16_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram578_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531))).map Grid.toRows)
private def box27686_16_gram579_run0 : Option (Grid 12) := box27686_16_gram579_run0Rows.map Grid.ofRows
private theorem box27686_16_gram579_run0_eq : (box27686_16_gram578_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531)) = box27686_16_gram579_run0 := by decide +kernel

private theorem box27686_16_gram579_run : box27686_16_gram578_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531) = box27686_16_gram579_run0 :=
  box27686_16_gram579_run0_eq

def box27686_16_gram579 : Tree 12 := .close 4 0x73a8a37575a17531
private theorem box27686_16_gram579_checked : box27686_16_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram578_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram579_run (by decide +kernel)

private def box27686_16_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram578_right.bind (run row27686Orientation.signs 13 0xa09490a3a983a341a49090a3a983a073a3414031a940a4714371))).map Grid.toRows)
private def box27686_16_gram580_run0 : Option (Grid 12) := box27686_16_gram580_run0Rows.map Grid.ofRows
private theorem box27686_16_gram580_run0_eq : (box27686_16_gram578_right.bind (run row27686Orientation.signs 13 0xa09490a3a983a341a49090a3a983a073a3414031a940a4714371)) = box27686_16_gram580_run0 := by decide +kernel

private theorem box27686_16_gram580_run : box27686_16_gram578_right.bind (run row27686Orientation.signs 13 0xa09490a3a983a341a49090a3a983a073a3414031a940a4714371) = box27686_16_gram580_run0 :=
  box27686_16_gram580_run0_eq

def box27686_16_gram580 : Tree 12 := .close 13 0xa09490a3a983a341a49090a3a983a073a3414031a940a4714371
private theorem box27686_16_gram580_checked : box27686_16_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram578_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram580_run (by decide +kernel)

def box27686_16_gram578 : Tree 12 := .split 7 0x879398739740879387a3a051a341 1 7 (-124193951997523) box27686_16_gram579 box27686_16_gram580
private theorem box27686_16_gram578_checked : box27686_16_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram576_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram578_run box27686_16_gram578_left_eq box27686_16_gram578_right_eq box27686_16_gram579_checked box27686_16_gram580_checked

def box27686_16_gram576 : Tree 12 := .split 18 0x984084a78793849390738073503140319840974084a787a3849390738073537143717031 1 10 (149210258988269) box27686_16_gram577 box27686_16_gram578
private theorem box27686_16_gram576_checked : box27686_16_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram575_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram576_run box27686_16_gram576_left_eq box27686_16_gram576_right_eq box27686_16_gram577_checked box27686_16_gram578_checked

private def box27686_16_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram575_right.bind (run row27686Orientation.signs 32 0x917497a3a9839173a341a49073a8a375437597a375a38793a983a073907354715371a34198a0a490a94098409740a37575a3a9837051a34150314031984084a7a37587a375a38493a073907380735371437175317031))).map Grid.toRows)
private def box27686_16_gram581_run0 : Option (Grid 12) := box27686_16_gram581_run0Rows.map Grid.ofRows
private theorem box27686_16_gram581_run0_eq : (box27686_16_gram575_right.bind (run row27686Orientation.signs 32 0x917497a3a9839173a341a49073a8a375437597a375a38793a983a073907354715371a34198a0a490a94098409740a37575a3a9837051a34150314031984084a7a37587a375a38493a073907380735371437175317031)) = box27686_16_gram581_run0 := by decide +kernel

private def box27686_16_gram581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram581_run0.bind (run row27686Orientation.signs 11 0x917497a3a9839173a341a49073a8a375437597a375a3))).map Grid.toRows)
private def box27686_16_gram581_run32 : Option (Grid 12) := box27686_16_gram581_run32Rows.map Grid.ofRows
private theorem box27686_16_gram581_run32_eq : (box27686_16_gram581_run0.bind (run row27686Orientation.signs 11 0x917497a3a9839173a341a49073a8a375437597a375a3)) = box27686_16_gram581_run32 := by decide +kernel

private theorem box27686_16_gram581_run : box27686_16_gram575_right.bind (run row27686Orientation.signs 43 0x917497a3a9839173a341a49073a8a375437597a375a38793a983a073907354715371a34198a0a490a94098409740a37575a3a9837051a34150314031984084a7a37587a375a38493a073907380735371437175317031) = box27686_16_gram581_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x917497a3a9839173a341a49073a8a375437597a375a38793a983a073907354715371a34198a0a490a94098409740a37575a3a9837051a34150314031984084a7a37587a375a38493a073907380735371437175317031 box27686_16_gram581_run0_eq (box27686_16_gram581_run32_eq)

def box27686_16_gram581 : Tree 12 := .close 43 0x917497a3a9839173a341a49073a8a375437597a375a38793a983a073907354715371a34198a0a490a94098409740a37575a3a9837051a34150314031984084a7a37587a375a38493a073907380735371437175317031
private theorem box27686_16_gram581_checked : box27686_16_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram575_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram581_run (by decide +kernel)

def box27686_16_gram575 : Tree 12 := .split 11 0x98a3a940974087a3a341a041403175a1a47143717031 3 7 (27866141072741) box27686_16_gram576 box27686_16_gram581
private theorem box27686_16_gram575_checked : box27686_16_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram573_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram575_run box27686_16_gram575_left_eq box27686_16_gram575_right_eq box27686_16_gram576_checked box27686_16_gram581_checked

def box27686_16_gram573 : Tree 12 := .split 4 0xa0514375507354a1 1 7 (-133808342622278) box27686_16_gram574 box27686_16_gram575
private theorem box27686_16_gram573_checked : box27686_16_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram567_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram573_run box27686_16_gram573_left_eq box27686_16_gram573_right_eq box27686_16_gram574_checked box27686_16_gram575_checked

def box27686_16_gram567 : Tree 12 := .split 1 0x7031 1 10 (137666693116435) box27686_16_gram568 box27686_16_gram573
private theorem box27686_16_gram567_checked : box27686_16_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram566_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram567_run box27686_16_gram567_left_eq box27686_16_gram567_right_eq box27686_16_gram568_checked box27686_16_gram573_checked

private def box27686_16_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram566_right.bind (run row27686Orientation.signs 6 0x435150735471437175317031))).map Grid.toRows)
private def box27686_16_gram582_run0 : Option (Grid 12) := box27686_16_gram582_run0Rows.map Grid.ofRows
private theorem box27686_16_gram582_run0_eq : (box27686_16_gram566_right.bind (run row27686Orientation.signs 6 0x435150735471437175317031)) = box27686_16_gram582_run0 := by decide +kernel

private theorem box27686_16_gram582_run : box27686_16_gram566_right.bind (run row27686Orientation.signs 6 0x435150735471437175317031) = box27686_16_gram582_run0 :=
  box27686_16_gram582_run0_eq

private def box27686_16_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram582_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
private def box27686_16_gram582_left : Option (Grid 12) := box27686_16_gram582_leftRows.map Grid.ofRows
private theorem box27686_16_gram582_left_eq : splitChild? row27686Orientation.signs box27686_16_gram582_run0 0 0 1 10 (137666693116435) false = box27686_16_gram582_left := by decide +kernel

private def box27686_16_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram582_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
private def box27686_16_gram582_right : Option (Grid 12) := box27686_16_gram582_rightRows.map Grid.ofRows
private theorem box27686_16_gram582_right_eq : splitChild? row27686Orientation.signs box27686_16_gram582_run0 0 0 1 10 (137666693116435) true = box27686_16_gram582_right := by decide +kernel

private def box27686_16_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram582_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_16_gram583_run0 : Option (Grid 12) := box27686_16_gram583_run0Rows.map Grid.ofRows
private theorem box27686_16_gram583_run0_eq : (box27686_16_gram582_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_16_gram583_run0 := by decide +kernel

private theorem box27686_16_gram583_run : box27686_16_gram582_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_16_gram583_run0 :=
  box27686_16_gram583_run0_eq

private def box27686_16_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram583_run0 0 0 1 7 (-133808342622278) false).map Grid.toRows)
private def box27686_16_gram583_left : Option (Grid 12) := box27686_16_gram583_leftRows.map Grid.ofRows
private theorem box27686_16_gram583_left_eq : splitChild? row27686Orientation.signs box27686_16_gram583_run0 0 0 1 7 (-133808342622278) false = box27686_16_gram583_left := by decide +kernel

private def box27686_16_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram583_run0 0 0 1 7 (-133808342622278) true).map Grid.toRows)
private def box27686_16_gram583_right : Option (Grid 12) := box27686_16_gram583_rightRows.map Grid.ofRows
private theorem box27686_16_gram583_right_eq : splitChild? row27686Orientation.signs box27686_16_gram583_run0 0 0 1 7 (-133808342622278) true = box27686_16_gram583_right := by decide +kernel

private def box27686_16_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram583_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_16_gram584_run0 : Option (Grid 12) := box27686_16_gram584_run0Rows.map Grid.ofRows
private theorem box27686_16_gram584_run0_eq : (box27686_16_gram583_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_16_gram584_run0 := by decide +kernel

private theorem box27686_16_gram584_run : box27686_16_gram583_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_16_gram584_run0 :=
  box27686_16_gram584_run0_eq

def box27686_16_gram584 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_16_gram584_checked : box27686_16_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram583_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram584_run (by decide +kernel)

private def box27686_16_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram583_right.bind (run row27686Orientation.signs 25 0xa09490a3a493a983a341403198a09870a9409740a37587a380a3a983a07353714351a3414031a37575a154a1a47143717031))).map Grid.toRows)
private def box27686_16_gram585_run0 : Option (Grid 12) := box27686_16_gram585_run0Rows.map Grid.ofRows
private theorem box27686_16_gram585_run0_eq : (box27686_16_gram583_right.bind (run row27686Orientation.signs 25 0xa09490a3a493a983a341403198a09870a9409740a37587a380a3a983a07353714351a3414031a37575a154a1a47143717031)) = box27686_16_gram585_run0 := by decide +kernel

private theorem box27686_16_gram585_run : box27686_16_gram583_right.bind (run row27686Orientation.signs 25 0xa09490a3a493a983a341403198a09870a9409740a37587a380a3a983a07353714351a3414031a37575a154a1a47143717031) = box27686_16_gram585_run0 :=
  box27686_16_gram585_run0_eq

def box27686_16_gram585 : Tree 12 := .close 25 0xa09490a3a493a983a341403198a09870a9409740a37587a380a3a983a07353714351a3414031a37575a154a1a47143717031
private theorem box27686_16_gram585_checked : box27686_16_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram583_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram585_run (by decide +kernel)

def box27686_16_gram583 : Tree 12 := .split 1 0xa051 1 7 (-133808342622278) box27686_16_gram584 box27686_16_gram585
private theorem box27686_16_gram583_checked : box27686_16_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram582_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram583_run box27686_16_gram583_left_eq box27686_16_gram583_right_eq box27686_16_gram584_checked box27686_16_gram585_checked

private def box27686_16_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram582_right.bind (run row27686Orientation.signs 4 0x753171a575a3a341))).map Grid.toRows)
private def box27686_16_gram586_run0 : Option (Grid 12) := box27686_16_gram586_run0Rows.map Grid.ofRows
private theorem box27686_16_gram586_run0_eq : (box27686_16_gram582_right.bind (run row27686Orientation.signs 4 0x753171a575a3a341)) = box27686_16_gram586_run0 := by decide +kernel

private theorem box27686_16_gram586_run : box27686_16_gram582_right.bind (run row27686Orientation.signs 4 0x753171a575a3a341) = box27686_16_gram586_run0 :=
  box27686_16_gram586_run0_eq

def box27686_16_gram586 : Tree 12 := .close 4 0x753171a575a3a341
private theorem box27686_16_gram586_checked : box27686_16_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram582_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram586_run (by decide +kernel)

def box27686_16_gram582 : Tree 12 := .split 6 0x435150735471437175317031 1 10 (137666693116435) box27686_16_gram583 box27686_16_gram586
private theorem box27686_16_gram582_checked : box27686_16_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram566_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram582_run box27686_16_gram582_left_eq box27686_16_gram582_right_eq box27686_16_gram583_checked box27686_16_gram586_checked

def box27686_16_gram566 : Tree 12 := .split 4 0xa94175a1a4719741 3 7 (39803604224388) box27686_16_gram567 box27686_16_gram582
private theorem box27686_16_gram566_checked : box27686_16_gram566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram564_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram566_run box27686_16_gram566_left_eq box27686_16_gram566_right_eq box27686_16_gram567_checked box27686_16_gram582_checked

def box27686_16_gram564 : Tree 12 := .split 0 0x0 1 7 (-153037123871789) box27686_16_gram565 box27686_16_gram566
private theorem box27686_16_gram564_checked : box27686_16_gram564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram563_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram564_run box27686_16_gram564_left_eq box27686_16_gram564_right_eq box27686_16_gram565_checked box27686_16_gram566_checked

private def box27686_16_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram563_right.bind (run row27686Orientation.signs 3 0x75a3a351a931))).map Grid.toRows)
private def box27686_16_gram587_run0 : Option (Grid 12) := box27686_16_gram587_run0Rows.map Grid.ofRows
private theorem box27686_16_gram587_run0_eq : (box27686_16_gram563_right.bind (run row27686Orientation.signs 3 0x75a3a351a931)) = box27686_16_gram587_run0 := by decide +kernel

private theorem box27686_16_gram587_run : box27686_16_gram563_right.bind (run row27686Orientation.signs 3 0x75a3a351a931) = box27686_16_gram587_run0 :=
  box27686_16_gram587_run0_eq

private def box27686_16_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram587_run0 0 0 1 7 (-141162043271351) false).map Grid.toRows)
private def box27686_16_gram587_left : Option (Grid 12) := box27686_16_gram587_leftRows.map Grid.ofRows
private theorem box27686_16_gram587_left_eq : splitChild? row27686Orientation.signs box27686_16_gram587_run0 0 0 1 7 (-141162043271351) false = box27686_16_gram587_left := by decide +kernel

private def box27686_16_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram587_run0 0 0 1 7 (-141162043271351) true).map Grid.toRows)
private def box27686_16_gram587_right : Option (Grid 12) := box27686_16_gram587_rightRows.map Grid.ofRows
private theorem box27686_16_gram587_right_eq : splitChild? row27686Orientation.signs box27686_16_gram587_run0 0 0 1 7 (-141162043271351) true = box27686_16_gram587_right := by decide +kernel

private def box27686_16_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram587_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_16_gram588_run0 : Option (Grid 12) := box27686_16_gram588_run0Rows.map Grid.ofRows
private theorem box27686_16_gram588_run0_eq : (box27686_16_gram587_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_16_gram588_run0 := by decide +kernel

private theorem box27686_16_gram588_run : box27686_16_gram587_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_16_gram588_run0 :=
  box27686_16_gram588_run0_eq

def box27686_16_gram588 : Tree 12 := .close 1 0x7531
private theorem box27686_16_gram588_checked : box27686_16_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram587_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram588_run (by decide +kernel)

private def box27686_16_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram587_right.bind (run row27686Orientation.signs 32 0x984084a7a47587a375a380a387938493a0739073807354715371a3517351703140319840974084a7a4754375705487a375a380a387938493907354715371a3517351a0517031503140319840974084a7a4754375a175705487a375a380a3849354715371a3517351a051703150314031984084a7a4754375a17587a375a380a3849354715371a3517351a05150314031984084a7a4754375a17587a375a380a3849354715371a3517351a0515031403192304375a17598a375a35371a4517351a940a475a17575a3a3517351a05150315073a47154715371437197417031))).map Grid.toRows)
private def box27686_16_gram589_run0 : Option (Grid 12) := box27686_16_gram589_run0Rows.map Grid.ofRows
private theorem box27686_16_gram589_run0_eq : (box27686_16_gram587_right.bind (run row27686Orientation.signs 32 0x984084a7a47587a375a380a387938493a0739073807354715371a3517351703140319840974084a7a4754375705487a375a380a387938493907354715371a3517351a0517031503140319840974084a7a4754375a175705487a375a380a3849354715371a3517351a051703150314031984084a7a4754375a17587a375a380a3849354715371a3517351a05150314031984084a7a4754375a17587a375a380a3849354715371a3517351a0515031403192304375a17598a375a35371a4517351a940a475a17575a3a3517351a05150315073a47154715371437197417031)) = box27686_16_gram589_run0 := by decide +kernel

private def box27686_16_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram589_run0.bind (run row27686Orientation.signs 32 0x984084a7a47587a375a380a387938493a0739073807354715371a3517351703140319840974084a7a4754375705487a375a380a387938493907354715371a3517351a0517031503140319840974084a7a4754375a175705487a375a380a3849354715371a3517351a051703150314031984084a7a4754375a17587a375a380a3849354715371a3517351a05150314031984084a7a4754375a17587a375a3))).map Grid.toRows)
private def box27686_16_gram589_run32 : Option (Grid 12) := box27686_16_gram589_run32Rows.map Grid.ofRows
private theorem box27686_16_gram589_run32_eq : (box27686_16_gram589_run0.bind (run row27686Orientation.signs 32 0x984084a7a47587a375a380a387938493a0739073807354715371a3517351703140319840974084a7a4754375705487a375a380a387938493907354715371a3517351a0517031503140319840974084a7a4754375a175705487a375a380a3849354715371a3517351a051703150314031984084a7a4754375a17587a375a380a3849354715371a3517351a05150314031984084a7a4754375a17587a375a3)) = box27686_16_gram589_run32 := by decide +kernel

private def box27686_16_gram589_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram589_run32.bind (run row27686Orientation.signs 32 0x984084a7a47587a375a380a387938493a0739073807354715371a3517351703140319840974084a7a4754375705487a375a380a387938493907354715371a3517351a0517031503140319840974084a7a4754375a175705487a375a380a3))).map Grid.toRows)
private def box27686_16_gram589_run64 : Option (Grid 12) := box27686_16_gram589_run64Rows.map Grid.ofRows
private theorem box27686_16_gram589_run64_eq : (box27686_16_gram589_run32.bind (run row27686Orientation.signs 32 0x984084a7a47587a375a380a387938493a0739073807354715371a3517351703140319840974084a7a4754375705487a375a380a387938493907354715371a3517351a0517031503140319840974084a7a4754375a175705487a375a380a3)) = box27686_16_gram589_run64 := by decide +kernel

private def box27686_16_gram589_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram589_run64.bind (run row27686Orientation.signs 15 0x984084a7a47587a375a380a387938493a0739073807354715371a3517351))).map Grid.toRows)
private def box27686_16_gram589_run96 : Option (Grid 12) := box27686_16_gram589_run96Rows.map Grid.ofRows
private theorem box27686_16_gram589_run96_eq : (box27686_16_gram589_run64.bind (run row27686Orientation.signs 15 0x984084a7a47587a375a380a387938493a0739073807354715371a3517351)) = box27686_16_gram589_run96 := by decide +kernel

private theorem box27686_16_gram589_run : box27686_16_gram587_right.bind (run row27686Orientation.signs 111 0x984084a7a47587a375a380a387938493a0739073807354715371a3517351703140319840974084a7a4754375705487a375a380a387938493907354715371a3517351a0517031503140319840974084a7a4754375a175705487a375a380a3849354715371a3517351a051703150314031984084a7a4754375a17587a375a380a3849354715371a3517351a05150314031984084a7a4754375a17587a375a380a3849354715371a3517351a0515031403192304375a17598a375a35371a4517351a940a475a17575a3a3517351a05150315073a47154715371437197417031) = box27686_16_gram589_run96 :=
  run_from_eq row27686Orientation.signs 32 79 0x984084a7a47587a375a380a387938493a0739073807354715371a3517351703140319840974084a7a4754375705487a375a380a387938493907354715371a3517351a0517031503140319840974084a7a4754375a175705487a375a380a3849354715371a3517351a051703150314031984084a7a4754375a17587a375a380a3849354715371a3517351a05150314031984084a7a4754375a17587a375a380a3849354715371a3517351a0515031403192304375a17598a375a35371a4517351a940a475a17575a3a3517351a05150315073a47154715371437197417031 box27686_16_gram589_run0_eq (run_from_eq row27686Orientation.signs 32 47 0x984084a7a47587a375a380a387938493a0739073807354715371a3517351703140319840974084a7a4754375705487a375a380a387938493907354715371a3517351a0517031503140319840974084a7a4754375a175705487a375a380a3849354715371a3517351a051703150314031984084a7a4754375a17587a375a380a3849354715371a3517351a05150314031984084a7a4754375a17587a375a3 box27686_16_gram589_run32_eq (run_from_eq row27686Orientation.signs 32 15 0x984084a7a47587a375a380a387938493a0739073807354715371a3517351703140319840974084a7a4754375705487a375a380a387938493907354715371a3517351a0517031503140319840974084a7a4754375a175705487a375a380a3 box27686_16_gram589_run64_eq (box27686_16_gram589_run96_eq)))

private def box27686_16_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram589_run96 0 0 1 10 (180288527563787) false).map Grid.toRows)
private def box27686_16_gram589_left : Option (Grid 12) := box27686_16_gram589_leftRows.map Grid.ofRows
private theorem box27686_16_gram589_left_eq : splitChild? row27686Orientation.signs box27686_16_gram589_run96 0 0 1 10 (180288527563787) false = box27686_16_gram589_left := by decide +kernel

private def box27686_16_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram589_run96 0 0 1 10 (180288527563787) true).map Grid.toRows)
private def box27686_16_gram589_right : Option (Grid 12) := box27686_16_gram589_rightRows.map Grid.ofRows
private theorem box27686_16_gram589_right_eq : splitChild? row27686Orientation.signs box27686_16_gram589_run96 0 0 1 10 (180288527563787) true = box27686_16_gram589_right := by decide +kernel

private def box27686_16_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram589_left.bind (run row27686Orientation.signs 32 0x437575a370a3a273907354715371a351735175a35371a351703175a370a35371a351735140319740437575a3907354715371a3517351703140319740437575a354715371a35173517031403175a370a35371a3517351a05175a35371a351437575a3907354715371a35175a35371a35175a3537175a3a35173515371))).map Grid.toRows)
private def box27686_16_gram590_run0 : Option (Grid 12) := box27686_16_gram590_run0Rows.map Grid.ofRows
private theorem box27686_16_gram590_run0_eq : (box27686_16_gram589_left.bind (run row27686Orientation.signs 32 0x437575a370a3a273907354715371a351735175a35371a351703175a370a35371a351735140319740437575a3907354715371a3517351703140319740437575a354715371a35173517031403175a370a35371a3517351a05175a35371a351437575a3907354715371a35175a35371a35175a3537175a3a35173515371)) = box27686_16_gram590_run0 := by decide +kernel

private def box27686_16_gram590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram590_run0.bind (run row27686Orientation.signs 30 0x437575a370a3a273907354715371a351735175a35371a351703175a370a35371a351735140319740437575a3907354715371a3517351703140319740))).map Grid.toRows)
private def box27686_16_gram590_run32 : Option (Grid 12) := box27686_16_gram590_run32Rows.map Grid.ofRows
private theorem box27686_16_gram590_run32_eq : (box27686_16_gram590_run0.bind (run row27686Orientation.signs 30 0x437575a370a3a273907354715371a351735175a35371a351703175a370a35371a351735140319740437575a3907354715371a3517351703140319740)) = box27686_16_gram590_run32 := by decide +kernel

private theorem box27686_16_gram590_run : box27686_16_gram589_left.bind (run row27686Orientation.signs 62 0x437575a370a3a273907354715371a351735175a35371a351703175a370a35371a351735140319740437575a3907354715371a3517351703140319740437575a354715371a35173517031403175a370a35371a3517351a05175a35371a351437575a3907354715371a35175a35371a35175a3537175a3a35173515371) = box27686_16_gram590_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x437575a370a3a273907354715371a351735175a35371a351703175a370a35371a351735140319740437575a3907354715371a3517351703140319740437575a354715371a35173517031403175a370a35371a3517351a05175a35371a351437575a3907354715371a35175a35371a35175a3537175a3a35173515371 box27686_16_gram590_run0_eq (box27686_16_gram590_run32_eq)

private def box27686_16_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram590_run32 0 0 1 7 (-127870802322059) false).map Grid.toRows)
private def box27686_16_gram590_left : Option (Grid 12) := box27686_16_gram590_leftRows.map Grid.ofRows
private theorem box27686_16_gram590_left_eq : splitChild? row27686Orientation.signs box27686_16_gram590_run32 0 0 1 7 (-127870802322059) false = box27686_16_gram590_left := by decide +kernel

private def box27686_16_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram590_run32 0 0 1 7 (-127870802322059) true).map Grid.toRows)
private def box27686_16_gram590_right : Option (Grid 12) := box27686_16_gram590_rightRows.map Grid.ofRows
private theorem box27686_16_gram590_right_eq : splitChild? row27686Orientation.signs box27686_16_gram590_run32 0 0 1 7 (-127870802322059) true = box27686_16_gram590_right := by decide +kernel

private def box27686_16_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram590_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_16_gram591_run0 : Option (Grid 12) := box27686_16_gram591_run0Rows.map Grid.ofRows
private theorem box27686_16_gram591_run0_eq : (box27686_16_gram590_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_16_gram591_run0 := by decide +kernel

private theorem box27686_16_gram591_run : box27686_16_gram590_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_16_gram591_run0 :=
  box27686_16_gram591_run0_eq

def box27686_16_gram591 : Tree 12 := .close 1 0x7531
private theorem box27686_16_gram591_checked : box27686_16_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram590_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram591_run (by decide +kernel)

private def box27686_16_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram590_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573a27352732173b3a2b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a05170517031503132a09740b7a8b39887a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a35173517031403132a09740437587a375a38793a27390735371a3517351a051705170315031403132a09740437575a3a2739073a471547153714371a3517351705170315031403132a09740))).map Grid.toRows)
private def box27686_16_gram592_run0 : Option (Grid 12) := box27686_16_gram592_run0Rows.map Grid.ofRows
private theorem box27686_16_gram592_run0_eq : (box27686_16_gram590_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573a27352732173b3a2b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a05170517031503132a09740b7a8b39887a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a35173517031403132a09740437587a375a38793a27390735371a3517351a051705170315031403132a09740437575a3a2739073a471547153714371a3517351705170315031403132a09740)) = box27686_16_gram592_run0 := by decide +kernel

private def box27686_16_gram592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram592_run0.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573a27352732173b3a2b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a05170517031503132a09740b7a8b39887a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a35173517031403132a09740))).map Grid.toRows)
private def box27686_16_gram592_run32 : Option (Grid 12) := box27686_16_gram592_run32Rows.map Grid.ofRows
private theorem box27686_16_gram592_run32_eq : (box27686_16_gram592_run0.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573a27352732173b3a2b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a05170517031503132a09740b7a8b39887a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a35173517031403132a09740)) = box27686_16_gram592_run32 := by decide +kernel

private def box27686_16_gram592_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram592_run32.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573a27352732173b3a2b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a05170517031503132a09740b7a8b39887a375a3))).map Grid.toRows)
private def box27686_16_gram592_run64 : Option (Grid 12) := box27686_16_gram592_run64Rows.map Grid.ofRows
private theorem box27686_16_gram592_run64_eq : (box27686_16_gram592_run32.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573a27352732173b3a2b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a05170517031503132a09740b7a8b39887a375a3)) = box27686_16_gram592_run64 := by decide +kernel

private def box27686_16_gram592_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram592_run64.bind (run row27686Orientation.signs 13 0xa15252b6b2a3b573a27352732173b3a2b792ba32a351735192a0))).map Grid.toRows)
private def box27686_16_gram592_run96 : Option (Grid 12) := box27686_16_gram592_run96Rows.map Grid.ofRows
private theorem box27686_16_gram592_run96_eq : (box27686_16_gram592_run64.bind (run row27686Orientation.signs 13 0xa15252b6b2a3b573a27352732173b3a2b792ba32a351735192a0)) = box27686_16_gram592_run96 := by decide +kernel

private theorem box27686_16_gram592_run : box27686_16_gram590_right.bind (run row27686Orientation.signs 109 0xa15252b6b2a3b573a27352732173b3a2b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a05170517031503132a09740b7a8b39887a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a35173517031403132a09740437587a375a38793a27390735371a3517351a051705170315031403132a09740437575a3a2739073a471547153714371a3517351705170315031403132a09740) = box27686_16_gram592_run96 :=
  run_from_eq row27686Orientation.signs 32 77 0xa15252b6b2a3b573a27352732173b3a2b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a05170517031503132a09740b7a8b39887a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a35173517031403132a09740437587a375a38793a27390735371a3517351a051705170315031403132a09740437575a3a2739073a471547153714371a3517351705170315031403132a09740 box27686_16_gram592_run0_eq (run_from_eq row27686Orientation.signs 32 45 0xa15252b6b2a3b573a27352732173b3a2b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a05170517031503132a09740b7a8b39887a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a35173517031403132a09740 box27686_16_gram592_run32_eq (run_from_eq row27686Orientation.signs 32 13 0xa15252b6b2a3b573a27352732173b3a2b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a05170517031503132a09740b7a8b39887a375a3 box27686_16_gram592_run64_eq (box27686_16_gram592_run96_eq)))

def box27686_16_gram592 : Tree 12 := .close 109 0xa15252b6b2a3b573a27352732173b3a2b792ba32a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a05170517031503132a09740b7a8b39887a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a35173517031403132a09740437587a375a38793a27390735371a3517351a051705170315031403132a09740437575a3a2739073a471547153714371a3517351705170315031403132a09740
private theorem box27686_16_gram592_checked : box27686_16_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram590_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram592_run (by decide +kernel)

def box27686_16_gram590 : Tree 12 := .split 62 0x437575a370a3a273907354715371a351735175a35371a351703175a370a35371a351735140319740437575a3907354715371a3517351703140319740437575a354715371a35173517031403175a370a35371a3517351a05175a35371a351437575a3907354715371a35175a35371a35175a3537175a3a35173515371 1 7 (-127870802322059) box27686_16_gram591 box27686_16_gram592
private theorem box27686_16_gram590_checked : box27686_16_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram589_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram590_run box27686_16_gram590_left_eq box27686_16_gram590_right_eq box27686_16_gram591_checked box27686_16_gram592_checked

private def box27686_16_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram589_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_16_gram593_run0 : Option (Grid 12) := box27686_16_gram593_run0Rows.map Grid.ofRows
private theorem box27686_16_gram593_run0_eq : (box27686_16_gram589_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_16_gram593_run0 := by decide +kernel

private theorem box27686_16_gram593_run : box27686_16_gram589_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_16_gram593_run0 :=
  box27686_16_gram593_run0_eq

def box27686_16_gram593 : Tree 12 := .close 1 0xa031
private theorem box27686_16_gram593_checked : box27686_16_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram589_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram593_run (by decide +kernel)

def box27686_16_gram589 : Tree 12 := .split 111 0x984084a7a47587a375a380a387938493a0739073807354715371a3517351703140319840974084a7a4754375705487a375a380a387938493907354715371a3517351a0517031503140319840974084a7a4754375a175705487a375a380a3849354715371a3517351a051703150314031984084a7a4754375a17587a375a380a3849354715371a3517351a05150314031984084a7a4754375a17587a375a380a3849354715371a3517351a0515031403192304375a17598a375a35371a4517351a940a475a17575a3a3517351a05150315073a47154715371437197417031 1 10 (180288527563787) box27686_16_gram590 box27686_16_gram593
private theorem box27686_16_gram589_checked : box27686_16_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram587_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram589_run box27686_16_gram589_left_eq box27686_16_gram589_right_eq box27686_16_gram590_checked box27686_16_gram593_checked

def box27686_16_gram587 : Tree 12 := .split 3 0x75a3a351a931 1 7 (-141162043271351) box27686_16_gram588 box27686_16_gram589
private theorem box27686_16_gram587_checked : box27686_16_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram563_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram587_run box27686_16_gram587_left_eq box27686_16_gram587_right_eq box27686_16_gram588_checked box27686_16_gram589_checked

def box27686_16_gram563 : Tree 12 := .split 1 0x9173 1 10 (160753824860104) box27686_16_gram564 box27686_16_gram587
private theorem box27686_16_gram563_checked : box27686_16_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram562_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram563_run box27686_16_gram563_left_eq box27686_16_gram563_right_eq box27686_16_gram564_checked box27686_16_gram587_checked

private def box27686_16_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram562_right.bind (run row27686Orientation.signs 7 0x73212130321071a5217332717531))).map Grid.toRows)
private def box27686_16_gram594_run0 : Option (Grid 12) := box27686_16_gram594_run0Rows.map Grid.ofRows
private theorem box27686_16_gram594_run0_eq : (box27686_16_gram562_right.bind (run row27686Orientation.signs 7 0x73212130321071a5217332717531)) = box27686_16_gram594_run0 := by decide +kernel

private theorem box27686_16_gram594_run : box27686_16_gram562_right.bind (run row27686Orientation.signs 7 0x73212130321071a5217332717531) = box27686_16_gram594_run0 :=
  box27686_16_gram594_run0_eq

def box27686_16_gram594 : Tree 12 := .close 7 0x73212130321071a5217332717531
private theorem box27686_16_gram594_checked : box27686_16_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram562_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram594_run (by decide +kernel)

def box27686_16_gram562 : Tree 12 := .split 0 0x0 3 7 (63678530527681) box27686_16_gram563 box27686_16_gram594
theorem box27686_16_gram562_checked : box27686_16_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram518_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram562_run box27686_16_gram562_left_eq box27686_16_gram562_right_eq box27686_16_gram563_checked box27686_16_gram594_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
