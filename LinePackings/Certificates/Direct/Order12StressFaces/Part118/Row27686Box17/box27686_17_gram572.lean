module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_17_gram572_run : box27686_17_gram532_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram532_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram532_right

private def box27686_17_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram532_right 0 0 3 7 (64034474783213) false).map Grid.toRows)
private def box27686_17_gram572_left : Option (Grid 12) := box27686_17_gram572_leftRows.map Grid.ofRows
private theorem box27686_17_gram572_left_eq : splitChild? row27686Orientation.signs box27686_17_gram532_right 0 0 3 7 (64034474783213) false = box27686_17_gram572_left := by decide +kernel

private def box27686_17_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram532_right 0 0 3 7 (64034474783213) true).map Grid.toRows)
private def box27686_17_gram572_right : Option (Grid 12) := box27686_17_gram572_rightRows.map Grid.ofRows
private theorem box27686_17_gram572_right_eq : splitChild? row27686Orientation.signs box27686_17_gram532_right 0 0 3 7 (64034474783213) true = box27686_17_gram572_right := by decide +kernel

private def box27686_17_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram572_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_17_gram573_run0 : Option (Grid 12) := box27686_17_gram573_run0Rows.map Grid.ofRows
private theorem box27686_17_gram573_run0_eq : (box27686_17_gram572_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_17_gram573_run0 := by decide +kernel

private theorem box27686_17_gram573_run : box27686_17_gram572_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_17_gram573_run0 :=
  box27686_17_gram573_run0_eq

private def box27686_17_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram573_run0 0 0 1 10 (161028099272603) false).map Grid.toRows)
private def box27686_17_gram573_left : Option (Grid 12) := box27686_17_gram573_leftRows.map Grid.ofRows
private theorem box27686_17_gram573_left_eq : splitChild? row27686Orientation.signs box27686_17_gram573_run0 0 0 1 10 (161028099272603) false = box27686_17_gram573_left := by decide +kernel

private def box27686_17_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram573_run0 0 0 1 10 (161028099272603) true).map Grid.toRows)
private def box27686_17_gram573_right : Option (Grid 12) := box27686_17_gram573_rightRows.map Grid.ofRows
private theorem box27686_17_gram573_right_eq : splitChild? row27686Orientation.signs box27686_17_gram573_run0 0 0 1 10 (161028099272603) true = box27686_17_gram573_right := by decide +kernel

private theorem box27686_17_gram574_run : box27686_17_gram573_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram573_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram573_left

private def box27686_17_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram573_left 0 0 1 7 (-152638577646603) false).map Grid.toRows)
private def box27686_17_gram574_left : Option (Grid 12) := box27686_17_gram574_leftRows.map Grid.ofRows
private theorem box27686_17_gram574_left_eq : splitChild? row27686Orientation.signs box27686_17_gram573_left 0 0 1 7 (-152638577646603) false = box27686_17_gram574_left := by decide +kernel

private def box27686_17_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram573_left 0 0 1 7 (-152638577646603) true).map Grid.toRows)
private def box27686_17_gram574_right : Option (Grid 12) := box27686_17_gram574_rightRows.map Grid.ofRows
private theorem box27686_17_gram574_right_eq : splitChild? row27686Orientation.signs box27686_17_gram573_left 0 0 1 7 (-152638577646603) true = box27686_17_gram574_right := by decide +kernel

private def box27686_17_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram574_left.bind (run row27686Orientation.signs 6 0x321021a771a575a132717531))).map Grid.toRows)
private def box27686_17_gram575_run0 : Option (Grid 12) := box27686_17_gram575_run0Rows.map Grid.ofRows
private theorem box27686_17_gram575_run0_eq : (box27686_17_gram574_left.bind (run row27686Orientation.signs 6 0x321021a771a575a132717531)) = box27686_17_gram575_run0 := by decide +kernel

private theorem box27686_17_gram575_run : box27686_17_gram574_left.bind (run row27686Orientation.signs 6 0x321021a771a575a132717531) = box27686_17_gram575_run0 :=
  box27686_17_gram575_run0_eq

def box27686_17_gram575 : Tree 12 := .close 6 0x321021a771a575a132717531
private theorem box27686_17_gram575_checked : box27686_17_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram574_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram575_run (by decide +kernel)

private def box27686_17_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram574_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741))).map Grid.toRows)
private def box27686_17_gram576_run0 : Option (Grid 12) := box27686_17_gram576_run0Rows.map Grid.ofRows
private theorem box27686_17_gram576_run0_eq : (box27686_17_gram574_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741)) = box27686_17_gram576_run0 := by decide +kernel

private theorem box27686_17_gram576_run : box27686_17_gram574_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741) = box27686_17_gram576_run0 :=
  box27686_17_gram576_run0_eq

private def box27686_17_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram576_run0 0 0 3 7 (40188086196931) false).map Grid.toRows)
private def box27686_17_gram576_left : Option (Grid 12) := box27686_17_gram576_leftRows.map Grid.ofRows
private theorem box27686_17_gram576_left_eq : splitChild? row27686Orientation.signs box27686_17_gram576_run0 0 0 3 7 (40188086196931) false = box27686_17_gram576_left := by decide +kernel

private def box27686_17_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram576_run0 0 0 3 7 (40188086196931) true).map Grid.toRows)
private def box27686_17_gram576_right : Option (Grid 12) := box27686_17_gram576_rightRows.map Grid.ofRows
private theorem box27686_17_gram576_right_eq : splitChild? row27686Orientation.signs box27686_17_gram576_run0 0 0 3 7 (40188086196931) true = box27686_17_gram576_right := by decide +kernel

private def box27686_17_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram576_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_17_gram577_run0 : Option (Grid 12) := box27686_17_gram577_run0Rows.map Grid.ofRows
private theorem box27686_17_gram577_run0_eq : (box27686_17_gram576_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_17_gram577_run0 := by decide +kernel

private theorem box27686_17_gram577_run : box27686_17_gram576_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_17_gram577_run0 :=
  box27686_17_gram577_run0_eq

private def box27686_17_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram577_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
private def box27686_17_gram577_left : Option (Grid 12) := box27686_17_gram577_leftRows.map Grid.ofRows
private theorem box27686_17_gram577_left_eq : splitChild? row27686Orientation.signs box27686_17_gram577_run0 0 0 1 10 (137985745758451) false = box27686_17_gram577_left := by decide +kernel

private def box27686_17_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram577_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
private def box27686_17_gram577_right : Option (Grid 12) := box27686_17_gram577_rightRows.map Grid.ofRows
private theorem box27686_17_gram577_right_eq : splitChild? row27686Orientation.signs box27686_17_gram577_run0 0 0 1 10 (137985745758451) true = box27686_17_gram577_right := by decide +kernel

private def box27686_17_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram577_left.bind (run row27686Orientation.signs 6 0xa0514375507375a154a1a471))).map Grid.toRows)
private def box27686_17_gram578_run0 : Option (Grid 12) := box27686_17_gram578_run0Rows.map Grid.ofRows
private theorem box27686_17_gram578_run0_eq : (box27686_17_gram577_left.bind (run row27686Orientation.signs 6 0xa0514375507375a154a1a471)) = box27686_17_gram578_run0 := by decide +kernel

private theorem box27686_17_gram578_run : box27686_17_gram577_left.bind (run row27686Orientation.signs 6 0xa0514375507375a154a1a471) = box27686_17_gram578_run0 :=
  box27686_17_gram578_run0_eq

private def box27686_17_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram578_run0 0 0 1 7 (-133790984945451) false).map Grid.toRows)
private def box27686_17_gram578_left : Option (Grid 12) := box27686_17_gram578_leftRows.map Grid.ofRows
private theorem box27686_17_gram578_left_eq : splitChild? row27686Orientation.signs box27686_17_gram578_run0 0 0 1 7 (-133790984945451) false = box27686_17_gram578_left := by decide +kernel

private def box27686_17_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram578_run0 0 0 1 7 (-133790984945451) true).map Grid.toRows)
private def box27686_17_gram578_right : Option (Grid 12) := box27686_17_gram578_rightRows.map Grid.ofRows
private theorem box27686_17_gram578_right_eq : splitChild? row27686Orientation.signs box27686_17_gram578_run0 0 0 1 7 (-133790984945451) true = box27686_17_gram578_right := by decide +kernel

private def box27686_17_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram578_left.bind (run row27686Orientation.signs 31 0xa983a34198a0a4909870a940a983907380734351403198709740a37587a380a3a0739073547153714351a34140319740a37575a1a4715471437175317031))).map Grid.toRows)
private def box27686_17_gram579_run0 : Option (Grid 12) := box27686_17_gram579_run0Rows.map Grid.ofRows
private theorem box27686_17_gram579_run0_eq : (box27686_17_gram578_left.bind (run row27686Orientation.signs 31 0xa983a34198a0a4909870a940a983907380734351403198709740a37587a380a3a0739073547153714351a34140319740a37575a1a4715471437175317031)) = box27686_17_gram579_run0 := by decide +kernel

private theorem box27686_17_gram579_run : box27686_17_gram578_left.bind (run row27686Orientation.signs 31 0xa983a34198a0a4909870a940a983907380734351403198709740a37587a380a3a0739073547153714351a34140319740a37575a1a4715471437175317031) = box27686_17_gram579_run0 :=
  box27686_17_gram579_run0_eq

def box27686_17_gram579 : Tree 12 := .close 31 0xa983a34198a0a4909870a940a983907380734351403198709740a37587a380a3a0739073547153714351a34140319740a37575a1a4715471437175317031
private theorem box27686_17_gram579_checked : box27686_17_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram578_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram579_run (by decide +kernel)

private def box27686_17_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram578_right.bind (run row27686Orientation.signs 6 0x974087a3a3414031a4714371))).map Grid.toRows)
private def box27686_17_gram580_run0 : Option (Grid 12) := box27686_17_gram580_run0Rows.map Grid.ofRows
private theorem box27686_17_gram580_run0_eq : (box27686_17_gram578_right.bind (run row27686Orientation.signs 6 0x974087a3a3414031a4714371)) = box27686_17_gram580_run0 := by decide +kernel

private theorem box27686_17_gram580_run : box27686_17_gram578_right.bind (run row27686Orientation.signs 6 0x974087a3a3414031a4714371) = box27686_17_gram580_run0 :=
  box27686_17_gram580_run0_eq

private def box27686_17_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram580_run0 0 0 3 7 (28264891903790) false).map Grid.toRows)
private def box27686_17_gram580_left : Option (Grid 12) := box27686_17_gram580_leftRows.map Grid.ofRows
private theorem box27686_17_gram580_left_eq : splitChild? row27686Orientation.signs box27686_17_gram580_run0 0 0 3 7 (28264891903790) false = box27686_17_gram580_left := by decide +kernel

private def box27686_17_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram580_run0 0 0 3 7 (28264891903790) true).map Grid.toRows)
private def box27686_17_gram580_right : Option (Grid 12) := box27686_17_gram580_rightRows.map Grid.ofRows
private theorem box27686_17_gram580_right_eq : splitChild? row27686Orientation.signs box27686_17_gram580_run0 0 0 3 7 (28264891903790) true = box27686_17_gram580_right := by decide +kernel

private def box27686_17_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram580_left.bind (run row27686Orientation.signs 23 0xa094a983a073a34198a0a490a940984084a787938493a983a073907380739871a3414031974087a3917343717031))).map Grid.toRows)
private def box27686_17_gram581_run0 : Option (Grid 12) := box27686_17_gram581_run0Rows.map Grid.ofRows
private theorem box27686_17_gram581_run0_eq : (box27686_17_gram580_left.bind (run row27686Orientation.signs 23 0xa094a983a073a34198a0a490a940984084a787938493a983a073907380739871a3414031974087a3917343717031)) = box27686_17_gram581_run0 := by decide +kernel

private theorem box27686_17_gram581_run : box27686_17_gram580_left.bind (run row27686Orientation.signs 23 0xa094a983a073a34198a0a490a940984084a787938493a983a073907380739871a3414031974087a3917343717031) = box27686_17_gram581_run0 :=
  box27686_17_gram581_run0_eq

def box27686_17_gram581 : Tree 12 := .close 23 0xa094a983a073a34198a0a490a940984084a787938493a983a073907380739871a3414031974087a3917343717031
private theorem box27686_17_gram581_checked : box27686_17_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram580_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram581_run (by decide +kernel)

private def box27686_17_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram580_right.bind (run row27686Orientation.signs 15 0xa983a34198a0a490a940a983a0739073a341403198709740807343717031))).map Grid.toRows)
private def box27686_17_gram582_run0 : Option (Grid 12) := box27686_17_gram582_run0Rows.map Grid.ofRows
private theorem box27686_17_gram582_run0_eq : (box27686_17_gram580_right.bind (run row27686Orientation.signs 15 0xa983a34198a0a490a940a983a0739073a341403198709740807343717031)) = box27686_17_gram582_run0 := by decide +kernel

private theorem box27686_17_gram582_run : box27686_17_gram580_right.bind (run row27686Orientation.signs 15 0xa983a34198a0a490a940a983a0739073a341403198709740807343717031) = box27686_17_gram582_run0 :=
  box27686_17_gram582_run0_eq

def box27686_17_gram582 : Tree 12 := .close 15 0xa983a34198a0a490a940a983a0739073a341403198709740807343717031
private theorem box27686_17_gram582_checked : box27686_17_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram580_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram582_run (by decide +kernel)

def box27686_17_gram580 : Tree 12 := .split 6 0x974087a3a3414031a4714371 3 7 (28264891903790) box27686_17_gram581 box27686_17_gram582
private theorem box27686_17_gram580_checked : box27686_17_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram578_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram580_run box27686_17_gram580_left_eq box27686_17_gram580_right_eq box27686_17_gram581_checked box27686_17_gram582_checked

def box27686_17_gram578 : Tree 12 := .split 6 0xa0514375507375a154a1a471 1 7 (-133790984945451) box27686_17_gram579 box27686_17_gram580
private theorem box27686_17_gram578_checked : box27686_17_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram577_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram578_run box27686_17_gram578_left_eq box27686_17_gram578_right_eq box27686_17_gram579_checked box27686_17_gram580_checked

private def box27686_17_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram577_right.bind (run row27686Orientation.signs 4 0xa0514375507354a1))).map Grid.toRows)
private def box27686_17_gram583_run0 : Option (Grid 12) := box27686_17_gram583_run0Rows.map Grid.ofRows
private theorem box27686_17_gram583_run0_eq : (box27686_17_gram577_right.bind (run row27686Orientation.signs 4 0xa0514375507354a1)) = box27686_17_gram583_run0 := by decide +kernel

private theorem box27686_17_gram583_run : box27686_17_gram577_right.bind (run row27686Orientation.signs 4 0xa0514375507354a1) = box27686_17_gram583_run0 :=
  box27686_17_gram583_run0_eq

private def box27686_17_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram583_run0 0 0 1 7 (-133790984945451) false).map Grid.toRows)
private def box27686_17_gram583_left : Option (Grid 12) := box27686_17_gram583_leftRows.map Grid.ofRows
private theorem box27686_17_gram583_left_eq : splitChild? row27686Orientation.signs box27686_17_gram583_run0 0 0 1 7 (-133790984945451) false = box27686_17_gram583_left := by decide +kernel

private def box27686_17_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram583_run0 0 0 1 7 (-133790984945451) true).map Grid.toRows)
private def box27686_17_gram583_right : Option (Grid 12) := box27686_17_gram583_rightRows.map Grid.ofRows
private theorem box27686_17_gram583_right_eq : splitChild? row27686Orientation.signs box27686_17_gram583_run0 0 0 1 7 (-133790984945451) true = box27686_17_gram583_right := by decide +kernel

private def box27686_17_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram583_left.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_17_gram584_run0 : Option (Grid 12) := box27686_17_gram584_run0Rows.map Grid.ofRows
private theorem box27686_17_gram584_run0_eq : (box27686_17_gram583_left.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_17_gram584_run0 := by decide +kernel

private theorem box27686_17_gram584_run : box27686_17_gram583_left.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_17_gram584_run0 :=
  box27686_17_gram584_run0_eq

def box27686_17_gram584 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_17_gram584_checked : box27686_17_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram583_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram584_run (by decide +kernel)

private def box27686_17_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram583_right.bind (run row27686Orientation.signs 8 0x98a3a940a341a041403175a1a4714371))).map Grid.toRows)
private def box27686_17_gram585_run0 : Option (Grid 12) := box27686_17_gram585_run0Rows.map Grid.ofRows
private theorem box27686_17_gram585_run0_eq : (box27686_17_gram583_right.bind (run row27686Orientation.signs 8 0x98a3a940a341a041403175a1a4714371)) = box27686_17_gram585_run0 := by decide +kernel

private theorem box27686_17_gram585_run : box27686_17_gram583_right.bind (run row27686Orientation.signs 8 0x98a3a940a341a041403175a1a4714371) = box27686_17_gram585_run0 :=
  box27686_17_gram585_run0_eq

private def box27686_17_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram585_run0 0 0 3 7 (28264891903790) false).map Grid.toRows)
private def box27686_17_gram585_left : Option (Grid 12) := box27686_17_gram585_leftRows.map Grid.ofRows
private theorem box27686_17_gram585_left_eq : splitChild? row27686Orientation.signs box27686_17_gram585_run0 0 0 3 7 (28264891903790) false = box27686_17_gram585_left := by decide +kernel

private def box27686_17_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram585_run0 0 0 3 7 (28264891903790) true).map Grid.toRows)
private def box27686_17_gram585_right : Option (Grid 12) := box27686_17_gram585_rightRows.map Grid.ofRows
private theorem box27686_17_gram585_right_eq : splitChild? row27686Orientation.signs box27686_17_gram585_run0 0 0 3 7 (28264891903790) true = box27686_17_gram585_right := by decide +kernel

private def box27686_17_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram585_left.bind (run row27686Orientation.signs 19 0x90739840974084a7879390738073503140319840974084a787a380a38493a073537143717031))).map Grid.toRows)
private def box27686_17_gram586_run0 : Option (Grid 12) := box27686_17_gram586_run0Rows.map Grid.ofRows
private theorem box27686_17_gram586_run0_eq : (box27686_17_gram585_left.bind (run row27686Orientation.signs 19 0x90739840974084a7879390738073503140319840974084a787a380a38493a073537143717031)) = box27686_17_gram586_run0 := by decide +kernel

private theorem box27686_17_gram586_run : box27686_17_gram585_left.bind (run row27686Orientation.signs 19 0x90739840974084a7879390738073503140319840974084a787a380a38493a073537143717031) = box27686_17_gram586_run0 :=
  box27686_17_gram586_run0_eq

private def box27686_17_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram586_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram586_left : Option (Grid 12) := box27686_17_gram586_leftRows.map Grid.ofRows
private theorem box27686_17_gram586_left_eq : splitChild? row27686Orientation.signs box27686_17_gram586_run0 0 0 1 10 (149506922515527) false = box27686_17_gram586_left := by decide +kernel

private def box27686_17_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram586_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram586_right : Option (Grid 12) := box27686_17_gram586_rightRows.map Grid.ofRows
private theorem box27686_17_gram586_right_eq : splitChild? row27686Orientation.signs box27686_17_gram586_run0 0 0 1 10 (149506922515527) true = box27686_17_gram586_right := by decide +kernel

private def box27686_17_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram586_left.bind (run row27686Orientation.signs 11 0xa09490a3a983a341a490a940a983a073a471a051a341))).map Grid.toRows)
private def box27686_17_gram587_run0 : Option (Grid 12) := box27686_17_gram587_run0Rows.map Grid.ofRows
private theorem box27686_17_gram587_run0_eq : (box27686_17_gram586_left.bind (run row27686Orientation.signs 11 0xa09490a3a983a341a490a940a983a073a471a051a341)) = box27686_17_gram587_run0 := by decide +kernel

private theorem box27686_17_gram587_run : box27686_17_gram586_left.bind (run row27686Orientation.signs 11 0xa09490a3a983a341a490a940a983a073a471a051a341) = box27686_17_gram587_run0 :=
  box27686_17_gram587_run0_eq

def box27686_17_gram587 : Tree 12 := .close 11 0xa09490a3a983a341a490a940a983a073a471a051a341
private theorem box27686_17_gram587_checked : box27686_17_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram586_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram587_run (by decide +kernel)

private def box27686_17_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram586_right.bind (run row27686Orientation.signs 5 0xb78387a38793a3413270))).map Grid.toRows)
private def box27686_17_gram588_run0 : Option (Grid 12) := box27686_17_gram588_run0Rows.map Grid.ofRows
private theorem box27686_17_gram588_run0_eq : (box27686_17_gram586_right.bind (run row27686Orientation.signs 5 0xb78387a38793a3413270)) = box27686_17_gram588_run0 := by decide +kernel

private theorem box27686_17_gram588_run : box27686_17_gram586_right.bind (run row27686Orientation.signs 5 0xb78387a38793a3413270) = box27686_17_gram588_run0 :=
  box27686_17_gram588_run0_eq

private def box27686_17_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram588_run0 0 0 1 7 (-124367188594875) false).map Grid.toRows)
private def box27686_17_gram588_left : Option (Grid 12) := box27686_17_gram588_leftRows.map Grid.ofRows
private theorem box27686_17_gram588_left_eq : splitChild? row27686Orientation.signs box27686_17_gram588_run0 0 0 1 7 (-124367188594875) false = box27686_17_gram588_left := by decide +kernel

private def box27686_17_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram588_run0 0 0 1 7 (-124367188594875) true).map Grid.toRows)
private def box27686_17_gram588_right : Option (Grid 12) := box27686_17_gram588_rightRows.map Grid.ofRows
private theorem box27686_17_gram588_right_eq : splitChild? row27686Orientation.signs box27686_17_gram588_run0 0 0 1 7 (-124367188594875) true = box27686_17_gram588_right := by decide +kernel

private def box27686_17_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram588_left.bind (run row27686Orientation.signs 6 0x73a8a3758793987375a17531))).map Grid.toRows)
private def box27686_17_gram589_run0 : Option (Grid 12) := box27686_17_gram589_run0Rows.map Grid.ofRows
private theorem box27686_17_gram589_run0_eq : (box27686_17_gram588_left.bind (run row27686Orientation.signs 6 0x73a8a3758793987375a17531)) = box27686_17_gram589_run0 := by decide +kernel

private theorem box27686_17_gram589_run : box27686_17_gram588_left.bind (run row27686Orientation.signs 6 0x73a8a3758793987375a17531) = box27686_17_gram589_run0 :=
  box27686_17_gram589_run0_eq

def box27686_17_gram589 : Tree 12 := .close 6 0x73a8a3758793987375a17531
private theorem box27686_17_gram589_checked : box27686_17_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram588_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram589_run (by decide +kernel)

private def box27686_17_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram588_right.bind (run row27686Orientation.signs 22 0x52b6b265b2a3ba83b573a273527332a0b3a9b398b79497a375a3a9839873a273a34132a0a940a273a4714371))).map Grid.toRows)
private def box27686_17_gram590_run0 : Option (Grid 12) := box27686_17_gram590_run0Rows.map Grid.ofRows
private theorem box27686_17_gram590_run0_eq : (box27686_17_gram588_right.bind (run row27686Orientation.signs 22 0x52b6b265b2a3ba83b573a273527332a0b3a9b398b79497a375a3a9839873a273a34132a0a940a273a4714371)) = box27686_17_gram590_run0 := by decide +kernel

private theorem box27686_17_gram590_run : box27686_17_gram588_right.bind (run row27686Orientation.signs 22 0x52b6b265b2a3ba83b573a273527332a0b3a9b398b79497a375a3a9839873a273a34132a0a940a273a4714371) = box27686_17_gram590_run0 :=
  box27686_17_gram590_run0_eq

def box27686_17_gram590 : Tree 12 := .close 22 0x52b6b265b2a3ba83b573a273527332a0b3a9b398b79497a375a3a9839873a273a34132a0a940a273a4714371
private theorem box27686_17_gram590_checked : box27686_17_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram588_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram590_run (by decide +kernel)

def box27686_17_gram588 : Tree 12 := .split 5 0xb78387a38793a3413270 1 7 (-124367188594875) box27686_17_gram589 box27686_17_gram590
private theorem box27686_17_gram588_checked : box27686_17_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram586_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram588_run box27686_17_gram588_left_eq box27686_17_gram588_right_eq box27686_17_gram589_checked box27686_17_gram590_checked

def box27686_17_gram586 : Tree 12 := .split 19 0x90739840974084a7879390738073503140319840974084a787a380a38493a073537143717031 1 10 (149506922515527) box27686_17_gram587 box27686_17_gram588
private theorem box27686_17_gram586_checked : box27686_17_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram585_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram586_run box27686_17_gram586_left_eq box27686_17_gram586_right_eq box27686_17_gram587_checked box27686_17_gram588_checked

private def box27686_17_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram585_right.bind (run row27686Orientation.signs 29 0x73a8a37575a387935371a34198a0a4909840974075a38493a983a073907380737051a34150314031974084a7a37587a375a35371437175317031))).map Grid.toRows)
private def box27686_17_gram591_run0 : Option (Grid 12) := box27686_17_gram591_run0Rows.map Grid.ofRows
private theorem box27686_17_gram591_run0_eq : (box27686_17_gram585_right.bind (run row27686Orientation.signs 29 0x73a8a37575a387935371a34198a0a4909840974075a38493a983a073907380737051a34150314031974084a7a37587a375a35371437175317031)) = box27686_17_gram591_run0 := by decide +kernel

private theorem box27686_17_gram591_run : box27686_17_gram585_right.bind (run row27686Orientation.signs 29 0x73a8a37575a387935371a34198a0a4909840974075a38493a983a073907380737051a34150314031974084a7a37587a375a35371437175317031) = box27686_17_gram591_run0 :=
  box27686_17_gram591_run0_eq

def box27686_17_gram591 : Tree 12 := .close 29 0x73a8a37575a387935371a34198a0a4909840974075a38493a983a073907380737051a34150314031974084a7a37587a375a35371437175317031
private theorem box27686_17_gram591_checked : box27686_17_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram585_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram591_run (by decide +kernel)

def box27686_17_gram585 : Tree 12 := .split 8 0x98a3a940a341a041403175a1a4714371 3 7 (28264891903790) box27686_17_gram586 box27686_17_gram591
private theorem box27686_17_gram585_checked : box27686_17_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram583_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram585_run box27686_17_gram585_left_eq box27686_17_gram585_right_eq box27686_17_gram586_checked box27686_17_gram591_checked

def box27686_17_gram583 : Tree 12 := .split 4 0xa0514375507354a1 1 7 (-133790984945451) box27686_17_gram584 box27686_17_gram585
private theorem box27686_17_gram583_checked : box27686_17_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram577_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram583_run box27686_17_gram583_left_eq box27686_17_gram583_right_eq box27686_17_gram584_checked box27686_17_gram585_checked

def box27686_17_gram577 : Tree 12 := .split 1 0x7031 1 10 (137985745758451) box27686_17_gram578 box27686_17_gram583
private theorem box27686_17_gram577_checked : box27686_17_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram576_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram577_run box27686_17_gram577_left_eq box27686_17_gram577_right_eq box27686_17_gram578_checked box27686_17_gram583_checked

private def box27686_17_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram576_right.bind (run row27686Orientation.signs 3 0x507375317031))).map Grid.toRows)
private def box27686_17_gram592_run0 : Option (Grid 12) := box27686_17_gram592_run0Rows.map Grid.ofRows
private theorem box27686_17_gram592_run0_eq : (box27686_17_gram576_right.bind (run row27686Orientation.signs 3 0x507375317031)) = box27686_17_gram592_run0 := by decide +kernel

private theorem box27686_17_gram592_run : box27686_17_gram576_right.bind (run row27686Orientation.signs 3 0x507375317031) = box27686_17_gram592_run0 :=
  box27686_17_gram592_run0_eq

private def box27686_17_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram592_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
private def box27686_17_gram592_left : Option (Grid 12) := box27686_17_gram592_leftRows.map Grid.ofRows
private theorem box27686_17_gram592_left_eq : splitChild? row27686Orientation.signs box27686_17_gram592_run0 0 0 1 10 (137985745758451) false = box27686_17_gram592_left := by decide +kernel

private def box27686_17_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram592_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
private def box27686_17_gram592_right : Option (Grid 12) := box27686_17_gram592_rightRows.map Grid.ofRows
private theorem box27686_17_gram592_right_eq : splitChild? row27686Orientation.signs box27686_17_gram592_run0 0 0 1 10 (137985745758451) true = box27686_17_gram592_right := by decide +kernel

private def box27686_17_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram592_left.bind (run row27686Orientation.signs 3 0x435154a1a051))).map Grid.toRows)
private def box27686_17_gram593_run0 : Option (Grid 12) := box27686_17_gram593_run0Rows.map Grid.ofRows
private theorem box27686_17_gram593_run0_eq : (box27686_17_gram592_left.bind (run row27686Orientation.signs 3 0x435154a1a051)) = box27686_17_gram593_run0 := by decide +kernel

private theorem box27686_17_gram593_run : box27686_17_gram592_left.bind (run row27686Orientation.signs 3 0x435154a1a051) = box27686_17_gram593_run0 :=
  box27686_17_gram593_run0_eq

private def box27686_17_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram593_run0 0 0 1 7 (-133790984945451) false).map Grid.toRows)
private def box27686_17_gram593_left : Option (Grid 12) := box27686_17_gram593_leftRows.map Grid.ofRows
private theorem box27686_17_gram593_left_eq : splitChild? row27686Orientation.signs box27686_17_gram593_run0 0 0 1 7 (-133790984945451) false = box27686_17_gram593_left := by decide +kernel

private def box27686_17_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram593_run0 0 0 1 7 (-133790984945451) true).map Grid.toRows)
private def box27686_17_gram593_right : Option (Grid 12) := box27686_17_gram593_rightRows.map Grid.ofRows
private theorem box27686_17_gram593_right_eq : splitChild? row27686Orientation.signs box27686_17_gram593_run0 0 0 1 7 (-133790984945451) true = box27686_17_gram593_right := by decide +kernel

private def box27686_17_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram593_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_17_gram594_run0 : Option (Grid 12) := box27686_17_gram594_run0Rows.map Grid.ofRows
private theorem box27686_17_gram594_run0_eq : (box27686_17_gram593_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_17_gram594_run0 := by decide +kernel

private theorem box27686_17_gram594_run : box27686_17_gram593_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_17_gram594_run0 :=
  box27686_17_gram594_run0_eq

def box27686_17_gram594 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_17_gram594_checked : box27686_17_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram593_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram594_run (by decide +kernel)

private def box27686_17_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram593_right.bind (run row27686Orientation.signs 22 0xa094a983a34198a09870a9409740a37587a380a3a983a073537143517051a3414031a37575a154a1a4714371))).map Grid.toRows)
private def box27686_17_gram595_run0 : Option (Grid 12) := box27686_17_gram595_run0Rows.map Grid.ofRows
private theorem box27686_17_gram595_run0_eq : (box27686_17_gram593_right.bind (run row27686Orientation.signs 22 0xa094a983a34198a09870a9409740a37587a380a3a983a073537143517051a3414031a37575a154a1a4714371)) = box27686_17_gram595_run0 := by decide +kernel

private theorem box27686_17_gram595_run : box27686_17_gram593_right.bind (run row27686Orientation.signs 22 0xa094a983a34198a09870a9409740a37587a380a3a983a073537143517051a3414031a37575a154a1a4714371) = box27686_17_gram595_run0 :=
  box27686_17_gram595_run0_eq

def box27686_17_gram595 : Tree 12 := .close 22 0xa094a983a34198a09870a9409740a37587a380a3a983a073537143517051a3414031a37575a154a1a4714371
private theorem box27686_17_gram595_checked : box27686_17_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram593_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram595_run (by decide +kernel)

def box27686_17_gram593 : Tree 12 := .split 3 0x435154a1a051 1 7 (-133790984945451) box27686_17_gram594 box27686_17_gram595
private theorem box27686_17_gram593_checked : box27686_17_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram592_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram593_run box27686_17_gram593_left_eq box27686_17_gram593_right_eq box27686_17_gram594_checked box27686_17_gram595_checked

private def box27686_17_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram592_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_17_gram596_run0 : Option (Grid 12) := box27686_17_gram596_run0Rows.map Grid.ofRows
private theorem box27686_17_gram596_run0_eq : (box27686_17_gram592_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_17_gram596_run0 := by decide +kernel

private theorem box27686_17_gram596_run : box27686_17_gram592_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_17_gram596_run0 :=
  box27686_17_gram596_run0_eq

def box27686_17_gram596 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_17_gram596_checked : box27686_17_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram592_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram596_run (by decide +kernel)

def box27686_17_gram592 : Tree 12 := .split 3 0x507375317031 1 10 (137985745758451) box27686_17_gram593 box27686_17_gram596
private theorem box27686_17_gram592_checked : box27686_17_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram576_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram592_run box27686_17_gram592_left_eq box27686_17_gram592_right_eq box27686_17_gram593_checked box27686_17_gram596_checked

def box27686_17_gram576 : Tree 12 := .split 4 0xa94175a1a4719741 3 7 (40188086196931) box27686_17_gram577 box27686_17_gram592
private theorem box27686_17_gram576_checked : box27686_17_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram574_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram576_run box27686_17_gram576_left_eq box27686_17_gram576_right_eq box27686_17_gram577_checked box27686_17_gram592_checked

def box27686_17_gram574 : Tree 12 := .split 0 0x0 1 7 (-152638577646603) box27686_17_gram575 box27686_17_gram576
private theorem box27686_17_gram574_checked : box27686_17_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram573_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram574_run box27686_17_gram574_left_eq box27686_17_gram574_right_eq box27686_17_gram575_checked box27686_17_gram576_checked

private def box27686_17_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram573_right.bind (run row27686Orientation.signs 3 0x75a3a351a931))).map Grid.toRows)
private def box27686_17_gram597_run0 : Option (Grid 12) := box27686_17_gram597_run0Rows.map Grid.ofRows
private theorem box27686_17_gram597_run0_eq : (box27686_17_gram573_right.bind (run row27686Orientation.signs 3 0x75a3a351a931)) = box27686_17_gram597_run0 := by decide +kernel

private theorem box27686_17_gram597_run : box27686_17_gram573_right.bind (run row27686Orientation.signs 3 0x75a3a351a931) = box27686_17_gram597_run0 :=
  box27686_17_gram597_run0_eq

private def box27686_17_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram597_run0 0 0 1 7 (-141168857858520) false).map Grid.toRows)
private def box27686_17_gram597_left : Option (Grid 12) := box27686_17_gram597_leftRows.map Grid.ofRows
private theorem box27686_17_gram597_left_eq : splitChild? row27686Orientation.signs box27686_17_gram597_run0 0 0 1 7 (-141168857858520) false = box27686_17_gram597_left := by decide +kernel

private def box27686_17_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram597_run0 0 0 1 7 (-141168857858520) true).map Grid.toRows)
private def box27686_17_gram597_right : Option (Grid 12) := box27686_17_gram597_rightRows.map Grid.ofRows
private theorem box27686_17_gram597_right_eq : splitChild? row27686Orientation.signs box27686_17_gram597_run0 0 0 1 7 (-141168857858520) true = box27686_17_gram597_right := by decide +kernel

private def box27686_17_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram597_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_17_gram598_run0 : Option (Grid 12) := box27686_17_gram598_run0Rows.map Grid.ofRows
private theorem box27686_17_gram598_run0_eq : (box27686_17_gram597_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_17_gram598_run0 := by decide +kernel

private theorem box27686_17_gram598_run : box27686_17_gram597_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_17_gram598_run0 :=
  box27686_17_gram598_run0_eq

def box27686_17_gram598 : Tree 12 := .close 1 0x7531
private theorem box27686_17_gram598_checked : box27686_17_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram597_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram598_run (by decide +kernel)

private def box27686_17_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram597_right.bind (run row27686Orientation.signs 32 0x984084a78793849340319840974084a7a4754375705487a375a380a38493a351a0517031503140314375a17598a3547153717351a940a47575a3a3517351a0515031547153719230321075a3a351735121735073537197417031))).map Grid.toRows)
private def box27686_17_gram599_run0 : Option (Grid 12) := box27686_17_gram599_run0Rows.map Grid.ofRows
private theorem box27686_17_gram599_run0_eq : (box27686_17_gram597_right.bind (run row27686Orientation.signs 32 0x984084a78793849340319840974084a7a4754375705487a375a380a38493a351a0517031503140314375a17598a3547153717351a940a47575a3a3517351a0515031547153719230321075a3a351735121735073537197417031)) = box27686_17_gram599_run0 := by decide +kernel

private def box27686_17_gram599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram599_run0.bind (run row27686Orientation.signs 13 0x984084a78793849340319840974084a7a4754375705487a375a3))).map Grid.toRows)
private def box27686_17_gram599_run32 : Option (Grid 12) := box27686_17_gram599_run32Rows.map Grid.ofRows
private theorem box27686_17_gram599_run32_eq : (box27686_17_gram599_run0.bind (run row27686Orientation.signs 13 0x984084a78793849340319840974084a7a4754375705487a375a3)) = box27686_17_gram599_run32 := by decide +kernel

private theorem box27686_17_gram599_run : box27686_17_gram597_right.bind (run row27686Orientation.signs 45 0x984084a78793849340319840974084a7a4754375705487a375a380a38493a351a0517031503140314375a17598a3547153717351a940a47575a3a3517351a0515031547153719230321075a3a351735121735073537197417031) = box27686_17_gram599_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x984084a78793849340319840974084a7a4754375705487a375a380a38493a351a0517031503140314375a17598a3547153717351a940a47575a3a3517351a0515031547153719230321075a3a351735121735073537197417031 box27686_17_gram599_run0_eq (box27686_17_gram599_run32_eq)

private def box27686_17_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram599_run32 0 0 1 10 (179173366757400) false).map Grid.toRows)
private def box27686_17_gram599_left : Option (Grid 12) := box27686_17_gram599_leftRows.map Grid.ofRows
private theorem box27686_17_gram599_left_eq : splitChild? row27686Orientation.signs box27686_17_gram599_run32 0 0 1 10 (179173366757400) false = box27686_17_gram599_left := by decide +kernel

private def box27686_17_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram599_run32 0 0 1 10 (179173366757400) true).map Grid.toRows)
private def box27686_17_gram599_right : Option (Grid 12) := box27686_17_gram599_rightRows.map Grid.ofRows
private theorem box27686_17_gram599_right_eq : splitChild? row27686Orientation.signs box27686_17_gram599_run32 0 0 1 10 (179173366757400) true = box27686_17_gram599_right := by decide +kernel

private def box27686_17_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram599_left.bind (run row27686Orientation.signs 22 0x537173514031437575a370a3a27390735471a351735132a0a273537132a075a3a351a0517031a27353717351))).map Grid.toRows)
private def box27686_17_gram600_run0 : Option (Grid 12) := box27686_17_gram600_run0Rows.map Grid.ofRows
private theorem box27686_17_gram600_run0_eq : (box27686_17_gram599_left.bind (run row27686Orientation.signs 22 0x537173514031437575a370a3a27390735471a351735132a0a273537132a075a3a351a0517031a27353717351)) = box27686_17_gram600_run0 := by decide +kernel

private theorem box27686_17_gram600_run : box27686_17_gram599_left.bind (run row27686Orientation.signs 22 0x537173514031437575a370a3a27390735471a351735132a0a273537132a075a3a351a0517031a27353717351) = box27686_17_gram600_run0 :=
  box27686_17_gram600_run0_eq

private def box27686_17_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram600_run0 0 0 1 7 (-128056125051410) false).map Grid.toRows)
private def box27686_17_gram600_left : Option (Grid 12) := box27686_17_gram600_leftRows.map Grid.ofRows
private theorem box27686_17_gram600_left_eq : splitChild? row27686Orientation.signs box27686_17_gram600_run0 0 0 1 7 (-128056125051410) false = box27686_17_gram600_left := by decide +kernel

private def box27686_17_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram600_run0 0 0 1 7 (-128056125051410) true).map Grid.toRows)
private def box27686_17_gram600_right : Option (Grid 12) := box27686_17_gram600_rightRows.map Grid.ofRows
private theorem box27686_17_gram600_right_eq : splitChild? row27686Orientation.signs box27686_17_gram600_run0 0 0 1 7 (-128056125051410) true = box27686_17_gram600_right := by decide +kernel

private def box27686_17_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram600_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_17_gram601_run0 : Option (Grid 12) := box27686_17_gram601_run0Rows.map Grid.ofRows
private theorem box27686_17_gram601_run0_eq : (box27686_17_gram600_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_17_gram601_run0 := by decide +kernel

private theorem box27686_17_gram601_run : box27686_17_gram600_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_17_gram601_run0 :=
  box27686_17_gram601_run0_eq

def box27686_17_gram601 : Tree 12 := .close 1 0x7531
private theorem box27686_17_gram601_checked : box27686_17_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram600_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram601_run (by decide +kernel)

private def box27686_17_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram600_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba93b573a2735273b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a27390735371a3517351a05170515031403132a09740437587a375a38793a2739073a471547153714371a35170517031503132a09740))).map Grid.toRows)
private def box27686_17_gram602_run0 : Option (Grid 12) := box27686_17_gram602_run0Rows.map Grid.ofRows
private theorem box27686_17_gram602_run0_eq : (box27686_17_gram600_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba93b573a2735273b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a27390735371a3517351a05170515031403132a09740437587a375a38793a2739073a471547153714371a35170517031503132a09740)) = box27686_17_gram602_run0 := by decide +kernel

private def box27686_17_gram602_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram602_run0.bind (run row27686Orientation.signs 32 0x52b6b2a3ba93b573a2735273b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398))).map Grid.toRows)
private def box27686_17_gram602_run32 : Option (Grid 12) := box27686_17_gram602_run32Rows.map Grid.ofRows
private theorem box27686_17_gram602_run32_eq : (box27686_17_gram602_run0.bind (run row27686Orientation.signs 32 0x52b6b2a3ba93b573a2735273b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398)) = box27686_17_gram602_run32 := by decide +kernel

private def box27686_17_gram602_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram602_run32.bind (run row27686Orientation.signs 31 0x52b6b2a3ba93b573a2735273b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a27352739073))).map Grid.toRows)
private def box27686_17_gram602_run64 : Option (Grid 12) := box27686_17_gram602_run64Rows.map Grid.ofRows
private theorem box27686_17_gram602_run64_eq : (box27686_17_gram602_run32.bind (run row27686Orientation.signs 31 0x52b6b2a3ba93b573a2735273b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a27352739073)) = box27686_17_gram602_run64 := by decide +kernel

private theorem box27686_17_gram602_run : box27686_17_gram600_right.bind (run row27686Orientation.signs 95 0x52b6b2a3ba93b573a2735273b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a27390735371a3517351a05170515031403132a09740437587a375a38793a2739073a471547153714371a35170517031503132a09740) = box27686_17_gram602_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0x52b6b2a3ba93b573a2735273b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a27390735371a3517351a05170515031403132a09740437587a375a38793a2739073a471547153714371a35170517031503132a09740 box27686_17_gram602_run0_eq (run_from_eq row27686Orientation.signs 32 31 0x52b6b2a3ba93b573a2735273b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398 box27686_17_gram602_run32_eq (box27686_17_gram602_run64_eq))

def box27686_17_gram602 : Tree 12 := .close 95 0x52b6b2a3ba93b573a2735273b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a27390735371a3517351a051705170315031403132a09740b398437587a375a387939873a27390735371a3517351a05170515031403132a09740437587a375a38793a2739073a471547153714371a35170517031503132a09740
private theorem box27686_17_gram602_checked : box27686_17_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram600_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram602_run (by decide +kernel)

def box27686_17_gram600 : Tree 12 := .split 22 0x537173514031437575a370a3a27390735471a351735132a0a273537132a075a3a351a0517031a27353717351 1 7 (-128056125051410) box27686_17_gram601 box27686_17_gram602
private theorem box27686_17_gram600_checked : box27686_17_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram599_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram600_run box27686_17_gram600_left_eq box27686_17_gram600_right_eq box27686_17_gram601_checked box27686_17_gram602_checked

private def box27686_17_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram599_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_17_gram603_run0 : Option (Grid 12) := box27686_17_gram603_run0Rows.map Grid.ofRows
private theorem box27686_17_gram603_run0_eq : (box27686_17_gram599_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_17_gram603_run0 := by decide +kernel

private theorem box27686_17_gram603_run : box27686_17_gram599_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_17_gram603_run0 :=
  box27686_17_gram603_run0_eq

def box27686_17_gram603 : Tree 12 := .close 1 0xa031
private theorem box27686_17_gram603_checked : box27686_17_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram599_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram603_run (by decide +kernel)

def box27686_17_gram599 : Tree 12 := .split 45 0x984084a78793849340319840974084a7a4754375705487a375a380a38493a351a0517031503140314375a17598a3547153717351a940a47575a3a3517351a0515031547153719230321075a3a351735121735073537197417031 1 10 (179173366757400) box27686_17_gram600 box27686_17_gram603
private theorem box27686_17_gram599_checked : box27686_17_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram597_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram599_run box27686_17_gram599_left_eq box27686_17_gram599_right_eq box27686_17_gram600_checked box27686_17_gram603_checked

def box27686_17_gram597 : Tree 12 := .split 3 0x75a3a351a931 1 7 (-141168857858520) box27686_17_gram598 box27686_17_gram599
private theorem box27686_17_gram597_checked : box27686_17_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram573_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram597_run box27686_17_gram597_left_eq box27686_17_gram597_right_eq box27686_17_gram598_checked box27686_17_gram599_checked

def box27686_17_gram573 : Tree 12 := .split 1 0x9173 1 10 (161028099272603) box27686_17_gram574 box27686_17_gram597
private theorem box27686_17_gram573_checked : box27686_17_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram572_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram573_run box27686_17_gram573_left_eq box27686_17_gram573_right_eq box27686_17_gram574_checked box27686_17_gram597_checked

private def box27686_17_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram572_right.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_17_gram604_run0 : Option (Grid 12) := box27686_17_gram604_run0Rows.map Grid.ofRows
private theorem box27686_17_gram604_run0_eq : (box27686_17_gram572_right.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_17_gram604_run0 := by decide +kernel

private theorem box27686_17_gram604_run : box27686_17_gram572_right.bind (run row27686Orientation.signs 2 0x31203271) = box27686_17_gram604_run0 :=
  box27686_17_gram604_run0_eq

def box27686_17_gram604 : Tree 12 := .close 2 0x31203271
private theorem box27686_17_gram604_checked : box27686_17_gram604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram572_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram604_run (by decide +kernel)

def box27686_17_gram572 : Tree 12 := .split 0 0x0 3 7 (64034474783213) box27686_17_gram573 box27686_17_gram604
theorem box27686_17_gram572_checked : box27686_17_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram532_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram572_run box27686_17_gram572_left_eq box27686_17_gram572_right_eq box27686_17_gram573_checked box27686_17_gram604_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
