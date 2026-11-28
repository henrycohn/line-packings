module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.Bounds

/-! # Gram checks for row 27689 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram0_right.bind (run row27689Orientation.signs 9 0x713221303210213032102130b39770933271))).map Grid.toRows)
private def box27689_15_gram140_run0 : Option (Grid 12) := box27689_15_gram140_run0Rows.map Grid.ofRows
private theorem box27689_15_gram140_run0_eq : (box27689_15_gram0_right.bind (run row27689Orientation.signs 9 0x713221303210213032102130b39770933271)) = box27689_15_gram140_run0 := by decide +kernel

private theorem box27689_15_gram140_run : box27689_15_gram0_right.bind (run row27689Orientation.signs 9 0x713221303210213032102130b39770933271) = box27689_15_gram140_run0 :=
  box27689_15_gram140_run0_eq

private def box27689_15_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram140_run0 0 0 3 7 (159839874197690) false).map Grid.toRows)
private def box27689_15_gram140_left : Option (Grid 12) := box27689_15_gram140_leftRows.map Grid.ofRows
private theorem box27689_15_gram140_left_eq : splitChild? row27689Orientation.signs box27689_15_gram140_run0 0 0 3 7 (159839874197690) false = box27689_15_gram140_left := by decide +kernel

private def box27689_15_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram140_run0 0 0 3 7 (159839874197690) true).map Grid.toRows)
private def box27689_15_gram140_right : Option (Grid 12) := box27689_15_gram140_rightRows.map Grid.ofRows
private theorem box27689_15_gram140_right_eq : splitChild? row27689Orientation.signs box27689_15_gram140_run0 0 0 3 7 (159839874197690) true = box27689_15_gram140_right := by decide +kernel

private def box27689_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram140_left.bind (run row27689Orientation.signs 2 0x52a3a387))).map Grid.toRows)
private def box27689_15_gram141_run0 : Option (Grid 12) := box27689_15_gram141_run0Rows.map Grid.ofRows
private theorem box27689_15_gram141_run0_eq : (box27689_15_gram140_left.bind (run row27689Orientation.signs 2 0x52a3a387)) = box27689_15_gram141_run0 := by decide +kernel

private theorem box27689_15_gram141_run : box27689_15_gram140_left.bind (run row27689Orientation.signs 2 0x52a3a387) = box27689_15_gram141_run0 :=
  box27689_15_gram141_run0_eq

private def box27689_15_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram141_run0 0 0 1 7 (-65762261012232) false).map Grid.toRows)
private def box27689_15_gram141_left : Option (Grid 12) := box27689_15_gram141_leftRows.map Grid.ofRows
private theorem box27689_15_gram141_left_eq : splitChild? row27689Orientation.signs box27689_15_gram141_run0 0 0 1 7 (-65762261012232) false = box27689_15_gram141_left := by decide +kernel

private def box27689_15_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram141_run0 0 0 1 7 (-65762261012232) true).map Grid.toRows)
private def box27689_15_gram141_right : Option (Grid 12) := box27689_15_gram141_rightRows.map Grid.ofRows
private theorem box27689_15_gram141_right_eq : splitChild? row27689Orientation.signs box27689_15_gram141_run0 0 0 1 7 (-65762261012232) true = box27689_15_gram141_right := by decide +kernel

private def box27689_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram141_left.bind (run row27689Orientation.signs 5 0x75a37532527132717531))).map Grid.toRows)
private def box27689_15_gram142_run0 : Option (Grid 12) := box27689_15_gram142_run0Rows.map Grid.ofRows
private theorem box27689_15_gram142_run0_eq : (box27689_15_gram141_left.bind (run row27689Orientation.signs 5 0x75a37532527132717531)) = box27689_15_gram142_run0 := by decide +kernel

private theorem box27689_15_gram142_run : box27689_15_gram141_left.bind (run row27689Orientation.signs 5 0x75a37532527132717531) = box27689_15_gram142_run0 :=
  box27689_15_gram142_run0_eq

def box27689_15_gram142 : Tree 12 := .close 5 0x75a37532527132717531
private theorem box27689_15_gram142_checked : box27689_15_gram142.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram141_left = true :=
  Tree.checkToFrom_close_eq box27689_15_gram142_run (by decide +kernel)

private def box27689_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram141_right.bind (run row27689Orientation.signs 2 0xa4717521))).map Grid.toRows)
private def box27689_15_gram143_run0 : Option (Grid 12) := box27689_15_gram143_run0Rows.map Grid.ofRows
private theorem box27689_15_gram143_run0_eq : (box27689_15_gram141_right.bind (run row27689Orientation.signs 2 0xa4717521)) = box27689_15_gram143_run0 := by decide +kernel

private theorem box27689_15_gram143_run : box27689_15_gram141_right.bind (run row27689Orientation.signs 2 0xa4717521) = box27689_15_gram143_run0 :=
  box27689_15_gram143_run0_eq

private def box27689_15_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram143_run0 0 0 3 7 (140783122405427) false).map Grid.toRows)
private def box27689_15_gram143_left : Option (Grid 12) := box27689_15_gram143_leftRows.map Grid.ofRows
private theorem box27689_15_gram143_left_eq : splitChild? row27689Orientation.signs box27689_15_gram143_run0 0 0 3 7 (140783122405427) false = box27689_15_gram143_left := by decide +kernel

private def box27689_15_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram143_run0 0 0 3 7 (140783122405427) true).map Grid.toRows)
private def box27689_15_gram143_right : Option (Grid 12) := box27689_15_gram143_rightRows.map Grid.ofRows
private theorem box27689_15_gram143_right_eq : splitChild? row27689Orientation.signs box27689_15_gram143_run0 0 0 3 7 (140783122405427) true = box27689_15_gram143_right := by decide +kernel

private def box27689_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram143_left.bind (run row27689Orientation.signs 3 0x502175a3a387))).map Grid.toRows)
private def box27689_15_gram144_run0 : Option (Grid 12) := box27689_15_gram144_run0Rows.map Grid.ofRows
private theorem box27689_15_gram144_run0_eq : (box27689_15_gram143_left.bind (run row27689Orientation.signs 3 0x502175a3a387)) = box27689_15_gram144_run0 := by decide +kernel

private theorem box27689_15_gram144_run : box27689_15_gram143_left.bind (run row27689Orientation.signs 3 0x502175a3a387) = box27689_15_gram144_run0 :=
  box27689_15_gram144_run0_eq

private def box27689_15_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram144_run0 0 0 1 7 (-47819316482917) false).map Grid.toRows)
private def box27689_15_gram144_left : Option (Grid 12) := box27689_15_gram144_leftRows.map Grid.ofRows
private theorem box27689_15_gram144_left_eq : splitChild? row27689Orientation.signs box27689_15_gram144_run0 0 0 1 7 (-47819316482917) false = box27689_15_gram144_left := by decide +kernel

private def box27689_15_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram144_run0 0 0 1 7 (-47819316482917) true).map Grid.toRows)
private def box27689_15_gram144_right : Option (Grid 12) := box27689_15_gram144_rightRows.map Grid.ofRows
private theorem box27689_15_gram144_right_eq : splitChild? row27689Orientation.signs box27689_15_gram144_run0 0 0 1 7 (-47819316482917) true = box27689_15_gram144_right := by decide +kernel

private def box27689_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram144_left.bind (run row27689Orientation.signs 3 0x75a353717531))).map Grid.toRows)
private def box27689_15_gram145_run0 : Option (Grid 12) := box27689_15_gram145_run0Rows.map Grid.ofRows
private theorem box27689_15_gram145_run0_eq : (box27689_15_gram144_left.bind (run row27689Orientation.signs 3 0x75a353717531)) = box27689_15_gram145_run0 := by decide +kernel

private theorem box27689_15_gram145_run : box27689_15_gram144_left.bind (run row27689Orientation.signs 3 0x75a353717531) = box27689_15_gram145_run0 :=
  box27689_15_gram145_run0_eq

def box27689_15_gram145 : Tree 12 := .close 3 0x75a353717531
private theorem box27689_15_gram145_checked : box27689_15_gram145.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram144_left = true :=
  Tree.checkToFrom_close_eq box27689_15_gram145_run (by decide +kernel)

private def box27689_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram144_right.bind (run row27689Orientation.signs 22 0x984085a784a775a38073a45370514051954153415431503175a354a3b193a453914386715471537143714390))).map Grid.toRows)
private def box27689_15_gram146_run0 : Option (Grid 12) := box27689_15_gram146_run0Rows.map Grid.ofRows
private theorem box27689_15_gram146_run0_eq : (box27689_15_gram144_right.bind (run row27689Orientation.signs 22 0x984085a784a775a38073a45370514051954153415431503175a354a3b193a453914386715471537143714390)) = box27689_15_gram146_run0 := by decide +kernel

private theorem box27689_15_gram146_run : box27689_15_gram144_right.bind (run row27689Orientation.signs 22 0x984085a784a775a38073a45370514051954153415431503175a354a3b193a453914386715471537143714390) = box27689_15_gram146_run0 :=
  box27689_15_gram146_run0_eq

private def box27689_15_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram146_run0 0 0 3 7 (131254746509296) false).map Grid.toRows)
private def box27689_15_gram146_left : Option (Grid 12) := box27689_15_gram146_leftRows.map Grid.ofRows
private theorem box27689_15_gram146_left_eq : splitChild? row27689Orientation.signs box27689_15_gram146_run0 0 0 3 7 (131254746509296) false = box27689_15_gram146_left := by decide +kernel

private def box27689_15_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram146_run0 0 0 3 7 (131254746509296) true).map Grid.toRows)
private def box27689_15_gram146_right : Option (Grid 12) := box27689_15_gram146_rightRows.map Grid.ofRows
private theorem box27689_15_gram146_right_eq : splitChild? row27689Orientation.signs box27689_15_gram146_run0 0 0 3 7 (131254746509296) true = box27689_15_gram146_right := by decide +kernel

private def box27689_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram146_left.bind (run row27689Orientation.signs 32 0x53b995b8b398b59798b6b576967586b1b78186717621218096b785a7b197b176617575a3857380739753984382714351705195415341762121806175618475a354a376b2b28182712180b197a3876485857382738173807397537031))).map Grid.toRows)
private def box27689_15_gram147_run0 : Option (Grid 12) := box27689_15_gram147_run0Rows.map Grid.ofRows
private theorem box27689_15_gram147_run0_eq : (box27689_15_gram146_left.bind (run row27689Orientation.signs 32 0x53b995b8b398b59798b6b576967586b1b78186717621218096b785a7b197b176617575a3857380739753984382714351705195415341762121806175618475a354a376b2b28182712180b197a3876485857382738173807397537031)) = box27689_15_gram147_run0 := by decide +kernel

private def box27689_15_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram147_run0.bind (run row27689Orientation.signs 14 0x53b995b8b398b59798b6b576967586b1b78186717621218096b785a7))).map Grid.toRows)
private def box27689_15_gram147_run32 : Option (Grid 12) := box27689_15_gram147_run32Rows.map Grid.ofRows
private theorem box27689_15_gram147_run32_eq : (box27689_15_gram147_run0.bind (run row27689Orientation.signs 14 0x53b995b8b398b59798b6b576967586b1b78186717621218096b785a7)) = box27689_15_gram147_run32 := by decide +kernel

private theorem box27689_15_gram147_run : box27689_15_gram146_left.bind (run row27689Orientation.signs 46 0x53b995b8b398b59798b6b576967586b1b78186717621218096b785a7b197b176617575a3857380739753984382714351705195415341762121806175618475a354a376b2b28182712180b197a3876485857382738173807397537031) = box27689_15_gram147_run32 :=
  run_from_eq row27689Orientation.signs 32 14 0x53b995b8b398b59798b6b576967586b1b78186717621218096b785a7b197b176617575a3857380739753984382714351705195415341762121806175618475a354a376b2b28182712180b197a3876485857382738173807397537031 box27689_15_gram147_run0_eq (box27689_15_gram147_run32_eq)

def box27689_15_gram147 : Tree 12 := .close 46 0x53b995b8b398b59798b6b576967586b1b78186717621218096b785a7b197b176617575a3857380739753984382714351705195415341762121806175618475a354a376b2b28182712180b197a3876485857382738173807397537031
private theorem box27689_15_gram147_checked : box27689_15_gram147.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram146_left = true :=
  Tree.checkToFrom_close_eq box27689_15_gram147_run (by decide +kernel)

private def box27689_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram146_right.bind (run row27689Orientation.signs 4 0x53a7a38753717531))).map Grid.toRows)
private def box27689_15_gram148_run0 : Option (Grid 12) := box27689_15_gram148_run0Rows.map Grid.ofRows
private theorem box27689_15_gram148_run0_eq : (box27689_15_gram146_right.bind (run row27689Orientation.signs 4 0x53a7a38753717531)) = box27689_15_gram148_run0 := by decide +kernel

private theorem box27689_15_gram148_run : box27689_15_gram146_right.bind (run row27689Orientation.signs 4 0x53a7a38753717531) = box27689_15_gram148_run0 :=
  box27689_15_gram148_run0_eq

def box27689_15_gram148 : Tree 12 := .close 4 0x53a7a38753717531
private theorem box27689_15_gram148_checked : box27689_15_gram148.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram146_right = true :=
  Tree.checkToFrom_close_eq box27689_15_gram148_run (by decide +kernel)

def box27689_15_gram146 : Tree 12 := .split 22 0x984085a784a775a38073a45370514051954153415431503175a354a3b193a453914386715471537143714390 3 7 (131254746509296) box27689_15_gram147 box27689_15_gram148
private theorem box27689_15_gram146_checked : box27689_15_gram146.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram144_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram146_run box27689_15_gram146_left_eq box27689_15_gram146_right_eq box27689_15_gram147_checked box27689_15_gram148_checked

def box27689_15_gram144 : Tree 12 := .split 3 0x502175a3a387 1 7 (-47819316482917) box27689_15_gram145 box27689_15_gram146
private theorem box27689_15_gram144_checked : box27689_15_gram144.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram143_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram144_run box27689_15_gram144_left_eq box27689_15_gram144_right_eq box27689_15_gram145_checked box27689_15_gram146_checked

private def box27689_15_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram143_right.bind (run row27689Orientation.signs 3 0x704343919173))).map Grid.toRows)
private def box27689_15_gram149_run0 : Option (Grid 12) := box27689_15_gram149_run0Rows.map Grid.ofRows
private theorem box27689_15_gram149_run0_eq : (box27689_15_gram143_right.bind (run row27689Orientation.signs 3 0x704343919173)) = box27689_15_gram149_run0 := by decide +kernel

private theorem box27689_15_gram149_run : box27689_15_gram143_right.bind (run row27689Orientation.signs 3 0x704343919173) = box27689_15_gram149_run0 :=
  box27689_15_gram149_run0_eq

def box27689_15_gram149 : Tree 12 := .close 3 0x704343919173
private theorem box27689_15_gram149_checked : box27689_15_gram149.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram143_right = true :=
  Tree.checkToFrom_close_eq box27689_15_gram149_run (by decide +kernel)

def box27689_15_gram143 : Tree 12 := .split 2 0xa4717521 3 7 (140783122405427) box27689_15_gram144 box27689_15_gram149
private theorem box27689_15_gram143_checked : box27689_15_gram143.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram141_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram143_run box27689_15_gram143_left_eq box27689_15_gram143_right_eq box27689_15_gram144_checked box27689_15_gram149_checked

def box27689_15_gram141 : Tree 12 := .split 2 0x52a3a387 1 7 (-65762261012232) box27689_15_gram142 box27689_15_gram143
private theorem box27689_15_gram141_checked : box27689_15_gram141.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram140_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram141_run box27689_15_gram141_left_eq box27689_15_gram141_right_eq box27689_15_gram142_checked box27689_15_gram143_checked

private def box27689_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram140_right.bind (run row27689Orientation.signs 2 0x97317130))).map Grid.toRows)
private def box27689_15_gram150_run0 : Option (Grid 12) := box27689_15_gram150_run0Rows.map Grid.ofRows
private theorem box27689_15_gram150_run0_eq : (box27689_15_gram140_right.bind (run row27689Orientation.signs 2 0x97317130)) = box27689_15_gram150_run0 := by decide +kernel

private theorem box27689_15_gram150_run : box27689_15_gram140_right.bind (run row27689Orientation.signs 2 0x97317130) = box27689_15_gram150_run0 :=
  box27689_15_gram150_run0_eq

def box27689_15_gram150 : Tree 12 := .close 2 0x97317130
private theorem box27689_15_gram150_checked : box27689_15_gram150.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram140_right = true :=
  Tree.checkToFrom_close_eq box27689_15_gram150_run (by decide +kernel)

def box27689_15_gram140 : Tree 12 := .split 9 0x713221303210213032102130b39770933271 3 7 (159839874197690) box27689_15_gram141 box27689_15_gram150
theorem box27689_15_gram140_checked : box27689_15_gram140.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram140_run box27689_15_gram140_left_eq box27689_15_gram140_right_eq box27689_15_gram141_checked box27689_15_gram150_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
