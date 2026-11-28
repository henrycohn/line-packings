module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_23_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram83_right.bind (run row30328Orientation.signs 11 0x75a687b5ba75a8b765b775a687b5ba7565b775a665a7))).map Grid.toRows)
private def box30328_23_gram139_run0 : Option (Grid 12) := box30328_23_gram139_run0Rows.map Grid.ofRows
private theorem box30328_23_gram139_run0_eq : (box30328_23_gram83_right.bind (run row30328Orientation.signs 11 0x75a687b5ba75a8b765b775a687b5ba7565b775a665a7)) = box30328_23_gram139_run0 := by decide +kernel

private theorem box30328_23_gram139_run : box30328_23_gram83_right.bind (run row30328Orientation.signs 11 0x75a687b5ba75a8b765b775a687b5ba7565b775a665a7) = box30328_23_gram139_run0 :=
  box30328_23_gram139_run0_eq

private def box30328_23_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram139_run0 0 0 0 7 (162676291391895) false).map Grid.toRows)
private def box30328_23_gram139_left : Option (Grid 12) := box30328_23_gram139_leftRows.map Grid.ofRows
private theorem box30328_23_gram139_left_eq : splitChild? row30328Orientation.signs box30328_23_gram139_run0 0 0 0 7 (162676291391895) false = box30328_23_gram139_left := by decide +kernel

private def box30328_23_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram139_run0 0 0 0 7 (162676291391895) true).map Grid.toRows)
private def box30328_23_gram139_right : Option (Grid 12) := box30328_23_gram139_rightRows.map Grid.ofRows
private theorem box30328_23_gram139_right_eq : splitChild? row30328Orientation.signs box30328_23_gram139_run0 0 0 0 7 (162676291391895) true = box30328_23_gram139_right := by decide +kernel

private def box30328_23_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram139_left.bind (run row30328Orientation.signs 3 0x8073a0723270))).map Grid.toRows)
private def box30328_23_gram140_run0 : Option (Grid 12) := box30328_23_gram140_run0Rows.map Grid.ofRows
private theorem box30328_23_gram140_run0_eq : (box30328_23_gram139_left.bind (run row30328Orientation.signs 3 0x8073a0723270)) = box30328_23_gram140_run0 := by decide +kernel

private theorem box30328_23_gram140_run : box30328_23_gram139_left.bind (run row30328Orientation.signs 3 0x8073a0723270) = box30328_23_gram140_run0 :=
  box30328_23_gram140_run0_eq

private def box30328_23_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram140_run0 0 0 0 5 (71586646132273) false).map Grid.toRows)
private def box30328_23_gram140_left : Option (Grid 12) := box30328_23_gram140_leftRows.map Grid.ofRows
private theorem box30328_23_gram140_left_eq : splitChild? row30328Orientation.signs box30328_23_gram140_run0 0 0 0 5 (71586646132273) false = box30328_23_gram140_left := by decide +kernel

private def box30328_23_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram140_run0 0 0 0 5 (71586646132273) true).map Grid.toRows)
private def box30328_23_gram140_right : Option (Grid 12) := box30328_23_gram140_rightRows.map Grid.ofRows
private theorem box30328_23_gram140_right_eq : splitChild? row30328Orientation.signs box30328_23_gram140_run0 0 0 0 5 (71586646132273) true = box30328_23_gram140_right := by decide +kernel

private def box30328_23_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram140_left.bind (run row30328Orientation.signs 19 0x807570838753532185b0538031808750815021503120b0a7a085a8758073b051502187502150))).map Grid.toRows)
private def box30328_23_gram141_run0 : Option (Grid 12) := box30328_23_gram141_run0Rows.map Grid.ofRows
private theorem box30328_23_gram141_run0_eq : (box30328_23_gram140_left.bind (run row30328Orientation.signs 19 0x807570838753532185b0538031808750815021503120b0a7a085a8758073b051502187502150)) = box30328_23_gram141_run0 := by decide +kernel

private theorem box30328_23_gram141_run : box30328_23_gram140_left.bind (run row30328Orientation.signs 19 0x807570838753532185b0538031808750815021503120b0a7a085a8758073b051502187502150) = box30328_23_gram141_run0 :=
  box30328_23_gram141_run0_eq

def box30328_23_gram141 : Tree 12 := .close 19 0x807570838753532185b0538031808750815021503120b0a7a085a8758073b051502187502150
private theorem box30328_23_gram141_checked : box30328_23_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram140_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram141_run (by decide +kernel)

private theorem box30328_23_gram142_run : box30328_23_gram140_right.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram140_right :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram140_right

private def box30328_23_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram140_right 0 0 5 7 (-86948049968411) false).map Grid.toRows)
private def box30328_23_gram142_left : Option (Grid 12) := box30328_23_gram142_leftRows.map Grid.ofRows
private theorem box30328_23_gram142_left_eq : splitChild? row30328Orientation.signs box30328_23_gram140_right 0 0 5 7 (-86948049968411) false = box30328_23_gram142_left := by decide +kernel

private def box30328_23_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram140_right 0 0 5 7 (-86948049968411) true).map Grid.toRows)
private def box30328_23_gram142_right : Option (Grid 12) := box30328_23_gram142_rightRows.map Grid.ofRows
private theorem box30328_23_gram142_right_eq : splitChild? row30328Orientation.signs box30328_23_gram140_right 0 0 5 7 (-86948049968411) true = box30328_23_gram142_right := by decide +kernel

private def box30328_23_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram142_left.bind (run row30328Orientation.signs 9 0x72a68675a8b7a6b765b7b3a7b2a687b5ba75))).map Grid.toRows)
private def box30328_23_gram143_run0 : Option (Grid 12) := box30328_23_gram143_run0Rows.map Grid.ofRows
private theorem box30328_23_gram143_run0_eq : (box30328_23_gram142_left.bind (run row30328Orientation.signs 9 0x72a68675a8b7a6b765b7b3a7b2a687b5ba75)) = box30328_23_gram143_run0 := by decide +kernel

private theorem box30328_23_gram143_run : box30328_23_gram142_left.bind (run row30328Orientation.signs 9 0x72a68675a8b7a6b765b7b3a7b2a687b5ba75) = box30328_23_gram143_run0 :=
  box30328_23_gram143_run0_eq

private def box30328_23_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram143_run0 0 0 0 5 (94359057447178) false).map Grid.toRows)
private def box30328_23_gram143_left : Option (Grid 12) := box30328_23_gram143_leftRows.map Grid.ofRows
private theorem box30328_23_gram143_left_eq : splitChild? row30328Orientation.signs box30328_23_gram143_run0 0 0 0 5 (94359057447178) false = box30328_23_gram143_left := by decide +kernel

private def box30328_23_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram143_run0 0 0 0 5 (94359057447178) true).map Grid.toRows)
private def box30328_23_gram143_right : Option (Grid 12) := box30328_23_gram143_rightRows.map Grid.ofRows
private theorem box30328_23_gram143_right_eq : splitChild? row30328Orientation.signs box30328_23_gram143_run0 0 0 0 5 (94359057447178) true = box30328_23_gram143_right := by decide +kernel

private def box30328_23_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram143_left.bind (run row30328Orientation.signs 16 0x76326320321060b8b0a7a0853180865081503120a8b78073b052605287502150))).map Grid.toRows)
private def box30328_23_gram144_run0 : Option (Grid 12) := box30328_23_gram144_run0Rows.map Grid.ofRows
private theorem box30328_23_gram144_run0_eq : (box30328_23_gram143_left.bind (run row30328Orientation.signs 16 0x76326320321060b8b0a7a0853180865081503120a8b78073b052605287502150)) = box30328_23_gram144_run0 := by decide +kernel

private theorem box30328_23_gram144_run : box30328_23_gram143_left.bind (run row30328Orientation.signs 16 0x76326320321060b8b0a7a0853180865081503120a8b78073b052605287502150) = box30328_23_gram144_run0 :=
  box30328_23_gram144_run0_eq

def box30328_23_gram144 : Tree 12 := .close 16 0x76326320321060b8b0a7a0853180865081503120a8b78073b052605287502150
private theorem box30328_23_gram144_checked : box30328_23_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram143_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram144_run (by decide +kernel)

private def box30328_23_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram143_right.bind (run row30328Orientation.signs 1 0xb052))).map Grid.toRows)
private def box30328_23_gram145_run0 : Option (Grid 12) := box30328_23_gram145_run0Rows.map Grid.ofRows
private theorem box30328_23_gram145_run0_eq : (box30328_23_gram143_right.bind (run row30328Orientation.signs 1 0xb052)) = box30328_23_gram145_run0 := by decide +kernel

private theorem box30328_23_gram145_run : box30328_23_gram143_right.bind (run row30328Orientation.signs 1 0xb052) = box30328_23_gram145_run0 :=
  box30328_23_gram145_run0_eq

private def box30328_23_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram145_run0 0 0 0 7 (139903880076989) false).map Grid.toRows)
private def box30328_23_gram145_left : Option (Grid 12) := box30328_23_gram145_leftRows.map Grid.ofRows
private theorem box30328_23_gram145_left_eq : splitChild? row30328Orientation.signs box30328_23_gram145_run0 0 0 0 7 (139903880076989) false = box30328_23_gram145_left := by decide +kernel

private def box30328_23_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram145_run0 0 0 0 7 (139903880076989) true).map Grid.toRows)
private def box30328_23_gram145_right : Option (Grid 12) := box30328_23_gram145_rightRows.map Grid.ofRows
private theorem box30328_23_gram145_right_eq : splitChild? row30328Orientation.signs box30328_23_gram145_run0 0 0 0 7 (139903880076989) true = box30328_23_gram145_right := by decide +kernel

private def box30328_23_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram145_left.bind (run row30328Orientation.signs 11 0x65707620652060b8b0a7a085a8758073a07260728750))).map Grid.toRows)
private def box30328_23_gram146_run0 : Option (Grid 12) := box30328_23_gram146_run0Rows.map Grid.ofRows
private theorem box30328_23_gram146_run0_eq : (box30328_23_gram145_left.bind (run row30328Orientation.signs 11 0x65707620652060b8b0a7a085a8758073a07260728750)) = box30328_23_gram146_run0 := by decide +kernel

private theorem box30328_23_gram146_run : box30328_23_gram145_left.bind (run row30328Orientation.signs 11 0x65707620652060b8b0a7a085a8758073a07260728750) = box30328_23_gram146_run0 :=
  box30328_23_gram146_run0_eq

def box30328_23_gram146 : Tree 12 := .close 11 0x65707620652060b8b0a7a085a8758073a07260728750
private theorem box30328_23_gram146_checked : box30328_23_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram145_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram146_run (by decide +kernel)

private def box30328_23_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram145_right.bind (run row30328Orientation.signs 26 0x6053536263526052653265703250763063b860b853b76587b387867587536072532053a7b0a772a6a0738073a672a37232707230))).map Grid.toRows)
private def box30328_23_gram147_run0 : Option (Grid 12) := box30328_23_gram147_run0Rows.map Grid.ofRows
private theorem box30328_23_gram147_run0_eq : (box30328_23_gram145_right.bind (run row30328Orientation.signs 26 0x6053536263526052653265703250763063b860b853b76587b387867587536072532053a7b0a772a6a0738073a672a37232707230)) = box30328_23_gram147_run0 := by decide +kernel

private theorem box30328_23_gram147_run : box30328_23_gram145_right.bind (run row30328Orientation.signs 26 0x6053536263526052653265703250763063b860b853b76587b387867587536072532053a7b0a772a6a0738073a672a37232707230) = box30328_23_gram147_run0 :=
  box30328_23_gram147_run0_eq

def box30328_23_gram147 : Tree 12 := .close 26 0x6053536263526052653265703250763063b860b853b76587b387867587536072532053a7b0a772a6a0738073a672a37232707230
private theorem box30328_23_gram147_checked : box30328_23_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram145_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram147_run (by decide +kernel)

def box30328_23_gram145 : Tree 12 := .split 1 0xb052 0 7 (139903880076989) box30328_23_gram146 box30328_23_gram147
private theorem box30328_23_gram145_checked : box30328_23_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram143_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram145_run box30328_23_gram145_left_eq box30328_23_gram145_right_eq box30328_23_gram146_checked box30328_23_gram147_checked

def box30328_23_gram143 : Tree 12 := .split 9 0x72a68675a8b7a6b765b7b3a7b2a687b5ba75 0 5 (94359057447178) box30328_23_gram144 box30328_23_gram145
private theorem box30328_23_gram143_checked : box30328_23_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram142_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram143_run box30328_23_gram143_left_eq box30328_23_gram143_right_eq box30328_23_gram144_checked box30328_23_gram145_checked

private def box30328_23_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram142_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_23_gram148_run0 : Option (Grid 12) := box30328_23_gram148_run0Rows.map Grid.ofRows
private theorem box30328_23_gram148_run0_eq : (box30328_23_gram142_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_23_gram148_run0 := by decide +kernel

private theorem box30328_23_gram148_run : box30328_23_gram142_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_23_gram148_run0 :=
  box30328_23_gram148_run0_eq

def box30328_23_gram148 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_23_gram148_checked : box30328_23_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram142_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram148_run (by decide +kernel)

def box30328_23_gram142 : Tree 12 := .split 0 0x0 5 7 (-86948049968411) box30328_23_gram143 box30328_23_gram148
private theorem box30328_23_gram142_checked : box30328_23_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram140_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram142_run box30328_23_gram142_left_eq box30328_23_gram142_right_eq box30328_23_gram143_checked box30328_23_gram148_checked

def box30328_23_gram140 : Tree 12 := .split 3 0x8073a0723270 0 5 (71586646132273) box30328_23_gram141 box30328_23_gram142
private theorem box30328_23_gram140_checked : box30328_23_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram139_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram140_run box30328_23_gram140_left_eq box30328_23_gram140_right_eq box30328_23_gram141_checked box30328_23_gram142_checked

private def box30328_23_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram139_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230))).map Grid.toRows)
private def box30328_23_gram149_run0 : Option (Grid 12) := box30328_23_gram149_run0Rows.map Grid.ofRows
private theorem box30328_23_gram149_run0_eq : (box30328_23_gram139_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230)) = box30328_23_gram149_run0 := by decide +kernel

private theorem box30328_23_gram149_run : box30328_23_gram139_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230) = box30328_23_gram149_run0 :=
  box30328_23_gram149_run0_eq

def box30328_23_gram149 : Tree 12 := .close 5 0x723032a7a37232707230
private theorem box30328_23_gram149_checked : box30328_23_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram139_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram149_run (by decide +kernel)

def box30328_23_gram139 : Tree 12 := .split 11 0x75a687b5ba75a8b765b775a687b5ba7565b775a665a7 0 7 (162676291391895) box30328_23_gram140 box30328_23_gram149
theorem box30328_23_gram139_checked : box30328_23_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram83_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram139_run box30328_23_gram139_left_eq box30328_23_gram139_right_eq box30328_23_gram140_checked box30328_23_gram149_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
