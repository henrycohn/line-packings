module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram139_left.bind (run row27686Orientation.signs 22 0x732171302130321070317321713021303210703173215021713021303210702171302130321021a732717041))).map Grid.toRows)
private def box27686_19_gram140_run0 : Option (Grid 12) := box27686_19_gram140_run0Rows.map Grid.ofRows
private theorem box27686_19_gram140_run0_eq : (box27686_19_gram139_left.bind (run row27686Orientation.signs 22 0x732171302130321070317321713021303210703173215021713021303210702171302130321021a732717041)) = box27686_19_gram140_run0 := by decide +kernel

private theorem box27686_19_gram140_run : box27686_19_gram139_left.bind (run row27686Orientation.signs 22 0x732171302130321070317321713021303210703173215021713021303210702171302130321021a732717041) = box27686_19_gram140_run0 :=
  box27686_19_gram140_run0_eq

private def box27686_19_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram140_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
private def box27686_19_gram140_left : Option (Grid 12) := box27686_19_gram140_leftRows.map Grid.ofRows
private theorem box27686_19_gram140_left_eq : splitChild? row27686Orientation.signs box27686_19_gram140_run0 0 0 1 10 (138624396537688) false = box27686_19_gram140_left := by decide +kernel

private def box27686_19_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram140_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
private def box27686_19_gram140_right : Option (Grid 12) := box27686_19_gram140_rightRows.map Grid.ofRows
private theorem box27686_19_gram140_right_eq : splitChild? row27686Orientation.signs box27686_19_gram140_run0 0 0 1 10 (138624396537688) true = box27686_19_gram140_right := by decide +kernel

private def box27686_19_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram140_left.bind (run row27686Orientation.signs 32 0x80a78793987080a78793987080a78793987080a78793987080a78793987080a78793974040319870437087a380a39073a341a0414031437097409073a471a051403143709740))).map Grid.toRows)
private def box27686_19_gram141_run0 : Option (Grid 12) := box27686_19_gram141_run0Rows.map Grid.ofRows
private theorem box27686_19_gram141_run0_eq : (box27686_19_gram140_left.bind (run row27686Orientation.signs 32 0x80a78793987080a78793987080a78793987080a78793987080a78793987080a78793974040319870437087a380a39073a341a0414031437097409073a471a051403143709740)) = box27686_19_gram141_run0 := by decide +kernel

private def box27686_19_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram141_run0.bind (run row27686Orientation.signs 3 0x80a787939870))).map Grid.toRows)
private def box27686_19_gram141_run32 : Option (Grid 12) := box27686_19_gram141_run32Rows.map Grid.ofRows
private theorem box27686_19_gram141_run32_eq : (box27686_19_gram141_run0.bind (run row27686Orientation.signs 3 0x80a787939870)) = box27686_19_gram141_run32 := by decide +kernel

private theorem box27686_19_gram141_run : box27686_19_gram140_left.bind (run row27686Orientation.signs 35 0x80a78793987080a78793987080a78793987080a78793987080a78793987080a78793974040319870437087a380a39073a341a0414031437097409073a471a051403143709740) = box27686_19_gram141_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x80a78793987080a78793987080a78793987080a78793987080a78793987080a78793974040319870437087a380a39073a341a0414031437097409073a471a051403143709740 box27686_19_gram141_run0_eq (box27686_19_gram141_run32_eq)

private def box27686_19_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram141_run32 0 0 3 7 (-17575453651759) false).map Grid.toRows)
private def box27686_19_gram141_left : Option (Grid 12) := box27686_19_gram141_leftRows.map Grid.ofRows
private theorem box27686_19_gram141_left_eq : splitChild? row27686Orientation.signs box27686_19_gram141_run32 0 0 3 7 (-17575453651759) false = box27686_19_gram141_left := by decide +kernel

private def box27686_19_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram141_run32 0 0 3 7 (-17575453651759) true).map Grid.toRows)
private def box27686_19_gram141_right : Option (Grid 12) := box27686_19_gram141_rightRows.map Grid.ofRows
private theorem box27686_19_gram141_right_eq : splitChild? row27686Orientation.signs box27686_19_gram141_run32 0 0 3 7 (-17575453651759) true = box27686_19_gram141_right := by decide +kernel

private def box27686_19_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram141_left.bind (run row27686Orientation.signs 6 0x73a88793a341987087a34371))).map Grid.toRows)
private def box27686_19_gram142_run0 : Option (Grid 12) := box27686_19_gram142_run0Rows.map Grid.ofRows
private theorem box27686_19_gram142_run0_eq : (box27686_19_gram141_left.bind (run row27686Orientation.signs 6 0x73a88793a341987087a34371)) = box27686_19_gram142_run0 := by decide +kernel

private theorem box27686_19_gram142_run : box27686_19_gram141_left.bind (run row27686Orientation.signs 6 0x73a88793a341987087a34371) = box27686_19_gram142_run0 :=
  box27686_19_gram142_run0_eq

def box27686_19_gram142 : Tree 12 := .close 6 0x73a88793a341987087a34371
private theorem box27686_19_gram142_checked : box27686_19_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram141_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram142_run (by decide +kernel)

private def box27686_19_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram141_right.bind (run row27686Orientation.signs 6 0x73a8879373219870a3707130))).map Grid.toRows)
private def box27686_19_gram143_run0 : Option (Grid 12) := box27686_19_gram143_run0Rows.map Grid.ofRows
private theorem box27686_19_gram143_run0_eq : (box27686_19_gram141_right.bind (run row27686Orientation.signs 6 0x73a8879373219870a3707130)) = box27686_19_gram143_run0 := by decide +kernel

private theorem box27686_19_gram143_run : box27686_19_gram141_right.bind (run row27686Orientation.signs 6 0x73a8879373219870a3707130) = box27686_19_gram143_run0 :=
  box27686_19_gram143_run0_eq

def box27686_19_gram143 : Tree 12 := .close 6 0x73a8879373219870a3707130
private theorem box27686_19_gram143_checked : box27686_19_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram141_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram143_run (by decide +kernel)

def box27686_19_gram141 : Tree 12 := .split 35 0x80a78793987080a78793987080a78793987080a78793987080a78793987080a78793974040319870437087a380a39073a341a0414031437097409073a471a051403143709740 3 7 (-17575453651759) box27686_19_gram142 box27686_19_gram143
private theorem box27686_19_gram141_checked : box27686_19_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram140_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram141_run box27686_19_gram141_left_eq box27686_19_gram141_right_eq box27686_19_gram142_checked box27686_19_gram143_checked

private def box27686_19_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram140_right.bind (run row27686Orientation.signs 12 0x987087a3a35180a35321a04197405273907375a1a4719740))).map Grid.toRows)
private def box27686_19_gram144_run0 : Option (Grid 12) := box27686_19_gram144_run0Rows.map Grid.ofRows
private theorem box27686_19_gram144_run0_eq : (box27686_19_gram140_right.bind (run row27686Orientation.signs 12 0x987087a3a35180a35321a04197405273907375a1a4719740)) = box27686_19_gram144_run0 := by decide +kernel

private theorem box27686_19_gram144_run : box27686_19_gram140_right.bind (run row27686Orientation.signs 12 0x987087a3a35180a35321a04197405273907375a1a4719740) = box27686_19_gram144_run0 :=
  box27686_19_gram144_run0_eq

private def box27686_19_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram144_run0 0 0 3 7 (-17575453651759) false).map Grid.toRows)
private def box27686_19_gram144_left : Option (Grid 12) := box27686_19_gram144_leftRows.map Grid.ofRows
private theorem box27686_19_gram144_left_eq : splitChild? row27686Orientation.signs box27686_19_gram144_run0 0 0 3 7 (-17575453651759) false = box27686_19_gram144_left := by decide +kernel

private def box27686_19_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram144_run0 0 0 3 7 (-17575453651759) true).map Grid.toRows)
private def box27686_19_gram144_right : Option (Grid 12) := box27686_19_gram144_rightRows.map Grid.ofRows
private theorem box27686_19_gram144_right_eq : splitChild? row27686Orientation.signs box27686_19_gram144_run0 0 0 3 7 (-17575453651759) true = box27686_19_gram144_right := by decide +kernel

private def box27686_19_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram144_left.bind (run row27686Orientation.signs 17 0x73a8a37575a38793753173a8a38787a387939740a38787a387937031403143707130))).map Grid.toRows)
private def box27686_19_gram145_run0 : Option (Grid 12) := box27686_19_gram145_run0Rows.map Grid.ofRows
private theorem box27686_19_gram145_run0_eq : (box27686_19_gram144_left.bind (run row27686Orientation.signs 17 0x73a8a37575a38793753173a8a38787a387939740a38787a387937031403143707130)) = box27686_19_gram145_run0 := by decide +kernel

private theorem box27686_19_gram145_run : box27686_19_gram144_left.bind (run row27686Orientation.signs 17 0x73a8a37575a38793753173a8a38787a387939740a38787a387937031403143707130) = box27686_19_gram145_run0 :=
  box27686_19_gram145_run0_eq

def box27686_19_gram145 : Tree 12 := .close 17 0x73a8a37575a38793753173a8a38787a387939740a38787a387937031403143707130
private theorem box27686_19_gram145_checked : box27686_19_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram144_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram145_run (by decide +kernel)

private def box27686_19_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram144_right.bind (run row27686Orientation.signs 4 0x73a8a37587937531))).map Grid.toRows)
private def box27686_19_gram146_run0 : Option (Grid 12) := box27686_19_gram146_run0Rows.map Grid.ofRows
private theorem box27686_19_gram146_run0_eq : (box27686_19_gram144_right.bind (run row27686Orientation.signs 4 0x73a8a37587937531)) = box27686_19_gram146_run0 := by decide +kernel

private theorem box27686_19_gram146_run : box27686_19_gram144_right.bind (run row27686Orientation.signs 4 0x73a8a37587937531) = box27686_19_gram146_run0 :=
  box27686_19_gram146_run0_eq

def box27686_19_gram146 : Tree 12 := .close 4 0x73a8a37587937531
private theorem box27686_19_gram146_checked : box27686_19_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram144_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram146_run (by decide +kernel)

def box27686_19_gram144 : Tree 12 := .split 12 0x987087a3a35180a35321a04197405273907375a1a4719740 3 7 (-17575453651759) box27686_19_gram145 box27686_19_gram146
private theorem box27686_19_gram144_checked : box27686_19_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram140_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram144_run box27686_19_gram144_left_eq box27686_19_gram144_right_eq box27686_19_gram145_checked box27686_19_gram146_checked

def box27686_19_gram140 : Tree 12 := .split 22 0x732171302130321070317321713021303210703173215021713021303210702171302130321021a732717041 1 10 (138624396537688) box27686_19_gram141 box27686_19_gram144
theorem box27686_19_gram140_checked : box27686_19_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram139_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram140_run box27686_19_gram140_left_eq box27686_19_gram140_right_eq box27686_19_gram141_checked box27686_19_gram144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
