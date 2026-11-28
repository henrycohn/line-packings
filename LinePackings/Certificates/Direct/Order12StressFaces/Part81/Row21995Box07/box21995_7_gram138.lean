module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.Bounds

/-! # Gram checks for row 21995 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_7_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram126_right.bind (run row21995Orientation.signs 1 0x5310))).map Grid.toRows)
private def box21995_7_gram138_run0 : Option (Grid 12) := box21995_7_gram138_run0Rows.map Grid.ofRows
private theorem box21995_7_gram138_run0_eq : (box21995_7_gram126_right.bind (run row21995Orientation.signs 1 0x5310)) = box21995_7_gram138_run0 := by decide +kernel

private theorem box21995_7_gram138_run : box21995_7_gram126_right.bind (run row21995Orientation.signs 1 0x5310) = box21995_7_gram138_run0 :=
  box21995_7_gram138_run0_eq

private def box21995_7_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram138_run0 0 0 1 11 (125544783990952) false).map Grid.toRows)
private def box21995_7_gram138_left : Option (Grid 12) := box21995_7_gram138_leftRows.map Grid.ofRows
private theorem box21995_7_gram138_left_eq : splitChild? row21995Orientation.signs box21995_7_gram138_run0 0 0 1 11 (125544783990952) false = box21995_7_gram138_left := by decide +kernel

private def box21995_7_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram138_run0 0 0 1 11 (125544783990952) true).map Grid.toRows)
private def box21995_7_gram138_right : Option (Grid 12) := box21995_7_gram138_rightRows.map Grid.ofRows
private theorem box21995_7_gram138_right_eq : splitChild? row21995Orientation.signs box21995_7_gram138_run0 0 0 1 11 (125544783990952) true = box21995_7_gram138_right := by decide +kernel

private def box21995_7_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram138_left.bind (run row21995Orientation.signs 2 0x98b3b351))).map Grid.toRows)
private def box21995_7_gram139_run0 : Option (Grid 12) := box21995_7_gram139_run0Rows.map Grid.ofRows
private theorem box21995_7_gram139_run0_eq : (box21995_7_gram138_left.bind (run row21995Orientation.signs 2 0x98b3b351)) = box21995_7_gram139_run0 := by decide +kernel

private theorem box21995_7_gram139_run : box21995_7_gram138_left.bind (run row21995Orientation.signs 2 0x98b3b351) = box21995_7_gram139_run0 :=
  box21995_7_gram139_run0_eq

private def box21995_7_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram139_run0 0 0 0 5 (195988626297236) false).map Grid.toRows)
private def box21995_7_gram139_left : Option (Grid 12) := box21995_7_gram139_leftRows.map Grid.ofRows
private theorem box21995_7_gram139_left_eq : splitChild? row21995Orientation.signs box21995_7_gram139_run0 0 0 0 5 (195988626297236) false = box21995_7_gram139_left := by decide +kernel

private def box21995_7_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram139_run0 0 0 0 5 (195988626297236) true).map Grid.toRows)
private def box21995_7_gram139_right : Option (Grid 12) := box21995_7_gram139_rightRows.map Grid.ofRows
private theorem box21995_7_gram139_right_eq : splitChild? row21995Orientation.signs box21995_7_gram139_run0 0 0 0 5 (195988626297236) true = box21995_7_gram139_right := by decide +kernel

private def box21995_7_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram139_left.bind (run row21995Orientation.signs 3 0x738521505310))).map Grid.toRows)
private def box21995_7_gram140_run0 : Option (Grid 12) := box21995_7_gram140_run0Rows.map Grid.ofRows
private theorem box21995_7_gram140_run0_eq : (box21995_7_gram139_left.bind (run row21995Orientation.signs 3 0x738521505310)) = box21995_7_gram140_run0 := by decide +kernel

private theorem box21995_7_gram140_run : box21995_7_gram139_left.bind (run row21995Orientation.signs 3 0x738521505310) = box21995_7_gram140_run0 :=
  box21995_7_gram140_run0_eq

private def box21995_7_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram140_run0 0 0 1 11 (119744884962165) false).map Grid.toRows)
private def box21995_7_gram140_left : Option (Grid 12) := box21995_7_gram140_leftRows.map Grid.ofRows
private theorem box21995_7_gram140_left_eq : splitChild? row21995Orientation.signs box21995_7_gram140_run0 0 0 1 11 (119744884962165) false = box21995_7_gram140_left := by decide +kernel

private def box21995_7_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram140_run0 0 0 1 11 (119744884962165) true).map Grid.toRows)
private def box21995_7_gram140_right : Option (Grid 12) := box21995_7_gram140_rightRows.map Grid.ofRows
private theorem box21995_7_gram140_right_eq : splitChild? row21995Orientation.signs box21995_7_gram140_run0 0 0 1 11 (119744884962165) true = box21995_7_gram140_right := by decide +kernel

private def box21995_7_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram140_left.bind (run row21995Orientation.signs 3 0xb460b690b051))).map Grid.toRows)
private def box21995_7_gram141_run0 : Option (Grid 12) := box21995_7_gram141_run0Rows.map Grid.ofRows
private theorem box21995_7_gram141_run0_eq : (box21995_7_gram140_left.bind (run row21995Orientation.signs 3 0xb460b690b051)) = box21995_7_gram141_run0 := by decide +kernel

private theorem box21995_7_gram141_run : box21995_7_gram140_left.bind (run row21995Orientation.signs 3 0xb460b690b051) = box21995_7_gram141_run0 :=
  box21995_7_gram141_run0_eq

private def box21995_7_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram141_run0 0 0 0 5 (190611254248866) false).map Grid.toRows)
private def box21995_7_gram141_left : Option (Grid 12) := box21995_7_gram141_leftRows.map Grid.ofRows
private theorem box21995_7_gram141_left_eq : splitChild? row21995Orientation.signs box21995_7_gram141_run0 0 0 0 5 (190611254248866) false = box21995_7_gram141_left := by decide +kernel

private def box21995_7_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram141_run0 0 0 0 5 (190611254248866) true).map Grid.toRows)
private def box21995_7_gram141_right : Option (Grid 12) := box21995_7_gram141_rightRows.map Grid.ofRows
private theorem box21995_7_gram141_right_eq : splitChild? row21995Orientation.signs box21995_7_gram141_run0 0 0 0 5 (190611254248866) true = box21995_7_gram141_right := by decide +kernel

private def box21995_7_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram141_left.bind (run row21995Orientation.signs 32 0x9174916461b2749197819471b690946074ba97b8719460b2b73291b0b690b4609460b7207120321074ba97b8738598b385b39083805360b2b732753271327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram142_run0 : Option (Grid 12) := box21995_7_gram142_run0Rows.map Grid.ofRows
private theorem box21995_7_gram142_run0_eq : (box21995_7_gram141_left.bind (run row21995Orientation.signs 32 0x9174916461b2749197819471b690946074ba97b8719460b2b73291b0b690b4609460b7207120321074ba97b8738598b385b39083805360b2b732753271327032b351b251b051325021505310)) = box21995_7_gram142_run0 := by decide +kernel

private def box21995_7_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram142_run0.bind (run row21995Orientation.signs 6 0x9174916461b2749197819471))).map Grid.toRows)
private def box21995_7_gram142_run32 : Option (Grid 12) := box21995_7_gram142_run32Rows.map Grid.ofRows
private theorem box21995_7_gram142_run32_eq : (box21995_7_gram142_run0.bind (run row21995Orientation.signs 6 0x9174916461b2749197819471)) = box21995_7_gram142_run32 := by decide +kernel

private theorem box21995_7_gram142_run : box21995_7_gram141_left.bind (run row21995Orientation.signs 38 0x9174916461b2749197819471b690946074ba97b8719460b2b73291b0b690b4609460b7207120321074ba97b8738598b385b39083805360b2b732753271327032b351b251b051325021505310) = box21995_7_gram142_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x9174916461b2749197819471b690946074ba97b8719460b2b73291b0b690b4609460b7207120321074ba97b8738598b385b39083805360b2b732753271327032b351b251b051325021505310 box21995_7_gram142_run0_eq (box21995_7_gram142_run32_eq)

def box21995_7_gram142 : Tree 12 := .close 38 0x9174916461b2749197819471b690946074ba97b8719460b2b73291b0b690b4609460b7207120321074ba97b8738598b385b39083805360b2b732753271327032b351b251b051325021505310
private theorem box21995_7_gram142_checked : box21995_7_gram142.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram141_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram142_run (by decide +kernel)

private def box21995_7_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram141_right.bind (run row21995Orientation.signs 32 0xa197a19471949174a16494719741a690946074ba97b8a08761b260b2b732713291b0b690b460b72071203210738598b385b380b3908380537053a8b2a0b260b27032b351b251b05121505310))).map Grid.toRows)
private def box21995_7_gram143_run0 : Option (Grid 12) := box21995_7_gram143_run0Rows.map Grid.ofRows
private theorem box21995_7_gram143_run0_eq : (box21995_7_gram141_right.bind (run row21995Orientation.signs 32 0xa197a19471949174a16494719741a690946074ba97b8a08761b260b2b732713291b0b690b460b72071203210738598b385b380b3908380537053a8b2a0b260b27032b351b251b05121505310)) = box21995_7_gram143_run0 := by decide +kernel

private def box21995_7_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram143_run0.bind (run row21995Orientation.signs 6 0xa197a19471949174a1649471))).map Grid.toRows)
private def box21995_7_gram143_run32 : Option (Grid 12) := box21995_7_gram143_run32Rows.map Grid.ofRows
private theorem box21995_7_gram143_run32_eq : (box21995_7_gram143_run0.bind (run row21995Orientation.signs 6 0xa197a19471949174a1649471)) = box21995_7_gram143_run32 := by decide +kernel

private theorem box21995_7_gram143_run : box21995_7_gram141_right.bind (run row21995Orientation.signs 38 0xa197a19471949174a16494719741a690946074ba97b8a08761b260b2b732713291b0b690b460b72071203210738598b385b380b3908380537053a8b2a0b260b27032b351b251b05121505310) = box21995_7_gram143_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0xa197a19471949174a16494719741a690946074ba97b8a08761b260b2b732713291b0b690b460b72071203210738598b385b380b3908380537053a8b2a0b260b27032b351b251b05121505310 box21995_7_gram143_run0_eq (box21995_7_gram143_run32_eq)

def box21995_7_gram143 : Tree 12 := .close 38 0xa197a19471949174a16494719741a690946074ba97b8a08761b260b2b732713291b0b690b460b72071203210738598b385b380b3908380537053a8b2a0b260b27032b351b251b05121505310
private theorem box21995_7_gram143_checked : box21995_7_gram143.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram141_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram143_run (by decide +kernel)

def box21995_7_gram141 : Tree 12 := .split 3 0xb460b690b051 0 5 (190611254248866) box21995_7_gram142 box21995_7_gram143
private theorem box21995_7_gram141_checked : box21995_7_gram141.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram140_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram141_run box21995_7_gram141_left_eq box21995_7_gram141_right_eq box21995_7_gram142_checked box21995_7_gram143_checked

private def box21995_7_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram140_right.bind (run row21995Orientation.signs 5 0xb460b690b720b251b051))).map Grid.toRows)
private def box21995_7_gram144_run0 : Option (Grid 12) := box21995_7_gram144_run0Rows.map Grid.ofRows
private theorem box21995_7_gram144_run0_eq : (box21995_7_gram140_right.bind (run row21995Orientation.signs 5 0xb460b690b720b251b051)) = box21995_7_gram144_run0 := by decide +kernel

private theorem box21995_7_gram144_run : box21995_7_gram140_right.bind (run row21995Orientation.signs 5 0xb460b690b720b251b051) = box21995_7_gram144_run0 :=
  box21995_7_gram144_run0_eq

private def box21995_7_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram144_run0 0 0 0 5 (190611254248866) false).map Grid.toRows)
private def box21995_7_gram144_left : Option (Grid 12) := box21995_7_gram144_leftRows.map Grid.ofRows
private theorem box21995_7_gram144_left_eq : splitChild? row21995Orientation.signs box21995_7_gram144_run0 0 0 0 5 (190611254248866) false = box21995_7_gram144_left := by decide +kernel

private def box21995_7_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram144_run0 0 0 0 5 (190611254248866) true).map Grid.toRows)
private def box21995_7_gram144_right : Option (Grid 12) := box21995_7_gram144_rightRows.map Grid.ofRows
private theorem box21995_7_gram144_right_eq : splitChild? row21995Orientation.signs box21995_7_gram144_run0 0 0 0 5 (190611254248866) true = box21995_7_gram144_right := by decide +kernel

private def box21995_7_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram144_left.bind (run row21995Orientation.signs 27 0x9741946074ba97b8719460b2b73291b0b690b4909460b7207120321074ba97b8738598b360b2b7327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram145_run0 : Option (Grid 12) := box21995_7_gram145_run0Rows.map Grid.ofRows
private theorem box21995_7_gram145_run0_eq : (box21995_7_gram144_left.bind (run row21995Orientation.signs 27 0x9741946074ba97b8719460b2b73291b0b690b4909460b7207120321074ba97b8738598b360b2b7327032b351b251b051325021505310)) = box21995_7_gram145_run0 := by decide +kernel

private theorem box21995_7_gram145_run : box21995_7_gram144_left.bind (run row21995Orientation.signs 27 0x9741946074ba97b8719460b2b73291b0b690b4909460b7207120321074ba97b8738598b360b2b7327032b351b251b051325021505310) = box21995_7_gram145_run0 :=
  box21995_7_gram145_run0_eq

def box21995_7_gram145 : Tree 12 := .close 27 0x9741946074ba97b8719460b2b73291b0b690b4909460b7207120321074ba97b8738598b360b2b7327032b351b251b051325021505310
private theorem box21995_7_gram145_checked : box21995_7_gram145.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram144_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram145_run (by decide +kernel)

private def box21995_7_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram144_right.bind (run row21995Orientation.signs 32 0x9741946074ba97b8719460b2b732409191b0b690b4909460b7207120321074ba97b8738598b385b39083b253805360b2b7327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram146_run0 : Option (Grid 12) := box21995_7_gram146_run0Rows.map Grid.ofRows
private theorem box21995_7_gram146_run0_eq : (box21995_7_gram144_right.bind (run row21995Orientation.signs 32 0x9741946074ba97b8719460b2b732409191b0b690b4909460b7207120321074ba97b8738598b385b39083b253805360b2b7327032b351b251b051325021505310)) = box21995_7_gram146_run0 := by decide +kernel

private theorem box21995_7_gram146_run : box21995_7_gram144_right.bind (run row21995Orientation.signs 32 0x9741946074ba97b8719460b2b732409191b0b690b4909460b7207120321074ba97b8738598b385b39083b253805360b2b7327032b351b251b051325021505310) = box21995_7_gram146_run0 :=
  box21995_7_gram146_run0_eq

def box21995_7_gram146 : Tree 12 := .close 32 0x9741946074ba97b8719460b2b732409191b0b690b4909460b7207120321074ba97b8738598b385b39083b253805360b2b7327032b351b251b051325021505310
private theorem box21995_7_gram146_checked : box21995_7_gram146.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram144_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram146_run (by decide +kernel)

def box21995_7_gram144 : Tree 12 := .split 5 0xb460b690b720b251b051 0 5 (190611254248866) box21995_7_gram145 box21995_7_gram146
private theorem box21995_7_gram144_checked : box21995_7_gram144.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram140_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram144_run box21995_7_gram144_left_eq box21995_7_gram144_right_eq box21995_7_gram145_checked box21995_7_gram146_checked

def box21995_7_gram140 : Tree 12 := .split 3 0x738521505310 1 11 (119744884962165) box21995_7_gram141 box21995_7_gram144
private theorem box21995_7_gram140_checked : box21995_7_gram140.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram139_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram140_run box21995_7_gram140_left_eq box21995_7_gram140_right_eq box21995_7_gram141_checked box21995_7_gram144_checked

private def box21995_7_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram139_right.bind (run row21995Orientation.signs 14 0x21533210715321537053703232107385908321538053325021505310))).map Grid.toRows)
private def box21995_7_gram147_run0 : Option (Grid 12) := box21995_7_gram147_run0Rows.map Grid.ofRows
private theorem box21995_7_gram147_run0_eq : (box21995_7_gram139_right.bind (run row21995Orientation.signs 14 0x21533210715321537053703232107385908321538053325021505310)) = box21995_7_gram147_run0 := by decide +kernel

private theorem box21995_7_gram147_run : box21995_7_gram139_right.bind (run row21995Orientation.signs 14 0x21533210715321537053703232107385908321538053325021505310) = box21995_7_gram147_run0 :=
  box21995_7_gram147_run0_eq

private def box21995_7_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram147_run0 0 0 1 11 (119744884962165) false).map Grid.toRows)
private def box21995_7_gram147_left : Option (Grid 12) := box21995_7_gram147_leftRows.map Grid.ofRows
private theorem box21995_7_gram147_left_eq : splitChild? row21995Orientation.signs box21995_7_gram147_run0 0 0 1 11 (119744884962165) false = box21995_7_gram147_left := by decide +kernel

private def box21995_7_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram147_run0 0 0 1 11 (119744884962165) true).map Grid.toRows)
private def box21995_7_gram147_right : Option (Grid 12) := box21995_7_gram147_rightRows.map Grid.ofRows
private theorem box21995_7_gram147_right_eq : splitChild? row21995Orientation.signs box21995_7_gram147_run0 0 0 1 11 (119744884962165) true = box21995_7_gram147_right := by decide +kernel

private def box21995_7_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram147_left.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_7_gram148_run0 : Option (Grid 12) := box21995_7_gram148_run0Rows.map Grid.ofRows
private theorem box21995_7_gram148_run0_eq : (box21995_7_gram147_left.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_7_gram148_run0 := by decide +kernel

private theorem box21995_7_gram148_run : box21995_7_gram147_left.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_7_gram148_run0 :=
  box21995_7_gram148_run0_eq

private def box21995_7_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram148_run0 0 0 0 5 (201365998345606) false).map Grid.toRows)
private def box21995_7_gram148_left : Option (Grid 12) := box21995_7_gram148_leftRows.map Grid.ofRows
private theorem box21995_7_gram148_left_eq : splitChild? row21995Orientation.signs box21995_7_gram148_run0 0 0 0 5 (201365998345606) false = box21995_7_gram148_left := by decide +kernel

private def box21995_7_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram148_run0 0 0 0 5 (201365998345606) true).map Grid.toRows)
private def box21995_7_gram148_right : Option (Grid 12) := box21995_7_gram148_rightRows.map Grid.ofRows
private theorem box21995_7_gram148_right_eq : splitChild? row21995Orientation.signs box21995_7_gram148_run0 0 0 0 5 (201365998345606) true = box21995_7_gram148_right := by decide +kernel

private def box21995_7_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram148_left.bind (run row21995Orientation.signs 32 0xb1a7a187b7a4a1947194a16461b2a8917491b741b690a690b460946074ba71ba97b8a16461b260b2b732409191b0b690a690b4909460b72071203210a0b9738598b3908380537053a0b260b2b351b251b05121505310))).map Grid.toRows)
private def box21995_7_gram149_run0 : Option (Grid 12) := box21995_7_gram149_run0Rows.map Grid.ofRows
private theorem box21995_7_gram149_run0_eq : (box21995_7_gram148_left.bind (run row21995Orientation.signs 32 0xb1a7a187b7a4a1947194a16461b2a8917491b741b690a690b460946074ba71ba97b8a16461b260b2b732409191b0b690a690b4909460b72071203210a0b9738598b3908380537053a0b260b2b351b251b05121505310)) = box21995_7_gram149_run0 := by decide +kernel

private def box21995_7_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram149_run0.bind (run row21995Orientation.signs 11 0xb1a7a187b7a4a1947194a16461b2a8917491b741b690))).map Grid.toRows)
private def box21995_7_gram149_run32 : Option (Grid 12) := box21995_7_gram149_run32Rows.map Grid.ofRows
private theorem box21995_7_gram149_run32_eq : (box21995_7_gram149_run0.bind (run row21995Orientation.signs 11 0xb1a7a187b7a4a1947194a16461b2a8917491b741b690)) = box21995_7_gram149_run32 := by decide +kernel

private theorem box21995_7_gram149_run : box21995_7_gram148_left.bind (run row21995Orientation.signs 43 0xb1a7a187b7a4a1947194a16461b2a8917491b741b690a690b460946074ba71ba97b8a16461b260b2b732409191b0b690a690b4909460b72071203210a0b9738598b3908380537053a0b260b2b351b251b05121505310) = box21995_7_gram149_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xb1a7a187b7a4a1947194a16461b2a8917491b741b690a690b460946074ba71ba97b8a16461b260b2b732409191b0b690a690b4909460b72071203210a0b9738598b3908380537053a0b260b2b351b251b05121505310 box21995_7_gram149_run0_eq (box21995_7_gram149_run32_eq)

def box21995_7_gram149 : Tree 12 := .close 43 0xb1a7a187b7a4a1947194a16461b2a8917491b741b690a690b460946074ba71ba97b8a16461b260b2b732409191b0b690a690b4909460b72071203210a0b9738598b3908380537053a0b260b2b351b251b05121505310
private theorem box21995_7_gram149_checked : box21995_7_gram149.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram148_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram149_run (by decide +kernel)

private def box21995_7_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram148_right.bind (run row21995Orientation.signs 28 0x753171baa1b97385a194a164b732753291b061b0b690a6909460b7203210a0b9738585b39083b2538053a0b260b2b351b251b05121505310))).map Grid.toRows)
private def box21995_7_gram150_run0 : Option (Grid 12) := box21995_7_gram150_run0Rows.map Grid.ofRows
private theorem box21995_7_gram150_run0_eq : (box21995_7_gram148_right.bind (run row21995Orientation.signs 28 0x753171baa1b97385a194a164b732753291b061b0b690a6909460b7203210a0b9738585b39083b2538053a0b260b2b351b251b05121505310)) = box21995_7_gram150_run0 := by decide +kernel

private theorem box21995_7_gram150_run : box21995_7_gram148_right.bind (run row21995Orientation.signs 28 0x753171baa1b97385a194a164b732753291b061b0b690a6909460b7203210a0b9738585b39083b2538053a0b260b2b351b251b05121505310) = box21995_7_gram150_run0 :=
  box21995_7_gram150_run0_eq

def box21995_7_gram150 : Tree 12 := .close 28 0x753171baa1b97385a194a164b732753291b061b0b690a6909460b7203210a0b9738585b39083b2538053a0b260b2b351b251b05121505310
private theorem box21995_7_gram150_checked : box21995_7_gram150.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram148_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram150_run (by decide +kernel)

def box21995_7_gram148 : Tree 12 := .split 2 0xb690b051 0 5 (201365998345606) box21995_7_gram149 box21995_7_gram150
private theorem box21995_7_gram148_checked : box21995_7_gram148.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram147_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram148_run box21995_7_gram148_left_eq box21995_7_gram148_right_eq box21995_7_gram149_checked box21995_7_gram150_checked

private def box21995_7_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram147_right.bind (run row21995Orientation.signs 32 0x74ba719440919781b460946074ba719440919781b460946074ba719460b240919781b460946074ba719440919781b690b460946074ba719460b240919781b690b4609460719460b2749140919460712074ba4091b690b460946060b24091b690946060b24091b690946060b2b69097b860b2b73291b0b690b72098b3b253b351b251b051))).map Grid.toRows)
private def box21995_7_gram151_run0 : Option (Grid 12) := box21995_7_gram151_run0Rows.map Grid.ofRows
private theorem box21995_7_gram151_run0_eq : (box21995_7_gram147_right.bind (run row21995Orientation.signs 32 0x74ba719440919781b460946074ba719440919781b460946074ba719460b240919781b460946074ba719440919781b690b460946074ba719460b240919781b690b4609460719460b2749140919460712074ba4091b690b460946060b24091b690946060b24091b690946060b2b69097b860b2b73291b0b690b72098b3b253b351b251b051)) = box21995_7_gram151_run0 := by decide +kernel

private def box21995_7_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram151_run0.bind (run row21995Orientation.signs 32 0x74ba719440919781b460946074ba719440919781b460946074ba719460b240919781b460946074ba719440919781b690b460946074ba719460b240919781b690b4609460))).map Grid.toRows)
private def box21995_7_gram151_run32 : Option (Grid 12) := box21995_7_gram151_run32Rows.map Grid.ofRows
private theorem box21995_7_gram151_run32_eq : (box21995_7_gram151_run0.bind (run row21995Orientation.signs 32 0x74ba719440919781b460946074ba719440919781b460946074ba719460b240919781b460946074ba719440919781b690b460946074ba719460b240919781b690b4609460)) = box21995_7_gram151_run32 := by decide +kernel

private def box21995_7_gram151_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram151_run32.bind (run row21995Orientation.signs 2 0x74ba7194))).map Grid.toRows)
private def box21995_7_gram151_run64 : Option (Grid 12) := box21995_7_gram151_run64Rows.map Grid.ofRows
private theorem box21995_7_gram151_run64_eq : (box21995_7_gram151_run32.bind (run row21995Orientation.signs 2 0x74ba7194)) = box21995_7_gram151_run64 := by decide +kernel

private theorem box21995_7_gram151_run : box21995_7_gram147_right.bind (run row21995Orientation.signs 66 0x74ba719440919781b460946074ba719440919781b460946074ba719460b240919781b460946074ba719440919781b690b460946074ba719460b240919781b690b4609460719460b2749140919460712074ba4091b690b460946060b24091b690946060b24091b690946060b2b69097b860b2b73291b0b690b72098b3b253b351b251b051) = box21995_7_gram151_run64 :=
  run_from_eq row21995Orientation.signs 32 34 0x74ba719440919781b460946074ba719440919781b460946074ba719460b240919781b460946074ba719440919781b690b460946074ba719460b240919781b690b4609460719460b2749140919460712074ba4091b690b460946060b24091b690946060b24091b690946060b2b69097b860b2b73291b0b690b72098b3b253b351b251b051 box21995_7_gram151_run0_eq (run_from_eq row21995Orientation.signs 32 2 0x74ba719440919781b460946074ba719440919781b460946074ba719460b240919781b460946074ba719440919781b690b460946074ba719460b240919781b690b4609460 box21995_7_gram151_run32_eq (box21995_7_gram151_run64_eq))

private def box21995_7_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram151_run64 0 0 0 5 (201365998345606) false).map Grid.toRows)
private def box21995_7_gram151_left : Option (Grid 12) := box21995_7_gram151_leftRows.map Grid.ofRows
private theorem box21995_7_gram151_left_eq : splitChild? row21995Orientation.signs box21995_7_gram151_run64 0 0 0 5 (201365998345606) false = box21995_7_gram151_left := by decide +kernel

private def box21995_7_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram151_run64 0 0 0 5 (201365998345606) true).map Grid.toRows)
private def box21995_7_gram151_right : Option (Grid 12) := box21995_7_gram151_rightRows.map Grid.ofRows
private theorem box21995_7_gram151_right_eq : splitChild? row21995Orientation.signs box21995_7_gram151_run64 0 0 0 5 (201365998345606) true = box21995_7_gram151_right := by decide +kernel

private def box21995_7_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram151_left.bind (run row21995Orientation.signs 21 0xa197a1949174749197819471974191b09460712074ba60b2b732b351b251b05170517321325021505310))).map Grid.toRows)
private def box21995_7_gram152_run0 : Option (Grid 12) := box21995_7_gram152_run0Rows.map Grid.ofRows
private theorem box21995_7_gram152_run0_eq : (box21995_7_gram151_left.bind (run row21995Orientation.signs 21 0xa197a1949174749197819471974191b09460712074ba60b2b732b351b251b05170517321325021505310)) = box21995_7_gram152_run0 := by decide +kernel

private theorem box21995_7_gram152_run : box21995_7_gram151_left.bind (run row21995Orientation.signs 21 0xa197a1949174749197819471974191b09460712074ba60b2b732b351b251b05170517321325021505310) = box21995_7_gram152_run0 :=
  box21995_7_gram152_run0_eq

def box21995_7_gram152 : Tree 12 := .close 21 0xa197a1949174749197819471974191b09460712074ba60b2b732b351b251b05170517321325021505310
private theorem box21995_7_gram152_checked : box21995_7_gram152.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram151_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram152_run (by decide +kernel)

private def box21995_7_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram151_right.bind (run row21995Orientation.signs 32 0x419797a4719491747132749197819471974191b094607120321074ba97b87385719498b385b39083b7538153805360b240b19781b351b251b05170517321b46021505310))).map Grid.toRows)
private def box21995_7_gram153_run0 : Option (Grid 12) := box21995_7_gram153_run0Rows.map Grid.ofRows
private theorem box21995_7_gram153_run0_eq : (box21995_7_gram151_right.bind (run row21995Orientation.signs 32 0x419797a4719491747132749197819471974191b094607120321074ba97b87385719498b385b39083b7538153805360b240b19781b351b251b05170517321b46021505310)) = box21995_7_gram153_run0 := by decide +kernel

private def box21995_7_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram153_run0.bind (run row21995Orientation.signs 2 0x419797a4))).map Grid.toRows)
private def box21995_7_gram153_run32 : Option (Grid 12) := box21995_7_gram153_run32Rows.map Grid.ofRows
private theorem box21995_7_gram153_run32_eq : (box21995_7_gram153_run0.bind (run row21995Orientation.signs 2 0x419797a4)) = box21995_7_gram153_run32 := by decide +kernel

private theorem box21995_7_gram153_run : box21995_7_gram151_right.bind (run row21995Orientation.signs 34 0x419797a4719491747132749197819471974191b094607120321074ba97b87385719498b385b39083b7538153805360b240b19781b351b251b05170517321b46021505310) = box21995_7_gram153_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0x419797a4719491747132749197819471974191b094607120321074ba97b87385719498b385b39083b7538153805360b240b19781b351b251b05170517321b46021505310 box21995_7_gram153_run0_eq (box21995_7_gram153_run32_eq)

def box21995_7_gram153 : Tree 12 := .close 34 0x419797a4719491747132749197819471974191b094607120321074ba97b87385719498b385b39083b7538153805360b240b19781b351b251b05170517321b46021505310
private theorem box21995_7_gram153_checked : box21995_7_gram153.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram151_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram153_run (by decide +kernel)

def box21995_7_gram151 : Tree 12 := .split 66 0x74ba719440919781b460946074ba719440919781b460946074ba719460b240919781b460946074ba719440919781b690b460946074ba719460b240919781b690b4609460719460b2749140919460712074ba4091b690b460946060b24091b690946060b24091b690946060b2b69097b860b2b73291b0b690b72098b3b253b351b251b051 0 5 (201365998345606) box21995_7_gram152 box21995_7_gram153
private theorem box21995_7_gram151_checked : box21995_7_gram151.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram147_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram151_run box21995_7_gram151_left_eq box21995_7_gram151_right_eq box21995_7_gram152_checked box21995_7_gram153_checked

def box21995_7_gram147 : Tree 12 := .split 14 0x21533210715321537053703232107385908321538053325021505310 1 11 (119744884962165) box21995_7_gram148 box21995_7_gram151
private theorem box21995_7_gram147_checked : box21995_7_gram147.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram139_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram147_run box21995_7_gram147_left_eq box21995_7_gram147_right_eq box21995_7_gram148_checked box21995_7_gram151_checked

def box21995_7_gram139 : Tree 12 := .split 2 0x98b3b351 0 5 (195988626297236) box21995_7_gram140 box21995_7_gram147
private theorem box21995_7_gram139_checked : box21995_7_gram139.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram138_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram139_run box21995_7_gram139_left_eq box21995_7_gram139_right_eq box21995_7_gram140_checked box21995_7_gram147_checked

private def box21995_7_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram138_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_7_gram154_run0 : Option (Grid 12) := box21995_7_gram154_run0Rows.map Grid.ofRows
private theorem box21995_7_gram154_run0_eq : (box21995_7_gram138_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_7_gram154_run0 := by decide +kernel

private theorem box21995_7_gram154_run : box21995_7_gram138_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_7_gram154_run0 :=
  box21995_7_gram154_run0_eq

private def box21995_7_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram154_run0 0 0 0 5 (195988626297236) false).map Grid.toRows)
private def box21995_7_gram154_left : Option (Grid 12) := box21995_7_gram154_leftRows.map Grid.ofRows
private theorem box21995_7_gram154_left_eq : splitChild? row21995Orientation.signs box21995_7_gram154_run0 0 0 0 5 (195988626297236) false = box21995_7_gram154_left := by decide +kernel

private def box21995_7_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram154_run0 0 0 0 5 (195988626297236) true).map Grid.toRows)
private def box21995_7_gram154_right : Option (Grid 12) := box21995_7_gram154_rightRows.map Grid.ofRows
private theorem box21995_7_gram154_right_eq : splitChild? row21995Orientation.signs box21995_7_gram154_run0 0 0 0 5 (195988626297236) true = box21995_7_gram154_right := by decide +kernel

private def box21995_7_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram154_left.bind (run row21995Orientation.signs 14 0xb69060b2b690712032107385b25370537032b351b051325021505310))).map Grid.toRows)
private def box21995_7_gram155_run0 : Option (Grid 12) := box21995_7_gram155_run0Rows.map Grid.ofRows
private theorem box21995_7_gram155_run0_eq : (box21995_7_gram154_left.bind (run row21995Orientation.signs 14 0xb69060b2b690712032107385b25370537032b351b051325021505310)) = box21995_7_gram155_run0 := by decide +kernel

private theorem box21995_7_gram155_run : box21995_7_gram154_left.bind (run row21995Orientation.signs 14 0xb69060b2b690712032107385b25370537032b351b051325021505310) = box21995_7_gram155_run0 :=
  box21995_7_gram155_run0_eq

private def box21995_7_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram155_run0 0 0 1 11 (131344683019739) false).map Grid.toRows)
private def box21995_7_gram155_left : Option (Grid 12) := box21995_7_gram155_leftRows.map Grid.ofRows
private theorem box21995_7_gram155_left_eq : splitChild? row21995Orientation.signs box21995_7_gram155_run0 0 0 1 11 (131344683019739) false = box21995_7_gram155_left := by decide +kernel

private def box21995_7_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram155_run0 0 0 1 11 (131344683019739) true).map Grid.toRows)
private def box21995_7_gram155_right : Option (Grid 12) := box21995_7_gram155_rightRows.map Grid.ofRows
private theorem box21995_7_gram155_right_eq : splitChild? row21995Orientation.signs box21995_7_gram155_run0 0 0 1 11 (131344683019739) true = box21995_7_gram155_right := by decide +kernel

private def box21995_7_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram155_left.bind (run row21995Orientation.signs 32 0x9064908380536072407276427042803242b140b176919781987194718271974161b0b6a0b4a0b460a64074baa09742967194a674928376427491a0917091978194718271b7519741423174ba42964375719492839781947154718271b690b460946074ba719460b254b19781b690b460946074ba719460b2b732b690b460946074baa1b997b898b3b25360b2b732749191b0b690b4609460b720b31097b8b25360b2b732b351b251b051))).map Grid.toRows)
private def box21995_7_gram156_run0 : Option (Grid 12) := box21995_7_gram156_run0Rows.map Grid.ofRows
private theorem box21995_7_gram156_run0_eq : (box21995_7_gram155_left.bind (run row21995Orientation.signs 32 0x9064908380536072407276427042803242b140b176919781987194718271974161b0b6a0b4a0b460a64074baa09742967194a674928376427491a0917091978194718271b7519741423174ba42964375719492839781947154718271b690b460946074ba719460b254b19781b690b460946074ba719460b2b732b690b460946074baa1b997b898b3b25360b2b732749191b0b690b4609460b720b31097b8b25360b2b732b351b251b051)) = box21995_7_gram156_run0 := by decide +kernel

private def box21995_7_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram156_run0.bind (run row21995Orientation.signs 32 0x9064908380536072407276427042803242b140b176919781987194718271974161b0b6a0b4a0b460a64074baa09742967194a674928376427491a0917091978194718271b7519741423174ba42964375719492839781947154718271b690b460946074ba719460b254b1))).map Grid.toRows)
private def box21995_7_gram156_run32 : Option (Grid 12) := box21995_7_gram156_run32Rows.map Grid.ofRows
private theorem box21995_7_gram156_run32_eq : (box21995_7_gram156_run0.bind (run row21995Orientation.signs 32 0x9064908380536072407276427042803242b140b176919781987194718271974161b0b6a0b4a0b460a64074baa09742967194a674928376427491a0917091978194718271b7519741423174ba42964375719492839781947154718271b690b460946074ba719460b254b1)) = box21995_7_gram156_run32 := by decide +kernel

private def box21995_7_gram156_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram156_run32.bind (run row21995Orientation.signs 21 0x9064908380536072407276427042803242b140b176919781987194718271974161b0b6a0b4a0b460a640))).map Grid.toRows)
private def box21995_7_gram156_run64 : Option (Grid 12) := box21995_7_gram156_run64Rows.map Grid.ofRows
private theorem box21995_7_gram156_run64_eq : (box21995_7_gram156_run32.bind (run row21995Orientation.signs 21 0x9064908380536072407276427042803242b140b176919781987194718271974161b0b6a0b4a0b460a640)) = box21995_7_gram156_run64 := by decide +kernel

private theorem box21995_7_gram156_run : box21995_7_gram155_left.bind (run row21995Orientation.signs 85 0x9064908380536072407276427042803242b140b176919781987194718271974161b0b6a0b4a0b460a64074baa09742967194a674928376427491a0917091978194718271b7519741423174ba42964375719492839781947154718271b690b460946074ba719460b254b19781b690b460946074ba719460b2b732b690b460946074baa1b997b898b3b25360b2b732749191b0b690b4609460b720b31097b8b25360b2b732b351b251b051) = box21995_7_gram156_run64 :=
  run_from_eq row21995Orientation.signs 32 53 0x9064908380536072407276427042803242b140b176919781987194718271974161b0b6a0b4a0b460a64074baa09742967194a674928376427491a0917091978194718271b7519741423174ba42964375719492839781947154718271b690b460946074ba719460b254b19781b690b460946074ba719460b2b732b690b460946074baa1b997b898b3b25360b2b732749191b0b690b4609460b720b31097b8b25360b2b732b351b251b051 box21995_7_gram156_run0_eq (run_from_eq row21995Orientation.signs 32 21 0x9064908380536072407276427042803242b140b176919781987194718271974161b0b6a0b4a0b460a64074baa09742967194a674928376427491a0917091978194718271b7519741423174ba42964375719492839781947154718271b690b460946074ba719460b254b1 box21995_7_gram156_run32_eq (box21995_7_gram156_run64_eq))

def box21995_7_gram156 : Tree 12 := .close 85 0x9064908380536072407276427042803242b140b176919781987194718271974161b0b6a0b4a0b460a64074baa09742967194a674928376427491a0917091978194718271b7519741423174ba42964375719492839781947154718271b690b460946074ba719460b254b19781b690b460946074ba719460b2b732b690b460946074baa1b997b898b3b25360b2b732749191b0b690b4609460b720b31097b8b25360b2b732b351b251b051
private theorem box21995_7_gram156_checked : box21995_7_gram156.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram155_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram156_run (by decide +kernel)

private def box21995_7_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram155_right.bind (run row21995Orientation.signs 31 0x71a4a194a17491747491978194719741946074baa197719460b240919741b690b460946074ba97b860b2b732b690b460b72098b3b25360b2b351b05191b0))).map Grid.toRows)
private def box21995_7_gram157_run0 : Option (Grid 12) := box21995_7_gram157_run0Rows.map Grid.ofRows
private theorem box21995_7_gram157_run0_eq : (box21995_7_gram155_right.bind (run row21995Orientation.signs 31 0x71a4a194a17491747491978194719741946074baa197719460b240919741b690b460946074ba97b860b2b732b690b460b72098b3b25360b2b351b05191b0)) = box21995_7_gram157_run0 := by decide +kernel

private theorem box21995_7_gram157_run : box21995_7_gram155_right.bind (run row21995Orientation.signs 31 0x71a4a194a17491747491978194719741946074baa197719460b240919741b690b460946074ba97b860b2b732b690b460b72098b3b25360b2b351b05191b0) = box21995_7_gram157_run0 :=
  box21995_7_gram157_run0_eq

def box21995_7_gram157 : Tree 12 := .close 31 0x71a4a194a17491747491978194719741946074baa197719460b240919741b690b460946074ba97b860b2b732b690b460b72098b3b25360b2b351b05191b0
private theorem box21995_7_gram157_checked : box21995_7_gram157.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram155_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram157_run (by decide +kernel)

def box21995_7_gram155 : Tree 12 := .split 14 0xb69060b2b690712032107385b25370537032b351b051325021505310 1 11 (131344683019739) box21995_7_gram156 box21995_7_gram157
private theorem box21995_7_gram155_checked : box21995_7_gram155.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram154_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram155_run box21995_7_gram155_left_eq box21995_7_gram155_right_eq box21995_7_gram156_checked box21995_7_gram157_checked

private def box21995_7_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram154_right.bind (run row21995Orientation.signs 32 0xa19797a4a1947194917474919471974174ba9781b751b46094607194409197819460712074ba7194709460b2b73240919781b690b4609460321074ba7194b253215360b2b73274914091b690b46094607120321074ba97b8215360b2b732b690b460b720b253705360b27032b25191b0b6903210738598b39083b25321538053b351b051325021505310))).map Grid.toRows)
private def box21995_7_gram158_run0 : Option (Grid 12) := box21995_7_gram158_run0Rows.map Grid.ofRows
private theorem box21995_7_gram158_run0_eq : (box21995_7_gram154_right.bind (run row21995Orientation.signs 32 0xa19797a4a1947194917474919471974174ba9781b751b46094607194409197819460712074ba7194709460b2b73240919781b690b4609460321074ba7194b253215360b2b73274914091b690b46094607120321074ba97b8215360b2b732b690b460b720b253705360b27032b25191b0b6903210738598b39083b25321538053b351b051325021505310)) = box21995_7_gram158_run0 := by decide +kernel

private def box21995_7_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram158_run0.bind (run row21995Orientation.signs 32 0xa19797a4a1947194917474919471974174ba9781b751b46094607194409197819460712074ba7194709460b2b73240919781b690b4609460321074ba7194b253215360b2b73274914091))).map Grid.toRows)
private def box21995_7_gram158_run32 : Option (Grid 12) := box21995_7_gram158_run32Rows.map Grid.ofRows
private theorem box21995_7_gram158_run32_eq : (box21995_7_gram158_run0.bind (run row21995Orientation.signs 32 0xa19797a4a1947194917474919471974174ba9781b751b46094607194409197819460712074ba7194709460b2b73240919781b690b4609460321074ba7194b253215360b2b73274914091)) = box21995_7_gram158_run32 := by decide +kernel

private def box21995_7_gram158_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram158_run32.bind (run row21995Orientation.signs 5 0xa19797a4a19471949174))).map Grid.toRows)
private def box21995_7_gram158_run64 : Option (Grid 12) := box21995_7_gram158_run64Rows.map Grid.ofRows
private theorem box21995_7_gram158_run64_eq : (box21995_7_gram158_run32.bind (run row21995Orientation.signs 5 0xa19797a4a19471949174)) = box21995_7_gram158_run64 := by decide +kernel

private theorem box21995_7_gram158_run : box21995_7_gram154_right.bind (run row21995Orientation.signs 69 0xa19797a4a1947194917474919471974174ba9781b751b46094607194409197819460712074ba7194709460b2b73240919781b690b4609460321074ba7194b253215360b2b73274914091b690b46094607120321074ba97b8215360b2b732b690b460b720b253705360b27032b25191b0b6903210738598b39083b25321538053b351b051325021505310) = box21995_7_gram158_run64 :=
  run_from_eq row21995Orientation.signs 32 37 0xa19797a4a1947194917474919471974174ba9781b751b46094607194409197819460712074ba7194709460b2b73240919781b690b4609460321074ba7194b253215360b2b73274914091b690b46094607120321074ba97b8215360b2b732b690b460b720b253705360b27032b25191b0b6903210738598b39083b25321538053b351b051325021505310 box21995_7_gram158_run0_eq (run_from_eq row21995Orientation.signs 32 5 0xa19797a4a1947194917474919471974174ba9781b751b46094607194409197819460712074ba7194709460b2b73240919781b690b4609460321074ba7194b253215360b2b73274914091 box21995_7_gram158_run32_eq (box21995_7_gram158_run64_eq))

def box21995_7_gram158 : Tree 12 := .close 69 0xa19797a4a1947194917474919471974174ba9781b751b46094607194409197819460712074ba7194709460b2b73240919781b690b4609460321074ba7194b253215360b2b73274914091b690b46094607120321074ba97b8215360b2b732b690b460b720b253705360b27032b25191b0b6903210738598b39083b25321538053b351b051325021505310
private theorem box21995_7_gram158_checked : box21995_7_gram158.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram154_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram158_run (by decide +kernel)

def box21995_7_gram154 : Tree 12 := .split 1 0x98b1 0 5 (195988626297236) box21995_7_gram155 box21995_7_gram158
private theorem box21995_7_gram154_checked : box21995_7_gram154.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram138_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram154_run box21995_7_gram154_left_eq box21995_7_gram154_right_eq box21995_7_gram155_checked box21995_7_gram158_checked

def box21995_7_gram138 : Tree 12 := .split 1 0x5310 1 11 (125544783990952) box21995_7_gram139 box21995_7_gram154
theorem box21995_7_gram138_checked : box21995_7_gram138.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram126_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram138_run box21995_7_gram138_left_eq box21995_7_gram138_right_eq box21995_7_gram139_checked box21995_7_gram154_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
