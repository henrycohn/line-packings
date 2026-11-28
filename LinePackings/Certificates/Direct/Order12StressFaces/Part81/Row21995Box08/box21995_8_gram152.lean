module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.Bounds

/-! # Gram checks for row 21995 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_8_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram140_right.bind (run row21995Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box21995_8_gram152_run0 : Option (Grid 12) := box21995_8_gram152_run0Rows.map Grid.ofRows
private theorem box21995_8_gram152_run0_eq : (box21995_8_gram140_right.bind (run row21995Orientation.signs 2 0x73855310)) = box21995_8_gram152_run0 := by decide +kernel

private theorem box21995_8_gram152_run : box21995_8_gram140_right.bind (run row21995Orientation.signs 2 0x73855310) = box21995_8_gram152_run0 :=
  box21995_8_gram152_run0_eq

private def box21995_8_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram152_run0 0 0 1 11 (126227031093426) false).map Grid.toRows)
private def box21995_8_gram152_left : Option (Grid 12) := box21995_8_gram152_leftRows.map Grid.ofRows
private theorem box21995_8_gram152_left_eq : splitChild? row21995Orientation.signs box21995_8_gram152_run0 0 0 1 11 (126227031093426) false = box21995_8_gram152_left := by decide +kernel

private def box21995_8_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram152_run0 0 0 1 11 (126227031093426) true).map Grid.toRows)
private def box21995_8_gram152_right : Option (Grid 12) := box21995_8_gram152_rightRows.map Grid.ofRows
private theorem box21995_8_gram152_right_eq : splitChild? row21995Orientation.signs box21995_8_gram152_run0 0 0 1 11 (126227031093426) true = box21995_8_gram152_right := by decide +kernel

private def box21995_8_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram152_left.bind (run row21995Orientation.signs 2 0x98b3b351))).map Grid.toRows)
private def box21995_8_gram153_run0 : Option (Grid 12) := box21995_8_gram153_run0Rows.map Grid.ofRows
private theorem box21995_8_gram153_run0_eq : (box21995_8_gram152_left.bind (run row21995Orientation.signs 2 0x98b3b351)) = box21995_8_gram153_run0 := by decide +kernel

private theorem box21995_8_gram153_run : box21995_8_gram152_left.bind (run row21995Orientation.signs 2 0x98b3b351) = box21995_8_gram153_run0 :=
  box21995_8_gram153_run0_eq

private def box21995_8_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram153_run0 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box21995_8_gram153_left : Option (Grid 12) := box21995_8_gram153_leftRows.map Grid.ofRows
private theorem box21995_8_gram153_left_eq : splitChild? row21995Orientation.signs box21995_8_gram153_run0 0 0 0 5 (196362625661373) false = box21995_8_gram153_left := by decide +kernel

private def box21995_8_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram153_run0 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box21995_8_gram153_right : Option (Grid 12) := box21995_8_gram153_rightRows.map Grid.ofRows
private theorem box21995_8_gram153_right_eq : splitChild? row21995Orientation.signs box21995_8_gram153_run0 0 0 0 5 (196362625661373) true = box21995_8_gram153_right := by decide +kernel

private theorem box21995_8_gram154_run : box21995_8_gram153_left.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram153_left :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram153_left

private def box21995_8_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram153_left 0 0 1 11 (120449475721463) false).map Grid.toRows)
private def box21995_8_gram154_left : Option (Grid 12) := box21995_8_gram154_leftRows.map Grid.ofRows
private theorem box21995_8_gram154_left_eq : splitChild? row21995Orientation.signs box21995_8_gram153_left 0 0 1 11 (120449475721463) false = box21995_8_gram154_left := by decide +kernel

private def box21995_8_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram153_left 0 0 1 11 (120449475721463) true).map Grid.toRows)
private def box21995_8_gram154_right : Option (Grid 12) := box21995_8_gram154_rightRows.map Grid.ofRows
private theorem box21995_8_gram154_right_eq : splitChild? row21995Orientation.signs box21995_8_gram153_left 0 0 1 11 (120449475721463) true = box21995_8_gram154_right := by decide +kernel

private def box21995_8_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram154_left.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_8_gram155_run0 : Option (Grid 12) := box21995_8_gram155_run0Rows.map Grid.ofRows
private theorem box21995_8_gram155_run0_eq : (box21995_8_gram154_left.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_8_gram155_run0 := by decide +kernel

private theorem box21995_8_gram155_run : box21995_8_gram154_left.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_8_gram155_run0 :=
  box21995_8_gram155_run0_eq

private def box21995_8_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram155_run0 0 0 0 5 (190987535341605) false).map Grid.toRows)
private def box21995_8_gram155_left : Option (Grid 12) := box21995_8_gram155_leftRows.map Grid.ofRows
private theorem box21995_8_gram155_left_eq : splitChild? row21995Orientation.signs box21995_8_gram155_run0 0 0 0 5 (190987535341605) false = box21995_8_gram155_left := by decide +kernel

private def box21995_8_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram155_run0 0 0 0 5 (190987535341605) true).map Grid.toRows)
private def box21995_8_gram155_right : Option (Grid 12) := box21995_8_gram155_rightRows.map Grid.ofRows
private theorem box21995_8_gram155_right_eq : splitChild? row21995Orientation.signs box21995_8_gram155_run0 0 0 0 5 (190987535341605) true = box21995_8_gram155_right := by decide +kernel

private def box21995_8_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram155_left.bind (run row21995Orientation.signs 32 0x974174ba97b87194b741b460946074ba97b860b2b7327491978191b0b690b4909460b7207120321097b8738598b390838053705360b2b7327032b351b251b05121505310))).map Grid.toRows)
private def box21995_8_gram156_run0 : Option (Grid 12) := box21995_8_gram156_run0Rows.map Grid.ofRows
private theorem box21995_8_gram156_run0_eq : (box21995_8_gram155_left.bind (run row21995Orientation.signs 32 0x974174ba97b87194b741b460946074ba97b860b2b7327491978191b0b690b4909460b7207120321097b8738598b390838053705360b2b7327032b351b251b05121505310)) = box21995_8_gram156_run0 := by decide +kernel

private def box21995_8_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram156_run0.bind (run row21995Orientation.signs 2 0x974174ba))).map Grid.toRows)
private def box21995_8_gram156_run32 : Option (Grid 12) := box21995_8_gram156_run32Rows.map Grid.ofRows
private theorem box21995_8_gram156_run32_eq : (box21995_8_gram156_run0.bind (run row21995Orientation.signs 2 0x974174ba)) = box21995_8_gram156_run32 := by decide +kernel

private theorem box21995_8_gram156_run : box21995_8_gram155_left.bind (run row21995Orientation.signs 34 0x974174ba97b87194b741b460946074ba97b860b2b7327491978191b0b690b4909460b7207120321097b8738598b390838053705360b2b7327032b351b251b05121505310) = box21995_8_gram156_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0x974174ba97b87194b741b460946074ba97b860b2b7327491978191b0b690b4909460b7207120321097b8738598b390838053705360b2b7327032b351b251b05121505310 box21995_8_gram156_run0_eq (box21995_8_gram156_run32_eq)

def box21995_8_gram156 : Tree 12 := .close 34 0x974174ba97b87194b741b460946074ba97b860b2b7327491978191b0b690b4909460b7207120321097b8738598b390838053705360b2b7327032b351b251b05121505310
private theorem box21995_8_gram156_checked : box21995_8_gram156.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram155_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram156_run (by decide +kernel)

private def box21995_8_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram155_right.bind (run row21995Orientation.signs 32 0x9781974174ba7194b741b460946074ba97b860b2b7327491409191b0b690b4909460b7207120321097b8738585b39083805360b2b73271327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram157_run0 : Option (Grid 12) := box21995_8_gram157_run0Rows.map Grid.ofRows
private theorem box21995_8_gram157_run0_eq : (box21995_8_gram155_right.bind (run row21995Orientation.signs 32 0x9781974174ba7194b741b460946074ba97b860b2b7327491409191b0b690b4909460b7207120321097b8738585b39083805360b2b73271327032b351b251b051325021505310)) = box21995_8_gram157_run0 := by decide +kernel

private def box21995_8_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram157_run0.bind (run row21995Orientation.signs 3 0x9781974174ba))).map Grid.toRows)
private def box21995_8_gram157_run32 : Option (Grid 12) := box21995_8_gram157_run32Rows.map Grid.ofRows
private theorem box21995_8_gram157_run32_eq : (box21995_8_gram157_run0.bind (run row21995Orientation.signs 3 0x9781974174ba)) = box21995_8_gram157_run32 := by decide +kernel

private theorem box21995_8_gram157_run : box21995_8_gram155_right.bind (run row21995Orientation.signs 35 0x9781974174ba7194b741b460946074ba97b860b2b7327491409191b0b690b4909460b7207120321097b8738585b39083805360b2b73271327032b351b251b051325021505310) = box21995_8_gram157_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0x9781974174ba7194b741b460946074ba97b860b2b7327491409191b0b690b4909460b7207120321097b8738585b39083805360b2b73271327032b351b251b051325021505310 box21995_8_gram157_run0_eq (box21995_8_gram157_run32_eq)

def box21995_8_gram157 : Tree 12 := .close 35 0x9781974174ba7194b741b460946074ba97b860b2b7327491409191b0b690b4909460b7207120321097b8738585b39083805360b2b73271327032b351b251b051325021505310
private theorem box21995_8_gram157_checked : box21995_8_gram157.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram155_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram157_run (by decide +kernel)

def box21995_8_gram155 : Tree 12 := .split 2 0xb690b051 0 5 (190987535341605) box21995_8_gram156 box21995_8_gram157
private theorem box21995_8_gram155_checked : box21995_8_gram155.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram154_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram155_run box21995_8_gram155_left_eq box21995_8_gram155_right_eq box21995_8_gram156_checked box21995_8_gram157_checked

private def box21995_8_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram154_right.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_8_gram158_run0 : Option (Grid 12) := box21995_8_gram158_run0Rows.map Grid.ofRows
private theorem box21995_8_gram158_run0_eq : (box21995_8_gram154_right.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_8_gram158_run0 := by decide +kernel

private theorem box21995_8_gram158_run : box21995_8_gram154_right.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_8_gram158_run0 :=
  box21995_8_gram158_run0_eq

private def box21995_8_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram158_run0 0 0 0 5 (190987535341605) false).map Grid.toRows)
private def box21995_8_gram158_left : Option (Grid 12) := box21995_8_gram158_leftRows.map Grid.ofRows
private theorem box21995_8_gram158_left_eq : splitChild? row21995Orientation.signs box21995_8_gram158_run0 0 0 0 5 (190987535341605) false = box21995_8_gram158_left := by decide +kernel

private def box21995_8_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram158_run0 0 0 0 5 (190987535341605) true).map Grid.toRows)
private def box21995_8_gram158_right : Option (Grid 12) := box21995_8_gram158_rightRows.map Grid.ofRows
private theorem box21995_8_gram158_right_eq : splitChild? row21995Orientation.signs box21995_8_gram158_run0 0 0 0 5 (190987535341605) true = box21995_8_gram158_right := by decide +kernel

private def box21995_8_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram158_left.bind (run row21995Orientation.signs 28 0x918771949741946074ba97b860b2b7327132409191b0b690b4909460b72071203210738590838053705360b27032b351b251b05121505310))).map Grid.toRows)
private def box21995_8_gram159_run0 : Option (Grid 12) := box21995_8_gram159_run0Rows.map Grid.ofRows
private theorem box21995_8_gram159_run0_eq : (box21995_8_gram158_left.bind (run row21995Orientation.signs 28 0x918771949741946074ba97b860b2b7327132409191b0b690b4909460b72071203210738590838053705360b27032b351b251b05121505310)) = box21995_8_gram159_run0 := by decide +kernel

private theorem box21995_8_gram159_run : box21995_8_gram158_left.bind (run row21995Orientation.signs 28 0x918771949741946074ba97b860b2b7327132409191b0b690b4909460b72071203210738590838053705360b27032b351b251b05121505310) = box21995_8_gram159_run0 :=
  box21995_8_gram159_run0_eq

def box21995_8_gram159 : Tree 12 := .close 28 0x918771949741946074ba97b860b2b7327132409191b0b690b4909460b72071203210738590838053705360b27032b351b251b05121505310
private theorem box21995_8_gram159_checked : box21995_8_gram159.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram158_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram159_run (by decide +kernel)

private def box21995_8_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram158_right.bind (run row21995Orientation.signs 32 0xa197a19471949174a1649471974161b0b690a690946074ba97b8a0b260b2b732409191b0b690b4909460b7207120a0b9738598b385b39083b253805360b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram160_run0 : Option (Grid 12) := box21995_8_gram160_run0Rows.map Grid.ofRows
private theorem box21995_8_gram160_run0_eq : (box21995_8_gram158_right.bind (run row21995Orientation.signs 32 0xa197a19471949174a1649471974161b0b690a690946074ba97b8a0b260b2b732409191b0b690b4909460b7207120a0b9738598b385b39083b253805360b27032b351b251b051325021505310)) = box21995_8_gram160_run0 := by decide +kernel

private def box21995_8_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram160_run0.bind (run row21995Orientation.signs 6 0xa197a19471949174a1649471))).map Grid.toRows)
private def box21995_8_gram160_run32 : Option (Grid 12) := box21995_8_gram160_run32Rows.map Grid.ofRows
private theorem box21995_8_gram160_run32_eq : (box21995_8_gram160_run0.bind (run row21995Orientation.signs 6 0xa197a19471949174a1649471)) = box21995_8_gram160_run32 := by decide +kernel

private theorem box21995_8_gram160_run : box21995_8_gram158_right.bind (run row21995Orientation.signs 38 0xa197a19471949174a1649471974161b0b690a690946074ba97b8a0b260b2b732409191b0b690b4909460b7207120a0b9738598b385b39083b253805360b27032b351b251b051325021505310) = box21995_8_gram160_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0xa197a19471949174a1649471974161b0b690a690946074ba97b8a0b260b2b732409191b0b690b4909460b7207120a0b9738598b385b39083b253805360b27032b351b251b051325021505310 box21995_8_gram160_run0_eq (box21995_8_gram160_run32_eq)

def box21995_8_gram160 : Tree 12 := .close 38 0xa197a19471949174a1649471974161b0b690a690946074ba97b8a0b260b2b732409191b0b690b4909460b7207120a0b9738598b385b39083b253805360b27032b351b251b051325021505310
private theorem box21995_8_gram160_checked : box21995_8_gram160.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram158_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram160_run (by decide +kernel)

def box21995_8_gram158 : Tree 12 := .split 2 0xb690b051 0 5 (190987535341605) box21995_8_gram159 box21995_8_gram160
private theorem box21995_8_gram158_checked : box21995_8_gram158.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram154_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram158_run box21995_8_gram158_left_eq box21995_8_gram158_right_eq box21995_8_gram159_checked box21995_8_gram160_checked

def box21995_8_gram154 : Tree 12 := .split 0 0x0 1 11 (120449475721463) box21995_8_gram155 box21995_8_gram158
private theorem box21995_8_gram154_checked : box21995_8_gram154.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram153_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram154_run box21995_8_gram154_left_eq box21995_8_gram154_right_eq box21995_8_gram155_checked box21995_8_gram158_checked

private def box21995_8_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram153_right.bind (run row21995Orientation.signs 7 0x7385908321538053325021505310))).map Grid.toRows)
private def box21995_8_gram161_run0 : Option (Grid 12) := box21995_8_gram161_run0Rows.map Grid.ofRows
private theorem box21995_8_gram161_run0_eq : (box21995_8_gram153_right.bind (run row21995Orientation.signs 7 0x7385908321538053325021505310)) = box21995_8_gram161_run0 := by decide +kernel

private theorem box21995_8_gram161_run : box21995_8_gram153_right.bind (run row21995Orientation.signs 7 0x7385908321538053325021505310) = box21995_8_gram161_run0 :=
  box21995_8_gram161_run0_eq

private def box21995_8_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram161_run0 0 0 1 11 (120449475721463) false).map Grid.toRows)
private def box21995_8_gram161_left : Option (Grid 12) := box21995_8_gram161_leftRows.map Grid.ofRows
private theorem box21995_8_gram161_left_eq : splitChild? row21995Orientation.signs box21995_8_gram161_run0 0 0 1 11 (120449475721463) false = box21995_8_gram161_left := by decide +kernel

private def box21995_8_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram161_run0 0 0 1 11 (120449475721463) true).map Grid.toRows)
private def box21995_8_gram161_right : Option (Grid 12) := box21995_8_gram161_rightRows.map Grid.ofRows
private theorem box21995_8_gram161_right_eq : splitChild? row21995Orientation.signs box21995_8_gram161_run0 0 0 1 11 (120449475721463) true = box21995_8_gram161_right := by decide +kernel

private def box21995_8_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram161_left.bind (run row21995Orientation.signs 7 0xb69060b2b690b253b351b251b051))).map Grid.toRows)
private def box21995_8_gram162_run0 : Option (Grid 12) := box21995_8_gram162_run0Rows.map Grid.ofRows
private theorem box21995_8_gram162_run0_eq : (box21995_8_gram161_left.bind (run row21995Orientation.signs 7 0xb69060b2b690b253b351b251b051)) = box21995_8_gram162_run0 := by decide +kernel

private theorem box21995_8_gram162_run : box21995_8_gram161_left.bind (run row21995Orientation.signs 7 0xb69060b2b690b253b351b251b051) = box21995_8_gram162_run0 :=
  box21995_8_gram162_run0_eq

private def box21995_8_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram162_run0 0 0 0 5 (201737715981140) false).map Grid.toRows)
private def box21995_8_gram162_left : Option (Grid 12) := box21995_8_gram162_leftRows.map Grid.ofRows
private theorem box21995_8_gram162_left_eq : splitChild? row21995Orientation.signs box21995_8_gram162_run0 0 0 0 5 (201737715981140) false = box21995_8_gram162_left := by decide +kernel

private def box21995_8_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram162_run0 0 0 0 5 (201737715981140) true).map Grid.toRows)
private def box21995_8_gram162_right : Option (Grid 12) := box21995_8_gram162_rightRows.map Grid.ofRows
private theorem box21995_8_gram162_right_eq : splitChild? row21995Orientation.signs box21995_8_gram162_run0 0 0 0 5 (201737715981140) true = box21995_8_gram162_right := by decide +kernel

private def box21995_8_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram162_left.bind (run row21995Orientation.signs 32 0xa097a0947094a091409197819741946074baa1877194a16461b240b1a891b690a690b460946074baa1b997b8a16461b260b2b732409191b0b690a690b4909460b72071203210a0b9738598b385b390838053a0b260b275327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram163_run0 : Option (Grid 12) := box21995_8_gram163_run0Rows.map Grid.ofRows
private theorem box21995_8_gram163_run0_eq : (box21995_8_gram162_left.bind (run row21995Orientation.signs 32 0xa097a0947094a091409197819741946074baa1877194a16461b240b1a891b690a690b460946074baa1b997b8a16461b260b2b732409191b0b690a690b4909460b72071203210a0b9738598b385b390838053a0b260b275327032b351b251b051325021505310)) = box21995_8_gram163_run0 := by decide +kernel

private def box21995_8_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram163_run0.bind (run row21995Orientation.signs 19 0xa097a0947094a091409197819741946074baa1877194a16461b240b1a891b690a690b4609460))).map Grid.toRows)
private def box21995_8_gram163_run32 : Option (Grid 12) := box21995_8_gram163_run32Rows.map Grid.ofRows
private theorem box21995_8_gram163_run32_eq : (box21995_8_gram163_run0.bind (run row21995Orientation.signs 19 0xa097a0947094a091409197819741946074baa1877194a16461b240b1a891b690a690b4609460)) = box21995_8_gram163_run32 := by decide +kernel

private theorem box21995_8_gram163_run : box21995_8_gram162_left.bind (run row21995Orientation.signs 51 0xa097a0947094a091409197819741946074baa1877194a16461b240b1a891b690a690b460946074baa1b997b8a16461b260b2b732409191b0b690a690b4909460b72071203210a0b9738598b385b390838053a0b260b275327032b351b251b051325021505310) = box21995_8_gram163_run32 :=
  run_from_eq row21995Orientation.signs 32 19 0xa097a0947094a091409197819741946074baa1877194a16461b240b1a891b690a690b460946074baa1b997b8a16461b260b2b732409191b0b690a690b4909460b72071203210a0b9738598b385b390838053a0b260b275327032b351b251b051325021505310 box21995_8_gram163_run0_eq (box21995_8_gram163_run32_eq)

def box21995_8_gram163 : Tree 12 := .close 51 0xa097a0947094a091409197819741946074baa1877194a16461b240b1a891b690a690b460946074baa1b997b8a16461b260b2b732409191b0b690a690b4909460b72071203210a0b9738598b385b390838053a0b260b275327032b351b251b051325021505310
private theorem box21995_8_gram163_checked : box21995_8_gram163.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram162_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram163_run (by decide +kernel)

private def box21995_8_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram162_right.bind (run row21995Orientation.signs 32 0x97a47491978194719741946074ba71baa1649783815361b260b2b7327132409191b0b690a690b4909460b7203210a0b9738598b385b39083b2538053a0b260b2b351b251b05121505310))).map Grid.toRows)
private def box21995_8_gram164_run0 : Option (Grid 12) := box21995_8_gram164_run0Rows.map Grid.ofRows
private theorem box21995_8_gram164_run0_eq : (box21995_8_gram162_right.bind (run row21995Orientation.signs 32 0x97a47491978194719741946074ba71baa1649783815361b260b2b7327132409191b0b690a690b4909460b7203210a0b9738598b385b39083b2538053a0b260b2b351b251b05121505310)) = box21995_8_gram164_run0 := by decide +kernel

private def box21995_8_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram164_run0.bind (run row21995Orientation.signs 5 0x97a47491978194719741))).map Grid.toRows)
private def box21995_8_gram164_run32 : Option (Grid 12) := box21995_8_gram164_run32Rows.map Grid.ofRows
private theorem box21995_8_gram164_run32_eq : (box21995_8_gram164_run0.bind (run row21995Orientation.signs 5 0x97a47491978194719741)) = box21995_8_gram164_run32 := by decide +kernel

private theorem box21995_8_gram164_run : box21995_8_gram162_right.bind (run row21995Orientation.signs 37 0x97a47491978194719741946074ba71baa1649783815361b260b2b7327132409191b0b690a690b4909460b7203210a0b9738598b385b39083b2538053a0b260b2b351b251b05121505310) = box21995_8_gram164_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0x97a47491978194719741946074ba71baa1649783815361b260b2b7327132409191b0b690a690b4909460b7203210a0b9738598b385b39083b2538053a0b260b2b351b251b05121505310 box21995_8_gram164_run0_eq (box21995_8_gram164_run32_eq)

def box21995_8_gram164 : Tree 12 := .close 37 0x97a47491978194719741946074ba71baa1649783815361b260b2b7327132409191b0b690a690b4909460b7203210a0b9738598b385b39083b2538053a0b260b2b351b251b05121505310
private theorem box21995_8_gram164_checked : box21995_8_gram164.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram162_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram164_run (by decide +kernel)

def box21995_8_gram162 : Tree 12 := .split 7 0xb69060b2b690b253b351b251b051 0 5 (201737715981140) box21995_8_gram163 box21995_8_gram164
private theorem box21995_8_gram162_checked : box21995_8_gram162.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram161_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram162_run box21995_8_gram162_left_eq box21995_8_gram162_right_eq box21995_8_gram163_checked box21995_8_gram164_checked

private def box21995_8_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram161_right.bind (run row21995Orientation.signs 15 0xb460b69060b2b69060b2b690a1b960b291b0b690b720b253b351b251b051))).map Grid.toRows)
private def box21995_8_gram165_run0 : Option (Grid 12) := box21995_8_gram165_run0Rows.map Grid.ofRows
private theorem box21995_8_gram165_run0_eq : (box21995_8_gram161_right.bind (run row21995Orientation.signs 15 0xb460b69060b2b69060b2b690a1b960b291b0b690b720b253b351b251b051)) = box21995_8_gram165_run0 := by decide +kernel

private theorem box21995_8_gram165_run : box21995_8_gram161_right.bind (run row21995Orientation.signs 15 0xb460b69060b2b69060b2b690a1b960b291b0b690b720b253b351b251b051) = box21995_8_gram165_run0 :=
  box21995_8_gram165_run0_eq

private def box21995_8_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram165_run0 0 0 0 5 (201737715981140) false).map Grid.toRows)
private def box21995_8_gram165_left : Option (Grid 12) := box21995_8_gram165_leftRows.map Grid.ofRows
private theorem box21995_8_gram165_left_eq : splitChild? row21995Orientation.signs box21995_8_gram165_run0 0 0 0 5 (201737715981140) false = box21995_8_gram165_left := by decide +kernel

private def box21995_8_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram165_run0 0 0 0 5 (201737715981140) true).map Grid.toRows)
private def box21995_8_gram165_right : Option (Grid 12) := box21995_8_gram165_rightRows.map Grid.ofRows
private theorem box21995_8_gram165_right_eq : splitChild? row21995Orientation.signs box21995_8_gram165_run0 0 0 0 5 (201737715981140) true = box21995_8_gram165_right := by decide +kernel

private def box21995_8_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram165_left.bind (run row21995Orientation.signs 32 0x97a47491978194719741946074ba97b8719460b2b732409191b0b690b4909460b7207120321074ba97b8738598b385b39083b253805360b2b7327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram166_run0 : Option (Grid 12) := box21995_8_gram166_run0Rows.map Grid.ofRows
private theorem box21995_8_gram166_run0_eq : (box21995_8_gram165_left.bind (run row21995Orientation.signs 32 0x97a47491978194719741946074ba97b8719460b2b732409191b0b690b4909460b7207120321074ba97b8738598b385b39083b253805360b2b7327032b351b251b051325021505310)) = box21995_8_gram166_run0 := by decide +kernel

private def box21995_8_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram166_run0.bind (run row21995Orientation.signs 4 0x97a4749197819471))).map Grid.toRows)
private def box21995_8_gram166_run32 : Option (Grid 12) := box21995_8_gram166_run32Rows.map Grid.ofRows
private theorem box21995_8_gram166_run32_eq : (box21995_8_gram166_run0.bind (run row21995Orientation.signs 4 0x97a4749197819471)) = box21995_8_gram166_run32 := by decide +kernel

private theorem box21995_8_gram166_run : box21995_8_gram165_left.bind (run row21995Orientation.signs 36 0x97a47491978194719741946074ba97b8719460b2b732409191b0b690b4909460b7207120321074ba97b8738598b385b39083b253805360b2b7327032b351b251b051325021505310) = box21995_8_gram166_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0x97a47491978194719741946074ba97b8719460b2b732409191b0b690b4909460b7207120321074ba97b8738598b385b39083b253805360b2b7327032b351b251b051325021505310 box21995_8_gram166_run0_eq (box21995_8_gram166_run32_eq)

def box21995_8_gram166 : Tree 12 := .close 36 0x97a47491978194719741946074ba97b8719460b2b732409191b0b690b4909460b7207120321074ba97b8738598b385b39083b253805360b2b7327032b351b251b051325021505310
private theorem box21995_8_gram166_checked : box21995_8_gram166.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram165_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram166_run (by decide +kernel)

private def box21995_8_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram165_right.bind (run row21995Orientation.signs 32 0x753171baa197738571a4a194a16461b2b73275327132749191b0b690a6909460b7207120321074baa0b997b8738598b385b39083b753b2538053a0b260b2753271327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram167_run0 : Option (Grid 12) := box21995_8_gram167_run0Rows.map Grid.ofRows
private theorem box21995_8_gram167_run0_eq : (box21995_8_gram165_right.bind (run row21995Orientation.signs 32 0x753171baa197738571a4a194a16461b2b73275327132749191b0b690a6909460b7207120321074baa0b997b8738598b385b39083b753b2538053a0b260b2753271327032b351b251b051325021505310)) = box21995_8_gram167_run0 := by decide +kernel

private def box21995_8_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram167_run0.bind (run row21995Orientation.signs 8 0x753171baa197738571a4a194a16461b2))).map Grid.toRows)
private def box21995_8_gram167_run32 : Option (Grid 12) := box21995_8_gram167_run32Rows.map Grid.ofRows
private theorem box21995_8_gram167_run32_eq : (box21995_8_gram167_run0.bind (run row21995Orientation.signs 8 0x753171baa197738571a4a194a16461b2)) = box21995_8_gram167_run32 := by decide +kernel

private theorem box21995_8_gram167_run : box21995_8_gram165_right.bind (run row21995Orientation.signs 40 0x753171baa197738571a4a194a16461b2b73275327132749191b0b690a6909460b7207120321074baa0b997b8738598b385b39083b753b2538053a0b260b2753271327032b351b251b051325021505310) = box21995_8_gram167_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0x753171baa197738571a4a194a16461b2b73275327132749191b0b690a6909460b7207120321074baa0b997b8738598b385b39083b753b2538053a0b260b2753271327032b351b251b051325021505310 box21995_8_gram167_run0_eq (box21995_8_gram167_run32_eq)

def box21995_8_gram167 : Tree 12 := .close 40 0x753171baa197738571a4a194a16461b2b73275327132749191b0b690a6909460b7207120321074baa0b997b8738598b385b39083b753b2538053a0b260b2753271327032b351b251b051325021505310
private theorem box21995_8_gram167_checked : box21995_8_gram167.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram165_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram167_run (by decide +kernel)

def box21995_8_gram165 : Tree 12 := .split 15 0xb460b69060b2b69060b2b690a1b960b291b0b690b720b253b351b251b051 0 5 (201737715981140) box21995_8_gram166 box21995_8_gram167
private theorem box21995_8_gram165_checked : box21995_8_gram165.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram161_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram165_run box21995_8_gram165_left_eq box21995_8_gram165_right_eq box21995_8_gram166_checked box21995_8_gram167_checked

def box21995_8_gram161 : Tree 12 := .split 7 0x7385908321538053325021505310 1 11 (120449475721463) box21995_8_gram162 box21995_8_gram165
private theorem box21995_8_gram161_checked : box21995_8_gram161.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram153_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram161_run box21995_8_gram161_left_eq box21995_8_gram161_right_eq box21995_8_gram162_checked box21995_8_gram165_checked

def box21995_8_gram153 : Tree 12 := .split 2 0x98b3b351 0 5 (196362625661373) box21995_8_gram154 box21995_8_gram161
private theorem box21995_8_gram153_checked : box21995_8_gram153.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram152_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram153_run box21995_8_gram153_left_eq box21995_8_gram153_right_eq box21995_8_gram154_checked box21995_8_gram161_checked

private def box21995_8_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram152_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_8_gram168_run0 : Option (Grid 12) := box21995_8_gram168_run0Rows.map Grid.ofRows
private theorem box21995_8_gram168_run0_eq : (box21995_8_gram152_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_8_gram168_run0 := by decide +kernel

private theorem box21995_8_gram168_run : box21995_8_gram152_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_8_gram168_run0 :=
  box21995_8_gram168_run0_eq

private def box21995_8_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram168_run0 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box21995_8_gram168_left : Option (Grid 12) := box21995_8_gram168_leftRows.map Grid.ofRows
private theorem box21995_8_gram168_left_eq : splitChild? row21995Orientation.signs box21995_8_gram168_run0 0 0 0 5 (196362625661373) false = box21995_8_gram168_left := by decide +kernel

private def box21995_8_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram168_run0 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box21995_8_gram168_right : Option (Grid 12) := box21995_8_gram168_rightRows.map Grid.ofRows
private theorem box21995_8_gram168_right_eq : splitChild? row21995Orientation.signs box21995_8_gram168_run0 0 0 0 5 (196362625661373) true = box21995_8_gram168_right := by decide +kernel

private def box21995_8_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram168_left.bind (run row21995Orientation.signs 12 0xb690712032107385b25370537032b351b051325021505310))).map Grid.toRows)
private def box21995_8_gram169_run0 : Option (Grid 12) := box21995_8_gram169_run0Rows.map Grid.ofRows
private theorem box21995_8_gram169_run0_eq : (box21995_8_gram168_left.bind (run row21995Orientation.signs 12 0xb690712032107385b25370537032b351b051325021505310)) = box21995_8_gram169_run0 := by decide +kernel

private theorem box21995_8_gram169_run : box21995_8_gram168_left.bind (run row21995Orientation.signs 12 0xb690712032107385b25370537032b351b051325021505310) = box21995_8_gram169_run0 :=
  box21995_8_gram169_run0_eq

private def box21995_8_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram169_run0 0 0 1 11 (132004586465389) false).map Grid.toRows)
private def box21995_8_gram169_left : Option (Grid 12) := box21995_8_gram169_leftRows.map Grid.ofRows
private theorem box21995_8_gram169_left_eq : splitChild? row21995Orientation.signs box21995_8_gram169_run0 0 0 1 11 (132004586465389) false = box21995_8_gram169_left := by decide +kernel

private def box21995_8_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram169_run0 0 0 1 11 (132004586465389) true).map Grid.toRows)
private def box21995_8_gram169_right : Option (Grid 12) := box21995_8_gram169_rightRows.map Grid.ofRows
private theorem box21995_8_gram169_right_eq : splitChild? row21995Orientation.signs box21995_8_gram169_run0 0 0 1 11 (132004586465389) true = box21995_8_gram169_right := by decide +kernel

private def box21995_8_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram169_left.bind (run row21995Orientation.signs 22 0xb460946074bab690b46060b2b690a1b997b898b3b25360b2b73291b0b690b720b310b25360b2b351b251b051))).map Grid.toRows)
private def box21995_8_gram170_run0 : Option (Grid 12) := box21995_8_gram170_run0Rows.map Grid.ofRows
private theorem box21995_8_gram170_run0_eq : (box21995_8_gram169_left.bind (run row21995Orientation.signs 22 0xb460946074bab690b46060b2b690a1b997b898b3b25360b2b73291b0b690b720b310b25360b2b351b251b051)) = box21995_8_gram170_run0 := by decide +kernel

private theorem box21995_8_gram170_run : box21995_8_gram169_left.bind (run row21995Orientation.signs 22 0xb460946074bab690b46060b2b690a1b997b898b3b25360b2b73291b0b690b720b310b25360b2b351b251b051) = box21995_8_gram170_run0 :=
  box21995_8_gram170_run0_eq

private def box21995_8_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram170_run0 0 0 0 5 (190987535341605) false).map Grid.toRows)
private def box21995_8_gram170_left : Option (Grid 12) := box21995_8_gram170_leftRows.map Grid.ofRows
private theorem box21995_8_gram170_left_eq : splitChild? row21995Orientation.signs box21995_8_gram170_run0 0 0 0 5 (190987535341605) false = box21995_8_gram170_left := by decide +kernel

private def box21995_8_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram170_run0 0 0 0 5 (190987535341605) true).map Grid.toRows)
private def box21995_8_gram170_right : Option (Grid 12) := box21995_8_gram170_rightRows.map Grid.ofRows
private theorem box21995_8_gram170_right_eq : splitChild? row21995Orientation.signs box21995_8_gram170_run0 0 0 0 5 (190987535341605) true = box21995_8_gram170_right := by decide +kernel

private def box21995_8_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram170_left.bind (run row21995Orientation.signs 26 0x40baa09797a47094749140919471974191b0b4609460712074ba97b871949083805360b2b7327491b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram171_run0 : Option (Grid 12) := box21995_8_gram171_run0Rows.map Grid.ofRows
private theorem box21995_8_gram171_run0_eq : (box21995_8_gram170_left.bind (run row21995Orientation.signs 26 0x40baa09797a47094749140919471974191b0b4609460712074ba97b871949083805360b2b7327491b351b251b051325021505310)) = box21995_8_gram171_run0 := by decide +kernel

private theorem box21995_8_gram171_run : box21995_8_gram170_left.bind (run row21995Orientation.signs 26 0x40baa09797a47094749140919471974191b0b4609460712074ba97b871949083805360b2b7327491b351b251b051325021505310) = box21995_8_gram171_run0 :=
  box21995_8_gram171_run0_eq

def box21995_8_gram171 : Tree 12 := .close 26 0x40baa09797a47094749140919471974191b0b4609460712074ba97b871949083805360b2b7327491b351b251b051325021505310
private theorem box21995_8_gram171_checked : box21995_8_gram171.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram170_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram171_run (by decide +kernel)

private def box21995_8_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram170_right.bind (run row21995Orientation.signs 31 0xb640b41040baa09760b2a0914091974191b0b690b4909460712074baa0b997b8719498b39083b2538053a0b260b2b7327491b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram172_run0 : Option (Grid 12) := box21995_8_gram172_run0Rows.map Grid.ofRows
private theorem box21995_8_gram172_run0_eq : (box21995_8_gram170_right.bind (run row21995Orientation.signs 31 0xb640b41040baa09760b2a0914091974191b0b690b4909460712074baa0b997b8719498b39083b2538053a0b260b2b7327491b351b251b051325021505310)) = box21995_8_gram172_run0 := by decide +kernel

private theorem box21995_8_gram172_run : box21995_8_gram170_right.bind (run row21995Orientation.signs 31 0xb640b41040baa09760b2a0914091974191b0b690b4909460712074baa0b997b8719498b39083b2538053a0b260b2b7327491b351b251b051325021505310) = box21995_8_gram172_run0 :=
  box21995_8_gram172_run0_eq

def box21995_8_gram172 : Tree 12 := .close 31 0xb640b41040baa09760b2a0914091974191b0b690b4909460712074baa0b997b8719498b39083b2538053a0b260b2b7327491b351b251b051325021505310
private theorem box21995_8_gram172_checked : box21995_8_gram172.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram170_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram172_run (by decide +kernel)

def box21995_8_gram170 : Tree 12 := .split 22 0xb460946074bab690b46060b2b690a1b997b898b3b25360b2b73291b0b690b720b310b25360b2b351b251b051 0 5 (190987535341605) box21995_8_gram171 box21995_8_gram172
private theorem box21995_8_gram170_checked : box21995_8_gram170.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram169_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram170_run box21995_8_gram170_left_eq box21995_8_gram170_right_eq box21995_8_gram171_checked box21995_8_gram172_checked

private def box21995_8_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram169_right.bind (run row21995Orientation.signs 32 0xb175b7a471a4a194a164749197819741a6b094b0a1b061b0b4a0b460946074baa197a097719470914091978194719741b460946074ba719460b2b690b460946074ba97b860b2b732b690b46060b291b0b690b720a0b998b3b25360b2b351b051))).map Grid.toRows)
private def box21995_8_gram173_run0 : Option (Grid 12) := box21995_8_gram173_run0Rows.map Grid.ofRows
private theorem box21995_8_gram173_run0_eq : (box21995_8_gram169_right.bind (run row21995Orientation.signs 32 0xb175b7a471a4a194a164749197819741a6b094b0a1b061b0b4a0b460946074baa197a097719470914091978194719741b460946074ba719460b2b690b460946074ba97b860b2b732b690b46060b291b0b690b720a0b998b3b25360b2b351b051)) = box21995_8_gram173_run0 := by decide +kernel

private def box21995_8_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram173_run0.bind (run row21995Orientation.signs 16 0xb175b7a471a4a194a164749197819741a6b094b0a1b061b0b4a0b460946074ba))).map Grid.toRows)
private def box21995_8_gram173_run32 : Option (Grid 12) := box21995_8_gram173_run32Rows.map Grid.ofRows
private theorem box21995_8_gram173_run32_eq : (box21995_8_gram173_run0.bind (run row21995Orientation.signs 16 0xb175b7a471a4a194a164749197819741a6b094b0a1b061b0b4a0b460946074ba)) = box21995_8_gram173_run32 := by decide +kernel

private theorem box21995_8_gram173_run : box21995_8_gram169_right.bind (run row21995Orientation.signs 48 0xb175b7a471a4a194a164749197819741a6b094b0a1b061b0b4a0b460946074baa197a097719470914091978194719741b460946074ba719460b2b690b460946074ba97b860b2b732b690b46060b291b0b690b720a0b998b3b25360b2b351b051) = box21995_8_gram173_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0xb175b7a471a4a194a164749197819741a6b094b0a1b061b0b4a0b460946074baa197a097719470914091978194719741b460946074ba719460b2b690b460946074ba97b860b2b732b690b46060b291b0b690b720a0b998b3b25360b2b351b051 box21995_8_gram173_run0_eq (box21995_8_gram173_run32_eq)

def box21995_8_gram173 : Tree 12 := .close 48 0xb175b7a471a4a194a164749197819741a6b094b0a1b061b0b4a0b460946074baa197a097719470914091978194719741b460946074ba719460b2b690b460946074ba97b860b2b732b690b46060b291b0b690b720a0b998b3b25360b2b351b051
private theorem box21995_8_gram173_checked : box21995_8_gram173.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram169_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram173_run (by decide +kernel)

def box21995_8_gram169 : Tree 12 := .split 12 0xb690712032107385b25370537032b351b051325021505310 1 11 (132004586465389) box21995_8_gram170 box21995_8_gram173
private theorem box21995_8_gram169_checked : box21995_8_gram169.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram168_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram169_run box21995_8_gram169_left_eq box21995_8_gram169_right_eq box21995_8_gram170_checked box21995_8_gram173_checked

private def box21995_8_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram168_right.bind (run row21995Orientation.signs 32 0x74ba719440919781b690b4609460712074ba719460b2709140919781b690b460946074ba719440919781b46094607120321074ba7194b253215360b2703240919781b690b460946074ba719460b2b73274914091b690b46094607120321074ba97b8b253215360b2b7324091b690b4609460b72060b270324091b69094603210b253215360b2b6903210b253215360b2b6903210b2537153215360b291b0b6903210738598b39083b25321538053b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram174_run0 : Option (Grid 12) := box21995_8_gram174_run0Rows.map Grid.ofRows
private theorem box21995_8_gram174_run0_eq : (box21995_8_gram168_right.bind (run row21995Orientation.signs 32 0x74ba719440919781b690b4609460712074ba719460b2709140919781b690b460946074ba719440919781b46094607120321074ba7194b253215360b2703240919781b690b460946074ba719460b2b73274914091b690b46094607120321074ba97b8b253215360b2b7324091b690b4609460b72060b270324091b69094603210b253215360b2b6903210b253215360b2b6903210b2537153215360b291b0b6903210738598b39083b25321538053b351b251b051325021505310)) = box21995_8_gram174_run0 := by decide +kernel

private def box21995_8_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram174_run0.bind (run row21995Orientation.signs 32 0x74ba719440919781b690b4609460712074ba719460b2709140919781b690b460946074ba719440919781b46094607120321074ba7194b253215360b2703240919781b690b460946074ba719460b2b73274914091b690b46094607120321074ba97b8b253215360b2b7324091b690b4609460b72060b270324091))).map Grid.toRows)
private def box21995_8_gram174_run32 : Option (Grid 12) := box21995_8_gram174_run32Rows.map Grid.ofRows
private theorem box21995_8_gram174_run32_eq : (box21995_8_gram174_run0.bind (run row21995Orientation.signs 32 0x74ba719440919781b690b4609460712074ba719460b2709140919781b690b460946074ba719440919781b46094607120321074ba7194b253215360b2703240919781b690b460946074ba719460b2b73274914091b690b46094607120321074ba97b8b253215360b2b7324091b690b4609460b72060b270324091)) = box21995_8_gram174_run32 := by decide +kernel

private def box21995_8_gram174_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram174_run32.bind (run row21995Orientation.signs 29 0x74ba719440919781b690b4609460712074ba719460b2709140919781b690b460946074ba719440919781b46094607120321074ba7194b2532153))).map Grid.toRows)
private def box21995_8_gram174_run64 : Option (Grid 12) := box21995_8_gram174_run64Rows.map Grid.ofRows
private theorem box21995_8_gram174_run64_eq : (box21995_8_gram174_run32.bind (run row21995Orientation.signs 29 0x74ba719440919781b690b4609460712074ba719460b2709140919781b690b460946074ba719440919781b46094607120321074ba7194b2532153)) = box21995_8_gram174_run64 := by decide +kernel

private theorem box21995_8_gram174_run : box21995_8_gram168_right.bind (run row21995Orientation.signs 93 0x74ba719440919781b690b4609460712074ba719460b2709140919781b690b460946074ba719440919781b46094607120321074ba7194b253215360b2703240919781b690b460946074ba719460b2b73274914091b690b46094607120321074ba97b8b253215360b2b7324091b690b4609460b72060b270324091b69094603210b253215360b2b6903210b253215360b2b6903210b2537153215360b291b0b6903210738598b39083b25321538053b351b251b051325021505310) = box21995_8_gram174_run64 :=
  run_from_eq row21995Orientation.signs 32 61 0x74ba719440919781b690b4609460712074ba719460b2709140919781b690b460946074ba719440919781b46094607120321074ba7194b253215360b2703240919781b690b460946074ba719460b2b73274914091b690b46094607120321074ba97b8b253215360b2b7324091b690b4609460b72060b270324091b69094603210b253215360b2b6903210b253215360b2b6903210b2537153215360b291b0b6903210738598b39083b25321538053b351b251b051325021505310 box21995_8_gram174_run0_eq (run_from_eq row21995Orientation.signs 32 29 0x74ba719440919781b690b4609460712074ba719460b2709140919781b690b460946074ba719440919781b46094607120321074ba7194b253215360b2703240919781b690b460946074ba719460b2b73274914091b690b46094607120321074ba97b8b253215360b2b7324091b690b4609460b72060b270324091 box21995_8_gram174_run32_eq (box21995_8_gram174_run64_eq))

private def box21995_8_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram174_run64 0 0 1 11 (132004586465389) false).map Grid.toRows)
private def box21995_8_gram174_left : Option (Grid 12) := box21995_8_gram174_leftRows.map Grid.ofRows
private theorem box21995_8_gram174_left_eq : splitChild? row21995Orientation.signs box21995_8_gram174_run64 0 0 1 11 (132004586465389) false = box21995_8_gram174_left := by decide +kernel

private def box21995_8_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram174_run64 0 0 1 11 (132004586465389) true).map Grid.toRows)
private def box21995_8_gram174_right : Option (Grid 12) := box21995_8_gram174_rightRows.map Grid.ofRows
private theorem box21995_8_gram174_right_eq : splitChild? row21995Orientation.signs box21995_8_gram174_run64 0 0 1 11 (132004586465389) true = box21995_8_gram174_right := by decide +kernel

private def box21995_8_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram174_left.bind (run row21995Orientation.signs 32 0x97419470946074ba97b8b7a4719460b27491709140919781b751b690b460946074ba719460b240919781b690b460946074ba719460b240919781b690b460946074ba719460b2b7324091978191b0b690b460946074ba719498b3b25360b2b73240919781b351b251b051b4609460))).map Grid.toRows)
private def box21995_8_gram175_run0 : Option (Grid 12) := box21995_8_gram175_run0Rows.map Grid.ofRows
private theorem box21995_8_gram175_run0_eq : (box21995_8_gram174_left.bind (run row21995Orientation.signs 32 0x97419470946074ba97b8b7a4719460b27491709140919781b751b690b460946074ba719460b240919781b690b460946074ba719460b240919781b690b460946074ba719460b2b7324091978191b0b690b460946074ba719498b3b25360b2b73240919781b351b251b051b4609460)) = box21995_8_gram175_run0 := by decide +kernel

private def box21995_8_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram175_run0.bind (run row21995Orientation.signs 23 0x97419470946074ba97b8b7a4719460b27491709140919781b751b690b460946074ba719460b240919781b690b460))).map Grid.toRows)
private def box21995_8_gram175_run32 : Option (Grid 12) := box21995_8_gram175_run32Rows.map Grid.ofRows
private theorem box21995_8_gram175_run32_eq : (box21995_8_gram175_run0.bind (run row21995Orientation.signs 23 0x97419470946074ba97b8b7a4719460b27491709140919781b751b690b460946074ba719460b240919781b690b460)) = box21995_8_gram175_run32 := by decide +kernel

private theorem box21995_8_gram175_run : box21995_8_gram174_left.bind (run row21995Orientation.signs 55 0x97419470946074ba97b8b7a4719460b27491709140919781b751b690b460946074ba719460b240919781b690b460946074ba719460b240919781b690b460946074ba719460b2b7324091978191b0b690b460946074ba719498b3b25360b2b73240919781b351b251b051b4609460) = box21995_8_gram175_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0x97419470946074ba97b8b7a4719460b27491709140919781b751b690b460946074ba719460b240919781b690b460946074ba719460b240919781b690b460946074ba719460b2b7324091978191b0b690b460946074ba719498b3b25360b2b73240919781b351b251b051b4609460 box21995_8_gram175_run0_eq (box21995_8_gram175_run32_eq)

def box21995_8_gram175 : Tree 12 := .close 55 0x97419470946074ba97b8b7a4719460b27491709140919781b751b690b460946074ba719460b240919781b690b460946074ba719460b240919781b690b460946074ba719460b2b7324091978191b0b690b460946074ba719498b3b25360b2b73240919781b351b251b051b4609460
private theorem box21995_8_gram175_checked : box21995_8_gram175.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram174_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram175_run (by decide +kernel)

private def box21995_8_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram174_right.bind (run row21995Orientation.signs 32 0xa970974074ba70a9a09797a4a0947491a091409197819741b460946074baa1b997b8a097719460b2b73270914091978191b0b690b460946074ba97b8719498b3b753b25360b240919781b351b05191b09460))).map Grid.toRows)
private def box21995_8_gram176_run0 : Option (Grid 12) := box21995_8_gram176_run0Rows.map Grid.ofRows
private theorem box21995_8_gram176_run0_eq : (box21995_8_gram174_right.bind (run row21995Orientation.signs 32 0xa970974074ba70a9a09797a4a0947491a091409197819741b460946074baa1b997b8a097719460b2b73270914091978191b0b690b460946074ba97b8719498b3b753b25360b240919781b351b05191b09460)) = box21995_8_gram176_run0 := by decide +kernel

private def box21995_8_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram176_run0.bind (run row21995Orientation.signs 9 0xa970974074ba70a9a09797a4a0947491a091))).map Grid.toRows)
private def box21995_8_gram176_run32 : Option (Grid 12) := box21995_8_gram176_run32Rows.map Grid.ofRows
private theorem box21995_8_gram176_run32_eq : (box21995_8_gram176_run0.bind (run row21995Orientation.signs 9 0xa970974074ba70a9a09797a4a0947491a091)) = box21995_8_gram176_run32 := by decide +kernel

private theorem box21995_8_gram176_run : box21995_8_gram174_right.bind (run row21995Orientation.signs 41 0xa970974074ba70a9a09797a4a0947491a091409197819741b460946074baa1b997b8a097719460b2b73270914091978191b0b690b460946074ba97b8719498b3b753b25360b240919781b351b05191b09460) = box21995_8_gram176_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xa970974074ba70a9a09797a4a0947491a091409197819741b460946074baa1b997b8a097719460b2b73270914091978191b0b690b460946074ba97b8719498b3b753b25360b240919781b351b05191b09460 box21995_8_gram176_run0_eq (box21995_8_gram176_run32_eq)

def box21995_8_gram176 : Tree 12 := .close 41 0xa970974074ba70a9a09797a4a0947491a091409197819741b460946074baa1b997b8a097719460b2b73270914091978191b0b690b460946074ba97b8719498b3b753b25360b240919781b351b05191b09460
private theorem box21995_8_gram176_checked : box21995_8_gram176.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram174_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram176_run (by decide +kernel)

def box21995_8_gram174 : Tree 12 := .split 93 0x74ba719440919781b690b4609460712074ba719460b2709140919781b690b460946074ba719440919781b46094607120321074ba7194b253215360b2703240919781b690b460946074ba719460b2b73274914091b690b46094607120321074ba97b8b253215360b2b7324091b690b4609460b72060b270324091b69094603210b253215360b2b6903210b253215360b2b6903210b2537153215360b291b0b6903210738598b39083b25321538053b351b251b051325021505310 1 11 (132004586465389) box21995_8_gram175 box21995_8_gram176
private theorem box21995_8_gram174_checked : box21995_8_gram174.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram168_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram174_run box21995_8_gram174_left_eq box21995_8_gram174_right_eq box21995_8_gram175_checked box21995_8_gram176_checked

def box21995_8_gram168 : Tree 12 := .split 1 0x98b1 0 5 (196362625661373) box21995_8_gram169 box21995_8_gram174
private theorem box21995_8_gram168_checked : box21995_8_gram168.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram152_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram168_run box21995_8_gram168_left_eq box21995_8_gram168_right_eq box21995_8_gram169_checked box21995_8_gram174_checked

def box21995_8_gram152 : Tree 12 := .split 2 0x73855310 1 11 (126227031093426) box21995_8_gram153 box21995_8_gram168
theorem box21995_8_gram152_checked : box21995_8_gram152.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram140_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram152_run box21995_8_gram152_left_eq box21995_8_gram152_right_eq box21995_8_gram153_checked box21995_8_gram168_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
