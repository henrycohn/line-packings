module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

/-! # Gram checks for row 21995 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram12_right.bind (run row21995Orientation.signs 5 0xb7207385b251b0515310))).map Grid.toRows)
private def box21995_13_gram36_run0 : Option (Grid 12) := box21995_13_gram36_run0Rows.map Grid.ofRows
private theorem box21995_13_gram36_run0_eq : (box21995_13_gram12_right.bind (run row21995Orientation.signs 5 0xb7207385b251b0515310)) = box21995_13_gram36_run0 := by decide +kernel

private theorem box21995_13_gram36_run : box21995_13_gram12_right.bind (run row21995Orientation.signs 5 0xb7207385b251b0515310) = box21995_13_gram36_run0 :=
  box21995_13_gram36_run0_eq

private def box21995_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram36_run0 0 0 1 11 (60505251435460) false).map Grid.toRows)
private def box21995_13_gram36_left : Option (Grid 12) := box21995_13_gram36_leftRows.map Grid.ofRows
private theorem box21995_13_gram36_left_eq : splitChild? row21995Orientation.signs box21995_13_gram36_run0 0 0 1 11 (60505251435460) false = box21995_13_gram36_left := by decide +kernel

private def box21995_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram36_run0 0 0 1 11 (60505251435460) true).map Grid.toRows)
private def box21995_13_gram36_right : Option (Grid 12) := box21995_13_gram36_rightRows.map Grid.ofRows
private theorem box21995_13_gram36_right_eq : splitChild? row21995Orientation.signs box21995_13_gram36_run0 0 0 1 11 (60505251435460) true = box21995_13_gram36_right := by decide +kernel

private def box21995_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram36_left.bind (run row21995Orientation.signs 1 0xb310))).map Grid.toRows)
private def box21995_13_gram37_run0 : Option (Grid 12) := box21995_13_gram37_run0Rows.map Grid.ofRows
private theorem box21995_13_gram37_run0_eq : (box21995_13_gram36_left.bind (run row21995Orientation.signs 1 0xb310)) = box21995_13_gram37_run0 := by decide +kernel

private theorem box21995_13_gram37_run : box21995_13_gram36_left.bind (run row21995Orientation.signs 1 0xb310) = box21995_13_gram37_run0 :=
  box21995_13_gram37_run0_eq

private def box21995_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram37_run0 0 0 0 5 (198219201960087) false).map Grid.toRows)
private def box21995_13_gram37_left : Option (Grid 12) := box21995_13_gram37_leftRows.map Grid.ofRows
private theorem box21995_13_gram37_left_eq : splitChild? row21995Orientation.signs box21995_13_gram37_run0 0 0 0 5 (198219201960087) false = box21995_13_gram37_left := by decide +kernel

private def box21995_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram37_run0 0 0 0 5 (198219201960087) true).map Grid.toRows)
private def box21995_13_gram37_right : Option (Grid 12) := box21995_13_gram37_rightRows.map Grid.ofRows
private theorem box21995_13_gram37_right_eq : splitChild? row21995Orientation.signs box21995_13_gram37_run0 0 0 0 5 (198219201960087) true = box21995_13_gram37_right := by decide +kernel

private def box21995_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram37_left.bind (run row21995Orientation.signs 21 0x40b1b4a040b1b4a0a0b1a1b5a532a1b8a2b58053a8b2a3b2a0b280b1b451b351b251b051542121505310))).map Grid.toRows)
private def box21995_13_gram38_run0 : Option (Grid 12) := box21995_13_gram38_run0Rows.map Grid.ofRows
private theorem box21995_13_gram38_run0_eq : (box21995_13_gram37_left.bind (run row21995Orientation.signs 21 0x40b1b4a040b1b4a0a0b1a1b5a532a1b8a2b58053a8b2a3b2a0b280b1b451b351b251b051542121505310)) = box21995_13_gram38_run0 := by decide +kernel

private theorem box21995_13_gram38_run : box21995_13_gram37_left.bind (run row21995Orientation.signs 21 0x40b1b4a040b1b4a0a0b1a1b5a532a1b8a2b58053a8b2a3b2a0b280b1b451b351b251b051542121505310) = box21995_13_gram38_run0 :=
  box21995_13_gram38_run0_eq

private def box21995_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram38_run0 0 0 1 11 (55034758213271) false).map Grid.toRows)
private def box21995_13_gram38_left : Option (Grid 12) := box21995_13_gram38_leftRows.map Grid.ofRows
private theorem box21995_13_gram38_left_eq : splitChild? row21995Orientation.signs box21995_13_gram38_run0 0 0 1 11 (55034758213271) false = box21995_13_gram38_left := by decide +kernel

private def box21995_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram38_run0 0 0 1 11 (55034758213271) true).map Grid.toRows)
private def box21995_13_gram38_right : Option (Grid 12) := box21995_13_gram38_rightRows.map Grid.ofRows
private theorem box21995_13_gram38_right_eq : splitChild? row21995Orientation.signs box21995_13_gram38_run0 0 0 1 11 (55034758213271) true = box21995_13_gram38_right := by decide +kernel

private def box21995_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram38_left.bind (run row21995Orientation.signs 32 0x32b992a6b396b2a392a3b693a69363a2a3424351b251b640a640321063b9a3b8a2b542b521b5b2a3a8b1a5b154b1a0b140b1b251b4a0b690b4909460b3103210a3b8a1b8a0b140b1b351b051b4a0))).map Grid.toRows)
private def box21995_13_gram39_run0 : Option (Grid 12) := box21995_13_gram39_run0Rows.map Grid.ofRows
private theorem box21995_13_gram39_run0_eq : (box21995_13_gram38_left.bind (run row21995Orientation.signs 32 0x32b992a6b396b2a392a3b693a69363a2a3424351b251b640a640321063b9a3b8a2b542b521b5b2a3a8b1a5b154b1a0b140b1b251b4a0b690b4909460b3103210a3b8a1b8a0b140b1b351b051b4a0)) = box21995_13_gram39_run0 := by decide +kernel

private def box21995_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram39_run0.bind (run row21995Orientation.signs 7 0x32b992a6b396b2a392a3b693a693))).map Grid.toRows)
private def box21995_13_gram39_run32 : Option (Grid 12) := box21995_13_gram39_run32Rows.map Grid.ofRows
private theorem box21995_13_gram39_run32_eq : (box21995_13_gram39_run0.bind (run row21995Orientation.signs 7 0x32b992a6b396b2a392a3b693a693)) = box21995_13_gram39_run32 := by decide +kernel

private theorem box21995_13_gram39_run : box21995_13_gram38_left.bind (run row21995Orientation.signs 39 0x32b992a6b396b2a392a3b693a69363a2a3424351b251b640a640321063b9a3b8a2b542b521b5b2a3a8b1a5b154b1a0b140b1b251b4a0b690b4909460b3103210a3b8a1b8a0b140b1b351b051b4a0) = box21995_13_gram39_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0x32b992a6b396b2a392a3b693a69363a2a3424351b251b640a640321063b9a3b8a2b542b521b5b2a3a8b1a5b154b1a0b140b1b251b4a0b690b4909460b3103210a3b8a1b8a0b140b1b351b051b4a0 box21995_13_gram39_run0_eq (box21995_13_gram39_run32_eq)

def box21995_13_gram39 : Tree 12 := .close 39 0x32b992a6b396b2a392a3b693a69363a2a3424351b251b640a640321063b9a3b8a2b542b521b5b2a3a8b1a5b154b1a0b140b1b251b4a0b690b4909460b3103210a3b8a1b8a0b140b1b351b051b4a0
private theorem box21995_13_gram39_checked : box21995_13_gram39.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram39_run (by decide +kernel)

private def box21995_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram38_right.bind (run row21995Orientation.signs 32 0xa064a063a362a63240b1b4a0b4909460a640321063b9a3b8a2b59083a3b2a8b198b1a5b1a0b140b191b0b4a0b4909460b64098b340b194b0b4a0b4909460b310a1b8a0b140b1b251b051b4a0))).map Grid.toRows)
private def box21995_13_gram40_run0 : Option (Grid 12) := box21995_13_gram40_run0Rows.map Grid.ofRows
private theorem box21995_13_gram40_run0_eq : (box21995_13_gram38_right.bind (run row21995Orientation.signs 32 0xa064a063a362a63240b1b4a0b4909460a640321063b9a3b8a2b59083a3b2a8b198b1a5b1a0b140b191b0b4a0b4909460b64098b340b194b0b4a0b4909460b310a1b8a0b140b1b251b051b4a0)) = box21995_13_gram40_run0 := by decide +kernel

private def box21995_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram40_run0.bind (run row21995Orientation.signs 6 0xa064a063a362a63240b1b4a0))).map Grid.toRows)
private def box21995_13_gram40_run32 : Option (Grid 12) := box21995_13_gram40_run32Rows.map Grid.ofRows
private theorem box21995_13_gram40_run32_eq : (box21995_13_gram40_run0.bind (run row21995Orientation.signs 6 0xa064a063a362a63240b1b4a0)) = box21995_13_gram40_run32 := by decide +kernel

private theorem box21995_13_gram40_run : box21995_13_gram38_right.bind (run row21995Orientation.signs 38 0xa064a063a362a63240b1b4a0b4909460a640321063b9a3b8a2b59083a3b2a8b198b1a5b1a0b140b191b0b4a0b4909460b64098b340b194b0b4a0b4909460b310a1b8a0b140b1b251b051b4a0) = box21995_13_gram40_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0xa064a063a362a63240b1b4a0b4909460a640321063b9a3b8a2b59083a3b2a8b198b1a5b1a0b140b191b0b4a0b4909460b64098b340b194b0b4a0b4909460b310a1b8a0b140b1b251b051b4a0 box21995_13_gram40_run0_eq (box21995_13_gram40_run32_eq)

def box21995_13_gram40 : Tree 12 := .close 38 0xa064a063a362a63240b1b4a0b4909460a640321063b9a3b8a2b59083a3b2a8b198b1a5b1a0b140b191b0b4a0b4909460b64098b340b194b0b4a0b4909460b310a1b8a0b140b1b251b051b4a0
private theorem box21995_13_gram40_checked : box21995_13_gram40.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram40_run (by decide +kernel)

def box21995_13_gram38 : Tree 12 := .split 21 0x40b1b4a040b1b4a0a0b1a1b5a532a1b8a2b58053a8b2a3b2a0b280b1b451b351b251b051542121505310 1 11 (55034758213271) box21995_13_gram39 box21995_13_gram40
private theorem box21995_13_gram38_checked : box21995_13_gram38.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram38_run box21995_13_gram38_left_eq box21995_13_gram38_right_eq box21995_13_gram39_checked box21995_13_gram40_checked

private def box21995_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram37_right.bind (run row21995Orientation.signs 32 0xa1b5a3b2a53240b1b251b4a03210a2b521b5b2a3a3b240b1b251b4a0a5b1a0b140b1b4a1a051a3b8a1b5a532b3103210a1b8a2b52153a8b2a3b2a5b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram41_run0 : Option (Grid 12) := box21995_13_gram41_run0Rows.map Grid.ofRows
private theorem box21995_13_gram41_run0_eq : (box21995_13_gram37_right.bind (run row21995Orientation.signs 32 0xa1b5a3b2a53240b1b251b4a03210a2b521b5b2a3a3b240b1b251b4a0a5b1a0b140b1b4a1a051a3b8a1b5a532b3103210a1b8a2b52153a8b2a3b2a5b1b351b251b051325021505310)) = box21995_13_gram41_run0 := by decide +kernel

private def box21995_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram41_run0.bind (run row21995Orientation.signs 4 0xa1b5a3b2a53240b1))).map Grid.toRows)
private def box21995_13_gram41_run32 : Option (Grid 12) := box21995_13_gram41_run32Rows.map Grid.ofRows
private theorem box21995_13_gram41_run32_eq : (box21995_13_gram41_run0.bind (run row21995Orientation.signs 4 0xa1b5a3b2a53240b1)) = box21995_13_gram41_run32 := by decide +kernel

private theorem box21995_13_gram41_run : box21995_13_gram37_right.bind (run row21995Orientation.signs 36 0xa1b5a3b2a53240b1b251b4a03210a2b521b5b2a3a3b240b1b251b4a0a5b1a0b140b1b4a1a051a3b8a1b5a532b3103210a1b8a2b52153a8b2a3b2a5b1b351b251b051325021505310) = box21995_13_gram41_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0xa1b5a3b2a53240b1b251b4a03210a2b521b5b2a3a3b240b1b251b4a0a5b1a0b140b1b4a1a051a3b8a1b5a532b3103210a1b8a2b52153a8b2a3b2a5b1b351b251b051325021505310 box21995_13_gram41_run0_eq (box21995_13_gram41_run32_eq)

private def box21995_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram41_run32 0 0 1 11 (55034758213271) false).map Grid.toRows)
private def box21995_13_gram41_left : Option (Grid 12) := box21995_13_gram41_leftRows.map Grid.ofRows
private theorem box21995_13_gram41_left_eq : splitChild? row21995Orientation.signs box21995_13_gram41_run32 0 0 1 11 (55034758213271) false = box21995_13_gram41_left := by decide +kernel

private def box21995_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram41_run32 0 0 1 11 (55034758213271) true).map Grid.toRows)
private def box21995_13_gram41_right : Option (Grid 12) := box21995_13_gram41_rightRows.map Grid.ofRows
private theorem box21995_13_gram41_right_eq : splitChild? row21995Orientation.signs box21995_13_gram41_run32 0 0 1 11 (55034758213271) true = box21995_13_gram41_right := by decide +kernel

private def box21995_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram41_left.bind (run row21995Orientation.signs 32 0xa164a693619363a2a342a132a2b1435191b061b042a0a640b210321063b9a3b8a1b84296a1b521b5b2a392a390a3a3b2a53254b1a2b1a0b140b1b351b251b051b4a094a0b640))).map Grid.toRows)
private def box21995_13_gram42_run0 : Option (Grid 12) := box21995_13_gram42_run0Rows.map Grid.ofRows
private theorem box21995_13_gram42_run0_eq : (box21995_13_gram41_left.bind (run row21995Orientation.signs 32 0xa164a693619363a2a342a132a2b1435191b061b042a0a640b210321063b9a3b8a1b84296a1b521b5b2a392a390a3a3b2a53254b1a2b1a0b140b1b351b251b051b4a094a0b640)) = box21995_13_gram42_run0 := by decide +kernel

private def box21995_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram42_run0.bind (run row21995Orientation.signs 3 0xa164a6936193))).map Grid.toRows)
private def box21995_13_gram42_run32 : Option (Grid 12) := box21995_13_gram42_run32Rows.map Grid.ofRows
private theorem box21995_13_gram42_run32_eq : (box21995_13_gram42_run0.bind (run row21995Orientation.signs 3 0xa164a6936193)) = box21995_13_gram42_run32 := by decide +kernel

private theorem box21995_13_gram42_run : box21995_13_gram41_left.bind (run row21995Orientation.signs 35 0xa164a693619363a2a342a132a2b1435191b061b042a0a640b210321063b9a3b8a1b84296a1b521b5b2a392a390a3a3b2a53254b1a2b1a0b140b1b351b251b051b4a094a0b640) = box21995_13_gram42_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0xa164a693619363a2a342a132a2b1435191b061b042a0a640b210321063b9a3b8a1b84296a1b521b5b2a392a390a3a3b2a53254b1a2b1a0b140b1b351b251b051b4a094a0b640 box21995_13_gram42_run0_eq (box21995_13_gram42_run32_eq)

def box21995_13_gram42 : Tree 12 := .close 35 0xa164a693619363a2a342a132a2b1435191b061b042a0a640b210321063b9a3b8a1b84296a1b521b5b2a392a390a3a3b2a53254b1a2b1a0b140b1b351b251b051b4a094a0b640
private theorem box21995_13_gram42_checked : box21995_13_gram42.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram42_run (by decide +kernel)

private def box21995_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram41_right.bind (run row21995Orientation.signs 27 0x312032b992a6a2b521b5b2a392a3a3b2a5b1b251a690a6403210a3b8a1b8a2b5a1b521b5b2a3a532a5b1a0b140b1b351b251b051b4a0))).map Grid.toRows)
private def box21995_13_gram43_run0 : Option (Grid 12) := box21995_13_gram43_run0Rows.map Grid.ofRows
private theorem box21995_13_gram43_run0_eq : (box21995_13_gram41_right.bind (run row21995Orientation.signs 27 0x312032b992a6a2b521b5b2a392a3a3b2a5b1b251a690a6403210a3b8a1b8a2b5a1b521b5b2a3a532a5b1a0b140b1b351b251b051b4a0)) = box21995_13_gram43_run0 := by decide +kernel

private theorem box21995_13_gram43_run : box21995_13_gram41_right.bind (run row21995Orientation.signs 27 0x312032b992a6a2b521b5b2a392a3a3b2a5b1b251a690a6403210a3b8a1b8a2b5a1b521b5b2a3a532a5b1a0b140b1b351b251b051b4a0) = box21995_13_gram43_run0 :=
  box21995_13_gram43_run0_eq

def box21995_13_gram43 : Tree 12 := .close 27 0x312032b992a6a2b521b5b2a392a3a3b2a5b1b251a690a6403210a3b8a1b8a2b5a1b521b5b2a3a532a5b1a0b140b1b351b251b051b4a0
private theorem box21995_13_gram43_checked : box21995_13_gram43.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram43_run (by decide +kernel)

def box21995_13_gram41 : Tree 12 := .split 36 0xa1b5a3b2a53240b1b251b4a03210a2b521b5b2a3a3b240b1b251b4a0a5b1a0b140b1b4a1a051a3b8a1b5a532b3103210a1b8a2b52153a8b2a3b2a5b1b351b251b051325021505310 1 11 (55034758213271) box21995_13_gram42 box21995_13_gram43
private theorem box21995_13_gram41_checked : box21995_13_gram41.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram41_run box21995_13_gram41_left_eq box21995_13_gram41_right_eq box21995_13_gram42_checked box21995_13_gram43_checked

def box21995_13_gram37 : Tree 12 := .split 1 0xb310 0 5 (198219201960087) box21995_13_gram38 box21995_13_gram41
private theorem box21995_13_gram37_checked : box21995_13_gram37.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram37_run box21995_13_gram37_left_eq box21995_13_gram37_right_eq box21995_13_gram38_checked box21995_13_gram41_checked

private def box21995_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram36_right.bind (run row21995Orientation.signs 1 0xb310))).map Grid.toRows)
private def box21995_13_gram44_run0 : Option (Grid 12) := box21995_13_gram44_run0Rows.map Grid.ofRows
private theorem box21995_13_gram44_run0_eq : (box21995_13_gram36_right.bind (run row21995Orientation.signs 1 0xb310)) = box21995_13_gram44_run0 := by decide +kernel

private theorem box21995_13_gram44_run : box21995_13_gram36_right.bind (run row21995Orientation.signs 1 0xb310) = box21995_13_gram44_run0 :=
  box21995_13_gram44_run0_eq

private def box21995_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram44_run0 0 0 0 5 (198219201960087) false).map Grid.toRows)
private def box21995_13_gram44_left : Option (Grid 12) := box21995_13_gram44_leftRows.map Grid.ofRows
private theorem box21995_13_gram44_left_eq : splitChild? row21995Orientation.signs box21995_13_gram44_run0 0 0 0 5 (198219201960087) false = box21995_13_gram44_left := by decide +kernel

private def box21995_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram44_run0 0 0 0 5 (198219201960087) true).map Grid.toRows)
private def box21995_13_gram44_right : Option (Grid 12) := box21995_13_gram44_rightRows.map Grid.ofRows
private theorem box21995_13_gram44_right_eq : splitChild? row21995Orientation.signs box21995_13_gram44_run0 0 0 0 5 (198219201960087) true = box21995_13_gram44_right := by decide +kernel

private def box21995_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram44_left.bind (run row21995Orientation.signs 21 0xa1b5a532a2b1b781713271203210a1b8738580537053a8b2a3b2a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram45_run0 : Option (Grid 12) := box21995_13_gram45_run0Rows.map Grid.ofRows
private theorem box21995_13_gram45_run0_eq : (box21995_13_gram44_left.bind (run row21995Orientation.signs 21 0xa1b5a532a2b1b781713271203210a1b8738580537053a8b2a3b2a0b27032b351b251b051325021505310)) = box21995_13_gram45_run0 := by decide +kernel

private theorem box21995_13_gram45_run : box21995_13_gram44_left.bind (run row21995Orientation.signs 21 0xa1b5a532a2b1b781713271203210a1b8738580537053a8b2a3b2a0b27032b351b251b051325021505310) = box21995_13_gram45_run0 :=
  box21995_13_gram45_run0_eq

private def box21995_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram45_run0 0 0 1 11 (65975744657649) false).map Grid.toRows)
private def box21995_13_gram45_left : Option (Grid 12) := box21995_13_gram45_leftRows.map Grid.ofRows
private theorem box21995_13_gram45_left_eq : splitChild? row21995Orientation.signs box21995_13_gram45_run0 0 0 1 11 (65975744657649) false = box21995_13_gram45_left := by decide +kernel

private def box21995_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram45_run0 0 0 1 11 (65975744657649) true).map Grid.toRows)
private def box21995_13_gram45_right : Option (Grid 12) := box21995_13_gram45_rightRows.map Grid.ofRows
private theorem box21995_13_gram45_right_eq : splitChild? row21995Orientation.signs box21995_13_gram45_run0 0 0 1 11 (65975744657649) true = box21995_13_gram45_right := by decide +kernel

private def box21995_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram45_left.bind (run row21995Orientation.signs 32 0x804343624231803184ba81ba63b943b8a1b8429681b4a16492a3a26363a2a362a63284b1b481b4909460b640a64084ba63b99083a34298b184b140b1435194b091b061b0b4a0b690b4909460b64054b1a2b142b140b194b0b4a0b4909460908340b1845194b0b4a0b460847598b374b154b1a0b140b1b4a0b690b460b310a3b8a1b8a1b5a8b1a0b180b1b351b251b051))).map Grid.toRows)
private def box21995_13_gram46_run0 : Option (Grid 12) := box21995_13_gram46_run0Rows.map Grid.ofRows
private theorem box21995_13_gram46_run0_eq : (box21995_13_gram45_left.bind (run row21995Orientation.signs 32 0x804343624231803184ba81ba63b943b8a1b8429681b4a16492a3a26363a2a362a63284b1b481b4909460b640a64084ba63b99083a34298b184b140b1435194b091b061b0b4a0b690b4909460b64054b1a2b142b140b194b0b4a0b4909460908340b1845194b0b4a0b460847598b374b154b1a0b140b1b4a0b690b460b310a3b8a1b8a1b5a8b1a0b180b1b351b251b051)) = box21995_13_gram46_run0 := by decide +kernel

private def box21995_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram46_run0.bind (run row21995Orientation.signs 32 0x804343624231803184ba81ba63b943b8a1b8429681b4a16492a3a26363a2a362a63284b1b481b4909460b640a64084ba63b99083a34298b184b140b1435194b091b061b0b4a0b690b4909460b64054b1))).map Grid.toRows)
private def box21995_13_gram46_run32 : Option (Grid 12) := box21995_13_gram46_run32Rows.map Grid.ofRows
private theorem box21995_13_gram46_run32_eq : (box21995_13_gram46_run0.bind (run row21995Orientation.signs 32 0x804343624231803184ba81ba63b943b8a1b8429681b4a16492a3a26363a2a362a63284b1b481b4909460b640a64084ba63b99083a34298b184b140b1435194b091b061b0b4a0b690b4909460b64054b1)) = box21995_13_gram46_run32 := by decide +kernel

private def box21995_13_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram46_run32.bind (run row21995Orientation.signs 8 0x804343624231803184ba81ba63b943b8))).map Grid.toRows)
private def box21995_13_gram46_run64 : Option (Grid 12) := box21995_13_gram46_run64Rows.map Grid.ofRows
private theorem box21995_13_gram46_run64_eq : (box21995_13_gram46_run32.bind (run row21995Orientation.signs 8 0x804343624231803184ba81ba63b943b8)) = box21995_13_gram46_run64 := by decide +kernel

private theorem box21995_13_gram46_run : box21995_13_gram45_left.bind (run row21995Orientation.signs 72 0x804343624231803184ba81ba63b943b8a1b8429681b4a16492a3a26363a2a362a63284b1b481b4909460b640a64084ba63b99083a34298b184b140b1435194b091b061b0b4a0b690b4909460b64054b1a2b142b140b194b0b4a0b4909460908340b1845194b0b4a0b460847598b374b154b1a0b140b1b4a0b690b460b310a3b8a1b8a1b5a8b1a0b180b1b351b251b051) = box21995_13_gram46_run64 :=
  run_from_eq row21995Orientation.signs 32 40 0x804343624231803184ba81ba63b943b8a1b8429681b4a16492a3a26363a2a362a63284b1b481b4909460b640a64084ba63b99083a34298b184b140b1435194b091b061b0b4a0b690b4909460b64054b1a2b142b140b194b0b4a0b4909460908340b1845194b0b4a0b460847598b374b154b1a0b140b1b4a0b690b460b310a3b8a1b8a1b5a8b1a0b180b1b351b251b051 box21995_13_gram46_run0_eq (run_from_eq row21995Orientation.signs 32 8 0x804343624231803184ba81ba63b943b8a1b8429681b4a16492a3a26363a2a362a63284b1b481b4909460b640a64084ba63b99083a34298b184b140b1435194b091b061b0b4a0b690b4909460b64054b1 box21995_13_gram46_run32_eq (box21995_13_gram46_run64_eq))

def box21995_13_gram46 : Tree 12 := .close 72 0x804343624231803184ba81ba63b943b8a1b8429681b4a16492a3a26363a2a362a63284b1b481b4909460b640a64084ba63b99083a34298b184b140b1435194b091b061b0b4a0b690b4909460b64054b1a2b142b140b194b0b4a0b4909460908340b1845194b0b4a0b460847598b374b154b1a0b140b1b4a0b690b460b310a3b8a1b8a1b5a8b1a0b180b1b351b251b051
private theorem box21995_13_gram46_checked : box21995_13_gram46.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram46_run (by decide +kernel)

private def box21995_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram45_right.bind (run row21995Orientation.signs 32 0x84314360634084ba81ba63b943b8a164a63284b140b1b4814351b341603161b0b690b4909460b640634084ba63b943b861a49083a63284b154b1a2b140b1b481a341b49094609840b64084ba63b943b8a1b480b4908340b1b481b49094609840b64084ba40b1b4814351b460946084ba84b154b140b1a6b094b0b4a0b46040b1b4a0b46040b1b4a0b690b49094609083a0b140b18451b4a0a3b8a1b884a798b3a8b174b154b1a0b140b1b4a0b460b310a1b8a1b5a532a2b1a0b180b1b251b051))).map Grid.toRows)
private def box21995_13_gram47_run0 : Option (Grid 12) := box21995_13_gram47_run0Rows.map Grid.ofRows
private theorem box21995_13_gram47_run0_eq : (box21995_13_gram45_right.bind (run row21995Orientation.signs 32 0x84314360634084ba81ba63b943b8a164a63284b140b1b4814351b341603161b0b690b4909460b640634084ba63b943b861a49083a63284b154b1a2b140b1b481a341b49094609840b64084ba63b943b8a1b480b4908340b1b481b49094609840b64084ba40b1b4814351b460946084ba84b154b140b1a6b094b0b4a0b46040b1b4a0b46040b1b4a0b690b49094609083a0b140b18451b4a0a3b8a1b884a798b3a8b174b154b1a0b140b1b4a0b460b310a1b8a1b5a532a2b1a0b180b1b251b051)) = box21995_13_gram47_run0 := by decide +kernel

private def box21995_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram47_run0.bind (run row21995Orientation.signs 32 0x84314360634084ba81ba63b943b8a164a63284b140b1b4814351b341603161b0b690b4909460b640634084ba63b943b861a49083a63284b154b1a2b140b1b481a341b49094609840b64084ba63b943b8a1b480b4908340b1b481b49094609840b64084ba40b1b4814351b460946084ba84b154b140b1a6b094b0b4a0b46040b1))).map Grid.toRows)
private def box21995_13_gram47_run32 : Option (Grid 12) := box21995_13_gram47_run32Rows.map Grid.ofRows
private theorem box21995_13_gram47_run32_eq : (box21995_13_gram47_run0.bind (run row21995Orientation.signs 32 0x84314360634084ba81ba63b943b8a164a63284b140b1b4814351b341603161b0b690b4909460b640634084ba63b943b861a49083a63284b154b1a2b140b1b481a341b49094609840b64084ba63b943b8a1b480b4908340b1b481b49094609840b64084ba40b1b4814351b460946084ba84b154b140b1a6b094b0b4a0b46040b1)) = box21995_13_gram47_run32 := by decide +kernel

private def box21995_13_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram47_run32.bind (run row21995Orientation.signs 32 0x84314360634084ba81ba63b943b8a164a63284b140b1b4814351b341603161b0b690b4909460b640634084ba63b943b861a49083a63284b154b1a2b140b1b481))).map Grid.toRows)
private def box21995_13_gram47_run64 : Option (Grid 12) := box21995_13_gram47_run64Rows.map Grid.ofRows
private theorem box21995_13_gram47_run64_eq : (box21995_13_gram47_run32.bind (run row21995Orientation.signs 32 0x84314360634084ba81ba63b943b8a164a63284b140b1b4814351b341603161b0b690b4909460b640634084ba63b943b861a49083a63284b154b1a2b140b1b481)) = box21995_13_gram47_run64 := by decide +kernel

private theorem box21995_13_gram47_run : box21995_13_gram45_right.bind (run row21995Orientation.signs 96 0x84314360634084ba81ba63b943b8a164a63284b140b1b4814351b341603161b0b690b4909460b640634084ba63b943b861a49083a63284b154b1a2b140b1b481a341b49094609840b64084ba63b943b8a1b480b4908340b1b481b49094609840b64084ba40b1b4814351b460946084ba84b154b140b1a6b094b0b4a0b46040b1b4a0b46040b1b4a0b690b49094609083a0b140b18451b4a0a3b8a1b884a798b3a8b174b154b1a0b140b1b4a0b460b310a1b8a1b5a532a2b1a0b180b1b251b051) = box21995_13_gram47_run64 :=
  run_from_eq row21995Orientation.signs 32 64 0x84314360634084ba81ba63b943b8a164a63284b140b1b4814351b341603161b0b690b4909460b640634084ba63b943b861a49083a63284b154b1a2b140b1b481a341b49094609840b64084ba63b943b8a1b480b4908340b1b481b49094609840b64084ba40b1b4814351b460946084ba84b154b140b1a6b094b0b4a0b46040b1b4a0b46040b1b4a0b690b49094609083a0b140b18451b4a0a3b8a1b884a798b3a8b174b154b1a0b140b1b4a0b460b310a1b8a1b5a532a2b1a0b180b1b251b051 box21995_13_gram47_run0_eq (run_from_eq row21995Orientation.signs 32 32 0x84314360634084ba81ba63b943b8a164a63284b140b1b4814351b341603161b0b690b4909460b640634084ba63b943b861a49083a63284b154b1a2b140b1b481a341b49094609840b64084ba63b943b8a1b480b4908340b1b481b49094609840b64084ba40b1b4814351b460946084ba84b154b140b1a6b094b0b4a0b46040b1 box21995_13_gram47_run32_eq (box21995_13_gram47_run64_eq))

def box21995_13_gram47 : Tree 12 := .close 96 0x84314360634084ba81ba63b943b8a164a63284b140b1b4814351b341603161b0b690b4909460b640634084ba63b943b861a49083a63284b154b1a2b140b1b481a341b49094609840b64084ba63b943b8a1b480b4908340b1b481b49094609840b64084ba40b1b4814351b460946084ba84b154b140b1a6b094b0b4a0b46040b1b4a0b46040b1b4a0b690b49094609083a0b140b18451b4a0a3b8a1b884a798b3a8b174b154b1a0b140b1b4a0b460b310a1b8a1b5a532a2b1a0b180b1b251b051
private theorem box21995_13_gram47_checked : box21995_13_gram47.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram47_run (by decide +kernel)

def box21995_13_gram45 : Tree 12 := .split 21 0xa1b5a532a2b1b781713271203210a1b8738580537053a8b2a3b2a0b27032b351b251b051325021505310 1 11 (65975744657649) box21995_13_gram46 box21995_13_gram47
private theorem box21995_13_gram45_checked : box21995_13_gram45.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram44_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram45_run box21995_13_gram45_left_eq box21995_13_gram45_right_eq box21995_13_gram46_checked box21995_13_gram47_checked

private def box21995_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram44_right.bind (run row21995Orientation.signs 31 0x849340b1435143b0b4a0946054b140b1b4a040b1b4a0a0b1a1b5a0b2a532a2b1b460321098b3b2a3b690a3b8a1b88053a8b2a3b2b351b251b05121505310))).map Grid.toRows)
private def box21995_13_gram48_run0 : Option (Grid 12) := box21995_13_gram48_run0Rows.map Grid.ofRows
private theorem box21995_13_gram48_run0_eq : (box21995_13_gram44_right.bind (run row21995Orientation.signs 31 0x849340b1435143b0b4a0946054b140b1b4a040b1b4a0a0b1a1b5a0b2a532a2b1b460321098b3b2a3b690a3b8a1b88053a8b2a3b2b351b251b05121505310)) = box21995_13_gram48_run0 := by decide +kernel

private theorem box21995_13_gram48_run : box21995_13_gram44_right.bind (run row21995Orientation.signs 31 0x849340b1435143b0b4a0946054b140b1b4a040b1b4a0a0b1a1b5a0b2a532a2b1b460321098b3b2a3b690a3b8a1b88053a8b2a3b2b351b251b05121505310) = box21995_13_gram48_run0 :=
  box21995_13_gram48_run0_eq

private def box21995_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram48_run0 0 0 1 11 (65975744657649) false).map Grid.toRows)
private def box21995_13_gram48_left : Option (Grid 12) := box21995_13_gram48_leftRows.map Grid.ofRows
private theorem box21995_13_gram48_left_eq : splitChild? row21995Orientation.signs box21995_13_gram48_run0 0 0 1 11 (65975744657649) false = box21995_13_gram48_left := by decide +kernel

private def box21995_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram48_run0 0 0 1 11 (65975744657649) true).map Grid.toRows)
private def box21995_13_gram48_right : Option (Grid 12) := box21995_13_gram48_rightRows.map Grid.ofRows
private theorem box21995_13_gram48_right_eq : splitChild? row21995Orientation.signs box21995_13_gram48_run0 0 0 1 11 (65975744657649) true = box21995_13_gram48_right := by decide +kernel

private def box21995_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram48_left.bind (run row21995Orientation.signs 32 0xa362a632a640321063b940b1b4a0b4909460b64021b5b2a3908340b1b4a0b49094603210a3b821b598b3b2a39083a3b2a0b140b1b4a0b310a3b8a1b8a1b598b3a0b180b140b1b351b251b051))).map Grid.toRows)
private def box21995_13_gram49_run0 : Option (Grid 12) := box21995_13_gram49_run0Rows.map Grid.ofRows
private theorem box21995_13_gram49_run0_eq : (box21995_13_gram48_left.bind (run row21995Orientation.signs 32 0xa362a632a640321063b940b1b4a0b4909460b64021b5b2a3908340b1b4a0b49094603210a3b821b598b3b2a39083a3b2a0b140b1b4a0b310a3b8a1b8a1b598b3a0b180b140b1b351b251b051)) = box21995_13_gram49_run0 := by decide +kernel

private def box21995_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram49_run0.bind (run row21995Orientation.signs 6 0xa362a632a640321063b940b1))).map Grid.toRows)
private def box21995_13_gram49_run32 : Option (Grid 12) := box21995_13_gram49_run32Rows.map Grid.ofRows
private theorem box21995_13_gram49_run32_eq : (box21995_13_gram49_run0.bind (run row21995Orientation.signs 6 0xa362a632a640321063b940b1)) = box21995_13_gram49_run32 := by decide +kernel

private theorem box21995_13_gram49_run : box21995_13_gram48_left.bind (run row21995Orientation.signs 38 0xa362a632a640321063b940b1b4a0b4909460b64021b5b2a3908340b1b4a0b49094603210a3b821b598b3b2a39083a3b2a0b140b1b4a0b310a3b8a1b8a1b598b3a0b180b140b1b351b251b051) = box21995_13_gram49_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0xa362a632a640321063b940b1b4a0b4909460b64021b5b2a3908340b1b4a0b49094603210a3b821b598b3b2a39083a3b2a0b140b1b4a0b310a3b8a1b8a1b598b3a0b180b140b1b351b251b051 box21995_13_gram49_run0_eq (box21995_13_gram49_run32_eq)

def box21995_13_gram49 : Tree 12 := .close 38 0xa362a632a640321063b940b1b4a0b4909460b64021b5b2a3908340b1b4a0b49094603210a3b821b598b3b2a39083a3b2a0b140b1b4a0b310a3b8a1b8a1b598b3a0b180b140b1b351b251b051
private theorem box21995_13_gram49_checked : box21995_13_gram49.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram48_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram49_run (by decide +kernel)

private def box21995_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram48_right.bind (run row21995Orientation.signs 32 0x61b991a4a194a1939143a34191b061b0b6909460a940b64043b8a1b4a0b49083a0b140b1b4814351b4909460984084baa1b4908384b154b140b1b4a094a0b4909460a3b898b39083a0b140b18451b4a0b310a1b898b354b1a0b180b140b1b351b051b4a0))).map Grid.toRows)
private def box21995_13_gram50_run0 : Option (Grid 12) := box21995_13_gram50_run0Rows.map Grid.ofRows
private theorem box21995_13_gram50_run0_eq : (box21995_13_gram48_right.bind (run row21995Orientation.signs 32 0x61b991a4a194a1939143a34191b061b0b6909460a940b64043b8a1b4a0b49083a0b140b1b4814351b4909460984084baa1b4908384b154b140b1b4a094a0b4909460a3b898b39083a0b140b18451b4a0b310a1b898b354b1a0b180b140b1b351b051b4a0)) = box21995_13_gram50_run0 := by decide +kernel

private def box21995_13_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram50_run0.bind (run row21995Orientation.signs 18 0x61b991a4a194a1939143a34191b061b0b6909460a940b64043b8a1b4a0b49083a0b140b1))).map Grid.toRows)
private def box21995_13_gram50_run32 : Option (Grid 12) := box21995_13_gram50_run32Rows.map Grid.ofRows
private theorem box21995_13_gram50_run32_eq : (box21995_13_gram50_run0.bind (run row21995Orientation.signs 18 0x61b991a4a194a1939143a34191b061b0b6909460a940b64043b8a1b4a0b49083a0b140b1)) = box21995_13_gram50_run32 := by decide +kernel

private theorem box21995_13_gram50_run : box21995_13_gram48_right.bind (run row21995Orientation.signs 50 0x61b991a4a194a1939143a34191b061b0b6909460a940b64043b8a1b4a0b49083a0b140b1b4814351b4909460984084baa1b4908384b154b140b1b4a094a0b4909460a3b898b39083a0b140b18451b4a0b310a1b898b354b1a0b180b140b1b351b051b4a0) = box21995_13_gram50_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0x61b991a4a194a1939143a34191b061b0b6909460a940b64043b8a1b4a0b49083a0b140b1b4814351b4909460984084baa1b4908384b154b140b1b4a094a0b4909460a3b898b39083a0b140b18451b4a0b310a1b898b354b1a0b180b140b1b351b051b4a0 box21995_13_gram50_run0_eq (box21995_13_gram50_run32_eq)

def box21995_13_gram50 : Tree 12 := .close 50 0x61b991a4a194a1939143a34191b061b0b6909460a940b64043b8a1b4a0b49083a0b140b1b4814351b4909460984084baa1b4908384b154b140b1b4a094a0b4909460a3b898b39083a0b140b18451b4a0b310a1b898b354b1a0b180b140b1b351b051b4a0
private theorem box21995_13_gram50_checked : box21995_13_gram50.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram50_run (by decide +kernel)

def box21995_13_gram48 : Tree 12 := .split 31 0x849340b1435143b0b4a0946054b140b1b4a040b1b4a0a0b1a1b5a0b2a532a2b1b460321098b3b2a3b690a3b8a1b88053a8b2a3b2b351b251b05121505310 1 11 (65975744657649) box21995_13_gram49 box21995_13_gram50
private theorem box21995_13_gram48_checked : box21995_13_gram48.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram44_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram48_run box21995_13_gram48_left_eq box21995_13_gram48_right_eq box21995_13_gram49_checked box21995_13_gram50_checked

def box21995_13_gram44 : Tree 12 := .split 1 0xb310 0 5 (198219201960087) box21995_13_gram45 box21995_13_gram48
private theorem box21995_13_gram44_checked : box21995_13_gram44.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram44_run box21995_13_gram44_left_eq box21995_13_gram44_right_eq box21995_13_gram45_checked box21995_13_gram48_checked

def box21995_13_gram36 : Tree 12 := .split 5 0xb7207385b251b0515310 1 11 (60505251435460) box21995_13_gram37 box21995_13_gram44
theorem box21995_13_gram36_checked : box21995_13_gram36.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram36_run box21995_13_gram36_left_eq box21995_13_gram36_right_eq box21995_13_gram37_checked box21995_13_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
