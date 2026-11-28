module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

/-! # Gram checks for row 21995 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram12_right.bind (run row21995Orientation.signs 5 0x73852153b05121505310))).map Grid.toRows)
private def box21995_14_gram42_run0 : Option (Grid 12) := box21995_14_gram42_run0Rows.map Grid.ofRows
private theorem box21995_14_gram42_run0_eq : (box21995_14_gram12_right.bind (run row21995Orientation.signs 5 0x73852153b05121505310)) = box21995_14_gram42_run0 := by decide +kernel

private theorem box21995_14_gram42_run : box21995_14_gram12_right.bind (run row21995Orientation.signs 5 0x73852153b05121505310) = box21995_14_gram42_run0 :=
  box21995_14_gram42_run0_eq

private def box21995_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram42_run0 0 0 1 11 (61216553046242) false).map Grid.toRows)
private def box21995_14_gram42_left : Option (Grid 12) := box21995_14_gram42_leftRows.map Grid.ofRows
private theorem box21995_14_gram42_left_eq : splitChild? row21995Orientation.signs box21995_14_gram42_run0 0 0 1 11 (61216553046242) false = box21995_14_gram42_left := by decide +kernel

private def box21995_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram42_run0 0 0 1 11 (61216553046242) true).map Grid.toRows)
private def box21995_14_gram42_right : Option (Grid 12) := box21995_14_gram42_rightRows.map Grid.ofRows
private theorem box21995_14_gram42_right_eq : splitChild? row21995Orientation.signs box21995_14_gram42_run0 0 0 1 11 (61216553046242) true = box21995_14_gram42_right := by decide +kernel

private def box21995_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram42_left.bind (run row21995Orientation.signs 1 0xb310))).map Grid.toRows)
private def box21995_14_gram43_run0 : Option (Grid 12) := box21995_14_gram43_run0Rows.map Grid.ofRows
private theorem box21995_14_gram43_run0_eq : (box21995_14_gram42_left.bind (run row21995Orientation.signs 1 0xb310)) = box21995_14_gram43_run0 := by decide +kernel

private theorem box21995_14_gram43_run : box21995_14_gram42_left.bind (run row21995Orientation.signs 1 0xb310) = box21995_14_gram43_run0 :=
  box21995_14_gram43_run0_eq

private def box21995_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram43_run0 0 0 0 5 (198587637295604) false).map Grid.toRows)
private def box21995_14_gram43_left : Option (Grid 12) := box21995_14_gram43_leftRows.map Grid.ofRows
private theorem box21995_14_gram43_left_eq : splitChild? row21995Orientation.signs box21995_14_gram43_run0 0 0 0 5 (198587637295604) false = box21995_14_gram43_left := by decide +kernel

private def box21995_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram43_run0 0 0 0 5 (198587637295604) true).map Grid.toRows)
private def box21995_14_gram43_right : Option (Grid 12) := box21995_14_gram43_rightRows.map Grid.ofRows
private theorem box21995_14_gram43_right_eq : splitChild? row21995Orientation.signs box21995_14_gram43_run0 0 0 0 5 (198587637295604) true = box21995_14_gram43_right := by decide +kernel

private def box21995_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram43_left.bind (run row21995Orientation.signs 23 0x40b1b4a0a1b5a53240b1b4a040b1b4a0a0b1a1b8a2b58053a8b2a3b2a0b280b1b451b351b251b051542121505310))).map Grid.toRows)
private def box21995_14_gram44_run0 : Option (Grid 12) := box21995_14_gram44_run0Rows.map Grid.ofRows
private theorem box21995_14_gram44_run0_eq : (box21995_14_gram43_left.bind (run row21995Orientation.signs 23 0x40b1b4a0a1b5a53240b1b4a040b1b4a0a0b1a1b8a2b58053a8b2a3b2a0b280b1b451b351b251b051542121505310)) = box21995_14_gram44_run0 := by decide +kernel

private theorem box21995_14_gram44_run : box21995_14_gram43_left.bind (run row21995Orientation.signs 23 0x40b1b4a0a1b5a53240b1b4a040b1b4a0a0b1a1b8a2b58053a8b2a3b2a0b280b1b451b351b251b051542121505310) = box21995_14_gram44_run0 :=
  box21995_14_gram44_run0_eq

private def box21995_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram44_run0 0 0 1 11 (55810187914986) false).map Grid.toRows)
private def box21995_14_gram44_left : Option (Grid 12) := box21995_14_gram44_leftRows.map Grid.ofRows
private theorem box21995_14_gram44_left_eq : splitChild? row21995Orientation.signs box21995_14_gram44_run0 0 0 1 11 (55810187914986) false = box21995_14_gram44_left := by decide +kernel

private def box21995_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram44_run0 0 0 1 11 (55810187914986) true).map Grid.toRows)
private def box21995_14_gram44_right : Option (Grid 12) := box21995_14_gram44_rightRows.map Grid.ofRows
private theorem box21995_14_gram44_right_eq : splitChild? row21995Orientation.signs box21995_14_gram44_run0 0 0 1 11 (55810187914986) true = box21995_14_gram44_right := by decide +kernel

private def box21995_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram44_left.bind (run row21995Orientation.signs 32 0xa362a640321063b9a3b821b5b2a360a2a8b1a0b140b1b4a0b4909460b640a6403210a3b8a2b5a1b521b5b2a39083a532a8b198b1a5b1a0b140b191b0b4a0b3103210a3b8a1b8a2b5a1b598b3a3b2a8b1a5b1a0b140b1b351b251b051b4a0))).map Grid.toRows)
private def box21995_14_gram45_run0 : Option (Grid 12) := box21995_14_gram45_run0Rows.map Grid.ofRows
private theorem box21995_14_gram45_run0_eq : (box21995_14_gram44_left.bind (run row21995Orientation.signs 32 0xa362a640321063b9a3b821b5b2a360a2a8b1a0b140b1b4a0b4909460b640a6403210a3b8a2b5a1b521b5b2a39083a532a8b198b1a5b1a0b140b191b0b4a0b3103210a3b8a1b8a2b5a1b598b3a3b2a8b1a5b1a0b140b1b351b251b051b4a0)) = box21995_14_gram45_run0 := by decide +kernel

private def box21995_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram45_run0.bind (run row21995Orientation.signs 15 0xa362a640321063b9a3b821b5b2a360a2a8b1a0b140b1b4a0b4909460b640))).map Grid.toRows)
private def box21995_14_gram45_run32 : Option (Grid 12) := box21995_14_gram45_run32Rows.map Grid.ofRows
private theorem box21995_14_gram45_run32_eq : (box21995_14_gram45_run0.bind (run row21995Orientation.signs 15 0xa362a640321063b9a3b821b5b2a360a2a8b1a0b140b1b4a0b4909460b640)) = box21995_14_gram45_run32 := by decide +kernel

private theorem box21995_14_gram45_run : box21995_14_gram44_left.bind (run row21995Orientation.signs 47 0xa362a640321063b9a3b821b5b2a360a2a8b1a0b140b1b4a0b4909460b640a6403210a3b8a2b5a1b521b5b2a39083a532a8b198b1a5b1a0b140b191b0b4a0b3103210a3b8a1b8a2b5a1b598b3a3b2a8b1a5b1a0b140b1b351b251b051b4a0) = box21995_14_gram45_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0xa362a640321063b9a3b821b5b2a360a2a8b1a0b140b1b4a0b4909460b640a6403210a3b8a2b5a1b521b5b2a39083a532a8b198b1a5b1a0b140b191b0b4a0b3103210a3b8a1b8a2b5a1b598b3a3b2a8b1a5b1a0b140b1b351b251b051b4a0 box21995_14_gram45_run0_eq (box21995_14_gram45_run32_eq)

def box21995_14_gram45 : Tree 12 := .close 47 0xa362a640321063b9a3b821b5b2a360a2a8b1a0b140b1b4a0b4909460b640a6403210a3b8a2b5a1b521b5b2a39083a532a8b198b1a5b1a0b140b191b0b4a0b3103210a3b8a1b8a2b5a1b598b3a3b2a8b1a5b1a0b140b1b351b251b051b4a0
private theorem box21995_14_gram45_checked : box21995_14_gram45.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram45_run (by decide +kernel)

private def box21995_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram44_right.bind (run row21995Orientation.signs 32 0x632161b0321063b921a661a4a164b693a26363a2a632b640a640321063b9a2b521b5a5b140b161b0b4a0b690b4909460b640a1b5b2a39083a3b2a53240b1b251b4a0b4603210a3b898b3a0b140b1b4a0b690b310a1b8a0b140b1b051b4a0))).map Grid.toRows)
private def box21995_14_gram46_run0 : Option (Grid 12) := box21995_14_gram46_run0Rows.map Grid.ofRows
private theorem box21995_14_gram46_run0_eq : (box21995_14_gram44_right.bind (run row21995Orientation.signs 32 0x632161b0321063b921a661a4a164b693a26363a2a632b640a640321063b9a2b521b5a5b140b161b0b4a0b690b4909460b640a1b5b2a39083a3b2a53240b1b251b4a0b4603210a3b898b3a0b140b1b4a0b690b310a1b8a0b140b1b051b4a0)) = box21995_14_gram46_run0 := by decide +kernel

private def box21995_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram46_run0.bind (run row21995Orientation.signs 15 0x632161b0321063b921a661a4a164b693a26363a2a632b640a640321063b9))).map Grid.toRows)
private def box21995_14_gram46_run32 : Option (Grid 12) := box21995_14_gram46_run32Rows.map Grid.ofRows
private theorem box21995_14_gram46_run32_eq : (box21995_14_gram46_run0.bind (run row21995Orientation.signs 15 0x632161b0321063b921a661a4a164b693a26363a2a632b640a640321063b9)) = box21995_14_gram46_run32 := by decide +kernel

private theorem box21995_14_gram46_run : box21995_14_gram44_right.bind (run row21995Orientation.signs 47 0x632161b0321063b921a661a4a164b693a26363a2a632b640a640321063b9a2b521b5a5b140b161b0b4a0b690b4909460b640a1b5b2a39083a3b2a53240b1b251b4a0b4603210a3b898b3a0b140b1b4a0b690b310a1b8a0b140b1b051b4a0) = box21995_14_gram46_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0x632161b0321063b921a661a4a164b693a26363a2a632b640a640321063b9a2b521b5a5b140b161b0b4a0b690b4909460b640a1b5b2a39083a3b2a53240b1b251b4a0b4603210a3b898b3a0b140b1b4a0b690b310a1b8a0b140b1b051b4a0 box21995_14_gram46_run0_eq (box21995_14_gram46_run32_eq)

def box21995_14_gram46 : Tree 12 := .close 47 0x632161b0321063b921a661a4a164b693a26363a2a632b640a640321063b9a2b521b5a5b140b161b0b4a0b690b4909460b640a1b5b2a39083a3b2a53240b1b251b4a0b4603210a3b898b3a0b140b1b4a0b690b310a1b8a0b140b1b051b4a0
private theorem box21995_14_gram46_checked : box21995_14_gram46.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram46_run (by decide +kernel)

def box21995_14_gram44 : Tree 12 := .split 23 0x40b1b4a0a1b5a53240b1b4a040b1b4a0a0b1a1b8a2b58053a8b2a3b2a0b280b1b451b351b251b051542121505310 1 11 (55810187914986) box21995_14_gram45 box21995_14_gram46
private theorem box21995_14_gram44_checked : box21995_14_gram44.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram44_run box21995_14_gram44_left_eq box21995_14_gram44_right_eq box21995_14_gram45_checked box21995_14_gram46_checked

private def box21995_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram43_right.bind (run row21995Orientation.signs 32 0x40b1b4a03210a1b521b5b2a3a53240b1b4a03210a3b8a2b521b5b2a3a3b2a8b1a5b140b1b4a0a0b140b1b4a1b2513210a3b8a1b521b5b2a3a532b690b3103210a3b8a1b8a2b5a8b2a3b2a0b2a5b1b351b251b05121505310))).map Grid.toRows)
private def box21995_14_gram47_run0 : Option (Grid 12) := box21995_14_gram47_run0Rows.map Grid.ofRows
private theorem box21995_14_gram47_run0_eq : (box21995_14_gram43_right.bind (run row21995Orientation.signs 32 0x40b1b4a03210a1b521b5b2a3a53240b1b4a03210a3b8a2b521b5b2a3a3b2a8b1a5b140b1b4a0a0b140b1b4a1b2513210a3b8a1b521b5b2a3a532b690b3103210a3b8a1b8a2b5a8b2a3b2a0b2a5b1b351b251b05121505310)) = box21995_14_gram47_run0 := by decide +kernel

private def box21995_14_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram47_run0.bind (run row21995Orientation.signs 12 0x40b1b4a03210a1b521b5b2a3a53240b1b4a03210a3b8a2b5))).map Grid.toRows)
private def box21995_14_gram47_run32 : Option (Grid 12) := box21995_14_gram47_run32Rows.map Grid.ofRows
private theorem box21995_14_gram47_run32_eq : (box21995_14_gram47_run0.bind (run row21995Orientation.signs 12 0x40b1b4a03210a1b521b5b2a3a53240b1b4a03210a3b8a2b5)) = box21995_14_gram47_run32 := by decide +kernel

private theorem box21995_14_gram47_run : box21995_14_gram43_right.bind (run row21995Orientation.signs 44 0x40b1b4a03210a1b521b5b2a3a53240b1b4a03210a3b8a2b521b5b2a3a3b2a8b1a5b140b1b4a0a0b140b1b4a1b2513210a3b8a1b521b5b2a3a532b690b3103210a3b8a1b8a2b5a8b2a3b2a0b2a5b1b351b251b05121505310) = box21995_14_gram47_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0x40b1b4a03210a1b521b5b2a3a53240b1b4a03210a3b8a2b521b5b2a3a3b2a8b1a5b140b1b4a0a0b140b1b4a1b2513210a3b8a1b521b5b2a3a532b690b3103210a3b8a1b8a2b5a8b2a3b2a0b2a5b1b351b251b05121505310 box21995_14_gram47_run0_eq (box21995_14_gram47_run32_eq)

private def box21995_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram47_run32 0 0 1 11 (55810187914986) false).map Grid.toRows)
private def box21995_14_gram47_left : Option (Grid 12) := box21995_14_gram47_leftRows.map Grid.ofRows
private theorem box21995_14_gram47_left_eq : splitChild? row21995Orientation.signs box21995_14_gram47_run32 0 0 1 11 (55810187914986) false = box21995_14_gram47_left := by decide +kernel

private def box21995_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram47_run32 0 0 1 11 (55810187914986) true).map Grid.toRows)
private def box21995_14_gram47_right : Option (Grid 12) := box21995_14_gram47_rightRows.map Grid.ofRows
private theorem box21995_14_gram47_right_eq : splitChild? row21995Orientation.signs box21995_14_gram47_run32 0 0 1 11 (55810187914986) true = box21995_14_gram47_right := by decide +kernel

private def box21995_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram47_left.bind (run row21995Orientation.signs 27 0xa164a6936193a3b263a2a132a2b191b0a640b210321063b9a3b8a1b8a1b521b5b2a390a3a3b2a532a2b1a0b140b1b351b251b051b4a0))).map Grid.toRows)
private def box21995_14_gram48_run0 : Option (Grid 12) := box21995_14_gram48_run0Rows.map Grid.ofRows
private theorem box21995_14_gram48_run0_eq : (box21995_14_gram47_left.bind (run row21995Orientation.signs 27 0xa164a6936193a3b263a2a132a2b191b0a640b210321063b9a3b8a1b8a1b521b5b2a390a3a3b2a532a2b1a0b140b1b351b251b051b4a0)) = box21995_14_gram48_run0 := by decide +kernel

private theorem box21995_14_gram48_run : box21995_14_gram47_left.bind (run row21995Orientation.signs 27 0xa164a6936193a3b263a2a132a2b191b0a640b210321063b9a3b8a1b8a1b521b5b2a390a3a3b2a532a2b1a0b140b1b351b251b051b4a0) = box21995_14_gram48_run0 :=
  box21995_14_gram48_run0_eq

def box21995_14_gram48 : Tree 12 := .close 27 0xa164a6936193a3b263a2a132a2b191b0a640b210321063b9a3b8a1b8a1b521b5b2a390a3a3b2a532a2b1a0b140b1b351b251b051b4a0
private theorem box21995_14_gram48_checked : box21995_14_gram48.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram48_run (by decide +kernel)

private def box21995_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram47_right.bind (run row21995Orientation.signs 19 0x312032b992a621b5b2a392a3a690a640a0b140b1b4a0a3b8a1b8a2b5a0b140b1b351b251b051))).map Grid.toRows)
private def box21995_14_gram49_run0 : Option (Grid 12) := box21995_14_gram49_run0Rows.map Grid.ofRows
private theorem box21995_14_gram49_run0_eq : (box21995_14_gram47_right.bind (run row21995Orientation.signs 19 0x312032b992a621b5b2a392a3a690a640a0b140b1b4a0a3b8a1b8a2b5a0b140b1b351b251b051)) = box21995_14_gram49_run0 := by decide +kernel

private theorem box21995_14_gram49_run : box21995_14_gram47_right.bind (run row21995Orientation.signs 19 0x312032b992a621b5b2a392a3a690a640a0b140b1b4a0a3b8a1b8a2b5a0b140b1b351b251b051) = box21995_14_gram49_run0 :=
  box21995_14_gram49_run0_eq

def box21995_14_gram49 : Tree 12 := .close 19 0x312032b992a621b5b2a392a3a690a640a0b140b1b4a0a3b8a1b8a2b5a0b140b1b351b251b051
private theorem box21995_14_gram49_checked : box21995_14_gram49.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram49_run (by decide +kernel)

def box21995_14_gram47 : Tree 12 := .split 44 0x40b1b4a03210a1b521b5b2a3a53240b1b4a03210a3b8a2b521b5b2a3a3b2a8b1a5b140b1b4a0a0b140b1b4a1b2513210a3b8a1b521b5b2a3a532b690b3103210a3b8a1b8a2b5a8b2a3b2a0b2a5b1b351b251b05121505310 1 11 (55810187914986) box21995_14_gram48 box21995_14_gram49
private theorem box21995_14_gram47_checked : box21995_14_gram47.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram43_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram47_run box21995_14_gram47_left_eq box21995_14_gram47_right_eq box21995_14_gram48_checked box21995_14_gram49_checked

def box21995_14_gram43 : Tree 12 := .split 1 0xb310 0 5 (198587637295604) box21995_14_gram44 box21995_14_gram47
private theorem box21995_14_gram43_checked : box21995_14_gram43.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram43_run box21995_14_gram43_left_eq box21995_14_gram43_right_eq box21995_14_gram44_checked box21995_14_gram47_checked

private def box21995_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram42_right.bind (run row21995Orientation.signs 8 0xa3b8b690b310a8b2b351b251b051b310))).map Grid.toRows)
private def box21995_14_gram50_run0 : Option (Grid 12) := box21995_14_gram50_run0Rows.map Grid.ofRows
private theorem box21995_14_gram50_run0_eq : (box21995_14_gram42_right.bind (run row21995Orientation.signs 8 0xa3b8b690b310a8b2b351b251b051b310)) = box21995_14_gram50_run0 := by decide +kernel

private theorem box21995_14_gram50_run : box21995_14_gram42_right.bind (run row21995Orientation.signs 8 0xa3b8b690b310a8b2b351b251b051b310) = box21995_14_gram50_run0 :=
  box21995_14_gram50_run0_eq

private def box21995_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram50_run0 0 0 0 5 (198587637295604) false).map Grid.toRows)
private def box21995_14_gram50_left : Option (Grid 12) := box21995_14_gram50_leftRows.map Grid.ofRows
private theorem box21995_14_gram50_left_eq : splitChild? row21995Orientation.signs box21995_14_gram50_run0 0 0 0 5 (198587637295604) false = box21995_14_gram50_left := by decide +kernel

private def box21995_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram50_run0 0 0 0 5 (198587637295604) true).map Grid.toRows)
private def box21995_14_gram50_right : Option (Grid 12) := box21995_14_gram50_rightRows.map Grid.ofRows
private theorem box21995_14_gram50_right_eq : splitChild? row21995Orientation.signs box21995_14_gram50_run0 0 0 0 5 (198587637295604) true = box21995_14_gram50_right := by decide +kernel

private def box21995_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram50_left.bind (run row21995Orientation.signs 20 0xb4a0a0b1a1b5a532b46071203210a1b88053a8b2a3b2a0b27032a2b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram51_run0 : Option (Grid 12) := box21995_14_gram51_run0Rows.map Grid.ofRows
private theorem box21995_14_gram51_run0_eq : (box21995_14_gram50_left.bind (run row21995Orientation.signs 20 0xb4a0a0b1a1b5a532b46071203210a1b88053a8b2a3b2a0b27032a2b1b351b251b051325021505310)) = box21995_14_gram51_run0 := by decide +kernel

private theorem box21995_14_gram51_run : box21995_14_gram50_left.bind (run row21995Orientation.signs 20 0xb4a0a0b1a1b5a532b46071203210a1b88053a8b2a3b2a0b27032a2b1b351b251b051325021505310) = box21995_14_gram51_run0 :=
  box21995_14_gram51_run0_eq

private def box21995_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram51_run0 0 0 1 11 (66622918177497) false).map Grid.toRows)
private def box21995_14_gram51_left : Option (Grid 12) := box21995_14_gram51_leftRows.map Grid.ofRows
private theorem box21995_14_gram51_left_eq : splitChild? row21995Orientation.signs box21995_14_gram51_run0 0 0 1 11 (66622918177497) false = box21995_14_gram51_left := by decide +kernel

private def box21995_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram51_run0 0 0 1 11 (66622918177497) true).map Grid.toRows)
private def box21995_14_gram51_right : Option (Grid 12) := box21995_14_gram51_rightRows.map Grid.ofRows
private theorem box21995_14_gram51_right_eq : splitChild? row21995Orientation.signs box21995_14_gram51_run0 0 0 1 11 (66622918177497) true = box21995_14_gram51_right := by decide +kernel

private def box21995_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram51_left.bind (run row21995Orientation.signs 32 0x63b940b1b4a0b4909460b64040b1b4a0b4909460908398b154b140b194b091b061b0b4a0b690b4909460908398b140b194b091b0b4a0b4909460908398b140b1b4a0b490946040b194b091b0b4a0b460a1b540b1b4a0b690b49094609083a53240b1b4a0a3b898b3a3b2a0b140b1b4a0b310a1b8a8b1a0b180b140b1b251b051))).map Grid.toRows)
private def box21995_14_gram52_run0 : Option (Grid 12) := box21995_14_gram52_run0Rows.map Grid.ofRows
private theorem box21995_14_gram52_run0_eq : (box21995_14_gram51_left.bind (run row21995Orientation.signs 32 0x63b940b1b4a0b4909460b64040b1b4a0b4909460908398b154b140b194b091b061b0b4a0b690b4909460908398b140b194b091b0b4a0b4909460908398b140b1b4a0b490946040b194b091b0b4a0b460a1b540b1b4a0b690b49094609083a53240b1b4a0a3b898b3a3b2a0b140b1b4a0b310a1b8a8b1a0b180b140b1b251b051)) = box21995_14_gram52_run0 := by decide +kernel

private def box21995_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram52_run0.bind (run row21995Orientation.signs 32 0x63b940b1b4a0b4909460b64040b1b4a0b4909460908398b154b140b194b091b061b0b4a0b690b4909460908398b140b194b091b0b4a0b4909460908398b140b1))).map Grid.toRows)
private def box21995_14_gram52_run32 : Option (Grid 12) := box21995_14_gram52_run32Rows.map Grid.ofRows
private theorem box21995_14_gram52_run32_eq : (box21995_14_gram52_run0.bind (run row21995Orientation.signs 32 0x63b940b1b4a0b4909460b64040b1b4a0b4909460908398b154b140b194b091b061b0b4a0b690b4909460908398b140b194b091b0b4a0b4909460908398b140b1)) = box21995_14_gram52_run32 := by decide +kernel

private theorem box21995_14_gram52_run : box21995_14_gram51_left.bind (run row21995Orientation.signs 64 0x63b940b1b4a0b4909460b64040b1b4a0b4909460908398b154b140b194b091b061b0b4a0b690b4909460908398b140b194b091b0b4a0b4909460908398b140b1b4a0b490946040b194b091b0b4a0b460a1b540b1b4a0b690b49094609083a53240b1b4a0a3b898b3a3b2a0b140b1b4a0b310a1b8a8b1a0b180b140b1b251b051) = box21995_14_gram52_run32 :=
  run_from_eq row21995Orientation.signs 32 32 0x63b940b1b4a0b4909460b64040b1b4a0b4909460908398b154b140b194b091b061b0b4a0b690b4909460908398b140b194b091b0b4a0b4909460908398b140b1b4a0b490946040b194b091b0b4a0b460a1b540b1b4a0b690b49094609083a53240b1b4a0a3b898b3a3b2a0b140b1b4a0b310a1b8a8b1a0b180b140b1b251b051 box21995_14_gram52_run0_eq (box21995_14_gram52_run32_eq)

private def box21995_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram52_run32 0 0 0 5 (193216745072153) false).map Grid.toRows)
private def box21995_14_gram52_left : Option (Grid 12) := box21995_14_gram52_leftRows.map Grid.ofRows
private theorem box21995_14_gram52_left_eq : splitChild? row21995Orientation.signs box21995_14_gram52_run32 0 0 0 5 (193216745072153) false = box21995_14_gram52_left := by decide +kernel

private def box21995_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram52_run32 0 0 0 5 (193216745072153) true).map Grid.toRows)
private def box21995_14_gram52_right : Option (Grid 12) := box21995_14_gram52_rightRows.map Grid.ofRows
private theorem box21995_14_gram52_right_eq : splitChild? row21995Orientation.signs box21995_14_gram52_run32 0 0 0 5 (193216745072153) true = box21995_14_gram52_right := by decide +kernel

private def box21995_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram52_left.bind (run row21995Orientation.signs 22 0x81baa1b8a164a632a32161b0b690321081ba63b9a3b8a16490838053a632a2b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram53_run0 : Option (Grid 12) := box21995_14_gram53_run0Rows.map Grid.ofRows
private theorem box21995_14_gram53_run0_eq : (box21995_14_gram52_left.bind (run row21995Orientation.signs 22 0x81baa1b8a164a632a32161b0b690321081ba63b9a3b8a16490838053a632a2b1b351b251b051325021505310)) = box21995_14_gram53_run0 := by decide +kernel

private theorem box21995_14_gram53_run : box21995_14_gram52_left.bind (run row21995Orientation.signs 22 0x81baa1b8a164a632a32161b0b690321081ba63b9a3b8a16490838053a632a2b1b351b251b051325021505310) = box21995_14_gram53_run0 :=
  box21995_14_gram53_run0_eq

def box21995_14_gram53 : Tree 12 := .close 22 0x81baa1b8a164a632a32161b0b690321081ba63b9a3b8a16490838053a632a2b1b351b251b051325021505310
private theorem box21995_14_gram53_checked : box21995_14_gram53.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram53_run (by decide +kernel)

private def box21995_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram52_right.bind (run row21995Orientation.signs 32 0x81baa164a1938153a362a63285b1a2b1a9b091b061b0b690b640a640321081ba63b9a3b8a364a164a064b2a39083805363a2a632a2b1a0b140b1b3514351b251b05132502150b640a6405310))).map Grid.toRows)
private def box21995_14_gram54_run0 : Option (Grid 12) := box21995_14_gram54_run0Rows.map Grid.ofRows
private theorem box21995_14_gram54_run0_eq : (box21995_14_gram52_right.bind (run row21995Orientation.signs 32 0x81baa164a1938153a362a63285b1a2b1a9b091b061b0b690b640a640321081ba63b9a3b8a364a164a064b2a39083805363a2a632a2b1a0b140b1b3514351b251b05132502150b640a6405310)) = box21995_14_gram54_run0 := by decide +kernel

private def box21995_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram54_run0.bind (run row21995Orientation.signs 6 0x81baa164a1938153a362a632))).map Grid.toRows)
private def box21995_14_gram54_run32 : Option (Grid 12) := box21995_14_gram54_run32Rows.map Grid.ofRows
private theorem box21995_14_gram54_run32_eq : (box21995_14_gram54_run0.bind (run row21995Orientation.signs 6 0x81baa164a1938153a362a632)) = box21995_14_gram54_run32 := by decide +kernel

private theorem box21995_14_gram54_run : box21995_14_gram52_right.bind (run row21995Orientation.signs 38 0x81baa164a1938153a362a63285b1a2b1a9b091b061b0b690b640a640321081ba63b9a3b8a364a164a064b2a39083805363a2a632a2b1a0b140b1b3514351b251b05132502150b640a6405310) = box21995_14_gram54_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x81baa164a1938153a362a63285b1a2b1a9b091b061b0b690b640a640321081ba63b9a3b8a364a164a064b2a39083805363a2a632a2b1a0b140b1b3514351b251b05132502150b640a6405310 box21995_14_gram54_run0_eq (box21995_14_gram54_run32_eq)

def box21995_14_gram54 : Tree 12 := .close 38 0x81baa164a1938153a362a63285b1a2b1a9b091b061b0b690b640a640321081ba63b9a3b8a364a164a064b2a39083805363a2a632a2b1a0b140b1b3514351b251b05132502150b640a6405310
private theorem box21995_14_gram54_checked : box21995_14_gram54.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram54_run (by decide +kernel)

def box21995_14_gram52 : Tree 12 := .split 64 0x63b940b1b4a0b4909460b64040b1b4a0b4909460908398b154b140b194b091b061b0b4a0b690b4909460908398b140b194b091b0b4a0b4909460908398b140b1b4a0b490946040b194b091b0b4a0b460a1b540b1b4a0b690b49094609083a53240b1b4a0a3b898b3a3b2a0b140b1b4a0b310a1b8a8b1a0b180b140b1b251b051 0 5 (193216745072153) box21995_14_gram53 box21995_14_gram54
private theorem box21995_14_gram52_checked : box21995_14_gram52.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram52_run box21995_14_gram52_left_eq box21995_14_gram52_right_eq box21995_14_gram53_checked box21995_14_gram54_checked

private def box21995_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram51_right.bind (run row21995Orientation.signs 32 0x40b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b4608453b690908354b140b18451435143b0b4a084a798b374b154b1a0b140b1b4a0b720b310a1b87185a8b1a0b180b140b1b051))).map Grid.toRows)
private def box21995_14_gram55_run0 : Option (Grid 12) := box21995_14_gram55_run0Rows.map Grid.ofRows
private theorem box21995_14_gram55_run0_eq : (box21995_14_gram51_right.bind (run row21995Orientation.signs 32 0x40b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b4608453b690908354b140b18451435143b0b4a084a798b374b154b1a0b140b1b4a0b720b310a1b87185a8b1a0b180b140b1b051)) = box21995_14_gram55_run0 := by decide +kernel

private def box21995_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram55_run0.bind (run row21995Orientation.signs 8 0x40b1b4a0b46040b1b4a0b46040b1b4a0))).map Grid.toRows)
private def box21995_14_gram55_run32 : Option (Grid 12) := box21995_14_gram55_run32Rows.map Grid.ofRows
private theorem box21995_14_gram55_run32_eq : (box21995_14_gram55_run0.bind (run row21995Orientation.signs 8 0x40b1b4a0b46040b1b4a0b46040b1b4a0)) = box21995_14_gram55_run32 := by decide +kernel

private theorem box21995_14_gram55_run : box21995_14_gram51_right.bind (run row21995Orientation.signs 40 0x40b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b4608453b690908354b140b18451435143b0b4a084a798b374b154b1a0b140b1b4a0b720b310a1b87185a8b1a0b180b140b1b051) = box21995_14_gram55_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0x40b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b4608453b690908354b140b18451435143b0b4a084a798b374b154b1a0b140b1b4a0b720b310a1b87185a8b1a0b180b140b1b051 box21995_14_gram55_run0_eq (box21995_14_gram55_run32_eq)

private def box21995_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram55_run32 0 0 0 5 (193216745072153) false).map Grid.toRows)
private def box21995_14_gram55_left : Option (Grid 12) := box21995_14_gram55_leftRows.map Grid.ofRows
private theorem box21995_14_gram55_left_eq : splitChild? row21995Orientation.signs box21995_14_gram55_run32 0 0 0 5 (193216745072153) false = box21995_14_gram55_left := by decide +kernel

private def box21995_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram55_run32 0 0 0 5 (193216745072153) true).map Grid.toRows)
private def box21995_14_gram55_right : Option (Grid 12) := box21995_14_gram55_rightRows.map Grid.ofRows
private theorem box21995_14_gram55_right_eq : splitChild? row21995Orientation.signs box21995_14_gram55_run32 0 0 0 5 (193216745072153) true = box21995_14_gram55_right := by decide +kernel

private def box21995_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram55_left.bind (run row21995Orientation.signs 32 0xb26442a3a243a342a2b1b481438142814351a2318231b690b490946084ba81ba43b84296a1b4908354b140b1b48194b0b4a0b49094609840b64084baa3b898b3a0b392839083825384b140b194b0b4a0b4909460b3103210a3b898b390838053a0b140b1b351b251b05194b0b4a0b46021505310))).map Grid.toRows)
private def box21995_14_gram56_run0 : Option (Grid 12) := box21995_14_gram56_run0Rows.map Grid.ofRows
private theorem box21995_14_gram56_run0_eq : (box21995_14_gram55_left.bind (run row21995Orientation.signs 32 0xb26442a3a243a342a2b1b481438142814351a2318231b690b490946084ba81ba43b84296a1b4908354b140b1b48194b0b4a0b49094609840b64084baa3b898b3a0b392839083825384b140b194b0b4a0b4909460b3103210a3b898b390838053a0b140b1b351b251b05194b0b4a0b46021505310)) = box21995_14_gram56_run0 := by decide +kernel

private def box21995_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram56_run0.bind (run row21995Orientation.signs 26 0xb26442a3a243a342a2b1b481438142814351a2318231b690b490946084ba81ba43b84296a1b4908354b140b1b48194b0b4a0b490))).map Grid.toRows)
private def box21995_14_gram56_run32 : Option (Grid 12) := box21995_14_gram56_run32Rows.map Grid.ofRows
private theorem box21995_14_gram56_run32_eq : (box21995_14_gram56_run0.bind (run row21995Orientation.signs 26 0xb26442a3a243a342a2b1b481438142814351a2318231b690b490946084ba81ba43b84296a1b4908354b140b1b48194b0b4a0b490)) = box21995_14_gram56_run32 := by decide +kernel

private theorem box21995_14_gram56_run : box21995_14_gram55_left.bind (run row21995Orientation.signs 58 0xb26442a3a243a342a2b1b481438142814351a2318231b690b490946084ba81ba43b84296a1b4908354b140b1b48194b0b4a0b49094609840b64084baa3b898b3a0b392839083825384b140b194b0b4a0b4909460b3103210a3b898b390838053a0b140b1b351b251b05194b0b4a0b46021505310) = box21995_14_gram56_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0xb26442a3a243a342a2b1b481438142814351a2318231b690b490946084ba81ba43b84296a1b4908354b140b1b48194b0b4a0b49094609840b64084baa3b898b3a0b392839083825384b140b194b0b4a0b4909460b3103210a3b898b390838053a0b140b1b351b251b05194b0b4a0b46021505310 box21995_14_gram56_run0_eq (box21995_14_gram56_run32_eq)

def box21995_14_gram56 : Tree 12 := .close 58 0xb26442a3a243a342a2b1b481438142814351a2318231b690b490946084ba81ba43b84296a1b4908354b140b1b48194b0b4a0b49094609840b64084baa3b898b3a0b392839083825384b140b194b0b4a0b4909460b3103210a3b898b390838053a0b140b1b351b251b05194b0b4a0b46021505310
private theorem box21995_14_gram56_checked : box21995_14_gram56.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram56_run (by decide +kernel)

private def box21995_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram55_right.bind (run row21995Orientation.signs 32 0xb4a0b4909460b0a49083a04343a2a34240b1b481435194b0b4a0b49094604250984084baa3b8429698b3a2b3a0b392839083825384b154b140b194b0b4a0b4909460b3103210a3b898b390838053a0b140b1b351b251b05194b0b4a0b46021505310))).map Grid.toRows)
private def box21995_14_gram57_run0 : Option (Grid 12) := box21995_14_gram57_run0Rows.map Grid.ofRows
private theorem box21995_14_gram57_run0_eq : (box21995_14_gram55_right.bind (run row21995Orientation.signs 32 0xb4a0b4909460b0a49083a04343a2a34240b1b481435194b0b4a0b49094604250984084baa3b8429698b3a2b3a0b392839083825384b154b140b194b0b4a0b4909460b3103210a3b898b390838053a0b140b1b351b251b05194b0b4a0b46021505310)) = box21995_14_gram57_run0 := by decide +kernel

private def box21995_14_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram57_run0.bind (run row21995Orientation.signs 17 0xb4a0b4909460b0a49083a04343a2a34240b1b481435194b0b4a0b490946042509840))).map Grid.toRows)
private def box21995_14_gram57_run32 : Option (Grid 12) := box21995_14_gram57_run32Rows.map Grid.ofRows
private theorem box21995_14_gram57_run32_eq : (box21995_14_gram57_run0.bind (run row21995Orientation.signs 17 0xb4a0b4909460b0a49083a04343a2a34240b1b481435194b0b4a0b490946042509840)) = box21995_14_gram57_run32 := by decide +kernel

private theorem box21995_14_gram57_run : box21995_14_gram55_right.bind (run row21995Orientation.signs 49 0xb4a0b4909460b0a49083a04343a2a34240b1b481435194b0b4a0b49094604250984084baa3b8429698b3a2b3a0b392839083825384b154b140b194b0b4a0b4909460b3103210a3b898b390838053a0b140b1b351b251b05194b0b4a0b46021505310) = box21995_14_gram57_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0xb4a0b4909460b0a49083a04343a2a34240b1b481435194b0b4a0b49094604250984084baa3b8429698b3a2b3a0b392839083825384b154b140b194b0b4a0b4909460b3103210a3b898b390838053a0b140b1b351b251b05194b0b4a0b46021505310 box21995_14_gram57_run0_eq (box21995_14_gram57_run32_eq)

def box21995_14_gram57 : Tree 12 := .close 49 0xb4a0b4909460b0a49083a04343a2a34240b1b481435194b0b4a0b49094604250984084baa3b8429698b3a2b3a0b392839083825384b154b140b194b0b4a0b4909460b3103210a3b898b390838053a0b140b1b351b251b05194b0b4a0b46021505310
private theorem box21995_14_gram57_checked : box21995_14_gram57.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram57_run (by decide +kernel)

def box21995_14_gram55 : Tree 12 := .split 40 0x40b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b4608453b690908354b140b18451435143b0b4a084a798b374b154b1a0b140b1b4a0b720b310a1b87185a8b1a0b180b140b1b051 0 5 (193216745072153) box21995_14_gram56 box21995_14_gram57
private theorem box21995_14_gram55_checked : box21995_14_gram55.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram55_run box21995_14_gram55_left_eq box21995_14_gram55_right_eq box21995_14_gram56_checked box21995_14_gram57_checked

def box21995_14_gram51 : Tree 12 := .split 20 0xb4a0a0b1a1b5a532b46071203210a1b88053a8b2a3b2a0b27032a2b1b351b251b051325021505310 1 11 (66622918177497) box21995_14_gram52 box21995_14_gram55
private theorem box21995_14_gram51_checked : box21995_14_gram51.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram51_run box21995_14_gram51_left_eq box21995_14_gram51_right_eq box21995_14_gram52_checked box21995_14_gram55_checked

private def box21995_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram50_right.bind (run row21995Orientation.signs 32 0x40b1b4a03210a1b5b2a384932153a3b240b14351b251b4a094603210b2a32153a3b2a53254b140b143b0b4a03210b2a32153a3b240b1b4a040b1b4a0a0b1b460a3b8a1b598b3b2a3a3b2a0b2a532a2b1b251b690b3103210a3b8a1b8b2a321538053a8b2a3b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram58_run0 : Option (Grid 12) := box21995_14_gram58_run0Rows.map Grid.ofRows
private theorem box21995_14_gram58_run0_eq : (box21995_14_gram50_right.bind (run row21995Orientation.signs 32 0x40b1b4a03210a1b5b2a384932153a3b240b14351b251b4a094603210b2a32153a3b2a53254b140b143b0b4a03210b2a32153a3b240b1b4a040b1b4a0a0b1b460a3b8a1b598b3b2a3a3b2a0b2a532a2b1b251b690b3103210a3b8a1b8b2a321538053a8b2a3b2b351b251b051325021505310)) = box21995_14_gram58_run0 := by decide +kernel

private def box21995_14_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram58_run0.bind (run row21995Orientation.signs 25 0x40b1b4a03210a1b5b2a384932153a3b240b14351b251b4a094603210b2a32153a3b2a53254b140b143b0b4a03210b2a32153))).map Grid.toRows)
private def box21995_14_gram58_run32 : Option (Grid 12) := box21995_14_gram58_run32Rows.map Grid.ofRows
private theorem box21995_14_gram58_run32_eq : (box21995_14_gram58_run0.bind (run row21995Orientation.signs 25 0x40b1b4a03210a1b5b2a384932153a3b240b14351b251b4a094603210b2a32153a3b2a53254b140b143b0b4a03210b2a32153)) = box21995_14_gram58_run32 := by decide +kernel

private theorem box21995_14_gram58_run : box21995_14_gram50_right.bind (run row21995Orientation.signs 57 0x40b1b4a03210a1b5b2a384932153a3b240b14351b251b4a094603210b2a32153a3b2a53254b140b143b0b4a03210b2a32153a3b240b1b4a040b1b4a0a0b1b460a3b8a1b598b3b2a3a3b2a0b2a532a2b1b251b690b3103210a3b8a1b8b2a321538053a8b2a3b2b351b251b051325021505310) = box21995_14_gram58_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0x40b1b4a03210a1b5b2a384932153a3b240b14351b251b4a094603210b2a32153a3b2a53254b140b143b0b4a03210b2a32153a3b240b1b4a040b1b4a0a0b1b460a3b8a1b598b3b2a3a3b2a0b2a532a2b1b251b690b3103210a3b8a1b8b2a321538053a8b2a3b2b351b251b051325021505310 box21995_14_gram58_run0_eq (box21995_14_gram58_run32_eq)

private def box21995_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram58_run32 0 0 1 11 (66622918177497) false).map Grid.toRows)
private def box21995_14_gram58_left : Option (Grid 12) := box21995_14_gram58_leftRows.map Grid.ofRows
private theorem box21995_14_gram58_left_eq : splitChild? row21995Orientation.signs box21995_14_gram58_run32 0 0 1 11 (66622918177497) false = box21995_14_gram58_left := by decide +kernel

private def box21995_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram58_run32 0 0 1 11 (66622918177497) true).map Grid.toRows)
private def box21995_14_gram58_right : Option (Grid 12) := box21995_14_gram58_rightRows.map Grid.ofRows
private theorem box21995_14_gram58_right_eq : splitChild? row21995Orientation.signs box21995_14_gram58_run32 0 0 1 11 (66622918177497) true = box21995_14_gram58_right := by decide +kernel

private def box21995_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram58_left.bind (run row21995Orientation.signs 32 0x5210219691a461a4a16492a3a193a263916363a2a362a63291b061b094a0b6909460a940a640321063b992a621b561a4a064b2a39083a26363a2a63240b1b4a0a690b49094609840b640a640321084ba63b921b5b2a392a3a3b240b1b4a0b4909460b640908340b1b4a094a0b4909460a3b898b39083a2b1a0b140b1b4a0b310a1b8a1b598b3a0b180b140b1b351b251b051))).map Grid.toRows)
private def box21995_14_gram59_run0 : Option (Grid 12) := box21995_14_gram59_run0Rows.map Grid.ofRows
private theorem box21995_14_gram59_run0_eq : (box21995_14_gram58_left.bind (run row21995Orientation.signs 32 0x5210219691a461a4a16492a3a193a263916363a2a362a63291b061b094a0b6909460a940a640321063b992a621b561a4a064b2a39083a26363a2a63240b1b4a0a690b49094609840b640a640321084ba63b921b5b2a392a3a3b240b1b4a0b4909460b640908340b1b4a094a0b4909460a3b898b39083a2b1a0b140b1b4a0b310a1b8a1b598b3a0b180b140b1b351b251b051)) = box21995_14_gram59_run0 := by decide +kernel

private def box21995_14_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram59_run0.bind (run row21995Orientation.signs 32 0x5210219691a461a4a16492a3a193a263916363a2a362a63291b061b094a0b6909460a940a640321063b992a621b561a4a064b2a39083a26363a2a63240b1b4a0a690b49094609840b640a640321084ba63b9))).map Grid.toRows)
private def box21995_14_gram59_run32 : Option (Grid 12) := box21995_14_gram59_run32Rows.map Grid.ofRows
private theorem box21995_14_gram59_run32_eq : (box21995_14_gram59_run0.bind (run row21995Orientation.signs 32 0x5210219691a461a4a16492a3a193a263916363a2a362a63291b061b094a0b6909460a940a640321063b992a621b561a4a064b2a39083a26363a2a63240b1b4a0a690b49094609840b640a640321084ba63b9)) = box21995_14_gram59_run32 := by decide +kernel

private def box21995_14_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram59_run32.bind (run row21995Orientation.signs 9 0x5210219691a461a4a16492a3a193a2639163))).map Grid.toRows)
private def box21995_14_gram59_run64 : Option (Grid 12) := box21995_14_gram59_run64Rows.map Grid.ofRows
private theorem box21995_14_gram59_run64_eq : (box21995_14_gram59_run32.bind (run row21995Orientation.signs 9 0x5210219691a461a4a16492a3a193a2639163)) = box21995_14_gram59_run64 := by decide +kernel

private theorem box21995_14_gram59_run : box21995_14_gram58_left.bind (run row21995Orientation.signs 73 0x5210219691a461a4a16492a3a193a263916363a2a362a63291b061b094a0b6909460a940a640321063b992a621b561a4a064b2a39083a26363a2a63240b1b4a0a690b49094609840b640a640321084ba63b921b5b2a392a3a3b240b1b4a0b4909460b640908340b1b4a094a0b4909460a3b898b39083a2b1a0b140b1b4a0b310a1b8a1b598b3a0b180b140b1b351b251b051) = box21995_14_gram59_run64 :=
  run_from_eq row21995Orientation.signs 32 41 0x5210219691a461a4a16492a3a193a263916363a2a362a63291b061b094a0b6909460a940a640321063b992a621b561a4a064b2a39083a26363a2a63240b1b4a0a690b49094609840b640a640321084ba63b921b5b2a392a3a3b240b1b4a0b4909460b640908340b1b4a094a0b4909460a3b898b39083a2b1a0b140b1b4a0b310a1b8a1b598b3a0b180b140b1b351b251b051 box21995_14_gram59_run0_eq (run_from_eq row21995Orientation.signs 32 9 0x5210219691a461a4a16492a3a193a263916363a2a362a63291b061b094a0b6909460a940a640321063b992a621b561a4a064b2a39083a26363a2a63240b1b4a0a690b49094609840b640a640321084ba63b9 box21995_14_gram59_run32_eq (box21995_14_gram59_run64_eq))

def box21995_14_gram59 : Tree 12 := .close 73 0x5210219691a461a4a16492a3a193a263916363a2a362a63291b061b094a0b6909460a940a640321063b992a621b561a4a064b2a39083a26363a2a63240b1b4a0a690b49094609840b640a640321084ba63b921b5b2a392a3a3b240b1b4a0b4909460b640908340b1b4a094a0b4909460a3b898b39083a2b1a0b140b1b4a0b310a1b8a1b598b3a0b180b140b1b351b251b051
private theorem box21995_14_gram59_checked : box21995_14_gram59.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram59_run (by decide +kernel)

private def box21995_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram58_right.bind (run row21995Orientation.signs 32 0xb1848493819391839843b48143814351983191b0b4909460984084ba81baa1b8a1b481b49083914384b154b140b1b4814351b490946084ba43b880b4908384b154b140b1b48194a0b4909460984084ba908384b1a0b140b1b4a094a0b4909460984084baa1b4a0b140b1b4a094a0b4909460a1b5a0b39083a532a2b1a0b140b1b4a094a0b4909460a3b8a1b598b390838453a3b2a53254b1a2b1a0b140b184514351b4a0b310a1b8a1b598b3b2a3a3b2a53254b1a2b1a0b180b140b1b351b251b051b4a0))).map Grid.toRows)
private def box21995_14_gram60_run0 : Option (Grid 12) := box21995_14_gram60_run0Rows.map Grid.ofRows
private theorem box21995_14_gram60_run0_eq : (box21995_14_gram58_right.bind (run row21995Orientation.signs 32 0xb1848493819391839843b48143814351983191b0b4909460984084ba81baa1b8a1b481b49083914384b154b140b1b4814351b490946084ba43b880b4908384b154b140b1b48194a0b4909460984084ba908384b1a0b140b1b4a094a0b4909460984084baa1b4a0b140b1b4a094a0b4909460a1b5a0b39083a532a2b1a0b140b1b4a094a0b4909460a3b8a1b598b390838453a3b2a53254b1a2b1a0b140b184514351b4a0b310a1b8a1b598b3b2a3a3b2a53254b1a2b1a0b180b140b1b351b251b051b4a0)) = box21995_14_gram60_run0 := by decide +kernel

private def box21995_14_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram60_run0.bind (run row21995Orientation.signs 32 0xb1848493819391839843b48143814351983191b0b4909460984084ba81baa1b8a1b481b49083914384b154b140b1b4814351b490946084ba43b880b4908384b154b140b1b48194a0b4909460984084ba908384b1a0b140b1b4a094a0b4909460984084baa1b4a0b140b1b4a094a0b4909460a1b5a0b39083a532a2b1a0b140b1b4a094a0))).map Grid.toRows)
private def box21995_14_gram60_run32 : Option (Grid 12) := box21995_14_gram60_run32Rows.map Grid.ofRows
private theorem box21995_14_gram60_run32_eq : (box21995_14_gram60_run0.bind (run row21995Orientation.signs 32 0xb1848493819391839843b48143814351983191b0b4909460984084ba81baa1b8a1b481b49083914384b154b140b1b4814351b490946084ba43b880b4908384b154b140b1b48194a0b4909460984084ba908384b1a0b140b1b4a094a0b4909460984084baa1b4a0b140b1b4a094a0b4909460a1b5a0b39083a532a2b1a0b140b1b4a094a0)) = box21995_14_gram60_run32 := by decide +kernel

private def box21995_14_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram60_run32.bind (run row21995Orientation.signs 32 0xb1848493819391839843b48143814351983191b0b4909460984084ba81baa1b8a1b481b49083914384b154b140b1b4814351b490946084ba43b880b4908384b154b140b1))).map Grid.toRows)
private def box21995_14_gram60_run64 : Option (Grid 12) := box21995_14_gram60_run64Rows.map Grid.ofRows
private theorem box21995_14_gram60_run64_eq : (box21995_14_gram60_run32.bind (run row21995Orientation.signs 32 0xb1848493819391839843b48143814351983191b0b4909460984084ba81baa1b8a1b481b49083914384b154b140b1b4814351b490946084ba43b880b4908384b154b140b1)) = box21995_14_gram60_run64 := by decide +kernel

private def box21995_14_gram60_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram60_run64.bind (run row21995Orientation.signs 2 0xb1848493))).map Grid.toRows)
private def box21995_14_gram60_run96 : Option (Grid 12) := box21995_14_gram60_run96Rows.map Grid.ofRows
private theorem box21995_14_gram60_run96_eq : (box21995_14_gram60_run64.bind (run row21995Orientation.signs 2 0xb1848493)) = box21995_14_gram60_run96 := by decide +kernel

private theorem box21995_14_gram60_run : box21995_14_gram58_right.bind (run row21995Orientation.signs 98 0xb1848493819391839843b48143814351983191b0b4909460984084ba81baa1b8a1b481b49083914384b154b140b1b4814351b490946084ba43b880b4908384b154b140b1b48194a0b4909460984084ba908384b1a0b140b1b4a094a0b4909460984084baa1b4a0b140b1b4a094a0b4909460a1b5a0b39083a532a2b1a0b140b1b4a094a0b4909460a3b8a1b598b390838453a3b2a53254b1a2b1a0b140b184514351b4a0b310a1b8a1b598b3b2a3a3b2a53254b1a2b1a0b180b140b1b351b251b051b4a0) = box21995_14_gram60_run96 :=
  run_from_eq row21995Orientation.signs 32 66 0xb1848493819391839843b48143814351983191b0b4909460984084ba81baa1b8a1b481b49083914384b154b140b1b4814351b490946084ba43b880b4908384b154b140b1b48194a0b4909460984084ba908384b1a0b140b1b4a094a0b4909460984084baa1b4a0b140b1b4a094a0b4909460a1b5a0b39083a532a2b1a0b140b1b4a094a0b4909460a3b8a1b598b390838453a3b2a53254b1a2b1a0b140b184514351b4a0b310a1b8a1b598b3b2a3a3b2a53254b1a2b1a0b180b140b1b351b251b051b4a0 box21995_14_gram60_run0_eq (run_from_eq row21995Orientation.signs 32 34 0xb1848493819391839843b48143814351983191b0b4909460984084ba81baa1b8a1b481b49083914384b154b140b1b4814351b490946084ba43b880b4908384b154b140b1b48194a0b4909460984084ba908384b1a0b140b1b4a094a0b4909460984084baa1b4a0b140b1b4a094a0b4909460a1b5a0b39083a532a2b1a0b140b1b4a094a0 box21995_14_gram60_run32_eq (run_from_eq row21995Orientation.signs 32 2 0xb1848493819391839843b48143814351983191b0b4909460984084ba81baa1b8a1b481b49083914384b154b140b1b4814351b490946084ba43b880b4908384b154b140b1 box21995_14_gram60_run64_eq (box21995_14_gram60_run96_eq)))

def box21995_14_gram60 : Tree 12 := .close 98 0xb1848493819391839843b48143814351983191b0b4909460984084ba81baa1b8a1b481b49083914384b154b140b1b4814351b490946084ba43b880b4908384b154b140b1b48194a0b4909460984084ba908384b1a0b140b1b4a094a0b4909460984084baa1b4a0b140b1b4a094a0b4909460a1b5a0b39083a532a2b1a0b140b1b4a094a0b4909460a3b8a1b598b390838453a3b2a53254b1a2b1a0b140b184514351b4a0b310a1b8a1b598b3b2a3a3b2a53254b1a2b1a0b180b140b1b351b251b051b4a0
private theorem box21995_14_gram60_checked : box21995_14_gram60.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram60_run (by decide +kernel)

def box21995_14_gram58 : Tree 12 := .split 57 0x40b1b4a03210a1b5b2a384932153a3b240b14351b251b4a094603210b2a32153a3b2a53254b140b143b0b4a03210b2a32153a3b240b1b4a040b1b4a0a0b1b460a3b8a1b598b3b2a3a3b2a0b2a532a2b1b251b690b3103210a3b8a1b8b2a321538053a8b2a3b2b351b251b051325021505310 1 11 (66622918177497) box21995_14_gram59 box21995_14_gram60
private theorem box21995_14_gram58_checked : box21995_14_gram58.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram58_run box21995_14_gram58_left_eq box21995_14_gram58_right_eq box21995_14_gram59_checked box21995_14_gram60_checked

def box21995_14_gram50 : Tree 12 := .split 8 0xa3b8b690b310a8b2b351b251b051b310 0 5 (198587637295604) box21995_14_gram51 box21995_14_gram58
private theorem box21995_14_gram50_checked : box21995_14_gram50.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram50_run box21995_14_gram50_left_eq box21995_14_gram50_right_eq box21995_14_gram51_checked box21995_14_gram58_checked

def box21995_14_gram42 : Tree 12 := .split 5 0x73852153b05121505310 1 11 (61216553046242) box21995_14_gram43 box21995_14_gram50
theorem box21995_14_gram42_checked : box21995_14_gram42.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram42_run box21995_14_gram42_left_eq box21995_14_gram42_right_eq box21995_14_gram43_checked box21995_14_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
