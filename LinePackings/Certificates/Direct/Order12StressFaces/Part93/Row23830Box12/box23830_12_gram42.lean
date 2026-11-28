module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12.Bounds

/-! # Gram checks for row 23830 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram41_left.bind (run row23830Orientation.signs 4 0x2130321073852150))).map Grid.toRows)
private def box23830_12_gram42_run0 : Option (Grid 12) := box23830_12_gram42_run0Rows.map Grid.ofRows
private theorem box23830_12_gram42_run0_eq : (box23830_12_gram41_left.bind (run row23830Orientation.signs 4 0x2130321073852150)) = box23830_12_gram42_run0 := by decide +kernel

private theorem box23830_12_gram42_run : box23830_12_gram41_left.bind (run row23830Orientation.signs 4 0x2130321073852150) = box23830_12_gram42_run0 :=
  box23830_12_gram42_run0_eq

private def box23830_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram42_run0 0 0 1 11 (102827631686452) false).map Grid.toRows)
private def box23830_12_gram42_left : Option (Grid 12) := box23830_12_gram42_leftRows.map Grid.ofRows
private theorem box23830_12_gram42_left_eq : splitChild? row23830Orientation.signs box23830_12_gram42_run0 0 0 1 11 (102827631686452) false = box23830_12_gram42_left := by decide +kernel

private def box23830_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram42_run0 0 0 1 11 (102827631686452) true).map Grid.toRows)
private def box23830_12_gram42_right : Option (Grid 12) := box23830_12_gram42_rightRows.map Grid.ofRows
private theorem box23830_12_gram42_right_eq : splitChild? row23830Orientation.signs box23830_12_gram42_run0 0 0 1 11 (102827631686452) true = box23830_12_gram42_right := by decide +kernel

private def box23830_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram42_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_12_gram43_run0 : Option (Grid 12) := box23830_12_gram43_run0Rows.map Grid.ofRows
private theorem box23830_12_gram43_run0_eq : (box23830_12_gram42_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_12_gram43_run0 := by decide +kernel

private theorem box23830_12_gram43_run : box23830_12_gram42_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_12_gram43_run0 :=
  box23830_12_gram43_run0_eq

private def box23830_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram43_run0 0 0 0 5 (176368198323610) false).map Grid.toRows)
private def box23830_12_gram43_left : Option (Grid 12) := box23830_12_gram43_leftRows.map Grid.ofRows
private theorem box23830_12_gram43_left_eq : splitChild? row23830Orientation.signs box23830_12_gram43_run0 0 0 0 5 (176368198323610) false = box23830_12_gram43_left := by decide +kernel

private def box23830_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram43_run0 0 0 0 5 (176368198323610) true).map Grid.toRows)
private def box23830_12_gram43_right : Option (Grid 12) := box23830_12_gram43_rightRows.map Grid.ofRows
private theorem box23830_12_gram43_right_eq : splitChild? row23830Orientation.signs box23830_12_gram43_run0 0 0 0 5 (176368198323610) true = box23830_12_gram43_right := by decide +kernel

private def box23830_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram43_left.bind (run row23830Orientation.signs 14 0x213032102130321021303210a3944253a37270324351325021505310))).map Grid.toRows)
private def box23830_12_gram44_run0 : Option (Grid 12) := box23830_12_gram44_run0Rows.map Grid.ofRows
private theorem box23830_12_gram44_run0_eq : (box23830_12_gram43_left.bind (run row23830Orientation.signs 14 0x213032102130321021303210a3944253a37270324351325021505310)) = box23830_12_gram44_run0 := by decide +kernel

private theorem box23830_12_gram44_run : box23830_12_gram43_left.bind (run row23830Orientation.signs 14 0x213032102130321021303210a3944253a37270324351325021505310) = box23830_12_gram44_run0 :=
  box23830_12_gram44_run0_eq

private def box23830_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram44_run0 0 0 1 11 (97381955243452) false).map Grid.toRows)
private def box23830_12_gram44_left : Option (Grid 12) := box23830_12_gram44_leftRows.map Grid.ofRows
private theorem box23830_12_gram44_left_eq : splitChild? row23830Orientation.signs box23830_12_gram44_run0 0 0 1 11 (97381955243452) false = box23830_12_gram44_left := by decide +kernel

private def box23830_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram44_run0 0 0 1 11 (97381955243452) true).map Grid.toRows)
private def box23830_12_gram44_right : Option (Grid 12) := box23830_12_gram44_rightRows.map Grid.ofRows
private theorem box23830_12_gram44_right_eq : splitChild? row23830Orientation.signs box23830_12_gram44_run0 0 0 1 11 (97381955243452) true = box23830_12_gram44_right := by decide +kernel

private def box23830_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram44_left.bind (run row23830Orientation.signs 32 0x73857532738575327385753273857532738575327420738542537532432194b064b043107385425365b27532435142514051b690b210738585b154b1b251b051))).map Grid.toRows)
private def box23830_12_gram45_run0 : Option (Grid 12) := box23830_12_gram45_run0Rows.map Grid.ofRows
private theorem box23830_12_gram45_run0_eq : (box23830_12_gram44_left.bind (run row23830Orientation.signs 32 0x73857532738575327385753273857532738575327420738542537532432194b064b043107385425365b27532435142514051b690b210738585b154b1b251b051)) = box23830_12_gram45_run0 := by decide +kernel

private theorem box23830_12_gram45_run : box23830_12_gram44_left.bind (run row23830Orientation.signs 32 0x73857532738575327385753273857532738575327420738542537532432194b064b043107385425365b27532435142514051b690b210738585b154b1b251b051) = box23830_12_gram45_run0 :=
  box23830_12_gram45_run0_eq

private def box23830_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram45_run0 0 0 0 5 (170997806389438) false).map Grid.toRows)
private def box23830_12_gram45_left : Option (Grid 12) := box23830_12_gram45_leftRows.map Grid.ofRows
private theorem box23830_12_gram45_left_eq : splitChild? row23830Orientation.signs box23830_12_gram45_run0 0 0 0 5 (170997806389438) false = box23830_12_gram45_left := by decide +kernel

private def box23830_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram45_run0 0 0 0 5 (170997806389438) true).map Grid.toRows)
private def box23830_12_gram45_right : Option (Grid 12) := box23830_12_gram45_rightRows.map Grid.ofRows
private theorem box23830_12_gram45_right_eq : splitChild? row23830Orientation.signs box23830_12_gram45_run0 0 0 0 5 (170997806389438) true = box23830_12_gram45_right := by decide +kernel

private def box23830_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram45_left.bind (run row23830Orientation.signs 32 0xb690b64064a774a676a49043607276527532743243514251b05140514321502194b064b0b690213074205320321064a7738576a47053904365b260b27652753274324351b2514251b051405121505310))).map Grid.toRows)
private def box23830_12_gram46_run0 : Option (Grid 12) := box23830_12_gram46_run0Rows.map Grid.ofRows
private theorem box23830_12_gram46_run0_eq : (box23830_12_gram45_left.bind (run row23830Orientation.signs 32 0xb690b64064a774a676a49043607276527532743243514251b05140514321502194b064b0b690213074205320321064a7738576a47053904365b260b27652753274324351b2514251b051405121505310)) = box23830_12_gram46_run0 := by decide +kernel

private def box23830_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram46_run0.bind (run row23830Orientation.signs 8 0xb690b64064a774a676a4904360727652))).map Grid.toRows)
private def box23830_12_gram46_run32 : Option (Grid 12) := box23830_12_gram46_run32Rows.map Grid.ofRows
private theorem box23830_12_gram46_run32_eq : (box23830_12_gram46_run0.bind (run row23830Orientation.signs 8 0xb690b64064a774a676a4904360727652)) = box23830_12_gram46_run32 := by decide +kernel

private theorem box23830_12_gram46_run : box23830_12_gram45_left.bind (run row23830Orientation.signs 40 0xb690b64064a774a676a49043607276527532743243514251b05140514321502194b064b0b690213074205320321064a7738576a47053904365b260b27652753274324351b2514251b051405121505310) = box23830_12_gram46_run32 :=
  run_from_eq row23830Orientation.signs 32 8 0xb690b64064a774a676a49043607276527532743243514251b05140514321502194b064b0b690213074205320321064a7738576a47053904365b260b27652753274324351b2514251b051405121505310 box23830_12_gram46_run0_eq (box23830_12_gram46_run32_eq)

def box23830_12_gram46 : Tree 12 := .close 40 0xb690b64064a774a676a49043607276527532743243514251b05140514321502194b064b0b690213074205320321064a7738576a47053904365b260b27652753274324351b2514251b051405121505310
private theorem box23830_12_gram46_checked : box23830_12_gram46.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram46_run (by decide +kernel)

private def box23830_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram45_right.bind (run row23830Orientation.signs 32 0x76a47652753264b0b69064a774a6738576a4904365b2607276527532743285b1b25194b064b0b690213074203210738576a4425381537053904365b24351b251b051405121505310))).map Grid.toRows)
private def box23830_12_gram47_run0 : Option (Grid 12) := box23830_12_gram47_run0Rows.map Grid.ofRows
private theorem box23830_12_gram47_run0_eq : (box23830_12_gram45_right.bind (run row23830Orientation.signs 32 0x76a47652753264b0b69064a774a6738576a4904365b2607276527532743285b1b25194b064b0b690213074203210738576a4425381537053904365b24351b251b051405121505310)) = box23830_12_gram47_run0 := by decide +kernel

private def box23830_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram47_run0.bind (run row23830Orientation.signs 4 0x76a47652753264b0))).map Grid.toRows)
private def box23830_12_gram47_run32 : Option (Grid 12) := box23830_12_gram47_run32Rows.map Grid.ofRows
private theorem box23830_12_gram47_run32_eq : (box23830_12_gram47_run0.bind (run row23830Orientation.signs 4 0x76a47652753264b0)) = box23830_12_gram47_run32 := by decide +kernel

private theorem box23830_12_gram47_run : box23830_12_gram45_right.bind (run row23830Orientation.signs 36 0x76a47652753264b0b69064a774a6738576a4904365b2607276527532743285b1b25194b064b0b690213074203210738576a4425381537053904365b24351b251b051405121505310) = box23830_12_gram47_run32 :=
  run_from_eq row23830Orientation.signs 32 4 0x76a47652753264b0b69064a774a6738576a4904365b2607276527532743285b1b25194b064b0b690213074203210738576a4425381537053904365b24351b251b051405121505310 box23830_12_gram47_run0_eq (box23830_12_gram47_run32_eq)

def box23830_12_gram47 : Tree 12 := .close 36 0x76a47652753264b0b69064a774a6738576a4904365b2607276527532743285b1b25194b064b0b690213074203210738576a4425381537053904365b24351b251b051405121505310
private theorem box23830_12_gram47_checked : box23830_12_gram47.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram47_run (by decide +kernel)

def box23830_12_gram45 : Tree 12 := .split 32 0x73857532738575327385753273857532738575327420738542537532432194b064b043107385425365b27532435142514051b690b210738585b154b1b251b051 0 5 (170997806389438) box23830_12_gram46 box23830_12_gram47
private theorem box23830_12_gram45_checked : box23830_12_gram45.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram44_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram45_run box23830_12_gram45_left_eq box23830_12_gram45_right_eq box23830_12_gram46_checked box23830_12_gram47_checked

private def box23830_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram44_right.bind (run row23830Orientation.signs 32 0x60a4a094a964a043a072a342a3b064a0ba40a296a072a940a2967053a0727532a94092407385a243a372a072753294b064b043107385a243a3727532435142514051b321b6907385a24385b154b142b1b251b051))).map Grid.toRows)
private def box23830_12_gram48_run0 : Option (Grid 12) := box23830_12_gram48_run0Rows.map Grid.ofRows
private theorem box23830_12_gram48_run0_eq : (box23830_12_gram44_right.bind (run row23830Orientation.signs 32 0x60a4a094a964a043a072a342a3b064a0ba40a296a072a940a2967053a0727532a94092407385a243a372a072753294b064b043107385a243a3727532435142514051b321b6907385a24385b154b142b1b251b051)) = box23830_12_gram48_run0 := by decide +kernel

private def box23830_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram48_run0.bind (run row23830Orientation.signs 10 0x60a4a094a964a043a072a342a3b064a0ba40a296))).map Grid.toRows)
private def box23830_12_gram48_run32 : Option (Grid 12) := box23830_12_gram48_run32Rows.map Grid.ofRows
private theorem box23830_12_gram48_run32_eq : (box23830_12_gram48_run0.bind (run row23830Orientation.signs 10 0x60a4a094a964a043a072a342a3b064a0ba40a296)) = box23830_12_gram48_run32 := by decide +kernel

private theorem box23830_12_gram48_run : box23830_12_gram44_right.bind (run row23830Orientation.signs 42 0x60a4a094a964a043a072a342a3b064a0ba40a296a072a940a2967053a0727532a94092407385a243a372a072753294b064b043107385a243a3727532435142514051b321b6907385a24385b154b142b1b251b051) = box23830_12_gram48_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0x60a4a094a964a043a072a342a3b064a0ba40a296a072a940a2967053a0727532a94092407385a243a372a072753294b064b043107385a243a3727532435142514051b321b6907385a24385b154b142b1b251b051 box23830_12_gram48_run0_eq (box23830_12_gram48_run32_eq)

def box23830_12_gram48 : Tree 12 := .close 42 0x60a4a094a964a043a072a342a3b064a0ba40a296a072a940a2967053a0727532a94092407385a243a372a072753294b064b043107385a243a3727532435142514051b321b6907385a24385b154b142b1b251b051
private theorem box23830_12_gram48_checked : box23830_12_gram48.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram48_run (by decide +kernel)

def box23830_12_gram44 : Tree 12 := .split 14 0x213032102130321021303210a3944253a37270324351325021505310 1 11 (97381955243452) box23830_12_gram45 box23830_12_gram48
private theorem box23830_12_gram44_checked : box23830_12_gram44.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram43_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram44_run box23830_12_gram44_left_eq box23830_12_gram44_right_eq box23830_12_gram45_checked box23830_12_gram48_checked

private def box23830_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram43_right.bind (run row23830Orientation.signs 2 0x70325310))).map Grid.toRows)
private def box23830_12_gram49_run0 : Option (Grid 12) := box23830_12_gram49_run0Rows.map Grid.ofRows
private theorem box23830_12_gram49_run0_eq : (box23830_12_gram43_right.bind (run row23830Orientation.signs 2 0x70325310)) = box23830_12_gram49_run0 := by decide +kernel

private theorem box23830_12_gram49_run : box23830_12_gram43_right.bind (run row23830Orientation.signs 2 0x70325310) = box23830_12_gram49_run0 :=
  box23830_12_gram49_run0_eq

private def box23830_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram49_run0 0 0 1 11 (97381955243452) false).map Grid.toRows)
private def box23830_12_gram49_left : Option (Grid 12) := box23830_12_gram49_leftRows.map Grid.ofRows
private theorem box23830_12_gram49_left_eq : splitChild? row23830Orientation.signs box23830_12_gram49_run0 0 0 1 11 (97381955243452) false = box23830_12_gram49_left := by decide +kernel

private def box23830_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram49_run0 0 0 1 11 (97381955243452) true).map Grid.toRows)
private def box23830_12_gram49_right : Option (Grid 12) := box23830_12_gram49_rightRows.map Grid.ofRows
private theorem box23830_12_gram49_right_eq : splitChild? row23830Orientation.signs box23830_12_gram49_run0 0 0 1 11 (97381955243452) true = box23830_12_gram49_right := by decide +kernel

private def box23830_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram49_left.bind (run row23830Orientation.signs 25 0x74a676a474a676a474a676a4764264b0b6906490904394b074204253904394b032404253705390434351405194b054b1b051))).map Grid.toRows)
private def box23830_12_gram50_run0 : Option (Grid 12) := box23830_12_gram50_run0Rows.map Grid.ofRows
private theorem box23830_12_gram50_run0_eq : (box23830_12_gram49_left.bind (run row23830Orientation.signs 25 0x74a676a474a676a474a676a4764264b0b6906490904394b074204253904394b032404253705390434351405194b054b1b051)) = box23830_12_gram50_run0 := by decide +kernel

private theorem box23830_12_gram50_run : box23830_12_gram49_left.bind (run row23830Orientation.signs 25 0x74a676a474a676a474a676a4764264b0b6906490904394b074204253904394b032404253705390434351405194b054b1b051) = box23830_12_gram50_run0 :=
  box23830_12_gram50_run0_eq

private def box23830_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram50_run0 0 0 0 5 (181738590257781) false).map Grid.toRows)
private def box23830_12_gram50_left : Option (Grid 12) := box23830_12_gram50_leftRows.map Grid.ofRows
private theorem box23830_12_gram50_left_eq : splitChild? row23830Orientation.signs box23830_12_gram50_run0 0 0 0 5 (181738590257781) false = box23830_12_gram50_left := by decide +kernel

private def box23830_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram50_run0 0 0 0 5 (181738590257781) true).map Grid.toRows)
private def box23830_12_gram50_right : Option (Grid 12) := box23830_12_gram50_rightRows.map Grid.ofRows
private theorem box23830_12_gram50_right_eq : splitChild? row23830Orientation.signs box23830_12_gram50_run0 0 0 0 5 (181738590257781) true = box23830_12_gram50_right := by decide +kernel

private def box23830_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram50_left.bind (run row23830Orientation.signs 32 0x90649043604294b064b0b69064a774a676a4425390436072705276427532703294b064b0b6907420321074a6738576a442539043764243514251b0514051325021505310))).map Grid.toRows)
private def box23830_12_gram51_run0 : Option (Grid 12) := box23830_12_gram51_run0Rows.map Grid.ofRows
private theorem box23830_12_gram51_run0_eq : (box23830_12_gram50_left.bind (run row23830Orientation.signs 32 0x90649043604294b064b0b69064a774a676a4425390436072705276427532703294b064b0b6907420321074a6738576a442539043764243514251b0514051325021505310)) = box23830_12_gram51_run0 := by decide +kernel

private def box23830_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram51_run0.bind (run row23830Orientation.signs 2 0x90649043))).map Grid.toRows)
private def box23830_12_gram51_run32 : Option (Grid 12) := box23830_12_gram51_run32Rows.map Grid.ofRows
private theorem box23830_12_gram51_run32_eq : (box23830_12_gram51_run0.bind (run row23830Orientation.signs 2 0x90649043)) = box23830_12_gram51_run32 := by decide +kernel

private theorem box23830_12_gram51_run : box23830_12_gram50_left.bind (run row23830Orientation.signs 34 0x90649043604294b064b0b69064a774a676a4425390436072705276427532703294b064b0b6907420321074a6738576a442539043764243514251b0514051325021505310) = box23830_12_gram51_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0x90649043604294b064b0b69064a774a676a4425390436072705276427532703294b064b0b6907420321074a6738576a442539043764243514251b0514051325021505310 box23830_12_gram51_run0_eq (box23830_12_gram51_run32_eq)

def box23830_12_gram51 : Tree 12 := .close 34 0x90649043604294b064b0b69064a774a676a4425390436072705276427532703294b064b0b6907420321074a6738576a442539043764243514251b0514051325021505310
private theorem box23830_12_gram51_checked : box23830_12_gram51.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram51_run (by decide +kernel)

private def box23830_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram50_right.bind (run row23830Orientation.signs 16 0x9064604294b064a774a676a4764264b0b6907420425390434351b05140515310))).map Grid.toRows)
private def box23830_12_gram52_run0 : Option (Grid 12) := box23830_12_gram52_run0Rows.map Grid.ofRows
private theorem box23830_12_gram52_run0_eq : (box23830_12_gram50_right.bind (run row23830Orientation.signs 16 0x9064604294b064a774a676a4764264b0b6907420425390434351b05140515310)) = box23830_12_gram52_run0 := by decide +kernel

private theorem box23830_12_gram52_run : box23830_12_gram50_right.bind (run row23830Orientation.signs 16 0x9064604294b064a774a676a4764264b0b6907420425390434351b05140515310) = box23830_12_gram52_run0 :=
  box23830_12_gram52_run0_eq

def box23830_12_gram52 : Tree 12 := .close 16 0x9064604294b064a774a676a4764264b0b6907420425390434351b05140515310
private theorem box23830_12_gram52_checked : box23830_12_gram52.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram52_run (by decide +kernel)

def box23830_12_gram50 : Tree 12 := .split 25 0x74a676a474a676a474a676a4764264b0b6906490904394b074204253904394b032404253705390434351405194b054b1b051 0 5 (181738590257781) box23830_12_gram51 box23830_12_gram52
private theorem box23830_12_gram50_checked : box23830_12_gram50.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram50_run box23830_12_gram50_left_eq box23830_12_gram50_right_eq box23830_12_gram51_checked box23830_12_gram52_checked

private def box23830_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram49_right.bind (run row23830Orientation.signs 10 0xa243a37294b0a394425343514051738554b1b051))).map Grid.toRows)
private def box23830_12_gram53_run0 : Option (Grid 12) := box23830_12_gram53_run0Rows.map Grid.ofRows
private theorem box23830_12_gram53_run0_eq : (box23830_12_gram49_right.bind (run row23830Orientation.signs 10 0xa243a37294b0a394425343514051738554b1b051)) = box23830_12_gram53_run0 := by decide +kernel

private theorem box23830_12_gram53_run : box23830_12_gram49_right.bind (run row23830Orientation.signs 10 0xa243a37294b0a394425343514051738554b1b051) = box23830_12_gram53_run0 :=
  box23830_12_gram53_run0_eq

private def box23830_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram53_run0 0 0 0 5 (181738590257781) false).map Grid.toRows)
private def box23830_12_gram53_left : Option (Grid 12) := box23830_12_gram53_leftRows.map Grid.ofRows
private theorem box23830_12_gram53_left_eq : splitChild? row23830Orientation.signs box23830_12_gram53_run0 0 0 0 5 (181738590257781) false = box23830_12_gram53_left := by decide +kernel

private def box23830_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram53_run0 0 0 0 5 (181738590257781) true).map Grid.toRows)
private def box23830_12_gram53_right : Option (Grid 12) := box23830_12_gram53_rightRows.map Grid.ofRows
private theorem box23830_12_gram53_right_eq : splitChild? row23830Orientation.signs box23830_12_gram53_run0 0 0 0 5 (181738590257781) true = box23830_12_gram53_right := by decide +kernel

private def box23830_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram53_left.bind (run row23830Orientation.signs 32 0xa096a07676a460a4a094a964a072a94064a774a6a29676a4a2439043a372a072764294b064b0b6909240742042537053a2439043a37243514251b0514051325021505310))).map Grid.toRows)
private def box23830_12_gram54_run0 : Option (Grid 12) := box23830_12_gram54_run0Rows.map Grid.ofRows
private theorem box23830_12_gram54_run0_eq : (box23830_12_gram53_left.bind (run row23830Orientation.signs 32 0xa096a07676a460a4a094a964a072a94064a774a6a29676a4a2439043a372a072764294b064b0b6909240742042537053a2439043a37243514251b0514051325021505310)) = box23830_12_gram54_run0 := by decide +kernel

private def box23830_12_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram54_run0.bind (run row23830Orientation.signs 2 0xa096a076))).map Grid.toRows)
private def box23830_12_gram54_run32 : Option (Grid 12) := box23830_12_gram54_run32Rows.map Grid.ofRows
private theorem box23830_12_gram54_run32_eq : (box23830_12_gram54_run0.bind (run row23830Orientation.signs 2 0xa096a076)) = box23830_12_gram54_run32 := by decide +kernel

private theorem box23830_12_gram54_run : box23830_12_gram53_left.bind (run row23830Orientation.signs 34 0xa096a07676a460a4a094a964a072a94064a774a6a29676a4a2439043a372a072764294b064b0b6909240742042537053a2439043a37243514251b0514051325021505310) = box23830_12_gram54_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0xa096a07676a460a4a094a964a072a94064a774a6a29676a4a2439043a372a072764294b064b0b6909240742042537053a2439043a37243514251b0514051325021505310 box23830_12_gram54_run0_eq (box23830_12_gram54_run32_eq)

def box23830_12_gram54 : Tree 12 := .close 34 0xa096a07676a460a4a094a964a072a94064a774a6a29676a4a2439043a372a072764294b064b0b6909240742042537053a2439043a37243514251b0514051325021505310
private theorem box23830_12_gram54_checked : box23830_12_gram54.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram53_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram54_run (by decide +kernel)

private def box23830_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram53_right.bind (run row23830Orientation.signs 32 0x60a4a0946094a9649043a07294b064b0b69064a774a6a29676a4a2439043a372764294b064b0b690924074203210738542537053a2439043a37243514251b0514051325021505310))).map Grid.toRows)
private def box23830_12_gram55_run0 : Option (Grid 12) := box23830_12_gram55_run0Rows.map Grid.ofRows
private theorem box23830_12_gram55_run0_eq : (box23830_12_gram53_right.bind (run row23830Orientation.signs 32 0x60a4a0946094a9649043a07294b064b0b69064a774a6a29676a4a2439043a372764294b064b0b690924074203210738542537053a2439043a37243514251b0514051325021505310)) = box23830_12_gram55_run0 := by decide +kernel

private def box23830_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram55_run0.bind (run row23830Orientation.signs 4 0x60a4a0946094a964))).map Grid.toRows)
private def box23830_12_gram55_run32 : Option (Grid 12) := box23830_12_gram55_run32Rows.map Grid.ofRows
private theorem box23830_12_gram55_run32_eq : (box23830_12_gram55_run0.bind (run row23830Orientation.signs 4 0x60a4a0946094a964)) = box23830_12_gram55_run32 := by decide +kernel

private theorem box23830_12_gram55_run : box23830_12_gram53_right.bind (run row23830Orientation.signs 36 0x60a4a0946094a9649043a07294b064b0b69064a774a6a29676a4a2439043a372764294b064b0b690924074203210738542537053a2439043a37243514251b0514051325021505310) = box23830_12_gram55_run32 :=
  run_from_eq row23830Orientation.signs 32 4 0x60a4a0946094a9649043a07294b064b0b69064a774a6a29676a4a2439043a372764294b064b0b690924074203210738542537053a2439043a37243514251b0514051325021505310 box23830_12_gram55_run0_eq (box23830_12_gram55_run32_eq)

def box23830_12_gram55 : Tree 12 := .close 36 0x60a4a0946094a9649043a07294b064b0b69064a774a6a29676a4a2439043a372764294b064b0b690924074203210738542537053a2439043a37243514251b0514051325021505310
private theorem box23830_12_gram55_checked : box23830_12_gram55.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram55_run (by decide +kernel)

def box23830_12_gram53 : Tree 12 := .split 10 0xa243a37294b0a394425343514051738554b1b051 0 5 (181738590257781) box23830_12_gram54 box23830_12_gram55
private theorem box23830_12_gram53_checked : box23830_12_gram53.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram53_run box23830_12_gram53_left_eq box23830_12_gram53_right_eq box23830_12_gram54_checked box23830_12_gram55_checked

def box23830_12_gram49 : Tree 12 := .split 2 0x70325310 1 11 (97381955243452) box23830_12_gram50 box23830_12_gram53
private theorem box23830_12_gram49_checked : box23830_12_gram49.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram43_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram49_run box23830_12_gram49_left_eq box23830_12_gram49_right_eq box23830_12_gram50_checked box23830_12_gram53_checked

def box23830_12_gram43 : Tree 12 := .split 1 0x54b1 0 5 (176368198323610) box23830_12_gram44 box23830_12_gram49
private theorem box23830_12_gram43_checked : box23830_12_gram43.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram42_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram43_run box23830_12_gram43_left_eq box23830_12_gram43_right_eq box23830_12_gram44_checked box23830_12_gram49_checked

private def box23830_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram42_right.bind (run row23830Orientation.signs 2 0xa39454b1))).map Grid.toRows)
private def box23830_12_gram56_run0 : Option (Grid 12) := box23830_12_gram56_run0Rows.map Grid.ofRows
private theorem box23830_12_gram56_run0_eq : (box23830_12_gram42_right.bind (run row23830Orientation.signs 2 0xa39454b1)) = box23830_12_gram56_run0 := by decide +kernel

private theorem box23830_12_gram56_run : box23830_12_gram42_right.bind (run row23830Orientation.signs 2 0xa39454b1) = box23830_12_gram56_run0 :=
  box23830_12_gram56_run0_eq

private def box23830_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram56_run0 0 0 0 5 (176368198323610) false).map Grid.toRows)
private def box23830_12_gram56_left : Option (Grid 12) := box23830_12_gram56_leftRows.map Grid.ofRows
private theorem box23830_12_gram56_left_eq : splitChild? row23830Orientation.signs box23830_12_gram56_run0 0 0 0 5 (176368198323610) false = box23830_12_gram56_left := by decide +kernel

private def box23830_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram56_run0 0 0 0 5 (176368198323610) true).map Grid.toRows)
private def box23830_12_gram56_right : Option (Grid 12) := box23830_12_gram56_rightRows.map Grid.ofRows
private theorem box23830_12_gram56_right_eq : splitChild? row23830Orientation.signs box23830_12_gram56_run0 0 0 0 5 (176368198323610) true = box23830_12_gram56_right := by decide +kernel

private def box23830_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram56_left.bind (run row23830Orientation.signs 32 0x94a6a940a072a296a243a372a94032107385a243a372a07275324251924021303210a243a372425121303210a243a372425194b064b0b690213032107385a394a243a372703243514251b0514051325021505310))).map Grid.toRows)
private def box23830_12_gram57_run0 : Option (Grid 12) := box23830_12_gram57_run0Rows.map Grid.ofRows
private theorem box23830_12_gram57_run0_eq : (box23830_12_gram56_left.bind (run row23830Orientation.signs 32 0x94a6a940a072a296a243a372a94032107385a243a372a07275324251924021303210a243a372425121303210a243a372425194b064b0b690213032107385a394a243a372703243514251b0514051325021505310)) = box23830_12_gram57_run0 := by decide +kernel

private def box23830_12_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram57_run0.bind (run row23830Orientation.signs 10 0x94a6a940a072a296a243a372a94032107385a243))).map Grid.toRows)
private def box23830_12_gram57_run32 : Option (Grid 12) := box23830_12_gram57_run32Rows.map Grid.ofRows
private theorem box23830_12_gram57_run32_eq : (box23830_12_gram57_run0.bind (run row23830Orientation.signs 10 0x94a6a940a072a296a243a372a94032107385a243)) = box23830_12_gram57_run32 := by decide +kernel

private theorem box23830_12_gram57_run : box23830_12_gram56_left.bind (run row23830Orientation.signs 42 0x94a6a940a072a296a243a372a94032107385a243a372a07275324251924021303210a243a372425121303210a243a372425194b064b0b690213032107385a394a243a372703243514251b0514051325021505310) = box23830_12_gram57_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0x94a6a940a072a296a243a372a94032107385a243a372a07275324251924021303210a243a372425121303210a243a372425194b064b0b690213032107385a394a243a372703243514251b0514051325021505310 box23830_12_gram57_run0_eq (box23830_12_gram57_run32_eq)

def box23830_12_gram57 : Tree 12 := .close 42 0x94a6a940a072a296a243a372a94032107385a243a372a07275324251924021303210a243a372425121303210a243a372425194b064b0b690213032107385a394a243a372703243514251b0514051325021505310
private theorem box23830_12_gram57_checked : box23830_12_gram57.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram56_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram57_run (by decide +kernel)

private def box23830_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram56_right.bind (run row23830Orientation.signs 17 0xa3723210a243a372213032104253a243a37270322130321073854253435121505310))).map Grid.toRows)
private def box23830_12_gram58_run0 : Option (Grid 12) := box23830_12_gram58_run0Rows.map Grid.ofRows
private theorem box23830_12_gram58_run0_eq : (box23830_12_gram56_right.bind (run row23830Orientation.signs 17 0xa3723210a243a372213032104253a243a37270322130321073854253435121505310)) = box23830_12_gram58_run0 := by decide +kernel

private theorem box23830_12_gram58_run : box23830_12_gram56_right.bind (run row23830Orientation.signs 17 0xa3723210a243a372213032104253a243a37270322130321073854253435121505310) = box23830_12_gram58_run0 :=
  box23830_12_gram58_run0_eq

private def box23830_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram58_run0 0 0 1 11 (108273308129452) false).map Grid.toRows)
private def box23830_12_gram58_left : Option (Grid 12) := box23830_12_gram58_leftRows.map Grid.ofRows
private theorem box23830_12_gram58_left_eq : splitChild? row23830Orientation.signs box23830_12_gram58_run0 0 0 1 11 (108273308129452) false = box23830_12_gram58_left := by decide +kernel

private def box23830_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram58_run0 0 0 1 11 (108273308129452) true).map Grid.toRows)
private def box23830_12_gram58_right : Option (Grid 12) := box23830_12_gram58_rightRows.map Grid.ofRows
private theorem box23830_12_gram58_right_eq : splitChild? row23830Orientation.signs box23830_12_gram58_run0 0 0 1 11 (108273308129452) true = box23830_12_gram58_right := by decide +kernel

private def box23830_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram58_left.bind (run row23830Orientation.signs 23 0x94a6a940a072a296a940a072a296a940a072a243a3729240a243a37294b064b04253a24343514051b69054b1b051))).map Grid.toRows)
private def box23830_12_gram59_run0 : Option (Grid 12) := box23830_12_gram59_run0Rows.map Grid.ofRows
private theorem box23830_12_gram59_run0_eq : (box23830_12_gram58_left.bind (run row23830Orientation.signs 23 0x94a6a940a072a296a940a072a296a940a072a243a3729240a243a37294b064b04253a24343514051b69054b1b051)) = box23830_12_gram59_run0 := by decide +kernel

private theorem box23830_12_gram59_run : box23830_12_gram58_left.bind (run row23830Orientation.signs 23 0x94a6a940a072a296a940a072a296a940a072a243a3729240a243a37294b064b04253a24343514051b69054b1b051) = box23830_12_gram59_run0 :=
  box23830_12_gram59_run0_eq

def box23830_12_gram59 : Tree 12 := .close 23 0x94a6a940a072a296a940a072a296a940a072a243a3729240a243a37294b064b04253a24343514051b69054b1b051
private theorem box23830_12_gram59_checked : box23830_12_gram59.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram58_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram59_run (by decide +kernel)

private def box23830_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram58_right.bind (run row23830Orientation.signs 32 0xa394a964a342a3b064a0649094a642a6a296a243a372a072a0b1ba40a940a296a1b4a072ba40a9409240a243a372a07294b064b04253a243904343514051b690425354b1b351b051))).map Grid.toRows)
private def box23830_12_gram60_run0 : Option (Grid 12) := box23830_12_gram60_run0Rows.map Grid.ofRows
private theorem box23830_12_gram60_run0_eq : (box23830_12_gram58_right.bind (run row23830Orientation.signs 32 0xa394a964a342a3b064a0649094a642a6a296a243a372a072a0b1ba40a940a296a1b4a072ba40a9409240a243a372a07294b064b04253a243904343514051b690425354b1b351b051)) = box23830_12_gram60_run0 := by decide +kernel

private def box23830_12_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram60_run0.bind (run row23830Orientation.signs 4 0xa394a964a342a3b0))).map Grid.toRows)
private def box23830_12_gram60_run32 : Option (Grid 12) := box23830_12_gram60_run32Rows.map Grid.ofRows
private theorem box23830_12_gram60_run32_eq : (box23830_12_gram60_run0.bind (run row23830Orientation.signs 4 0xa394a964a342a3b0)) = box23830_12_gram60_run32 := by decide +kernel

private theorem box23830_12_gram60_run : box23830_12_gram58_right.bind (run row23830Orientation.signs 36 0xa394a964a342a3b064a0649094a642a6a296a243a372a072a0b1ba40a940a296a1b4a072ba40a9409240a243a372a07294b064b04253a243904343514051b690425354b1b351b051) = box23830_12_gram60_run32 :=
  run_from_eq row23830Orientation.signs 32 4 0xa394a964a342a3b064a0649094a642a6a296a243a372a072a0b1ba40a940a296a1b4a072ba40a9409240a243a372a07294b064b04253a243904343514051b690425354b1b351b051 box23830_12_gram60_run0_eq (box23830_12_gram60_run32_eq)

def box23830_12_gram60 : Tree 12 := .close 36 0xa394a964a342a3b064a0649094a642a6a296a243a372a072a0b1ba40a940a296a1b4a072ba40a9409240a243a372a07294b064b04253a243904343514051b690425354b1b351b051
private theorem box23830_12_gram60_checked : box23830_12_gram60.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram58_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram60_run (by decide +kernel)

def box23830_12_gram58 : Tree 12 := .split 17 0xa3723210a243a372213032104253a243a37270322130321073854253435121505310 1 11 (108273308129452) box23830_12_gram59 box23830_12_gram60
private theorem box23830_12_gram58_checked : box23830_12_gram58.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram56_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram58_run box23830_12_gram58_left_eq box23830_12_gram58_right_eq box23830_12_gram59_checked box23830_12_gram60_checked

def box23830_12_gram56 : Tree 12 := .split 2 0xa39454b1 0 5 (176368198323610) box23830_12_gram57 box23830_12_gram58
private theorem box23830_12_gram56_checked : box23830_12_gram56.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram42_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram56_run box23830_12_gram56_left_eq box23830_12_gram56_right_eq box23830_12_gram57_checked box23830_12_gram58_checked

def box23830_12_gram42 : Tree 12 := .split 4 0x2130321073852150 1 11 (102827631686452) box23830_12_gram43 box23830_12_gram56
theorem box23830_12_gram42_checked : box23830_12_gram42.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram42_run box23830_12_gram42_left_eq box23830_12_gram42_right_eq box23830_12_gram43_checked box23830_12_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
