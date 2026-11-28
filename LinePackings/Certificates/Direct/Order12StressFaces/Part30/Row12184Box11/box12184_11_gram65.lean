module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box11.Bounds

/-! # Gram checks for row 12184 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram64_left.bind (run row12184Orientation.signs 1 0x6370))).map Grid.toRows)
private def box12184_11_gram65_run0 : Option (Grid 12) := box12184_11_gram65_run0Rows.map Grid.ofRows
private theorem box12184_11_gram65_run0_eq : (box12184_11_gram64_left.bind (run row12184Orientation.signs 1 0x6370)) = box12184_11_gram65_run0 := by decide +kernel

private theorem box12184_11_gram65_run : box12184_11_gram64_left.bind (run row12184Orientation.signs 1 0x6370) = box12184_11_gram65_run0 :=
  box12184_11_gram65_run0_eq

private def box12184_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram65_run0 0 0 0 5 (185380471069630) false).map Grid.toRows)
private def box12184_11_gram65_left : Option (Grid 12) := box12184_11_gram65_leftRows.map Grid.ofRows
private theorem box12184_11_gram65_left_eq : splitChild? row12184Orientation.signs box12184_11_gram65_run0 0 0 0 5 (185380471069630) false = box12184_11_gram65_left := by decide +kernel

private def box12184_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram65_run0 0 0 0 5 (185380471069630) true).map Grid.toRows)
private def box12184_11_gram65_right : Option (Grid 12) := box12184_11_gram65_rightRows.map Grid.ofRows
private theorem box12184_11_gram65_right_eq : splitChild? row12184Orientation.signs box12184_11_gram65_run0 0 0 0 5 (185380471069630) true = box12184_11_gram65_right := by decide +kernel

private def box12184_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram65_left.bind (run row12184Orientation.signs 1 0xa052))).map Grid.toRows)
private def box12184_11_gram66_run0 : Option (Grid 12) := box12184_11_gram66_run0Rows.map Grid.ofRows
private theorem box12184_11_gram66_run0_eq : (box12184_11_gram65_left.bind (run row12184Orientation.signs 1 0xa052)) = box12184_11_gram66_run0 := by decide +kernel

private theorem box12184_11_gram66_run : box12184_11_gram65_left.bind (run row12184Orientation.signs 1 0xa052) = box12184_11_gram66_run0 :=
  box12184_11_gram66_run0_eq

private def box12184_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram66_run0 0 0 0 7 (140359362723837) false).map Grid.toRows)
private def box12184_11_gram66_left : Option (Grid 12) := box12184_11_gram66_leftRows.map Grid.ofRows
private theorem box12184_11_gram66_left_eq : splitChild? row12184Orientation.signs box12184_11_gram66_run0 0 0 0 7 (140359362723837) false = box12184_11_gram66_left := by decide +kernel

private def box12184_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram66_run0 0 0 0 7 (140359362723837) true).map Grid.toRows)
private def box12184_11_gram66_right : Option (Grid 12) := box12184_11_gram66_rightRows.map Grid.ofRows
private theorem box12184_11_gram66_right_eq : splitChild? row12184Orientation.signs box12184_11_gram66_run0 0 0 0 7 (140359362723837) true = box12184_11_gram66_right := by decide +kernel

private def box12184_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram66_left.bind (run row12184Orientation.signs 6 0x61205120b0a5a07521707130))).map Grid.toRows)
private def box12184_11_gram67_run0 : Option (Grid 12) := box12184_11_gram67_run0Rows.map Grid.ofRows
private theorem box12184_11_gram67_run0_eq : (box12184_11_gram66_left.bind (run row12184Orientation.signs 6 0x61205120b0a5a07521707130)) = box12184_11_gram67_run0 := by decide +kernel

private theorem box12184_11_gram67_run : box12184_11_gram66_left.bind (run row12184Orientation.signs 6 0x61205120b0a5a07521707130) = box12184_11_gram67_run0 :=
  box12184_11_gram67_run0_eq

private def box12184_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram67_run0 0 0 0 5 (173960149593592) false).map Grid.toRows)
private def box12184_11_gram67_left : Option (Grid 12) := box12184_11_gram67_leftRows.map Grid.ofRows
private theorem box12184_11_gram67_left_eq : splitChild? row12184Orientation.signs box12184_11_gram67_run0 0 0 0 5 (173960149593592) false = box12184_11_gram67_left := by decide +kernel

private def box12184_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram67_run0 0 0 0 5 (173960149593592) true).map Grid.toRows)
private def box12184_11_gram67_right : Option (Grid 12) := box12184_11_gram67_rightRows.map Grid.ofRows
private theorem box12184_11_gram67_right_eq : splitChild? row12184Orientation.signs box12184_11_gram67_run0 0 0 0 5 (173960149593592) true = box12184_11_gram67_right := by decide +kernel

private def box12184_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram67_left.bind (run row12184Orientation.signs 32 0x637561b460b461a46052653240b1a6b064b051b7a6756375b1836052653240b140a16370a3b7a1b7b3756375b175b1838173b0736052653287b032a0b3706370a25053b7b3a5b075a07553703270517072505310))).map Grid.toRows)
private def box12184_11_gram68_run0 : Option (Grid 12) := box12184_11_gram68_run0Rows.map Grid.ofRows
private theorem box12184_11_gram68_run0_eq : (box12184_11_gram67_left.bind (run row12184Orientation.signs 32 0x637561b460b461a46052653240b1a6b064b051b7a6756375b1836052653240b140a16370a3b7a1b7b3756375b175b1838173b0736052653287b032a0b3706370a25053b7b3a5b075a07553703270517072505310)) = box12184_11_gram68_run0 := by decide +kernel

private def box12184_11_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram68_run0.bind (run row12184Orientation.signs 10 0x637561b460b461a46052653240b1a6b064b051b7))).map Grid.toRows)
private def box12184_11_gram68_run32 : Option (Grid 12) := box12184_11_gram68_run32Rows.map Grid.ofRows
private theorem box12184_11_gram68_run32_eq : (box12184_11_gram68_run0.bind (run row12184Orientation.signs 10 0x637561b460b461a46052653240b1a6b064b051b7)) = box12184_11_gram68_run32 := by decide +kernel

private theorem box12184_11_gram68_run : box12184_11_gram67_left.bind (run row12184Orientation.signs 42 0x637561b460b461a46052653240b1a6b064b051b7a6756375b1836052653240b140a16370a3b7a1b7b3756375b175b1838173b0736052653287b032a0b3706370a25053b7b3a5b075a07553703270517072505310) = box12184_11_gram68_run32 :=
  run_from_eq row12184Orientation.signs 32 10 0x637561b460b461a46052653240b1a6b064b051b7a6756375b1836052653240b140a16370a3b7a1b7b3756375b175b1838173b0736052653287b032a0b3706370a25053b7b3a5b075a07553703270517072505310 box12184_11_gram68_run0_eq (box12184_11_gram68_run32_eq)

private def box12184_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram68_run32 0 0 0 7 (129640982098035) false).map Grid.toRows)
private def box12184_11_gram68_left : Option (Grid 12) := box12184_11_gram68_leftRows.map Grid.ofRows
private theorem box12184_11_gram68_left_eq : splitChild? row12184Orientation.signs box12184_11_gram68_run32 0 0 0 7 (129640982098035) false = box12184_11_gram68_left := by decide +kernel

private def box12184_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram68_run32 0 0 0 7 (129640982098035) true).map Grid.toRows)
private def box12184_11_gram68_right : Option (Grid 12) := box12184_11_gram68_rightRows.map Grid.ofRows
private theorem box12184_11_gram68_right_eq : splitChild? row12184Orientation.signs box12184_11_gram68_run32 0 0 0 7 (129640982098035) true = box12184_11_gram68_right := by decide +kernel

private def box12184_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram68_left.bind (run row12184Orientation.signs 24 0x217661a4725164b02170a1b751b7b6a7a675b075b073a653607265717261725165216370537061705170217072507130))).map Grid.toRows)
private def box12184_11_gram69_run0 : Option (Grid 12) := box12184_11_gram69_run0Rows.map Grid.ofRows
private theorem box12184_11_gram69_run0_eq : (box12184_11_gram68_left.bind (run row12184Orientation.signs 24 0x217661a4725164b02170a1b751b7b6a7a675b075b073a653607265717261725165216370537061705170217072507130)) = box12184_11_gram69_run0 := by decide +kernel

private theorem box12184_11_gram69_run : box12184_11_gram68_left.bind (run row12184Orientation.signs 24 0x217661a4725164b02170a1b751b7b6a7a675b075b073a653607265717261725165216370537061705170217072507130) = box12184_11_gram69_run0 :=
  box12184_11_gram69_run0_eq

def box12184_11_gram69 : Tree 12 := .close 24 0x217661a4725164b02170a1b751b7b6a7a675b075b073a653607265717261725165216370537061705170217072507130
private theorem box12184_11_gram69_checked : box12184_11_gram69.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram68_left = true :=
  Tree.checkToFrom_close_eq box12184_11_gram69_run (by decide +kernel)

private def box12184_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram68_right.bind (run row12184Orientation.signs 26 0x217661a46498a1b786a78496a675653287b0a6b086b084b064b032a06375b075a075b07380736532637053703270217072507130))).map Grid.toRows)
private def box12184_11_gram70_run0 : Option (Grid 12) := box12184_11_gram70_run0Rows.map Grid.ofRows
private theorem box12184_11_gram70_run0_eq : (box12184_11_gram68_right.bind (run row12184Orientation.signs 26 0x217661a46498a1b786a78496a675653287b0a6b086b084b064b032a06375b075a075b07380736532637053703270217072507130)) = box12184_11_gram70_run0 := by decide +kernel

private theorem box12184_11_gram70_run : box12184_11_gram68_right.bind (run row12184Orientation.signs 26 0x217661a46498a1b786a78496a675653287b0a6b086b084b064b032a06375b075a075b07380736532637053703270217072507130) = box12184_11_gram70_run0 :=
  box12184_11_gram70_run0_eq

def box12184_11_gram70 : Tree 12 := .close 26 0x217661a46498a1b786a78496a675653287b0a6b086b084b064b032a06375b075a075b07380736532637053703270217072507130
private theorem box12184_11_gram70_checked : box12184_11_gram70.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram68_right = true :=
  Tree.checkToFrom_close_eq box12184_11_gram70_run (by decide +kernel)

def box12184_11_gram68 : Tree 12 := .split 42 0x637561b460b461a46052653240b1a6b064b051b7a6756375b1836052653240b140a16370a3b7a1b7b3756375b175b1838173b0736052653287b032a0b3706370a25053b7b3a5b075a07553703270517072505310 0 7 (129640982098035) box12184_11_gram69 box12184_11_gram70
private theorem box12184_11_gram68_checked : box12184_11_gram68.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram67_left = true :=
  Tree.checkToFrom_split_eq box12184_11_gram68_run box12184_11_gram68_left_eq box12184_11_gram68_right_eq box12184_11_gram69_checked box12184_11_gram70_checked

private def box12184_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram67_right.bind (run row12184Orientation.signs 32 0x86b0b1836052653240b140a16370a1b7b3756375b175b1836052b370817053b7b3a5807387b032a053705170652051205310b075a07560752170a25072505120))).map Grid.toRows)
private def box12184_11_gram71_run0 : Option (Grid 12) := box12184_11_gram71_run0Rows.map Grid.ofRows
private theorem box12184_11_gram71_run0_eq : (box12184_11_gram67_right.bind (run row12184Orientation.signs 32 0x86b0b1836052653240b140a16370a1b7b3756375b175b1836052b370817053b7b3a5807387b032a053705170652051205310b075a07560752170a25072505120)) = box12184_11_gram71_run0 := by decide +kernel

private theorem box12184_11_gram71_run : box12184_11_gram67_right.bind (run row12184Orientation.signs 32 0x86b0b1836052653240b140a16370a1b7b3756375b175b1836052b370817053b7b3a5807387b032a053705170652051205310b075a07560752170a25072505120) = box12184_11_gram71_run0 :=
  box12184_11_gram71_run0_eq

private def box12184_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram71_run0 0 0 0 7 (129640982098035) false).map Grid.toRows)
private def box12184_11_gram71_left : Option (Grid 12) := box12184_11_gram71_leftRows.map Grid.ofRows
private theorem box12184_11_gram71_left_eq : splitChild? row12184Orientation.signs box12184_11_gram71_run0 0 0 0 7 (129640982098035) false = box12184_11_gram71_left := by decide +kernel

private def box12184_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram71_run0 0 0 0 7 (129640982098035) true).map Grid.toRows)
private def box12184_11_gram71_right : Option (Grid 12) := box12184_11_gram71_rightRows.map Grid.ofRows
private theorem box12184_11_gram71_right_eq : splitChild? row12184Orientation.signs box12184_11_gram71_run0 0 0 0 7 (129640982098035) true = box12184_11_gram71_right := by decide +kernel

private def box12184_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram71_left.bind (run row12184Orientation.signs 32 0x716561a46572726164b021706498b6a78496a67561a460727261652186b084b064b06170217086b9b6a740b6b986a67561a4605240a160717261652186b064b0617086b9a1b7b6a7b986a67561b461a4b18380736052653240a187b0a6b064b06370a1b7a675b3756375b175b075a0756052653240b16370537032705170217072507130))).map Grid.toRows)
private def box12184_11_gram72_run0 : Option (Grid 12) := box12184_11_gram72_run0Rows.map Grid.ofRows
private theorem box12184_11_gram72_run0_eq : (box12184_11_gram71_left.bind (run row12184Orientation.signs 32 0x716561a46572726164b021706498b6a78496a67561a460727261652186b084b064b06170217086b9b6a740b6b986a67561a4605240a160717261652186b064b0617086b9a1b7b6a7b986a67561b461a4b18380736052653240a187b0a6b064b06370a1b7a675b3756375b175b075a0756052653240b16370537032705170217072507130)) = box12184_11_gram72_run0 := by decide +kernel

private def box12184_11_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram72_run0.bind (run row12184Orientation.signs 32 0x716561a46572726164b021706498b6a78496a67561a460727261652186b084b064b06170217086b9b6a740b6b986a67561a4605240a160717261652186b064b0617086b9))).map Grid.toRows)
private def box12184_11_gram72_run32 : Option (Grid 12) := box12184_11_gram72_run32Rows.map Grid.ofRows
private theorem box12184_11_gram72_run32_eq : (box12184_11_gram72_run0.bind (run row12184Orientation.signs 32 0x716561a46572726164b021706498b6a78496a67561a460727261652186b084b064b06170217086b9b6a740b6b986a67561a4605240a160717261652186b064b0617086b9)) = box12184_11_gram72_run32 := by decide +kernel

private def box12184_11_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram72_run32.bind (run row12184Orientation.signs 2 0x716561a4))).map Grid.toRows)
private def box12184_11_gram72_run64 : Option (Grid 12) := box12184_11_gram72_run64Rows.map Grid.ofRows
private theorem box12184_11_gram72_run64_eq : (box12184_11_gram72_run32.bind (run row12184Orientation.signs 2 0x716561a4)) = box12184_11_gram72_run64 := by decide +kernel

private theorem box12184_11_gram72_run : box12184_11_gram71_left.bind (run row12184Orientation.signs 66 0x716561a46572726164b021706498b6a78496a67561a460727261652186b084b064b06170217086b9b6a740b6b986a67561a4605240a160717261652186b064b0617086b9a1b7b6a7b986a67561b461a4b18380736052653240a187b0a6b064b06370a1b7a675b3756375b175b075a0756052653240b16370537032705170217072507130) = box12184_11_gram72_run64 :=
  run_from_eq row12184Orientation.signs 32 34 0x716561a46572726164b021706498b6a78496a67561a460727261652186b084b064b06170217086b9b6a740b6b986a67561a4605240a160717261652186b064b0617086b9a1b7b6a7b986a67561b461a4b18380736052653240a187b0a6b064b06370a1b7a675b3756375b175b075a0756052653240b16370537032705170217072507130 box12184_11_gram72_run0_eq (run_from_eq row12184Orientation.signs 32 2 0x716561a46572726164b021706498b6a78496a67561a460727261652186b084b064b06170217086b9b6a740b6b986a67561a4605240a160717261652186b064b0617086b9 box12184_11_gram72_run32_eq (box12184_11_gram72_run64_eq))

def box12184_11_gram72 : Tree 12 := .close 66 0x716561a46572726164b021706498b6a78496a67561a460727261652186b084b064b06170217086b9b6a740b6b986a67561a4605240a160717261652186b064b0617086b9a1b7b6a7b986a67561b461a4b18380736052653240a187b0a6b064b06370a1b7a675b3756375b175b075a0756052653240b16370537032705170217072507130
private theorem box12184_11_gram72_checked : box12184_11_gram72.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram71_left = true :=
  Tree.checkToFrom_close_eq box12184_11_gram72_run (by decide +kernel)

private def box12184_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram71_right.bind (run row12184Orientation.signs 32 0xa64164b061706498a1b7849661a48694b1646052653286b064b084a06498b6a740b68496a67563756052653240a1a8b086b064b084a06370617086b9a1b7b6a740b6b986b675a675637580736052653240a1a8b087b0a6b086b064b06370b17086b9a1b7b9866375b175b075a07560756052653263703270517072507130))).map Grid.toRows)
private def box12184_11_gram73_run0 : Option (Grid 12) := box12184_11_gram73_run0Rows.map Grid.ofRows
private theorem box12184_11_gram73_run0_eq : (box12184_11_gram71_right.bind (run row12184Orientation.signs 32 0xa64164b061706498a1b7849661a48694b1646052653286b064b084a06498b6a740b68496a67563756052653240a1a8b086b064b084a06370617086b9a1b7b6a740b6b986b675a675637580736052653240a1a8b087b0a6b086b064b06370b17086b9a1b7b9866375b175b075a07560756052653263703270517072507130)) = box12184_11_gram73_run0 := by decide +kernel

private def box12184_11_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram73_run0.bind (run row12184Orientation.signs 31 0xa64164b061706498a1b7849661a48694b1646052653286b064b084a06498b6a740b68496a67563756052653240a1a8b086b064b084a06370617086b9a1b7))).map Grid.toRows)
private def box12184_11_gram73_run32 : Option (Grid 12) := box12184_11_gram73_run32Rows.map Grid.ofRows
private theorem box12184_11_gram73_run32_eq : (box12184_11_gram73_run0.bind (run row12184Orientation.signs 31 0xa64164b061706498a1b7849661a48694b1646052653286b064b084a06498b6a740b68496a67563756052653240a1a8b086b064b084a06370617086b9a1b7)) = box12184_11_gram73_run32 := by decide +kernel

private theorem box12184_11_gram73_run : box12184_11_gram71_right.bind (run row12184Orientation.signs 63 0xa64164b061706498a1b7849661a48694b1646052653286b064b084a06498b6a740b68496a67563756052653240a1a8b086b064b084a06370617086b9a1b7b6a740b6b986b675a675637580736052653240a1a8b087b0a6b086b064b06370b17086b9a1b7b9866375b175b075a07560756052653263703270517072507130) = box12184_11_gram73_run32 :=
  run_from_eq row12184Orientation.signs 32 31 0xa64164b061706498a1b7849661a48694b1646052653286b064b084a06498b6a740b68496a67563756052653240a1a8b086b064b084a06370617086b9a1b7b6a740b6b986b675a675637580736052653240a1a8b087b0a6b086b064b06370b17086b9a1b7b9866375b175b075a07560756052653263703270517072507130 box12184_11_gram73_run0_eq (box12184_11_gram73_run32_eq)

def box12184_11_gram73 : Tree 12 := .close 63 0xa64164b061706498a1b7849661a48694b1646052653286b064b084a06498b6a740b68496a67563756052653240a1a8b086b064b084a06370617086b9a1b7b6a740b6b986b675a675637580736052653240a1a8b087b0a6b086b064b06370b17086b9a1b7b9866375b175b075a07560756052653263703270517072507130
private theorem box12184_11_gram73_checked : box12184_11_gram73.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram71_right = true :=
  Tree.checkToFrom_close_eq box12184_11_gram73_run (by decide +kernel)

def box12184_11_gram71 : Tree 12 := .split 32 0x86b0b1836052653240b140a16370a1b7b3756375b175b1836052b370817053b7b3a5807387b032a053705170652051205310b075a07560752170a25072505120 0 7 (129640982098035) box12184_11_gram72 box12184_11_gram73
private theorem box12184_11_gram71_checked : box12184_11_gram71.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram67_right = true :=
  Tree.checkToFrom_split_eq box12184_11_gram71_run box12184_11_gram71_left_eq box12184_11_gram71_right_eq box12184_11_gram72_checked box12184_11_gram73_checked

def box12184_11_gram67 : Tree 12 := .split 6 0x61205120b0a5a07521707130 0 5 (173960149593592) box12184_11_gram68 box12184_11_gram71
private theorem box12184_11_gram67_checked : box12184_11_gram67.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram66_left = true :=
  Tree.checkToFrom_split_eq box12184_11_gram67_run box12184_11_gram67_left_eq box12184_11_gram67_right_eq box12184_11_gram68_checked box12184_11_gram71_checked

private def box12184_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram66_right.bind (run row12184Orientation.signs 9 0x6370617061306375a0756075605265707130))).map Grid.toRows)
private def box12184_11_gram74_run0 : Option (Grid 12) := box12184_11_gram74_run0Rows.map Grid.ofRows
private theorem box12184_11_gram74_run0_eq : (box12184_11_gram66_right.bind (run row12184Orientation.signs 9 0x6370617061306375a0756075605265707130)) = box12184_11_gram74_run0 := by decide +kernel

private theorem box12184_11_gram74_run : box12184_11_gram66_right.bind (run row12184Orientation.signs 9 0x6370617061306375a0756075605265707130) = box12184_11_gram74_run0 :=
  box12184_11_gram74_run0_eq

private def box12184_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram74_run0 0 0 0 5 (173960149593592) false).map Grid.toRows)
private def box12184_11_gram74_left : Option (Grid 12) := box12184_11_gram74_leftRows.map Grid.ofRows
private theorem box12184_11_gram74_left_eq : splitChild? row12184Orientation.signs box12184_11_gram74_run0 0 0 0 5 (173960149593592) false = box12184_11_gram74_left := by decide +kernel

private def box12184_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram74_run0 0 0 0 5 (173960149593592) true).map Grid.toRows)
private def box12184_11_gram74_right : Option (Grid 12) := box12184_11_gram74_rightRows.map Grid.ofRows
private theorem box12184_11_gram74_right_eq : splitChild? row12184Orientation.signs box12184_11_gram74_run0 0 0 0 5 (173960149593592) true = box12184_11_gram74_right := by decide +kernel

private def box12184_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram74_left.bind (run row12184Orientation.signs 32 0x64b086b9b6a7b986a675637587b3b173b0736052653240a1a8b086b032a0a250a13086b9a3b7b6a7b986a675b3756375b075b073a6b086b0b3a5b0a5b075a075a0526052653232a053705360a250))).map Grid.toRows)
private def box12184_11_gram75_run0 : Option (Grid 12) := box12184_11_gram75_run0Rows.map Grid.ofRows
private theorem box12184_11_gram75_run0_eq : (box12184_11_gram74_left.bind (run row12184Orientation.signs 32 0x64b086b9b6a7b986a675637587b3b173b0736052653240a1a8b086b032a0a250a13086b9a3b7b6a7b986a675b3756375b075b073a6b086b0b3a5b0a5b075a075a0526052653232a053705360a250)) = box12184_11_gram75_run0 := by decide +kernel

private def box12184_11_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram75_run0.bind (run row12184Orientation.signs 7 0x64b086b9b6a7b986a675637587b3))).map Grid.toRows)
private def box12184_11_gram75_run32 : Option (Grid 12) := box12184_11_gram75_run32Rows.map Grid.ofRows
private theorem box12184_11_gram75_run32_eq : (box12184_11_gram75_run0.bind (run row12184Orientation.signs 7 0x64b086b9b6a7b986a675637587b3)) = box12184_11_gram75_run32 := by decide +kernel

private theorem box12184_11_gram75_run : box12184_11_gram74_left.bind (run row12184Orientation.signs 39 0x64b086b9b6a7b986a675637587b3b173b0736052653240a1a8b086b032a0a250a13086b9a3b7b6a7b986a675b3756375b075b073a6b086b0b3a5b0a5b075a075a0526052653232a053705360a250) = box12184_11_gram75_run32 :=
  run_from_eq row12184Orientation.signs 32 7 0x64b086b9b6a7b986a675637587b3b173b0736052653240a1a8b086b032a0a250a13086b9a3b7b6a7b986a675b3756375b075b073a6b086b0b3a5b0a5b075a075a0526052653232a053705360a250 box12184_11_gram75_run0_eq (box12184_11_gram75_run32_eq)

private def box12184_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram75_run32 0 0 0 7 (151077743349639) false).map Grid.toRows)
private def box12184_11_gram75_left : Option (Grid 12) := box12184_11_gram75_leftRows.map Grid.ofRows
private theorem box12184_11_gram75_left_eq : splitChild? row12184Orientation.signs box12184_11_gram75_run32 0 0 0 7 (151077743349639) false = box12184_11_gram75_left := by decide +kernel

private def box12184_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram75_run32 0 0 0 7 (151077743349639) true).map Grid.toRows)
private def box12184_11_gram75_right : Option (Grid 12) := box12184_11_gram75_rightRows.map Grid.ofRows
private theorem box12184_11_gram75_right_eq : splitChild? row12184Orientation.signs box12184_11_gram75_run32 0 0 0 7 (151077743349639) true = box12184_11_gram75_right := by decide +kernel

private def box12184_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram75_left.bind (run row12184Orientation.signs 32 0x64988496869486b064b0b4a084a06498b6a740b68496a67580736052653240b1a8b087b086b084b064b032a0b170b6a740b6a6756375b075a075b0738073a2536052653240b187b0637053703270b17072507130))).map Grid.toRows)
private def box12184_11_gram76_run0 : Option (Grid 12) := box12184_11_gram76_run0Rows.map Grid.ofRows
private theorem box12184_11_gram76_run0_eq : (box12184_11_gram75_left.bind (run row12184Orientation.signs 32 0x64988496869486b064b0b4a084a06498b6a740b68496a67580736052653240b1a8b087b086b084b064b032a0b170b6a740b6a6756375b075a075b0738073a2536052653240b187b0637053703270b17072507130)) = box12184_11_gram76_run0 := by decide +kernel

private def box12184_11_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram76_run0.bind (run row12184Orientation.signs 10 0x64988496869486b064b0b4a084a06498b6a740b6))).map Grid.toRows)
private def box12184_11_gram76_run32 : Option (Grid 12) := box12184_11_gram76_run32Rows.map Grid.ofRows
private theorem box12184_11_gram76_run32_eq : (box12184_11_gram76_run0.bind (run row12184Orientation.signs 10 0x64988496869486b064b0b4a084a06498b6a740b6)) = box12184_11_gram76_run32 := by decide +kernel

private theorem box12184_11_gram76_run : box12184_11_gram75_left.bind (run row12184Orientation.signs 42 0x64988496869486b064b0b4a084a06498b6a740b68496a67580736052653240b1a8b087b086b084b064b032a0b170b6a740b6a6756375b075a075b0738073a2536052653240b187b0637053703270b17072507130) = box12184_11_gram76_run32 :=
  run_from_eq row12184Orientation.signs 32 10 0x64988496869486b064b0b4a084a06498b6a740b68496a67580736052653240b1a8b087b086b084b064b032a0b170b6a740b6a6756375b075a075b0738073a2536052653240b187b0637053703270b17072507130 box12184_11_gram76_run0_eq (box12184_11_gram76_run32_eq)

def box12184_11_gram76 : Tree 12 := .close 42 0x64988496869486b064b0b4a084a06498b6a740b68496a67580736052653240b1a8b087b086b084b064b032a0b170b6a740b6a6756375b075a075b0738073a2536052653240b187b0637053703270b17072507130
private theorem box12184_11_gram76_checked : box12184_11_gram76.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram75_left = true :=
  Tree.checkToFrom_close_eq box12184_11_gram76_run (by decide +kernel)

private def box12184_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram75_right.bind (run row12184Orientation.signs 32 0xa16464b0b4a06170a1306498a1b7b6a740b68496a67561a4a0526052653240b186b064b0b4a084a032a06370b170b6a740b6a675b075a07560756052653264b140b163703270b17072507130))).map Grid.toRows)
private def box12184_11_gram77_run0 : Option (Grid 12) := box12184_11_gram77_run0Rows.map Grid.ofRows
private theorem box12184_11_gram77_run0_eq : (box12184_11_gram75_right.bind (run row12184Orientation.signs 32 0xa16464b0b4a06170a1306498a1b7b6a740b68496a67561a4a0526052653240b186b064b0b4a084a032a06370b170b6a740b6a675b075a07560756052653264b140b163703270b17072507130)) = box12184_11_gram77_run0 := by decide +kernel

private def box12184_11_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram77_run0.bind (run row12184Orientation.signs 6 0xa16464b0b4a06170a1306498))).map Grid.toRows)
private def box12184_11_gram77_run32 : Option (Grid 12) := box12184_11_gram77_run32Rows.map Grid.ofRows
private theorem box12184_11_gram77_run32_eq : (box12184_11_gram77_run0.bind (run row12184Orientation.signs 6 0xa16464b0b4a06170a1306498)) = box12184_11_gram77_run32 := by decide +kernel

private theorem box12184_11_gram77_run : box12184_11_gram75_right.bind (run row12184Orientation.signs 38 0xa16464b0b4a06170a1306498a1b7b6a740b68496a67561a4a0526052653240b186b064b0b4a084a032a06370b170b6a740b6a675b075a07560756052653264b140b163703270b17072507130) = box12184_11_gram77_run32 :=
  run_from_eq row12184Orientation.signs 32 6 0xa16464b0b4a06170a1306498a1b7b6a740b68496a67561a4a0526052653240b186b064b0b4a084a032a06370b170b6a740b6a675b075a07560756052653264b140b163703270b17072507130 box12184_11_gram77_run0_eq (box12184_11_gram77_run32_eq)

def box12184_11_gram77 : Tree 12 := .close 38 0xa16464b0b4a06170a1306498a1b7b6a740b68496a67561a4a0526052653240b186b064b0b4a084a032a06370b170b6a740b6a675b075a07560756052653264b140b163703270b17072507130
private theorem box12184_11_gram77_checked : box12184_11_gram77.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram75_right = true :=
  Tree.checkToFrom_close_eq box12184_11_gram77_run (by decide +kernel)

def box12184_11_gram75 : Tree 12 := .split 39 0x64b086b9b6a7b986a675637587b3b173b0736052653240a1a8b086b032a0a250a13086b9a3b7b6a7b986a675b3756375b075b073a6b086b0b3a5b0a5b075a075a0526052653232a053705360a250 0 7 (151077743349639) box12184_11_gram76 box12184_11_gram77
private theorem box12184_11_gram75_checked : box12184_11_gram75.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram74_left = true :=
  Tree.checkToFrom_split_eq box12184_11_gram75_run box12184_11_gram75_left_eq box12184_11_gram75_right_eq box12184_11_gram76_checked box12184_11_gram77_checked

private def box12184_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram74_right.bind (run row12184Orientation.signs 32 0x973191b0b9809710931091b690b6b17591a461a490a4b1a240a164b051a0b980a9802170a130613072baa3b7b6a790b6b0a5a675b375a052605240a1a8b0b98063705360a250a1306520a3b7b6a790b6b986b2a5b0a5a675b37563759062a052605286b05360a2506520b6a792b6b675a6756375b3a2a0526052a6b0b2a0a25065205310b176b2a5b0a5b075a0756075a052605232a05170a2506520))).map Grid.toRows)
private def box12184_11_gram78_run0 : Option (Grid 12) := box12184_11_gram78_run0Rows.map Grid.ofRows
private theorem box12184_11_gram78_run0_eq : (box12184_11_gram74_right.bind (run row12184Orientation.signs 32 0x973191b0b9809710931091b690b6b17591a461a490a4b1a240a164b051a0b980a9802170a130613072baa3b7b6a790b6b0a5a675b375a052605240a1a8b0b98063705360a250a1306520a3b7b6a790b6b986b2a5b0a5a675b37563759062a052605286b05360a2506520b6a792b6b675a6756375b3a2a0526052a6b0b2a0a25065205310b176b2a5b0a5b075a0756075a052605232a05170a2506520)) = box12184_11_gram78_run0 := by decide +kernel

private def box12184_11_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram78_run0.bind (run row12184Orientation.signs 32 0x973191b0b9809710931091b690b6b17591a461a490a4b1a240a164b051a0b980a9802170a130613072baa3b7b6a790b6b0a5a675b375a052605240a1a8b0b98063705360a250a1306520a3b7b6a790b6b986b2a5b0a5a675b3756375))).map Grid.toRows)
private def box12184_11_gram78_run32 : Option (Grid 12) := box12184_11_gram78_run32Rows.map Grid.ofRows
private theorem box12184_11_gram78_run32_eq : (box12184_11_gram78_run0.bind (run row12184Orientation.signs 32 0x973191b0b9809710931091b690b6b17591a461a490a4b1a240a164b051a0b980a9802170a130613072baa3b7b6a790b6b0a5a675b375a052605240a1a8b0b98063705360a250a1306520a3b7b6a790b6b986b2a5b0a5a675b3756375)) = box12184_11_gram78_run32 := by decide +kernel

private def box12184_11_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram78_run32.bind (run row12184Orientation.signs 14 0x973191b0b9809710931091b690b6b17591a461a490a4b1a240a164b0))).map Grid.toRows)
private def box12184_11_gram78_run64 : Option (Grid 12) := box12184_11_gram78_run64Rows.map Grid.ofRows
private theorem box12184_11_gram78_run64_eq : (box12184_11_gram78_run32.bind (run row12184Orientation.signs 14 0x973191b0b9809710931091b690b6b17591a461a490a4b1a240a164b0)) = box12184_11_gram78_run64 := by decide +kernel

private theorem box12184_11_gram78_run : box12184_11_gram74_right.bind (run row12184Orientation.signs 78 0x973191b0b9809710931091b690b6b17591a461a490a4b1a240a164b051a0b980a9802170a130613072baa3b7b6a790b6b0a5a675b375a052605240a1a8b0b98063705360a250a1306520a3b7b6a790b6b986b2a5b0a5a675b37563759062a052605286b05360a2506520b6a792b6b675a6756375b3a2a0526052a6b0b2a0a25065205310b176b2a5b0a5b075a0756075a052605232a05170a2506520) = box12184_11_gram78_run64 :=
  run_from_eq row12184Orientation.signs 32 46 0x973191b0b9809710931091b690b6b17591a461a490a4b1a240a164b051a0b980a9802170a130613072baa3b7b6a790b6b0a5a675b375a052605240a1a8b0b98063705360a250a1306520a3b7b6a790b6b986b2a5b0a5a675b37563759062a052605286b05360a2506520b6a792b6b675a6756375b3a2a0526052a6b0b2a0a25065205310b176b2a5b0a5b075a0756075a052605232a05170a2506520 box12184_11_gram78_run0_eq (run_from_eq row12184Orientation.signs 32 14 0x973191b0b9809710931091b690b6b17591a461a490a4b1a240a164b051a0b980a9802170a130613072baa3b7b6a790b6b0a5a675b375a052605240a1a8b0b98063705360a250a1306520a3b7b6a790b6b986b2a5b0a5a675b3756375 box12184_11_gram78_run32_eq (box12184_11_gram78_run64_eq))

def box12184_11_gram78 : Tree 12 := .close 78 0x973191b0b9809710931091b690b6b17591a461a490a4b1a240a164b051a0b980a9802170a130613072baa3b7b6a790b6b0a5a675b375a052605240a1a8b0b98063705360a250a1306520a3b7b6a790b6b986b2a5b0a5a675b37563759062a052605286b05360a2506520b6a792b6b675a6756375b3a2a0526052a6b0b2a0a25065205310b176b2a5b0a5b075a0756075a052605232a05170a2506520
private theorem box12184_11_gram78_checked : box12184_11_gram78.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram74_right = true :=
  Tree.checkToFrom_close_eq box12184_11_gram78_run (by decide +kernel)

def box12184_11_gram74 : Tree 12 := .split 9 0x6370617061306375a0756075605265707130 0 5 (173960149593592) box12184_11_gram75 box12184_11_gram78
private theorem box12184_11_gram74_checked : box12184_11_gram74.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram66_right = true :=
  Tree.checkToFrom_split_eq box12184_11_gram74_run box12184_11_gram74_left_eq box12184_11_gram74_right_eq box12184_11_gram75_checked box12184_11_gram78_checked

def box12184_11_gram66 : Tree 12 := .split 1 0xa052 0 7 (140359362723837) box12184_11_gram67 box12184_11_gram74
private theorem box12184_11_gram66_checked : box12184_11_gram66.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram65_left = true :=
  Tree.checkToFrom_split_eq box12184_11_gram66_run box12184_11_gram66_left_eq box12184_11_gram66_right_eq box12184_11_gram67_checked box12184_11_gram74_checked

private def box12184_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram65_right.bind (run row12184Orientation.signs 21 0xa0526052a25065206375a05260526520605265206052a250613065205310a0756075a052605265705120))).map Grid.toRows)
private def box12184_11_gram79_run0 : Option (Grid 12) := box12184_11_gram79_run0Rows.map Grid.ofRows
private theorem box12184_11_gram79_run0_eq : (box12184_11_gram65_right.bind (run row12184Orientation.signs 21 0xa0526052a25065206375a05260526520605265206052a250613065205310a0756075a052605265705120)) = box12184_11_gram79_run0 := by decide +kernel

private theorem box12184_11_gram79_run : box12184_11_gram65_right.bind (run row12184Orientation.signs 21 0xa0526052a25065206375a05260526520605265206052a250613065205310a0756075a052605265705120) = box12184_11_gram79_run0 :=
  box12184_11_gram79_run0_eq

private def box12184_11_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram79_run0 0 0 0 7 (140359362723837) false).map Grid.toRows)
private def box12184_11_gram79_left : Option (Grid 12) := box12184_11_gram79_leftRows.map Grid.ofRows
private theorem box12184_11_gram79_left_eq : splitChild? row12184Orientation.signs box12184_11_gram79_run0 0 0 0 7 (140359362723837) false = box12184_11_gram79_left := by decide +kernel

private def box12184_11_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram79_run0 0 0 0 7 (140359362723837) true).map Grid.toRows)
private def box12184_11_gram79_right : Option (Grid 12) := box12184_11_gram79_rightRows.map Grid.ofRows
private theorem box12184_11_gram79_right_eq : splitChild? row12184Orientation.signs box12184_11_gram79_run0 0 0 0 7 (140359362723837) true = box12184_11_gram79_right := by decide +kernel

private def box12184_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram79_left.bind (run row12184Orientation.signs 4 0xb176617051707130))).map Grid.toRows)
private def box12184_11_gram80_run0 : Option (Grid 12) := box12184_11_gram80_run0Rows.map Grid.ofRows
private theorem box12184_11_gram80_run0_eq : (box12184_11_gram79_left.bind (run row12184Orientation.signs 4 0xb176617051707130)) = box12184_11_gram80_run0 := by decide +kernel

private theorem box12184_11_gram80_run : box12184_11_gram79_left.bind (run row12184Orientation.signs 4 0xb176617051707130) = box12184_11_gram80_run0 :=
  box12184_11_gram80_run0_eq

private def box12184_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram80_run0 0 0 0 5 (196800792545668) false).map Grid.toRows)
private def box12184_11_gram80_left : Option (Grid 12) := box12184_11_gram80_leftRows.map Grid.ofRows
private theorem box12184_11_gram80_left_eq : splitChild? row12184Orientation.signs box12184_11_gram80_run0 0 0 0 5 (196800792545668) false = box12184_11_gram80_left := by decide +kernel

private def box12184_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram80_run0 0 0 0 5 (196800792545668) true).map Grid.toRows)
private def box12184_11_gram80_right : Option (Grid 12) := box12184_11_gram80_rightRows.map Grid.ofRows
private theorem box12184_11_gram80_right_eq : splitChild? row12184Orientation.signs box12184_11_gram80_run0 0 0 0 5 (196800792545668) true = box12184_11_gram80_right := by decide +kernel

private def box12184_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram80_left.bind (run row12184Orientation.signs 25 0xb1a2605240312170a250a1306520b2a5b0a5a675a0527261a6b06170a250b0a56375b075a075a0526052a250725065205310))).map Grid.toRows)
private def box12184_11_gram81_run0 : Option (Grid 12) := box12184_11_gram81_run0Rows.map Grid.ofRows
private theorem box12184_11_gram81_run0_eq : (box12184_11_gram80_left.bind (run row12184Orientation.signs 25 0xb1a2605240312170a250a1306520b2a5b0a5a675a0527261a6b06170a250b0a56375b075a075a0526052a250725065205310)) = box12184_11_gram81_run0 := by decide +kernel

private theorem box12184_11_gram81_run : box12184_11_gram80_left.bind (run row12184Orientation.signs 25 0xb1a2605240312170a250a1306520b2a5b0a5a675a0527261a6b06170a250b0a56375b075a075a0526052a250725065205310) = box12184_11_gram81_run0 :=
  box12184_11_gram81_run0_eq

private def box12184_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram81_run0 0 0 0 7 (129640982098035) false).map Grid.toRows)
private def box12184_11_gram81_left : Option (Grid 12) := box12184_11_gram81_leftRows.map Grid.ofRows
private theorem box12184_11_gram81_left_eq : splitChild? row12184Orientation.signs box12184_11_gram81_run0 0 0 0 7 (129640982098035) false = box12184_11_gram81_left := by decide +kernel

private def box12184_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram81_run0 0 0 0 7 (129640982098035) true).map Grid.toRows)
private def box12184_11_gram81_right : Option (Grid 12) := box12184_11_gram81_rightRows.map Grid.ofRows
private theorem box12184_11_gram81_right_eq : splitChild? row12184Orientation.signs box12184_11_gram81_run0 0 0 0 7 (129640982098035) true = box12184_11_gram81_right := by decide +kernel

private def box12184_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram81_left.bind (run row12184Orientation.signs 32 0x217672b5b2a5b275a27561a4a6727261217072ba64988496a2b5b2a5b275a27561a4b271726186b084b064b086b9b6a740b6b986a67561a46052653264b140a186b063706170a1b7b6a7a6756375b175b075a07561b461a4a18381736052653264b187b064b0637053703270b17061705170217072507130))).map Grid.toRows)
private def box12184_11_gram82_run0 : Option (Grid 12) := box12184_11_gram82_run0Rows.map Grid.ofRows
private theorem box12184_11_gram82_run0_eq : (box12184_11_gram81_left.bind (run row12184Orientation.signs 32 0x217672b5b2a5b275a27561a4a6727261217072ba64988496a2b5b2a5b275a27561a4b271726186b084b064b086b9b6a740b6b986a67561a46052653264b140a186b063706170a1b7b6a7a6756375b175b075a07561b461a4a18381736052653264b187b064b0637053703270b17061705170217072507130)) = box12184_11_gram82_run0 := by decide +kernel

private def box12184_11_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram82_run0.bind (run row12184Orientation.signs 28 0x217672b5b2a5b275a27561a4a6727261217072ba64988496a2b5b2a5b275a27561a4b271726186b084b064b086b9b6a740b6b986a67561a4))).map Grid.toRows)
private def box12184_11_gram82_run32 : Option (Grid 12) := box12184_11_gram82_run32Rows.map Grid.ofRows
private theorem box12184_11_gram82_run32_eq : (box12184_11_gram82_run0.bind (run row12184Orientation.signs 28 0x217672b5b2a5b275a27561a4a6727261217072ba64988496a2b5b2a5b275a27561a4b271726186b084b064b086b9b6a740b6b986a67561a4)) = box12184_11_gram82_run32 := by decide +kernel

private theorem box12184_11_gram82_run : box12184_11_gram81_left.bind (run row12184Orientation.signs 60 0x217672b5b2a5b275a27561a4a6727261217072ba64988496a2b5b2a5b275a27561a4b271726186b084b064b086b9b6a740b6b986a67561a46052653264b140a186b063706170a1b7b6a7a6756375b175b075a07561b461a4a18381736052653264b187b064b0637053703270b17061705170217072507130) = box12184_11_gram82_run32 :=
  run_from_eq row12184Orientation.signs 32 28 0x217672b5b2a5b275a27561a4a6727261217072ba64988496a2b5b2a5b275a27561a4b271726186b084b064b086b9b6a740b6b986a67561a46052653264b140a186b063706170a1b7b6a7a6756375b175b075a07561b461a4a18381736052653264b187b064b0637053703270b17061705170217072507130 box12184_11_gram82_run0_eq (box12184_11_gram82_run32_eq)

def box12184_11_gram82 : Tree 12 := .close 60 0x217672b5b2a5b275a27561a4a6727261217072ba64988496a2b5b2a5b275a27561a4b271726186b084b064b086b9b6a740b6b986a67561a46052653264b140a186b063706170a1b7b6a7a6756375b175b075a07561b461a4a18381736052653264b187b064b0637053703270b17061705170217072507130
private theorem box12184_11_gram82_checked : box12184_11_gram82.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram81_left = true :=
  Tree.checkToFrom_close_eq box12184_11_gram82_run (by decide +kernel)

private def box12184_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram81_right.bind (run row12184Orientation.signs 32 0xb460b640649884968694605240b186b064b0b4a084a06520b6a740b68496a675a052605264b140b1a8b086b0b1706170a2506520b6a7a675b075a075607561b4605264b164b06570b17061707130))).map Grid.toRows)
private def box12184_11_gram83_run0 : Option (Grid 12) := box12184_11_gram83_run0Rows.map Grid.ofRows
private theorem box12184_11_gram83_run0_eq : (box12184_11_gram81_right.bind (run row12184Orientation.signs 32 0xb460b640649884968694605240b186b064b0b4a084a06520b6a740b68496a675a052605264b140b1a8b086b0b1706170a2506520b6a7a675b075a075607561b4605264b164b06570b17061707130)) = box12184_11_gram83_run0 := by decide +kernel

private def box12184_11_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram83_run0.bind (run row12184Orientation.signs 7 0xb460b640649884968694605240b1))).map Grid.toRows)
private def box12184_11_gram83_run32 : Option (Grid 12) := box12184_11_gram83_run32Rows.map Grid.ofRows
private theorem box12184_11_gram83_run32_eq : (box12184_11_gram83_run0.bind (run row12184Orientation.signs 7 0xb460b640649884968694605240b1)) = box12184_11_gram83_run32 := by decide +kernel

private theorem box12184_11_gram83_run : box12184_11_gram81_right.bind (run row12184Orientation.signs 39 0xb460b640649884968694605240b186b064b0b4a084a06520b6a740b68496a675a052605264b140b1a8b086b0b1706170a2506520b6a7a675b075a075607561b4605264b164b06570b17061707130) = box12184_11_gram83_run32 :=
  run_from_eq row12184Orientation.signs 32 7 0xb460b640649884968694605240b186b064b0b4a084a06520b6a740b68496a675a052605264b140b1a8b086b0b1706170a2506520b6a7a675b075a075607561b4605264b164b06570b17061707130 box12184_11_gram83_run0_eq (box12184_11_gram83_run32_eq)

def box12184_11_gram83 : Tree 12 := .close 39 0xb460b640649884968694605240b186b064b0b4a084a06520b6a740b68496a675a052605264b140b1a8b086b0b1706170a2506520b6a7a675b075a075607561b4605264b164b06570b17061707130
private theorem box12184_11_gram83_checked : box12184_11_gram83.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram81_right = true :=
  Tree.checkToFrom_close_eq box12184_11_gram83_run (by decide +kernel)

def box12184_11_gram81 : Tree 12 := .split 25 0xb1a2605240312170a250a1306520b2a5b0a5a675a0527261a6b06170a250b0a56375b075a075a0526052a250725065205310 0 7 (129640982098035) box12184_11_gram82 box12184_11_gram83
private theorem box12184_11_gram81_checked : box12184_11_gram81.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram80_left = true :=
  Tree.checkToFrom_split_eq box12184_11_gram81_run box12184_11_gram81_left_eq box12184_11_gram81_right_eq box12184_11_gram82_checked box12184_11_gram83_checked

private def box12184_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram80_right.bind (run row12184Orientation.signs 32 0x51a7517661a4a164a14264b1b4a0b1a0a140a130713061306520a3b7b6a742b640b6a2b5b2a5b0a570a5a675b375b175a07561a450a2a052605264b140b1b2a042a051a06370b1702170b3605360a130613065205310b6a740b6a2b572b5b2a5b0a5b675a6756375a075b1a250a2a05260524031a6b0b2a0637021707260a250a13065205310b075a0756075b265a052605265705170a250))).map Grid.toRows)
private def box12184_11_gram84_run0 : Option (Grid 12) := box12184_11_gram84_run0Rows.map Grid.ofRows
private theorem box12184_11_gram84_run0_eq : (box12184_11_gram80_right.bind (run row12184Orientation.signs 32 0x51a7517661a4a164a14264b1b4a0b1a0a140a130713061306520a3b7b6a742b640b6a2b5b2a5b0a570a5a675b375b175a07561a450a2a052605264b140b1b2a042a051a06370b1702170b3605360a130613065205310b6a740b6a2b572b5b2a5b0a5b675a6756375a075b1a250a2a05260524031a6b0b2a0637021707260a250a13065205310b075a0756075b265a052605265705170a250)) = box12184_11_gram84_run0 := by decide +kernel

private def box12184_11_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram84_run0.bind (run row12184Orientation.signs 32 0x51a7517661a4a164a14264b1b4a0b1a0a140a130713061306520a3b7b6a742b640b6a2b5b2a5b0a570a5a675b375b175a07561a450a2a052605264b140b1b2a042a051a06370b1702170b3605360a130613065205310b6a7))).map Grid.toRows)
private def box12184_11_gram84_run32 : Option (Grid 12) := box12184_11_gram84_run32Rows.map Grid.ofRows
private theorem box12184_11_gram84_run32_eq : (box12184_11_gram84_run0.bind (run row12184Orientation.signs 32 0x51a7517661a4a164a14264b1b4a0b1a0a140a130713061306520a3b7b6a742b640b6a2b5b2a5b0a570a5a675b375b175a07561a450a2a052605264b140b1b2a042a051a06370b1702170b3605360a130613065205310b6a7)) = box12184_11_gram84_run32 := by decide +kernel

private def box12184_11_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram84_run32.bind (run row12184Orientation.signs 12 0x51a7517661a4a164a14264b1b4a0b1a0a140a13071306130))).map Grid.toRows)
private def box12184_11_gram84_run64 : Option (Grid 12) := box12184_11_gram84_run64Rows.map Grid.ofRows
private theorem box12184_11_gram84_run64_eq : (box12184_11_gram84_run32.bind (run row12184Orientation.signs 12 0x51a7517661a4a164a14264b1b4a0b1a0a140a13071306130)) = box12184_11_gram84_run64 := by decide +kernel

private theorem box12184_11_gram84_run : box12184_11_gram80_right.bind (run row12184Orientation.signs 76 0x51a7517661a4a164a14264b1b4a0b1a0a140a130713061306520a3b7b6a742b640b6a2b5b2a5b0a570a5a675b375b175a07561a450a2a052605264b140b1b2a042a051a06370b1702170b3605360a130613065205310b6a740b6a2b572b5b2a5b0a5b675a6756375a075b1a250a2a05260524031a6b0b2a0637021707260a250a13065205310b075a0756075b265a052605265705170a250) = box12184_11_gram84_run64 :=
  run_from_eq row12184Orientation.signs 32 44 0x51a7517661a4a164a14264b1b4a0b1a0a140a130713061306520a3b7b6a742b640b6a2b5b2a5b0a570a5a675b375b175a07561a450a2a052605264b140b1b2a042a051a06370b1702170b3605360a130613065205310b6a740b6a2b572b5b2a5b0a5b675a6756375a075b1a250a2a05260524031a6b0b2a0637021707260a250a13065205310b075a0756075b265a052605265705170a250 box12184_11_gram84_run0_eq (run_from_eq row12184Orientation.signs 32 12 0x51a7517661a4a164a14264b1b4a0b1a0a140a130713061306520a3b7b6a742b640b6a2b5b2a5b0a570a5a675b375b175a07561a450a2a052605264b140b1b2a042a051a06370b1702170b3605360a130613065205310b6a7 box12184_11_gram84_run32_eq (box12184_11_gram84_run64_eq))

def box12184_11_gram84 : Tree 12 := .close 76 0x51a7517661a4a164a14264b1b4a0b1a0a140a130713061306520a3b7b6a742b640b6a2b5b2a5b0a570a5a675b375b175a07561a450a2a052605264b140b1b2a042a051a06370b1702170b3605360a130613065205310b6a740b6a2b572b5b2a5b0a5b675a6756375a075b1a250a2a05260524031a6b0b2a0637021707260a250a13065205310b075a0756075b265a052605265705170a250
private theorem box12184_11_gram84_checked : box12184_11_gram84.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram80_right = true :=
  Tree.checkToFrom_close_eq box12184_11_gram84_run (by decide +kernel)

def box12184_11_gram80 : Tree 12 := .split 4 0xb176617051707130 0 5 (196800792545668) box12184_11_gram81 box12184_11_gram84
private theorem box12184_11_gram80_checked : box12184_11_gram80.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram79_left = true :=
  Tree.checkToFrom_split_eq box12184_11_gram80_run box12184_11_gram80_left_eq box12184_11_gram80_right_eq box12184_11_gram81_checked box12184_11_gram84_checked

private def box12184_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram79_right.bind (run row12184Orientation.signs 29 0xa041a13040b6b0a5a0755062a052605264b1a25061306520b6a7b176b675a675b1756175a0756075a673a05260526570637061705170a2507130))).map Grid.toRows)
private def box12184_11_gram85_run0 : Option (Grid 12) := box12184_11_gram85_run0Rows.map Grid.ofRows
private theorem box12184_11_gram85_run0_eq : (box12184_11_gram79_right.bind (run row12184Orientation.signs 29 0xa041a13040b6b0a5a0755062a052605264b1a25061306520b6a7b176b675a675b1756175a0756075a673a05260526570637061705170a2507130)) = box12184_11_gram85_run0 := by decide +kernel

private theorem box12184_11_gram85_run : box12184_11_gram79_right.bind (run row12184Orientation.signs 29 0xa041a13040b6b0a5a0755062a052605264b1a25061306520b6a7b176b675a675b1756175a0756075a673a05260526570637061705170a2507130) = box12184_11_gram85_run0 :=
  box12184_11_gram85_run0_eq

def box12184_11_gram85 : Tree 12 := .close 29 0xa041a13040b6b0a5a0755062a052605264b1a25061306520b6a7b176b675a675b1756175a0756075a673a05260526570637061705170a2507130
private theorem box12184_11_gram85_checked : box12184_11_gram85.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram79_right = true :=
  Tree.checkToFrom_close_eq box12184_11_gram85_run (by decide +kernel)

def box12184_11_gram79 : Tree 12 := .split 21 0xa0526052a25065206375a05260526520605265206052a250613065205310a0756075a052605265705120 0 7 (140359362723837) box12184_11_gram80 box12184_11_gram85
private theorem box12184_11_gram79_checked : box12184_11_gram79.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram65_right = true :=
  Tree.checkToFrom_split_eq box12184_11_gram79_run box12184_11_gram79_left_eq box12184_11_gram79_right_eq box12184_11_gram80_checked box12184_11_gram85_checked

def box12184_11_gram65 : Tree 12 := .split 1 0x6370 0 5 (185380471069630) box12184_11_gram66 box12184_11_gram79
theorem box12184_11_gram65_checked : box12184_11_gram65.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram64_left = true :=
  Tree.checkToFrom_split_eq box12184_11_gram65_run box12184_11_gram65_left_eq box12184_11_gram65_right_eq box12184_11_gram66_checked box12184_11_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
