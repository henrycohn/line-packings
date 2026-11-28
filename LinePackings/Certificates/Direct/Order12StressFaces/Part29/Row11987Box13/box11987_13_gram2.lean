module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box13.Bounds

/-! # Gram checks for row 11987 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11987_13_gram2_run : box11987_13_gram1_left.bind (run row11987Orientation.signs 0 0x0) = box11987_13_gram1_left :=
  run_from_zero row11987Orientation.signs 0 box11987_13_gram1_left

private def box11987_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram1_left 0 0 0 7 (74894760728321) false).map Grid.toRows)
private def box11987_13_gram2_left : Option (Grid 12) := box11987_13_gram2_leftRows.map Grid.ofRows
private theorem box11987_13_gram2_left_eq : splitChild? row11987Orientation.signs box11987_13_gram1_left 0 0 0 7 (74894760728321) false = box11987_13_gram2_left := by decide +kernel

private def box11987_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram1_left 0 0 0 7 (74894760728321) true).map Grid.toRows)
private def box11987_13_gram2_right : Option (Grid 12) := box11987_13_gram2_rightRows.map Grid.ofRows
private theorem box11987_13_gram2_right_eq : splitChild? row11987Orientation.signs box11987_13_gram1_left 0 0 0 7 (74894760728321) true = box11987_13_gram2_right := by decide +kernel

private def box11987_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram2_left.bind (run row11987Orientation.signs 8 0x42705120421051a4a183407181702170))).map Grid.toRows)
private def box11987_13_gram3_run0 : Option (Grid 12) := box11987_13_gram3_run0Rows.map Grid.ofRows
private theorem box11987_13_gram3_run0_eq : (box11987_13_gram2_left.bind (run row11987Orientation.signs 8 0x42705120421051a4a183407181702170)) = box11987_13_gram3_run0 := by decide +kernel

private theorem box11987_13_gram3_run : box11987_13_gram2_left.bind (run row11987Orientation.signs 8 0x42705120421051a4a183407181702170) = box11987_13_gram3_run0 :=
  box11987_13_gram3_run0_eq

private def box11987_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram3_run0 0 0 0 5 (70745119805688) false).map Grid.toRows)
private def box11987_13_gram3_left : Option (Grid 12) := box11987_13_gram3_leftRows.map Grid.ofRows
private theorem box11987_13_gram3_left_eq : splitChild? row11987Orientation.signs box11987_13_gram3_run0 0 0 0 5 (70745119805688) false = box11987_13_gram3_left := by decide +kernel

private def box11987_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram3_run0 0 0 0 5 (70745119805688) true).map Grid.toRows)
private def box11987_13_gram3_right : Option (Grid 12) := box11987_13_gram3_rightRows.map Grid.ofRows
private theorem box11987_13_gram3_right_eq : splitChild? row11987Orientation.signs box11987_13_gram3_run0 0 0 0 5 (70745119805688) true = box11987_13_gram3_right := by decide +kernel

private def box11987_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram3_left.bind (run row11987Orientation.signs 2 0x74505420))).map Grid.toRows)
private def box11987_13_gram4_run0 : Option (Grid 12) := box11987_13_gram4_run0Rows.map Grid.ofRows
private theorem box11987_13_gram4_run0_eq : (box11987_13_gram3_left.bind (run row11987Orientation.signs 2 0x74505420)) = box11987_13_gram4_run0 := by decide +kernel

private theorem box11987_13_gram4_run : box11987_13_gram3_left.bind (run row11987Orientation.signs 2 0x74505420) = box11987_13_gram4_run0 :=
  box11987_13_gram4_run0_eq

def box11987_13_gram4 : Tree 12 := .close 2 0x74505420
private theorem box11987_13_gram4_checked : box11987_13_gram4.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box11987_13_gram4_run (by decide +kernel)

private def box11987_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram3_right.bind (run row11987Orientation.signs 1 0xa085))).map Grid.toRows)
private def box11987_13_gram5_run0 : Option (Grid 12) := box11987_13_gram5_run0Rows.map Grid.ofRows
private theorem box11987_13_gram5_run0_eq : (box11987_13_gram3_right.bind (run row11987Orientation.signs 1 0xa085)) = box11987_13_gram5_run0 := by decide +kernel

private theorem box11987_13_gram5_run : box11987_13_gram3_right.bind (run row11987Orientation.signs 1 0xa085) = box11987_13_gram5_run0 :=
  box11987_13_gram5_run0_eq

private def box11987_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram5_run0 0 0 0 7 (53289261435194) false).map Grid.toRows)
private def box11987_13_gram5_left : Option (Grid 12) := box11987_13_gram5_leftRows.map Grid.ofRows
private theorem box11987_13_gram5_left_eq : splitChild? row11987Orientation.signs box11987_13_gram5_run0 0 0 0 7 (53289261435194) false = box11987_13_gram5_left := by decide +kernel

private def box11987_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram5_run0 0 0 0 7 (53289261435194) true).map Grid.toRows)
private def box11987_13_gram5_right : Option (Grid 12) := box11987_13_gram5_rightRows.map Grid.ofRows
private theorem box11987_13_gram5_right_eq : splitChild? row11987Orientation.signs box11987_13_gram5_run0 0 0 0 7 (53289261435194) true = box11987_13_gram5_right := by decide +kernel

private def box11987_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram5_left.bind (run row11987Orientation.signs 8 0x54834352534242518470547042708730))).map Grid.toRows)
private def box11987_13_gram6_run0 : Option (Grid 12) := box11987_13_gram6_run0Rows.map Grid.ofRows
private theorem box11987_13_gram6_run0_eq : (box11987_13_gram5_left.bind (run row11987Orientation.signs 8 0x54834352534242518470547042708730)) = box11987_13_gram6_run0 := by decide +kernel

private theorem box11987_13_gram6_run : box11987_13_gram5_left.bind (run row11987Orientation.signs 8 0x54834352534242518470547042708730) = box11987_13_gram6_run0 :=
  box11987_13_gram6_run0_eq

def box11987_13_gram6 : Tree 12 := .close 8 0x54834352534242518470547042708730
private theorem box11987_13_gram6_checked : box11987_13_gram6.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box11987_13_gram6_run (by decide +kernel)

private def box11987_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram5_right.bind (run row11987Orientation.signs 5 0x54808470a07440717130))).map Grid.toRows)
private def box11987_13_gram7_run0 : Option (Grid 12) := box11987_13_gram7_run0Rows.map Grid.ofRows
private theorem box11987_13_gram7_run0_eq : (box11987_13_gram5_right.bind (run row11987Orientation.signs 5 0x54808470a07440717130)) = box11987_13_gram7_run0 := by decide +kernel

private theorem box11987_13_gram7_run : box11987_13_gram5_right.bind (run row11987Orientation.signs 5 0x54808470a07440717130) = box11987_13_gram7_run0 :=
  box11987_13_gram7_run0_eq

private def box11987_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram7_run0 0 0 0 5 (92276533657368) false).map Grid.toRows)
private def box11987_13_gram7_left : Option (Grid 12) := box11987_13_gram7_leftRows.map Grid.ofRows
private theorem box11987_13_gram7_left_eq : splitChild? row11987Orientation.signs box11987_13_gram7_run0 0 0 0 5 (92276533657368) false = box11987_13_gram7_left := by decide +kernel

private def box11987_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram7_run0 0 0 0 5 (92276533657368) true).map Grid.toRows)
private def box11987_13_gram7_right : Option (Grid 12) := box11987_13_gram7_rightRows.map Grid.ofRows
private theorem box11987_13_gram7_right_eq : splitChild? row11987Orientation.signs box11987_13_gram7_run0 0 0 0 5 (92276533657368) true = box11987_13_gram7_right := by decide +kernel

private def box11987_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram7_left.bind (run row11987Orientation.signs 1 0x7450))).map Grid.toRows)
private def box11987_13_gram8_run0 : Option (Grid 12) := box11987_13_gram8_run0Rows.map Grid.ofRows
private theorem box11987_13_gram8_run0_eq : (box11987_13_gram7_left.bind (run row11987Orientation.signs 1 0x7450)) = box11987_13_gram8_run0 := by decide +kernel

private theorem box11987_13_gram8_run : box11987_13_gram7_left.bind (run row11987Orientation.signs 1 0x7450) = box11987_13_gram8_run0 :=
  box11987_13_gram8_run0_eq

def box11987_13_gram8 : Tree 12 := .close 1 0x7450
private theorem box11987_13_gram8_checked : box11987_13_gram8.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box11987_13_gram8_run (by decide +kernel)

private def box11987_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram7_right.bind (run row11987Orientation.signs 32 0x409890b680b58475b075b9a45074b05460b260724071b451b251b17051702170745072507130b0754075b1a490a4a17451745074b0547054a18354708170b4507450a150b0754075517454a0b0a5a07587505140))).map Grid.toRows)
private def box11987_13_gram9_run0 : Option (Grid 12) := box11987_13_gram9_run0Rows.map Grid.ofRows
private theorem box11987_13_gram9_run0_eq : (box11987_13_gram7_right.bind (run row11987Orientation.signs 32 0x409890b680b58475b075b9a45074b05460b260724071b451b251b17051702170745072507130b0754075b1a490a4a17451745074b0547054a18354708170b4507450a150b0754075517454a0b0a5a07587505140)) = box11987_13_gram9_run0 := by decide +kernel

private def box11987_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram9_run0.bind (run row11987Orientation.signs 10 0x409890b680b58475b075b9a45074b05460b26072))).map Grid.toRows)
private def box11987_13_gram9_run32 : Option (Grid 12) := box11987_13_gram9_run32Rows.map Grid.ofRows
private theorem box11987_13_gram9_run32_eq : (box11987_13_gram9_run0.bind (run row11987Orientation.signs 10 0x409890b680b58475b075b9a45074b05460b26072)) = box11987_13_gram9_run32 := by decide +kernel

private theorem box11987_13_gram9_run : box11987_13_gram7_right.bind (run row11987Orientation.signs 42 0x409890b680b58475b075b9a45074b05460b260724071b451b251b17051702170745072507130b0754075b1a490a4a17451745074b0547054a18354708170b4507450a150b0754075517454a0b0a5a07587505140) = box11987_13_gram9_run32 :=
  run_from_eq row11987Orientation.signs 32 10 0x409890b680b58475b075b9a45074b05460b260724071b451b251b17051702170745072507130b0754075b1a490a4a17451745074b0547054a18354708170b4507450a150b0754075517454a0b0a5a07587505140 box11987_13_gram9_run0_eq (box11987_13_gram9_run32_eq)

def box11987_13_gram9 : Tree 12 := .close 42 0x409890b680b58475b075b9a45074b05460b260724071b451b251b17051702170745072507130b0754075b1a490a4a17451745074b0547054a18354708170b4507450a150b0754075517454a0b0a5a07587505140
private theorem box11987_13_gram9_checked : box11987_13_gram9.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box11987_13_gram9_run (by decide +kernel)

def box11987_13_gram7 : Tree 12 := .split 5 0x54808470a07440717130 0 5 (92276533657368) box11987_13_gram8 box11987_13_gram9
private theorem box11987_13_gram7_checked : box11987_13_gram7.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box11987_13_gram7_run box11987_13_gram7_left_eq box11987_13_gram7_right_eq box11987_13_gram8_checked box11987_13_gram9_checked

def box11987_13_gram5 : Tree 12 := .split 1 0xa085 0 7 (53289261435194) box11987_13_gram6 box11987_13_gram7
private theorem box11987_13_gram5_checked : box11987_13_gram5.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box11987_13_gram5_run box11987_13_gram5_left_eq box11987_13_gram5_right_eq box11987_13_gram6_checked box11987_13_gram7_checked

def box11987_13_gram3 : Tree 12 := .split 8 0x42705120421051a4a183407181702170 0 5 (70745119805688) box11987_13_gram4 box11987_13_gram5
private theorem box11987_13_gram3_checked : box11987_13_gram3.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box11987_13_gram3_run box11987_13_gram3_left_eq box11987_13_gram3_right_eq box11987_13_gram4_checked box11987_13_gram5_checked

private def box11987_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram2_right.bind (run row11987Orientation.signs 4 0x42102130b0724071))).map Grid.toRows)
private def box11987_13_gram10_run0 : Option (Grid 12) := box11987_13_gram10_run0Rows.map Grid.ofRows
private theorem box11987_13_gram10_run0_eq : (box11987_13_gram2_right.bind (run row11987Orientation.signs 4 0x42102130b0724071)) = box11987_13_gram10_run0 := by decide +kernel

private theorem box11987_13_gram10_run : box11987_13_gram2_right.bind (run row11987Orientation.signs 4 0x42102130b0724071) = box11987_13_gram10_run0 :=
  box11987_13_gram10_run0_eq

private def box11987_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram10_run0 0 0 0 5 (70745119805688) false).map Grid.toRows)
private def box11987_13_gram10_left : Option (Grid 12) := box11987_13_gram10_leftRows.map Grid.ofRows
private theorem box11987_13_gram10_left_eq : splitChild? row11987Orientation.signs box11987_13_gram10_run0 0 0 0 5 (70745119805688) false = box11987_13_gram10_left := by decide +kernel

private def box11987_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram10_run0 0 0 0 5 (70745119805688) true).map Grid.toRows)
private def box11987_13_gram10_right : Option (Grid 12) := box11987_13_gram10_rightRows.map Grid.ofRows
private theorem box11987_13_gram10_right_eq : splitChild? row11987Orientation.signs box11987_13_gram10_run0 0 0 0 5 (70745119805688) true = box11987_13_gram10_right := by decide +kernel

private theorem box11987_13_gram11_run : box11987_13_gram10_left.bind (run row11987Orientation.signs 0 0x0) = box11987_13_gram10_left :=
  run_from_zero row11987Orientation.signs 0 box11987_13_gram10_left

private def box11987_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram10_left 0 0 0 7 (96500260021448) false).map Grid.toRows)
private def box11987_13_gram11_left : Option (Grid 12) := box11987_13_gram11_leftRows.map Grid.ofRows
private theorem box11987_13_gram11_left_eq : splitChild? row11987Orientation.signs box11987_13_gram10_left 0 0 0 7 (96500260021448) false = box11987_13_gram11_left := by decide +kernel

private def box11987_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram10_left 0 0 0 7 (96500260021448) true).map Grid.toRows)
private def box11987_13_gram11_right : Option (Grid 12) := box11987_13_gram11_rightRows.map Grid.ofRows
private theorem box11987_13_gram11_right_eq : splitChild? row11987Orientation.signs box11987_13_gram10_left 0 0 0 7 (96500260021448) true = box11987_13_gram11_right := by decide +kernel

private def box11987_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram11_left.bind (run row11987Orientation.signs 4 0x5480847054708750))).map Grid.toRows)
private def box11987_13_gram12_run0 : Option (Grid 12) := box11987_13_gram12_run0Rows.map Grid.ofRows
private theorem box11987_13_gram12_run0_eq : (box11987_13_gram11_left.bind (run row11987Orientation.signs 4 0x5480847054708750)) = box11987_13_gram12_run0 := by decide +kernel

private theorem box11987_13_gram12_run : box11987_13_gram11_left.bind (run row11987Orientation.signs 4 0x5480847054708750) = box11987_13_gram12_run0 :=
  box11987_13_gram12_run0_eq

def box11987_13_gram12 : Tree 12 := .close 4 0x5480847054708750
private theorem box11987_13_gram12_checked : box11987_13_gram12.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box11987_13_gram12_run (by decide +kernel)

private def box11987_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram11_right.bind (run row11987Orientation.signs 32 0x409890b68475b075b9a460745074b0548073875360b2647276b154714271b4517451b25172514251405153705170b250b15021507130213076206120512053103210b07590a451745074b154b05470546172407154708750b4507450b1502150213051203210b0a5a0755174507454a021303210a0755140a0b7a07460724071217072307130))).map Grid.toRows)
private def box11987_13_gram13_run0 : Option (Grid 12) := box11987_13_gram13_run0Rows.map Grid.ofRows
private theorem box11987_13_gram13_run0_eq : (box11987_13_gram11_right.bind (run row11987Orientation.signs 32 0x409890b68475b075b9a460745074b0548073875360b2647276b154714271b4517451b25172514251405153705170b250b15021507130213076206120512053103210b07590a451745074b154b05470546172407154708750b4507450b1502150213051203210b0a5a0755174507454a021303210a0755140a0b7a07460724071217072307130)) = box11987_13_gram13_run0 := by decide +kernel

private def box11987_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram13_run0.bind (run row11987Orientation.signs 32 0x409890b68475b075b9a460745074b0548073875360b2647276b154714271b4517451b25172514251405153705170b250b15021507130213076206120512053103210b07590a4))).map Grid.toRows)
private def box11987_13_gram13_run32 : Option (Grid 12) := box11987_13_gram13_run32Rows.map Grid.ofRows
private theorem box11987_13_gram13_run32_eq : (box11987_13_gram13_run0.bind (run row11987Orientation.signs 32 0x409890b68475b075b9a460745074b0548073875360b2647276b154714271b4517451b25172514251405153705170b250b15021507130213076206120512053103210b07590a4)) = box11987_13_gram13_run32 := by decide +kernel

private def box11987_13_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram13_run32.bind (run row11987Orientation.signs 3 0x409890b68475))).map Grid.toRows)
private def box11987_13_gram13_run64 : Option (Grid 12) := box11987_13_gram13_run64Rows.map Grid.ofRows
private theorem box11987_13_gram13_run64_eq : (box11987_13_gram13_run32.bind (run row11987Orientation.signs 3 0x409890b68475)) = box11987_13_gram13_run64 := by decide +kernel

private theorem box11987_13_gram13_run : box11987_13_gram11_right.bind (run row11987Orientation.signs 67 0x409890b68475b075b9a460745074b0548073875360b2647276b154714271b4517451b25172514251405153705170b250b15021507130213076206120512053103210b07590a451745074b154b05470546172407154708750b4507450b1502150213051203210b0a5a0755174507454a021303210a0755140a0b7a07460724071217072307130) = box11987_13_gram13_run64 :=
  run_from_eq row11987Orientation.signs 32 35 0x409890b68475b075b9a460745074b0548073875360b2647276b154714271b4517451b25172514251405153705170b250b15021507130213076206120512053103210b07590a451745074b154b05470546172407154708750b4507450b1502150213051203210b0a5a0755174507454a021303210a0755140a0b7a07460724071217072307130 box11987_13_gram13_run0_eq (run_from_eq row11987Orientation.signs 32 3 0x409890b68475b075b9a460745074b0548073875360b2647276b154714271b4517451b25172514251405153705170b250b15021507130213076206120512053103210b07590a4 box11987_13_gram13_run32_eq (box11987_13_gram13_run64_eq))

def box11987_13_gram13 : Tree 12 := .close 67 0x409890b68475b075b9a460745074b0548073875360b2647276b154714271b4517451b25172514251405153705170b250b15021507130213076206120512053103210b07590a451745074b154b05470546172407154708750b4507450b1502150213051203210b0a5a0755174507454a021303210a0755140a0b7a07460724071217072307130
private theorem box11987_13_gram13_checked : box11987_13_gram13.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box11987_13_gram13_run (by decide +kernel)

def box11987_13_gram11 : Tree 12 := .split 0 0x0 0 7 (96500260021448) box11987_13_gram12 box11987_13_gram13
private theorem box11987_13_gram11_checked : box11987_13_gram11.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box11987_13_gram11_run box11987_13_gram11_left_eq box11987_13_gram11_right_eq box11987_13_gram12_checked box11987_13_gram13_checked

private def box11987_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram10_right.bind (run row11987Orientation.signs 1 0xa085))).map Grid.toRows)
private def box11987_13_gram14_run0 : Option (Grid 12) := box11987_13_gram14_run0Rows.map Grid.ofRows
private theorem box11987_13_gram14_run0_eq : (box11987_13_gram10_right.bind (run row11987Orientation.signs 1 0xa085)) = box11987_13_gram14_run0 := by decide +kernel

private theorem box11987_13_gram14_run : box11987_13_gram10_right.bind (run row11987Orientation.signs 1 0xa085) = box11987_13_gram14_run0 :=
  box11987_13_gram14_run0_eq

private def box11987_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram14_run0 0 0 0 7 (96500260021448) false).map Grid.toRows)
private def box11987_13_gram14_left : Option (Grid 12) := box11987_13_gram14_leftRows.map Grid.ofRows
private theorem box11987_13_gram14_left_eq : splitChild? row11987Orientation.signs box11987_13_gram14_run0 0 0 0 7 (96500260021448) false = box11987_13_gram14_left := by decide +kernel

private def box11987_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram14_run0 0 0 0 7 (96500260021448) true).map Grid.toRows)
private def box11987_13_gram14_right : Option (Grid 12) := box11987_13_gram14_rightRows.map Grid.ofRows
private theorem box11987_13_gram14_right_eq : splitChild? row11987Orientation.signs box11987_13_gram14_run0 0 0 0 7 (96500260021448) true = box11987_13_gram14_right := by decide +kernel

private def box11987_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram14_left.bind (run row11987Orientation.signs 3 0xa07440717130))).map Grid.toRows)
private def box11987_13_gram15_run0 : Option (Grid 12) := box11987_13_gram15_run0Rows.map Grid.ofRows
private theorem box11987_13_gram15_run0_eq : (box11987_13_gram14_left.bind (run row11987Orientation.signs 3 0xa07440717130)) = box11987_13_gram15_run0 := by decide +kernel

private theorem box11987_13_gram15_run : box11987_13_gram14_left.bind (run row11987Orientation.signs 3 0xa07440717130) = box11987_13_gram15_run0 :=
  box11987_13_gram15_run0_eq

private def box11987_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram15_run0 0 0 0 5 (92276533657368) false).map Grid.toRows)
private def box11987_13_gram15_left : Option (Grid 12) := box11987_13_gram15_leftRows.map Grid.ofRows
private theorem box11987_13_gram15_left_eq : splitChild? row11987Orientation.signs box11987_13_gram15_run0 0 0 0 5 (92276533657368) false = box11987_13_gram15_left := by decide +kernel

private def box11987_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram15_run0 0 0 0 5 (92276533657368) true).map Grid.toRows)
private def box11987_13_gram15_right : Option (Grid 12) := box11987_13_gram15_rightRows.map Grid.ofRows
private theorem box11987_13_gram15_right_eq : splitChild? row11987Orientation.signs box11987_13_gram15_run0 0 0 0 5 (92276533657368) true = box11987_13_gram15_right := by decide +kernel

private def box11987_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram15_left.bind (run row11987Orientation.signs 10 0x7430431040755074705440715470745054a0a075))).map Grid.toRows)
private def box11987_13_gram16_run0 : Option (Grid 12) := box11987_13_gram16_run0Rows.map Grid.ofRows
private theorem box11987_13_gram16_run0_eq : (box11987_13_gram15_left.bind (run row11987Orientation.signs 10 0x7430431040755074705440715470745054a0a075)) = box11987_13_gram16_run0 := by decide +kernel

private theorem box11987_13_gram16_run : box11987_13_gram15_left.bind (run row11987Orientation.signs 10 0x7430431040755074705440715470745054a0a075) = box11987_13_gram16_run0 :=
  box11987_13_gram16_run0_eq

def box11987_13_gram16 : Tree 12 := .close 10 0x7430431040755074705440715470745054a0a075
private theorem box11987_13_gram16_checked : box11987_13_gram16.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box11987_13_gram16_run (by decide +kernel)

private def box11987_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram15_right.bind (run row11987Orientation.signs 5 0x90a4a085a87551708750))).map Grid.toRows)
private def box11987_13_gram17_run0 : Option (Grid 12) := box11987_13_gram17_run0Rows.map Grid.ofRows
private theorem box11987_13_gram17_run0_eq : (box11987_13_gram15_right.bind (run row11987Orientation.signs 5 0x90a4a085a87551708750)) = box11987_13_gram17_run0 := by decide +kernel

private theorem box11987_13_gram17_run : box11987_13_gram15_right.bind (run row11987Orientation.signs 5 0x90a4a085a87551708750) = box11987_13_gram17_run0 :=
  box11987_13_gram17_run0_eq

private def box11987_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram17_run0 0 0 0 7 (85697510374884) false).map Grid.toRows)
private def box11987_13_gram17_left : Option (Grid 12) := box11987_13_gram17_leftRows.map Grid.ofRows
private theorem box11987_13_gram17_left_eq : splitChild? row11987Orientation.signs box11987_13_gram17_run0 0 0 0 7 (85697510374884) false = box11987_13_gram17_left := by decide +kernel

private def box11987_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram17_run0 0 0 0 7 (85697510374884) true).map Grid.toRows)
private def box11987_13_gram17_right : Option (Grid 12) := box11987_13_gram17_rightRows.map Grid.ofRows
private theorem box11987_13_gram17_right_eq : splitChild? row11987Orientation.signs box11987_13_gram17_run0 0 0 0 7 (85697510374884) true = box11987_13_gram17_right := by decide +kernel

private def box11987_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram17_left.bind (run row11987Orientation.signs 8 0x517454a0825442714071847021707130))).map Grid.toRows)
private def box11987_13_gram18_run0 : Option (Grid 12) := box11987_13_gram18_run0Rows.map Grid.ofRows
private theorem box11987_13_gram18_run0_eq : (box11987_13_gram17_left.bind (run row11987Orientation.signs 8 0x517454a0825442714071847021707130)) = box11987_13_gram18_run0 := by decide +kernel

private theorem box11987_13_gram18_run : box11987_13_gram17_left.bind (run row11987Orientation.signs 8 0x517454a0825442714071847021707130) = box11987_13_gram18_run0 :=
  box11987_13_gram18_run0_eq

private def box11987_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram18_run0 0 0 0 5 (103042240583208) false).map Grid.toRows)
private def box11987_13_gram18_left : Option (Grid 12) := box11987_13_gram18_leftRows.map Grid.ofRows
private theorem box11987_13_gram18_left_eq : splitChild? row11987Orientation.signs box11987_13_gram18_run0 0 0 0 5 (103042240583208) false = box11987_13_gram18_left := by decide +kernel

private def box11987_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram18_run0 0 0 0 5 (103042240583208) true).map Grid.toRows)
private def box11987_13_gram18_right : Option (Grid 12) := box11987_13_gram18_rightRows.map Grid.ofRows
private theorem box11987_13_gram18_right_eq : splitChild? row11987Orientation.signs box11987_13_gram18_run0 0 0 0 5 (103042240583208) true = box11987_13_gram18_right := by decide +kernel

private def box11987_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram18_left.bind (run row11987Orientation.signs 9 0x431043754075405154705370517051205310))).map Grid.toRows)
private def box11987_13_gram19_run0 : Option (Grid 12) := box11987_13_gram19_run0Rows.map Grid.ofRows
private theorem box11987_13_gram19_run0_eq : (box11987_13_gram18_left.bind (run row11987Orientation.signs 9 0x431043754075405154705370517051205310)) = box11987_13_gram19_run0 := by decide +kernel

private theorem box11987_13_gram19_run : box11987_13_gram18_left.bind (run row11987Orientation.signs 9 0x431043754075405154705370517051205310) = box11987_13_gram19_run0 :=
  box11987_13_gram19_run0_eq

def box11987_13_gram19 : Tree 12 := .close 9 0x431043754075405154705370517051205310
private theorem box11987_13_gram19_checked : box11987_13_gram19.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box11987_13_gram19_run (by decide +kernel)

private def box11987_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram18_right.bind (run row11987Orientation.signs 19 0x9052904242712170429892b6b985b285928572859580825095a8b875a8759084807387508450))).map Grid.toRows)
private def box11987_13_gram20_run0 : Option (Grid 12) := box11987_13_gram20_run0Rows.map Grid.ofRows
private theorem box11987_13_gram20_run0_eq : (box11987_13_gram18_right.bind (run row11987Orientation.signs 19 0x9052904242712170429892b6b985b285928572859580825095a8b875a8759084807387508450)) = box11987_13_gram20_run0 := by decide +kernel

private theorem box11987_13_gram20_run : box11987_13_gram18_right.bind (run row11987Orientation.signs 19 0x9052904242712170429892b6b985b285928572859580825095a8b875a8759084807387508450) = box11987_13_gram20_run0 :=
  box11987_13_gram20_run0_eq

def box11987_13_gram20 : Tree 12 := .close 19 0x9052904242712170429892b6b985b285928572859580825095a8b875a8759084807387508450
private theorem box11987_13_gram20_checked : box11987_13_gram20.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box11987_13_gram20_run (by decide +kernel)

def box11987_13_gram18 : Tree 12 := .split 8 0x517454a0825442714071847021707130 0 5 (103042240583208) box11987_13_gram19 box11987_13_gram20
private theorem box11987_13_gram18_checked : box11987_13_gram18.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box11987_13_gram18_run box11987_13_gram18_left_eq box11987_13_gram18_right_eq box11987_13_gram19_checked box11987_13_gram20_checked

private def box11987_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram17_right.bind (run row11987Orientation.signs 20 0x9084847043708270b1708450431095a8b875a875b07590a4a074807342714071a980217087507130))).map Grid.toRows)
private def box11987_13_gram21_run0 : Option (Grid 12) := box11987_13_gram21_run0Rows.map Grid.ofRows
private theorem box11987_13_gram21_run0_eq : (box11987_13_gram17_right.bind (run row11987Orientation.signs 20 0x9084847043708270b1708450431095a8b875a875b07590a4a074807342714071a980217087507130)) = box11987_13_gram21_run0 := by decide +kernel

private theorem box11987_13_gram21_run : box11987_13_gram17_right.bind (run row11987Orientation.signs 20 0x9084847043708270b1708450431095a8b875a875b07590a4a074807342714071a980217087507130) = box11987_13_gram21_run0 :=
  box11987_13_gram21_run0_eq

private def box11987_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram21_run0 0 0 0 5 (103042240583208) false).map Grid.toRows)
private def box11987_13_gram21_left : Option (Grid 12) := box11987_13_gram21_leftRows.map Grid.ofRows
private theorem box11987_13_gram21_left_eq : splitChild? row11987Orientation.signs box11987_13_gram21_run0 0 0 0 5 (103042240583208) false = box11987_13_gram21_left := by decide +kernel

private def box11987_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram21_run0 0 0 0 5 (103042240583208) true).map Grid.toRows)
private def box11987_13_gram21_right : Option (Grid 12) := box11987_13_gram21_rightRows.map Grid.ofRows
private theorem box11987_13_gram21_right_eq : splitChild? row11987Orientation.signs box11987_13_gram21_run0 0 0 0 5 (103042240583208) true = box11987_13_gram21_right := by decide +kernel

private def box11987_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram21_left.bind (run row11987Orientation.signs 31 0xb296b285829492749783974293429741429892b6b98591849172427195803270217092b681b5b9859785b2859285728593849084517454a0958084508250))).map Grid.toRows)
private def box11987_13_gram22_run0 : Option (Grid 12) := box11987_13_gram22_run0Rows.map Grid.ofRows
private theorem box11987_13_gram22_run0_eq : (box11987_13_gram21_left.bind (run row11987Orientation.signs 31 0xb296b285829492749783974293429741429892b6b98591849172427195803270217092b681b5b9859785b2859285728593849084517454a0958084508250)) = box11987_13_gram22_run0 := by decide +kernel

private theorem box11987_13_gram22_run : box11987_13_gram21_left.bind (run row11987Orientation.signs 31 0xb296b285829492749783974293429741429892b6b98591849172427195803270217092b681b5b9859785b2859285728593849084517454a0958084508250) = box11987_13_gram22_run0 :=
  box11987_13_gram22_run0_eq

def box11987_13_gram22 : Tree 12 := .close 31 0xb296b285829492749783974293429741429892b6b98591849172427195803270217092b681b5b9859785b2859285728593849084517454a0958084508250
private theorem box11987_13_gram22_checked : box11987_13_gram22.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box11987_13_gram22_run (by decide +kernel)

private def box11987_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram21_right.bind (run row11987Orientation.signs 15 0x54a054204298a0b792b6b985b2859285b085b875b0759580875084508250))).map Grid.toRows)
private def box11987_13_gram23_run0 : Option (Grid 12) := box11987_13_gram23_run0Rows.map Grid.ofRows
private theorem box11987_13_gram23_run0_eq : (box11987_13_gram21_right.bind (run row11987Orientation.signs 15 0x54a054204298a0b792b6b985b2859285b085b875b0759580875084508250)) = box11987_13_gram23_run0 := by decide +kernel

private theorem box11987_13_gram23_run : box11987_13_gram21_right.bind (run row11987Orientation.signs 15 0x54a054204298a0b792b6b985b2859285b085b875b0759580875084508250) = box11987_13_gram23_run0 :=
  box11987_13_gram23_run0_eq

def box11987_13_gram23 : Tree 12 := .close 15 0x54a054204298a0b792b6b985b2859285b085b875b0759580875084508250
private theorem box11987_13_gram23_checked : box11987_13_gram23.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box11987_13_gram23_run (by decide +kernel)

def box11987_13_gram21 : Tree 12 := .split 20 0x9084847043708270b1708450431095a8b875a875b07590a4a074807342714071a980217087507130 0 5 (103042240583208) box11987_13_gram22 box11987_13_gram23
private theorem box11987_13_gram21_checked : box11987_13_gram21.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box11987_13_gram21_run box11987_13_gram21_left_eq box11987_13_gram21_right_eq box11987_13_gram22_checked box11987_13_gram23_checked

def box11987_13_gram17 : Tree 12 := .split 5 0x90a4a085a87551708750 0 7 (85697510374884) box11987_13_gram18 box11987_13_gram21
private theorem box11987_13_gram17_checked : box11987_13_gram17.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box11987_13_gram17_run box11987_13_gram17_left_eq box11987_13_gram17_right_eq box11987_13_gram18_checked box11987_13_gram21_checked

def box11987_13_gram15 : Tree 12 := .split 3 0xa07440717130 0 5 (92276533657368) box11987_13_gram16 box11987_13_gram17
private theorem box11987_13_gram15_checked : box11987_13_gram15.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box11987_13_gram15_run box11987_13_gram15_left_eq box11987_13_gram15_right_eq box11987_13_gram16_checked box11987_13_gram17_checked

private def box11987_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram14_right.bind (run row11987Orientation.signs 3 0x327051707230))).map Grid.toRows)
private def box11987_13_gram24_run0 : Option (Grid 12) := box11987_13_gram24_run0Rows.map Grid.ofRows
private theorem box11987_13_gram24_run0_eq : (box11987_13_gram14_right.bind (run row11987Orientation.signs 3 0x327051707230)) = box11987_13_gram24_run0 := by decide +kernel

private theorem box11987_13_gram24_run : box11987_13_gram14_right.bind (run row11987Orientation.signs 3 0x327051707230) = box11987_13_gram24_run0 :=
  box11987_13_gram24_run0_eq

private def box11987_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram24_run0 0 0 0 5 (92276533657368) false).map Grid.toRows)
private def box11987_13_gram24_left : Option (Grid 12) := box11987_13_gram24_leftRows.map Grid.ofRows
private theorem box11987_13_gram24_left_eq : splitChild? row11987Orientation.signs box11987_13_gram24_run0 0 0 0 5 (92276533657368) false = box11987_13_gram24_left := by decide +kernel

private def box11987_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram24_run0 0 0 0 5 (92276533657368) true).map Grid.toRows)
private def box11987_13_gram24_right : Option (Grid 12) := box11987_13_gram24_rightRows.map Grid.ofRows
private theorem box11987_13_gram24_right_eq : splitChild? row11987Orientation.signs box11987_13_gram24_run0 0 0 0 5 (92276533657368) true = box11987_13_gram24_right := by decide +kernel

private theorem box11987_13_gram25_run : box11987_13_gram24_left.bind (run row11987Orientation.signs 0 0x0) = box11987_13_gram24_left :=
  run_from_zero row11987Orientation.signs 0 box11987_13_gram24_left

private def box11987_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram24_left 0 0 0 7 (107303009668011) false).map Grid.toRows)
private def box11987_13_gram25_left : Option (Grid 12) := box11987_13_gram25_leftRows.map Grid.ofRows
private theorem box11987_13_gram25_left_eq : splitChild? row11987Orientation.signs box11987_13_gram24_left 0 0 0 7 (107303009668011) false = box11987_13_gram25_left := by decide +kernel

private def box11987_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram24_left 0 0 0 7 (107303009668011) true).map Grid.toRows)
private def box11987_13_gram25_right : Option (Grid 12) := box11987_13_gram25_rightRows.map Grid.ofRows
private theorem box11987_13_gram25_right_eq : splitChild? row11987Orientation.signs box11987_13_gram24_left 0 0 0 7 (107303009668011) true = box11987_13_gram25_right := by decide +kernel

private def box11987_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram25_left.bind (run row11987Orientation.signs 9 0x5174825454a08470a0744271407121707130))).map Grid.toRows)
private def box11987_13_gram26_run0 : Option (Grid 12) := box11987_13_gram26_run0Rows.map Grid.ofRows
private theorem box11987_13_gram26_run0_eq : (box11987_13_gram25_left.bind (run row11987Orientation.signs 9 0x5174825454a08470a0744271407121707130)) = box11987_13_gram26_run0 := by decide +kernel

private theorem box11987_13_gram26_run : box11987_13_gram25_left.bind (run row11987Orientation.signs 9 0x5174825454a08470a0744271407121707130) = box11987_13_gram26_run0 :=
  box11987_13_gram26_run0_eq

private def box11987_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram26_run0 0 0 0 5 (81510826731528) false).map Grid.toRows)
private def box11987_13_gram26_left : Option (Grid 12) := box11987_13_gram26_leftRows.map Grid.ofRows
private theorem box11987_13_gram26_left_eq : splitChild? row11987Orientation.signs box11987_13_gram26_run0 0 0 0 5 (81510826731528) false = box11987_13_gram26_left := by decide +kernel

private def box11987_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram26_run0 0 0 0 5 (81510826731528) true).map Grid.toRows)
private def box11987_13_gram26_right : Option (Grid 12) := box11987_13_gram26_rightRows.map Grid.ofRows
private theorem box11987_13_gram26_right_eq : splitChild? row11987Orientation.signs box11987_13_gram26_run0 0 0 0 5 (81510826731528) true = box11987_13_gram26_right := by decide +kernel

private def box11987_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram26_left.bind (run row11987Orientation.signs 9 0x431043754075405154705370517074505120))).map Grid.toRows)
private def box11987_13_gram27_run0 : Option (Grid 12) := box11987_13_gram27_run0Rows.map Grid.ofRows
private theorem box11987_13_gram27_run0_eq : (box11987_13_gram26_left.bind (run row11987Orientation.signs 9 0x431043754075405154705370517074505120)) = box11987_13_gram27_run0 := by decide +kernel

private theorem box11987_13_gram27_run : box11987_13_gram26_left.bind (run row11987Orientation.signs 9 0x431043754075405154705370517074505120) = box11987_13_gram27_run0 :=
  box11987_13_gram27_run0_eq

def box11987_13_gram27 : Tree 12 := .close 9 0x431043754075405154705370517074505120
private theorem box11987_13_gram27_checked : box11987_13_gram27.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box11987_13_gram27_run (by decide +kernel)

private def box11987_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram26_right.bind (run row11987Orientation.signs 18 0x84a084505120a0b790a4b05454a0b4702170b0a77285a0758250a0b7b085b07580738750))).map Grid.toRows)
private def box11987_13_gram28_run0 : Option (Grid 12) := box11987_13_gram28_run0Rows.map Grid.ofRows
private theorem box11987_13_gram28_run0_eq : (box11987_13_gram26_right.bind (run row11987Orientation.signs 18 0x84a084505120a0b790a4b05454a0b4702170b0a77285a0758250a0b7b085b07580738750)) = box11987_13_gram28_run0 := by decide +kernel

private theorem box11987_13_gram28_run : box11987_13_gram26_right.bind (run row11987Orientation.signs 18 0x84a084505120a0b790a4b05454a0b4702170b0a77285a0758250a0b7b085b07580738750) = box11987_13_gram28_run0 :=
  box11987_13_gram28_run0_eq

private def box11987_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram28_run0 0 0 0 7 (101901634844729) false).map Grid.toRows)
private def box11987_13_gram28_left : Option (Grid 12) := box11987_13_gram28_leftRows.map Grid.ofRows
private theorem box11987_13_gram28_left_eq : splitChild? row11987Orientation.signs box11987_13_gram28_run0 0 0 0 7 (101901634844729) false = box11987_13_gram28_left := by decide +kernel

private def box11987_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram28_run0 0 0 0 7 (101901634844729) true).map Grid.toRows)
private def box11987_13_gram28_right : Option (Grid 12) := box11987_13_gram28_rightRows.map Grid.ofRows
private theorem box11987_13_gram28_right_eq : splitChild? row11987Orientation.signs box11987_13_gram28_run0 0 0 0 7 (101901634844729) true = box11987_13_gram28_right := by decide +kernel

private def box11987_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram28_left.bind (run row11987Orientation.signs 27 0xb086869460746472607276b174514051b170b85084506120b0755174b154b05461726072547142714071b17051702170745072507130))).map Grid.toRows)
private def box11987_13_gram29_run0 : Option (Grid 12) := box11987_13_gram29_run0Rows.map Grid.ofRows
private theorem box11987_13_gram29_run0_eq : (box11987_13_gram28_left.bind (run row11987Orientation.signs 27 0xb086869460746472607276b174514051b170b85084506120b0755174b154b05461726072547142714071b17051702170745072507130)) = box11987_13_gram29_run0 := by decide +kernel

private theorem box11987_13_gram29_run : box11987_13_gram28_left.bind (run row11987Orientation.signs 27 0xb086869460746472607276b174514051b170b85084506120b0755174b154b05461726072547142714071b17051702170745072507130) = box11987_13_gram29_run0 :=
  box11987_13_gram29_run0_eq

def box11987_13_gram29 : Tree 12 := .close 27 0xb086869460746472607276b174514051b170b85084506120b0755174b154b05461726072547142714071b17051702170745072507130
private theorem box11987_13_gram29_checked : box11987_13_gram29.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box11987_13_gram29_run (by decide +kernel)

private def box11987_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram28_right.bind (run row11987Orientation.signs 32 0x917497839183934274ba429892b6b985b2859384924384a095804370b450845082504250431095a8a0b7b875a875b0759084807342714071327081702170875072507130))).map Grid.toRows)
private def box11987_13_gram30_run0 : Option (Grid 12) := box11987_13_gram30_run0Rows.map Grid.ofRows
private theorem box11987_13_gram30_run0_eq : (box11987_13_gram28_right.bind (run row11987Orientation.signs 32 0x917497839183934274ba429892b6b985b2859384924384a095804370b450845082504250431095a8a0b7b875a875b0759084807342714071327081702170875072507130)) = box11987_13_gram30_run0 := by decide +kernel

private def box11987_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram30_run0.bind (run row11987Orientation.signs 2 0x91749783))).map Grid.toRows)
private def box11987_13_gram30_run32 : Option (Grid 12) := box11987_13_gram30_run32Rows.map Grid.ofRows
private theorem box11987_13_gram30_run32_eq : (box11987_13_gram30_run0.bind (run row11987Orientation.signs 2 0x91749783)) = box11987_13_gram30_run32 := by decide +kernel

private theorem box11987_13_gram30_run : box11987_13_gram28_right.bind (run row11987Orientation.signs 34 0x917497839183934274ba429892b6b985b2859384924384a095804370b450845082504250431095a8a0b7b875a875b0759084807342714071327081702170875072507130) = box11987_13_gram30_run32 :=
  run_from_eq row11987Orientation.signs 32 2 0x917497839183934274ba429892b6b985b2859384924384a095804370b450845082504250431095a8a0b7b875a875b0759084807342714071327081702170875072507130 box11987_13_gram30_run0_eq (box11987_13_gram30_run32_eq)

def box11987_13_gram30 : Tree 12 := .close 34 0x917497839183934274ba429892b6b985b2859384924384a095804370b450845082504250431095a8a0b7b875a875b0759084807342714071327081702170875072507130
private theorem box11987_13_gram30_checked : box11987_13_gram30.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box11987_13_gram30_run (by decide +kernel)

def box11987_13_gram28 : Tree 12 := .split 18 0x84a084505120a0b790a4b05454a0b4702170b0a77285a0758250a0b7b085b07580738750 0 7 (101901634844729) box11987_13_gram29 box11987_13_gram30
private theorem box11987_13_gram28_checked : box11987_13_gram28.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box11987_13_gram28_run box11987_13_gram28_left_eq box11987_13_gram28_right_eq box11987_13_gram29_checked box11987_13_gram30_checked

def box11987_13_gram26 : Tree 12 := .split 9 0x5174825454a08470a0744271407121707130 0 5 (81510826731528) box11987_13_gram27 box11987_13_gram28
private theorem box11987_13_gram26_checked : box11987_13_gram26.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box11987_13_gram26_run box11987_13_gram26_left_eq box11987_13_gram26_right_eq box11987_13_gram27_checked box11987_13_gram28_checked

private def box11987_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram25_right.bind (run row11987Orientation.signs 23 0x76b242716120b27676b2b1702130b2858250a0b7b276b875b0758273807361726072407132702170875072307130))).map Grid.toRows)
private def box11987_13_gram31_run0 : Option (Grid 12) := box11987_13_gram31_run0Rows.map Grid.ofRows
private theorem box11987_13_gram31_run0_eq : (box11987_13_gram25_right.bind (run row11987Orientation.signs 23 0x76b242716120b27676b2b1702130b2858250a0b7b276b875b0758273807361726072407132702170875072307130)) = box11987_13_gram31_run0 := by decide +kernel

private theorem box11987_13_gram31_run : box11987_13_gram25_right.bind (run row11987Orientation.signs 23 0x76b242716120b27676b2b1702130b2858250a0b7b276b875b0758273807361726072407132702170875072307130) = box11987_13_gram31_run0 :=
  box11987_13_gram31_run0_eq

private def box11987_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram31_run0 0 0 0 5 (81510826731528) false).map Grid.toRows)
private def box11987_13_gram31_left : Option (Grid 12) := box11987_13_gram31_leftRows.map Grid.ofRows
private theorem box11987_13_gram31_left_eq : splitChild? row11987Orientation.signs box11987_13_gram31_run0 0 0 0 5 (81510826731528) false = box11987_13_gram31_left := by decide +kernel

private def box11987_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram31_run0 0 0 0 5 (81510826731528) true).map Grid.toRows)
private def box11987_13_gram31_right : Option (Grid 12) := box11987_13_gram31_rightRows.map Grid.ofRows
private theorem box11987_13_gram31_right_eq : splitChild? row11987Orientation.signs box11987_13_gram31_run0 0 0 0 5 (81510826731528) true = box11987_13_gram31_right := by decide +kernel

private def box11987_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram31_left.bind (run row11987Orientation.signs 32 0x764164988496869486a364726372617276b1427184a0845042502130321063a8a6b7a3b7a0b7b375b175869461745174b154b05464726372617276b14271403184a054a0437021502130531043103210a0b7b4a5b17561745174b154b0546472617276b1403154a043708450b4a5b1755174b154617276b1b451403154a04370425064204310a0b7b175b075a0755174b1545471403154a0b4704370517051204310))).map Grid.toRows)
private def box11987_13_gram32_run0 : Option (Grid 12) := box11987_13_gram32_run0Rows.map Grid.ofRows
private theorem box11987_13_gram32_run0_eq : (box11987_13_gram31_left.bind (run row11987Orientation.signs 32 0x764164988496869486a364726372617276b1427184a0845042502130321063a8a6b7a3b7a0b7b375b175869461745174b154b05464726372617276b14271403184a054a0437021502130531043103210a0b7b4a5b17561745174b154b0546472617276b1403154a043708450b4a5b1755174b154617276b1b451403154a04370425064204310a0b7b175b075a0755174b1545471403154a0b4704370517051204310)) = box11987_13_gram32_run0 := by decide +kernel

private def box11987_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram32_run0.bind (run row11987Orientation.signs 32 0x764164988496869486a364726372617276b1427184a0845042502130321063a8a6b7a3b7a0b7b375b175869461745174b154b05464726372617276b14271403184a054a0437021502130531043103210a0b7b4a5b17561745174b154b05464726172))).map Grid.toRows)
private def box11987_13_gram32_run32 : Option (Grid 12) := box11987_13_gram32_run32Rows.map Grid.ofRows
private theorem box11987_13_gram32_run32_eq : (box11987_13_gram32_run0.bind (run row11987Orientation.signs 32 0x764164988496869486a364726372617276b1427184a0845042502130321063a8a6b7a3b7a0b7b375b175869461745174b154b05464726372617276b14271403184a054a0437021502130531043103210a0b7b4a5b17561745174b154b05464726172)) = box11987_13_gram32_run32 := by decide +kernel

private def box11987_13_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram32_run32.bind (run row11987Orientation.signs 17 0x764164988496869486a364726372617276b1427184a0845042502130321063a8a6b7))).map Grid.toRows)
private def box11987_13_gram32_run64 : Option (Grid 12) := box11987_13_gram32_run64Rows.map Grid.ofRows
private theorem box11987_13_gram32_run64_eq : (box11987_13_gram32_run32.bind (run row11987Orientation.signs 17 0x764164988496869486a364726372617276b1427184a0845042502130321063a8a6b7)) = box11987_13_gram32_run64 := by decide +kernel

private theorem box11987_13_gram32_run : box11987_13_gram31_left.bind (run row11987Orientation.signs 81 0x764164988496869486a364726372617276b1427184a0845042502130321063a8a6b7a3b7a0b7b375b175869461745174b154b05464726372617276b14271403184a054a0437021502130531043103210a0b7b4a5b17561745174b154b0546472617276b1403154a043708450b4a5b1755174b154617276b1b451403154a04370425064204310a0b7b175b075a0755174b1545471403154a0b4704370517051204310) = box11987_13_gram32_run64 :=
  run_from_eq row11987Orientation.signs 32 49 0x764164988496869486a364726372617276b1427184a0845042502130321063a8a6b7a3b7a0b7b375b175869461745174b154b05464726372617276b14271403184a054a0437021502130531043103210a0b7b4a5b17561745174b154b0546472617276b1403154a043708450b4a5b1755174b154617276b1b451403154a04370425064204310a0b7b175b075a0755174b1545471403154a0b4704370517051204310 box11987_13_gram32_run0_eq (run_from_eq row11987Orientation.signs 32 17 0x764164988496869486a364726372617276b1427184a0845042502130321063a8a6b7a3b7a0b7b375b175869461745174b154b05464726372617276b14271403184a054a0437021502130531043103210a0b7b4a5b17561745174b154b05464726172 box11987_13_gram32_run32_eq (box11987_13_gram32_run64_eq))

def box11987_13_gram32 : Tree 12 := .close 81 0x764164988496869486a364726372617276b1427184a0845042502130321063a8a6b7a3b7a0b7b375b175869461745174b154b05464726372617276b14271403184a054a0437021502130531043103210a0b7b4a5b17561745174b154b0546472617276b1403154a043708450b4a5b1755174b154617276b1b451403154a04370425064204310a0b7b175b075a0755174b1545471403154a0b4704370517051204310
private theorem box11987_13_gram32_checked : box11987_13_gram32.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box11987_13_gram32_run (by decide +kernel)

private def box11987_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram31_right.bind (run row11987Orientation.signs 23 0x429892b6b985924395804370908490a4938484a0845082504250431095a8a0b7b285a085b875b075807387508250))).map Grid.toRows)
private def box11987_13_gram33_run0 : Option (Grid 12) := box11987_13_gram33_run0Rows.map Grid.ofRows
private theorem box11987_13_gram33_run0_eq : (box11987_13_gram31_right.bind (run row11987Orientation.signs 23 0x429892b6b985924395804370908490a4938484a0845082504250431095a8a0b7b285a085b875b075807387508250)) = box11987_13_gram33_run0 := by decide +kernel

private theorem box11987_13_gram33_run : box11987_13_gram31_right.bind (run row11987Orientation.signs 23 0x429892b6b985924395804370908490a4938484a0845082504250431095a8a0b7b285a085b875b075807387508250) = box11987_13_gram33_run0 :=
  box11987_13_gram33_run0_eq

def box11987_13_gram33 : Tree 12 := .close 23 0x429892b6b985924395804370908490a4938484a0845082504250431095a8a0b7b285a085b875b075807387508250
private theorem box11987_13_gram33_checked : box11987_13_gram33.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box11987_13_gram33_run (by decide +kernel)

def box11987_13_gram31 : Tree 12 := .split 23 0x76b242716120b27676b2b1702130b2858250a0b7b276b875b0758273807361726072407132702170875072307130 0 5 (81510826731528) box11987_13_gram32 box11987_13_gram33
private theorem box11987_13_gram31_checked : box11987_13_gram31.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box11987_13_gram31_run box11987_13_gram31_left_eq box11987_13_gram31_right_eq box11987_13_gram32_checked box11987_13_gram33_checked

def box11987_13_gram25 : Tree 12 := .split 0 0x0 0 7 (107303009668011) box11987_13_gram26 box11987_13_gram31
private theorem box11987_13_gram25_checked : box11987_13_gram25.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box11987_13_gram25_run box11987_13_gram25_left_eq box11987_13_gram25_right_eq box11987_13_gram26_checked box11987_13_gram31_checked

private def box11987_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram24_right.bind (run row11987Orientation.signs 7 0xb085a085b875b075a07582738750))).map Grid.toRows)
private def box11987_13_gram34_run0 : Option (Grid 12) := box11987_13_gram34_run0Rows.map Grid.ofRows
private theorem box11987_13_gram34_run0_eq : (box11987_13_gram24_right.bind (run row11987Orientation.signs 7 0xb085a085b875b075a07582738750)) = box11987_13_gram34_run0 := by decide +kernel

private theorem box11987_13_gram34_run : box11987_13_gram24_right.bind (run row11987Orientation.signs 7 0xb085a085b875b075a07582738750) = box11987_13_gram34_run0 :=
  box11987_13_gram34_run0_eq

private def box11987_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram34_run0 0 0 0 7 (107303009668011) false).map Grid.toRows)
private def box11987_13_gram34_left : Option (Grid 12) := box11987_13_gram34_leftRows.map Grid.ofRows
private theorem box11987_13_gram34_left_eq : splitChild? row11987Orientation.signs box11987_13_gram34_run0 0 0 0 7 (107303009668011) false = box11987_13_gram34_left := by decide +kernel

private def box11987_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram34_run0 0 0 0 7 (107303009668011) true).map Grid.toRows)
private def box11987_13_gram34_right : Option (Grid 12) := box11987_13_gram34_rightRows.map Grid.ofRows
private theorem box11987_13_gram34_right_eq : splitChild? row11987Orientation.signs box11987_13_gram34_run0 0 0 0 7 (107303009668011) true = box11987_13_gram34_right := by decide +kernel

private def box11987_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram34_left.bind (run row11987Orientation.signs 19 0x90529042429892b6b98592859580b2859084427184a084508250a0b790a48073407121707130))).map Grid.toRows)
private def box11987_13_gram35_run0 : Option (Grid 12) := box11987_13_gram35_run0Rows.map Grid.ofRows
private theorem box11987_13_gram35_run0_eq : (box11987_13_gram34_left.bind (run row11987Orientation.signs 19 0x90529042429892b6b98592859580b2859084427184a084508250a0b790a48073407121707130)) = box11987_13_gram35_run0 := by decide +kernel

private theorem box11987_13_gram35_run : box11987_13_gram34_left.bind (run row11987Orientation.signs 19 0x90529042429892b6b98592859580b2859084427184a084508250a0b790a48073407121707130) = box11987_13_gram35_run0 :=
  box11987_13_gram35_run0_eq

def box11987_13_gram35 : Tree 12 := .close 19 0x90529042429892b6b98592859580b2859084427184a084508250a0b790a48073407121707130
private theorem box11987_13_gram35_checked : box11987_13_gram35.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box11987_13_gram35_run (by decide +kernel)

private def box11987_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram34_right.bind (run row11987Orientation.signs 32 0x869486b2647276b1427186b084a074a082a042a0b180a2508250b13021306120b3a8a0b750b781b5b285b875a875b175b07582738073617260724071327051702170875072307130))).map Grid.toRows)
private def box11987_13_gram36_run0 : Option (Grid 12) := box11987_13_gram36_run0Rows.map Grid.ofRows
private theorem box11987_13_gram36_run0_eq : (box11987_13_gram34_right.bind (run row11987Orientation.signs 32 0x869486b2647276b1427186b084a074a082a042a0b180a2508250b13021306120b3a8a0b750b781b5b285b875a875b175b07582738073617260724071327051702170875072307130)) = box11987_13_gram36_run0 := by decide +kernel

private def box11987_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram36_run0.bind (run row11987Orientation.signs 4 0x869486b2647276b1))).map Grid.toRows)
private def box11987_13_gram36_run32 : Option (Grid 12) := box11987_13_gram36_run32Rows.map Grid.ofRows
private theorem box11987_13_gram36_run32_eq : (box11987_13_gram36_run0.bind (run row11987Orientation.signs 4 0x869486b2647276b1)) = box11987_13_gram36_run32 := by decide +kernel

private theorem box11987_13_gram36_run : box11987_13_gram34_right.bind (run row11987Orientation.signs 36 0x869486b2647276b1427186b084a074a082a042a0b180a2508250b13021306120b3a8a0b750b781b5b285b875a875b175b07582738073617260724071327051702170875072307130) = box11987_13_gram36_run32 :=
  run_from_eq row11987Orientation.signs 32 4 0x869486b2647276b1427186b084a074a082a042a0b180a2508250b13021306120b3a8a0b750b781b5b285b875a875b175b07582738073617260724071327051702170875072307130 box11987_13_gram36_run0_eq (box11987_13_gram36_run32_eq)

def box11987_13_gram36 : Tree 12 := .close 36 0x869486b2647276b1427186b084a074a082a042a0b180a2508250b13021306120b3a8a0b750b781b5b285b875a875b175b07582738073617260724071327051702170875072307130
private theorem box11987_13_gram36_checked : box11987_13_gram36.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box11987_13_gram36_run (by decide +kernel)

def box11987_13_gram34 : Tree 12 := .split 7 0xb085a085b875b075a07582738750 0 7 (107303009668011) box11987_13_gram35 box11987_13_gram36
private theorem box11987_13_gram34_checked : box11987_13_gram34.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box11987_13_gram34_run box11987_13_gram34_left_eq box11987_13_gram34_right_eq box11987_13_gram35_checked box11987_13_gram36_checked

def box11987_13_gram24 : Tree 12 := .split 3 0x327051707230 0 5 (92276533657368) box11987_13_gram25 box11987_13_gram34
private theorem box11987_13_gram24_checked : box11987_13_gram24.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box11987_13_gram24_run box11987_13_gram24_left_eq box11987_13_gram24_right_eq box11987_13_gram25_checked box11987_13_gram34_checked

def box11987_13_gram14 : Tree 12 := .split 1 0xa085 0 7 (96500260021448) box11987_13_gram15 box11987_13_gram24
private theorem box11987_13_gram14_checked : box11987_13_gram14.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box11987_13_gram14_run box11987_13_gram14_left_eq box11987_13_gram14_right_eq box11987_13_gram15_checked box11987_13_gram24_checked

def box11987_13_gram10 : Tree 12 := .split 4 0x42102130b0724071 0 5 (70745119805688) box11987_13_gram11 box11987_13_gram14
private theorem box11987_13_gram10_checked : box11987_13_gram10.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box11987_13_gram10_run box11987_13_gram10_left_eq box11987_13_gram10_right_eq box11987_13_gram11_checked box11987_13_gram14_checked

def box11987_13_gram2 : Tree 12 := .split 0 0x0 0 7 (74894760728321) box11987_13_gram3 box11987_13_gram10
theorem box11987_13_gram2_checked : box11987_13_gram2.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box11987_13_gram2_run box11987_13_gram2_left_eq box11987_13_gram2_right_eq box11987_13_gram3_checked box11987_13_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
