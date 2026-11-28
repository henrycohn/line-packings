module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box09.Bounds

/-! # Gram checks for row 27136 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27136_9_gram1_run : box27136_9_gram0_left.bind (run row27136Orientation.signs 0 0x0) = box27136_9_gram0_left :=
  run_from_zero row27136Orientation.signs 0 box27136_9_gram0_left

private def box27136_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram0_left 0 0 4 7 (-113236924568395) false).map Grid.toRows)
private def box27136_9_gram1_left : Option (Grid 12) := box27136_9_gram1_leftRows.map Grid.ofRows
private theorem box27136_9_gram1_left_eq : splitChild? row27136Orientation.signs box27136_9_gram0_left 0 0 4 7 (-113236924568395) false = box27136_9_gram1_left := by decide +kernel

private def box27136_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram0_left 0 0 4 7 (-113236924568395) true).map Grid.toRows)
private def box27136_9_gram1_right : Option (Grid 12) := box27136_9_gram1_rightRows.map Grid.ofRows
private theorem box27136_9_gram1_right_eq : splitChild? row27136Orientation.signs box27136_9_gram0_left 0 0 4 7 (-113236924568395) true = box27136_9_gram1_right := by decide +kernel

private def box27136_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram1_left.bind (run row27136Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box27136_9_gram2_run0 : Option (Grid 12) := box27136_9_gram2_run0Rows.map Grid.ofRows
private theorem box27136_9_gram2_run0_eq : (box27136_9_gram1_left.bind (run row27136Orientation.signs 1 0x97a4)) = box27136_9_gram2_run0 := by decide +kernel

private theorem box27136_9_gram2_run : box27136_9_gram1_left.bind (run row27136Orientation.signs 1 0x97a4) = box27136_9_gram2_run0 :=
  box27136_9_gram2_run0_eq

def box27136_9_gram2 : Tree 12 := .close 1 0x97a4
private theorem box27136_9_gram2_checked : box27136_9_gram2.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box27136_9_gram2_run (by decide +kernel)

private def box27136_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram1_right.bind (run row27136Orientation.signs 3 0xb198b9a3a974))).map Grid.toRows)
private def box27136_9_gram3_run0 : Option (Grid 12) := box27136_9_gram3_run0Rows.map Grid.ofRows
private theorem box27136_9_gram3_run0_eq : (box27136_9_gram1_right.bind (run row27136Orientation.signs 3 0xb198b9a3a974)) = box27136_9_gram3_run0 := by decide +kernel

private theorem box27136_9_gram3_run : box27136_9_gram1_right.bind (run row27136Orientation.signs 3 0xb198b9a3a974) = box27136_9_gram3_run0 :=
  box27136_9_gram3_run0_eq

private def box27136_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram3_run0 0 0 3 7 (72551732516032) false).map Grid.toRows)
private def box27136_9_gram3_left : Option (Grid 12) := box27136_9_gram3_leftRows.map Grid.ofRows
private theorem box27136_9_gram3_left_eq : splitChild? row27136Orientation.signs box27136_9_gram3_run0 0 0 3 7 (72551732516032) false = box27136_9_gram3_left := by decide +kernel

private def box27136_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram3_run0 0 0 3 7 (72551732516032) true).map Grid.toRows)
private def box27136_9_gram3_right : Option (Grid 12) := box27136_9_gram3_rightRows.map Grid.ofRows
private theorem box27136_9_gram3_right_eq : splitChild? row27136Orientation.signs box27136_9_gram3_run0 0 0 3 7 (72551732516032) true = box27136_9_gram3_right := by decide +kernel

private def box27136_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram3_left.bind (run row27136Orientation.signs 3 0xba7575a3b783))).map Grid.toRows)
private def box27136_9_gram4_run0 : Option (Grid 12) := box27136_9_gram4_run0Rows.map Grid.ofRows
private theorem box27136_9_gram4_run0_eq : (box27136_9_gram3_left.bind (run row27136Orientation.signs 3 0xba7575a3b783)) = box27136_9_gram4_run0 := by decide +kernel

private theorem box27136_9_gram4_run : box27136_9_gram3_left.bind (run row27136Orientation.signs 3 0xba7575a3b783) = box27136_9_gram4_run0 :=
  box27136_9_gram4_run0_eq

def box27136_9_gram4 : Tree 12 := .close 3 0xba7575a3b783
private theorem box27136_9_gram4_checked : box27136_9_gram4.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box27136_9_gram4_run (by decide +kernel)

private def box27136_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram3_right.bind (run row27136Orientation.signs 1 0xb783))).map Grid.toRows)
private def box27136_9_gram5_run0 : Option (Grid 12) := box27136_9_gram5_run0Rows.map Grid.ofRows
private theorem box27136_9_gram5_run0_eq : (box27136_9_gram3_right.bind (run row27136Orientation.signs 1 0xb783)) = box27136_9_gram5_run0 := by decide +kernel

private theorem box27136_9_gram5_run : box27136_9_gram3_right.bind (run row27136Orientation.signs 1 0xb783) = box27136_9_gram5_run0 :=
  box27136_9_gram5_run0_eq

private def box27136_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram5_run0 0 0 4 7 (-68277165715155) false).map Grid.toRows)
private def box27136_9_gram5_left : Option (Grid 12) := box27136_9_gram5_leftRows.map Grid.ofRows
private theorem box27136_9_gram5_left_eq : splitChild? row27136Orientation.signs box27136_9_gram5_run0 0 0 4 7 (-68277165715155) false = box27136_9_gram5_left := by decide +kernel

private def box27136_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram5_run0 0 0 4 7 (-68277165715155) true).map Grid.toRows)
private def box27136_9_gram5_right : Option (Grid 12) := box27136_9_gram5_rightRows.map Grid.ofRows
private theorem box27136_9_gram5_right_eq : splitChild? row27136Orientation.signs box27136_9_gram5_run0 0 0 4 7 (-68277165715155) true = box27136_9_gram5_right := by decide +kernel

private def box27136_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram5_left.bind (run row27136Orientation.signs 5 0xb05171a4a1947194a974))).map Grid.toRows)
private def box27136_9_gram6_run0 : Option (Grid 12) := box27136_9_gram6_run0Rows.map Grid.ofRows
private theorem box27136_9_gram6_run0_eq : (box27136_9_gram5_left.bind (run row27136Orientation.signs 5 0xb05171a4a1947194a974)) = box27136_9_gram6_run0 := by decide +kernel

private theorem box27136_9_gram6_run : box27136_9_gram5_left.bind (run row27136Orientation.signs 5 0xb05171a4a1947194a974) = box27136_9_gram6_run0 :=
  box27136_9_gram6_run0_eq

private def box27136_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram6_run0 0 0 3 7 (95040150798000) false).map Grid.toRows)
private def box27136_9_gram6_left : Option (Grid 12) := box27136_9_gram6_leftRows.map Grid.ofRows
private theorem box27136_9_gram6_left_eq : splitChild? row27136Orientation.signs box27136_9_gram6_run0 0 0 3 7 (95040150798000) false = box27136_9_gram6_left := by decide +kernel

private def box27136_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram6_run0 0 0 3 7 (95040150798000) true).map Grid.toRows)
private def box27136_9_gram6_right : Option (Grid 12) := box27136_9_gram6_rightRows.map Grid.ofRows
private theorem box27136_9_gram6_right_eq : splitChild? row27136Orientation.signs box27136_9_gram6_run0 0 0 3 7 (95040150798000) true = box27136_9_gram6_right := by decide +kernel

private def box27136_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram6_left.bind (run row27136Orientation.signs 3 0x97a4a9739371))).map Grid.toRows)
private def box27136_9_gram7_run0 : Option (Grid 12) := box27136_9_gram7_run0Rows.map Grid.ofRows
private theorem box27136_9_gram7_run0_eq : (box27136_9_gram6_left.bind (run row27136Orientation.signs 3 0x97a4a9739371)) = box27136_9_gram7_run0 := by decide +kernel

private theorem box27136_9_gram7_run : box27136_9_gram6_left.bind (run row27136Orientation.signs 3 0x97a4a9739371) = box27136_9_gram7_run0 :=
  box27136_9_gram7_run0_eq

def box27136_9_gram7 : Tree 12 := .close 3 0x97a4a9739371
private theorem box27136_9_gram7_checked : box27136_9_gram7.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box27136_9_gram7_run (by decide +kernel)

private def box27136_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram6_right.bind (run row27136Orientation.signs 6 0x904380439374b7a384738273))).map Grid.toRows)
private def box27136_9_gram8_run0 : Option (Grid 12) := box27136_9_gram8_run0Rows.map Grid.ofRows
private theorem box27136_9_gram8_run0_eq : (box27136_9_gram6_right.bind (run row27136Orientation.signs 6 0x904380439374b7a384738273)) = box27136_9_gram8_run0 := by decide +kernel

private theorem box27136_9_gram8_run : box27136_9_gram6_right.bind (run row27136Orientation.signs 6 0x904380439374b7a384738273) = box27136_9_gram8_run0 :=
  box27136_9_gram8_run0_eq

private def box27136_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram8_run0 0 0 4 7 (-90757045141775) false).map Grid.toRows)
private def box27136_9_gram8_left : Option (Grid 12) := box27136_9_gram8_leftRows.map Grid.ofRows
private theorem box27136_9_gram8_left_eq : splitChild? row27136Orientation.signs box27136_9_gram8_run0 0 0 4 7 (-90757045141775) false = box27136_9_gram8_left := by decide +kernel

private def box27136_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram8_run0 0 0 4 7 (-90757045141775) true).map Grid.toRows)
private def box27136_9_gram8_right : Option (Grid 12) := box27136_9_gram8_rightRows.map Grid.ofRows
private theorem box27136_9_gram8_right_eq : splitChild? row27136Orientation.signs box27136_9_gram8_run0 0 0 4 7 (-90757045141775) true = box27136_9_gram8_right := by decide +kernel

private def box27136_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram8_left.bind (run row27136Orientation.signs 28 0x732032ba70bab7a9b0a9a297b296927670a4a974a074b9a3b07376929271a04121902180a19797a471a471947094a9749374907480737043))).map Grid.toRows)
private def box27136_9_gram9_run0 : Option (Grid 12) := box27136_9_gram9_run0Rows.map Grid.ofRows
private theorem box27136_9_gram9_run0_eq : (box27136_9_gram8_left.bind (run row27136Orientation.signs 28 0x732032ba70bab7a9b0a9a297b296927670a4a974a074b9a3b07376929271a04121902180a19797a471a471947094a9749374907480737043)) = box27136_9_gram9_run0 := by decide +kernel

private theorem box27136_9_gram9_run : box27136_9_gram8_left.bind (run row27136Orientation.signs 28 0x732032ba70bab7a9b0a9a297b296927670a4a974a074b9a3b07376929271a04121902180a19797a471a471947094a9749374907480737043) = box27136_9_gram9_run0 :=
  box27136_9_gram9_run0_eq

def box27136_9_gram9 : Tree 12 := .close 28 0x732032ba70bab7a9b0a9a297b296927670a4a974a074b9a3b07376929271a04121902180a19797a471a471947094a9749374907480737043
private theorem box27136_9_gram9_checked : box27136_9_gram9.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box27136_9_gram9_run (by decide +kernel)

private def box27136_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram8_right.bind (run row27136Orientation.signs 10 0xb0a9a041a1749174b0a3b4a771a4a194a094a974))).map Grid.toRows)
private def box27136_9_gram10_run0 : Option (Grid 12) := box27136_9_gram10_run0Rows.map Grid.ofRows
private theorem box27136_9_gram10_run0_eq : (box27136_9_gram8_right.bind (run row27136Orientation.signs 10 0xb0a9a041a1749174b0a3b4a771a4a194a094a974)) = box27136_9_gram10_run0 := by decide +kernel

private theorem box27136_9_gram10_run : box27136_9_gram8_right.bind (run row27136Orientation.signs 10 0xb0a9a041a1749174b0a3b4a771a4a194a094a974) = box27136_9_gram10_run0 :=
  box27136_9_gram10_run0_eq

private def box27136_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram10_run0 0 0 3 7 (106284359938984) false).map Grid.toRows)
private def box27136_9_gram10_left : Option (Grid 12) := box27136_9_gram10_leftRows.map Grid.ofRows
private theorem box27136_9_gram10_left_eq : splitChild? row27136Orientation.signs box27136_9_gram10_run0 0 0 3 7 (106284359938984) false = box27136_9_gram10_left := by decide +kernel

private def box27136_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram10_run0 0 0 3 7 (106284359938984) true).map Grid.toRows)
private def box27136_9_gram10_right : Option (Grid 12) := box27136_9_gram10_rightRows.map Grid.ofRows
private theorem box27136_9_gram10_right_eq : splitChild? row27136Orientation.signs box27136_9_gram10_run0 0 0 3 7 (106284359938984) true = box27136_9_gram10_right := by decide +kernel

private def box27136_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram10_left.bind (run row27136Orientation.signs 22 0xb0a4b074b7a3b4a370a3ba73a0737043b4a1b781b471a341a04170417431b198b1a5a174b9a3b7a381737143))).map Grid.toRows)
private def box27136_9_gram11_run0 : Option (Grid 12) := box27136_9_gram11_run0Rows.map Grid.ofRows
private theorem box27136_9_gram11_run0_eq : (box27136_9_gram10_left.bind (run row27136Orientation.signs 22 0xb0a4b074b7a3b4a370a3ba73a0737043b4a1b781b471a341a04170417431b198b1a5a174b9a3b7a381737143)) = box27136_9_gram11_run0 := by decide +kernel

private theorem box27136_9_gram11_run : box27136_9_gram10_left.bind (run row27136Orientation.signs 22 0xb0a4b074b7a3b4a370a3ba73a0737043b4a1b781b471a341a04170417431b198b1a5a174b9a3b7a381737143) = box27136_9_gram11_run0 :=
  box27136_9_gram11_run0_eq

def box27136_9_gram11 : Tree 12 := .close 22 0xb0a4b074b7a3b4a370a3ba73a0737043b4a1b781b471a341a04170417431b198b1a5a174b9a3b7a381737143
private theorem box27136_9_gram11_checked : box27136_9_gram11.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box27136_9_gram11_run (by decide +kernel)

private def box27136_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram10_right.bind (run row27136Orientation.signs 4 0xb4a0b9a375ba9374))).map Grid.toRows)
private def box27136_9_gram12_run0 : Option (Grid 12) := box27136_9_gram12_run0Rows.map Grid.ofRows
private theorem box27136_9_gram12_run0_eq : (box27136_9_gram10_right.bind (run row27136Orientation.signs 4 0xb4a0b9a375ba9374)) = box27136_9_gram12_run0 := by decide +kernel

private theorem box27136_9_gram12_run : box27136_9_gram10_right.bind (run row27136Orientation.signs 4 0xb4a0b9a375ba9374) = box27136_9_gram12_run0 :=
  box27136_9_gram12_run0_eq

private def box27136_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram12_run0 0 0 4 7 (-79517105428465) false).map Grid.toRows)
private def box27136_9_gram12_left : Option (Grid 12) := box27136_9_gram12_leftRows.map Grid.ofRows
private theorem box27136_9_gram12_left_eq : splitChild? row27136Orientation.signs box27136_9_gram12_run0 0 0 4 7 (-79517105428465) false = box27136_9_gram12_left := by decide +kernel

private def box27136_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram12_run0 0 0 4 7 (-79517105428465) true).map Grid.toRows)
private def box27136_9_gram12_right : Option (Grid 12) := box27136_9_gram12_rightRows.map Grid.ofRows
private theorem box27136_9_gram12_right_eq : splitChild? row27136Orientation.signs box27136_9_gram12_run0 0 0 4 7 (-79517105428465) true = box27136_9_gram12_right := by decide +kernel

private def box27136_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram12_left.bind (run row27136Orientation.signs 25 0xb75375415341b740b7a954a775a4a97475b354b3b473b9a0b4a0b740b7a9b0a954a797a471a470a4a974a0749074b0737043))).map Grid.toRows)
private def box27136_9_gram13_run0 : Option (Grid 12) := box27136_9_gram13_run0Rows.map Grid.ofRows
private theorem box27136_9_gram13_run0_eq : (box27136_9_gram12_left.bind (run row27136Orientation.signs 25 0xb75375415341b740b7a954a775a4a97475b354b3b473b9a0b4a0b740b7a9b0a954a797a471a470a4a974a0749074b0737043)) = box27136_9_gram13_run0 := by decide +kernel

private theorem box27136_9_gram13_run : box27136_9_gram12_left.bind (run row27136Orientation.signs 25 0xb75375415341b740b7a954a775a4a97475b354b3b473b9a0b4a0b740b7a9b0a954a797a471a470a4a974a0749074b0737043) = box27136_9_gram13_run0 :=
  box27136_9_gram13_run0_eq

def box27136_9_gram13 : Tree 12 := .close 25 0xb75375415341b740b7a954a775a4a97475b354b3b473b9a0b4a0b740b7a9b0a954a797a471a470a4a974a0749074b0737043
private theorem box27136_9_gram13_checked : box27136_9_gram13.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box27136_9_gram13_run (by decide +kernel)

private def box27136_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram12_right.bind (run row27136Orientation.signs 15 0xba74b7a3b4a3b7a1b4a1b471ba51a341b198b1a571a4a174917481737143))).map Grid.toRows)
private def box27136_9_gram14_run0 : Option (Grid 12) := box27136_9_gram14_run0Rows.map Grid.ofRows
private theorem box27136_9_gram14_run0_eq : (box27136_9_gram12_right.bind (run row27136Orientation.signs 15 0xba74b7a3b4a3b7a1b4a1b471ba51a341b198b1a571a4a174917481737143)) = box27136_9_gram14_run0 := by decide +kernel

private theorem box27136_9_gram14_run : box27136_9_gram12_right.bind (run row27136Orientation.signs 15 0xba74b7a3b4a3b7a1b4a1b471ba51a341b198b1a571a4a174917481737143) = box27136_9_gram14_run0 :=
  box27136_9_gram14_run0_eq

def box27136_9_gram14 : Tree 12 := .close 15 0xba74b7a3b4a3b7a1b4a1b471ba51a341b198b1a571a4a174917481737143
private theorem box27136_9_gram14_checked : box27136_9_gram14.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box27136_9_gram14_run (by decide +kernel)

def box27136_9_gram12 : Tree 12 := .split 4 0xb4a0b9a375ba9374 4 7 (-79517105428465) box27136_9_gram13 box27136_9_gram14
private theorem box27136_9_gram12_checked : box27136_9_gram12.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box27136_9_gram12_run box27136_9_gram12_left_eq box27136_9_gram12_right_eq box27136_9_gram13_checked box27136_9_gram14_checked

def box27136_9_gram10 : Tree 12 := .split 10 0xb0a9a041a1749174b0a3b4a771a4a194a094a974 3 7 (106284359938984) box27136_9_gram11 box27136_9_gram12
private theorem box27136_9_gram10_checked : box27136_9_gram10.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box27136_9_gram10_run box27136_9_gram10_left_eq box27136_9_gram10_right_eq box27136_9_gram11_checked box27136_9_gram12_checked

def box27136_9_gram8 : Tree 12 := .split 6 0x904380439374b7a384738273 4 7 (-90757045141775) box27136_9_gram9 box27136_9_gram10
private theorem box27136_9_gram8_checked : box27136_9_gram8.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box27136_9_gram8_run box27136_9_gram8_left_eq box27136_9_gram8_right_eq box27136_9_gram9_checked box27136_9_gram10_checked

def box27136_9_gram6 : Tree 12 := .split 5 0xb05171a4a1947194a974 3 7 (95040150798000) box27136_9_gram7 box27136_9_gram8
private theorem box27136_9_gram6_checked : box27136_9_gram6.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box27136_9_gram6_run box27136_9_gram6_left_eq box27136_9_gram6_right_eq box27136_9_gram7_checked box27136_9_gram8_checked

private def box27136_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram5_right.bind (run row27136Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27136_9_gram15_run0 : Option (Grid 12) := box27136_9_gram15_run0Rows.map Grid.ofRows
private theorem box27136_9_gram15_run0_eq : (box27136_9_gram5_right.bind (run row27136Orientation.signs 1 0xb051)) = box27136_9_gram15_run0 := by decide +kernel

private theorem box27136_9_gram15_run : box27136_9_gram5_right.bind (run row27136Orientation.signs 1 0xb051) = box27136_9_gram15_run0 :=
  box27136_9_gram15_run0_eq

private def box27136_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram15_run0 0 0 3 7 (95040150798000) false).map Grid.toRows)
private def box27136_9_gram15_left : Option (Grid 12) := box27136_9_gram15_leftRows.map Grid.ofRows
private theorem box27136_9_gram15_left_eq : splitChild? row27136Orientation.signs box27136_9_gram15_run0 0 0 3 7 (95040150798000) false = box27136_9_gram15_left := by decide +kernel

private def box27136_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram15_run0 0 0 3 7 (95040150798000) true).map Grid.toRows)
private def box27136_9_gram15_right : Option (Grid 12) := box27136_9_gram15_rightRows.map Grid.ofRows
private theorem box27136_9_gram15_right_eq : splitChild? row27136Orientation.signs box27136_9_gram15_run0 0 0 3 7 (95040150798000) true = box27136_9_gram15_right := by decide +kernel

private def box27136_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram15_left.bind (run row27136Orientation.signs 11 0x5031502153a752a775a35073704175bab7a371437130))).map Grid.toRows)
private def box27136_9_gram16_run0 : Option (Grid 12) := box27136_9_gram16_run0Rows.map Grid.ofRows
private theorem box27136_9_gram16_run0_eq : (box27136_9_gram15_left.bind (run row27136Orientation.signs 11 0x5031502153a752a775a35073704175bab7a371437130)) = box27136_9_gram16_run0 := by decide +kernel

private theorem box27136_9_gram16_run : box27136_9_gram15_left.bind (run row27136Orientation.signs 11 0x5031502153a752a775a35073704175bab7a371437130) = box27136_9_gram16_run0 :=
  box27136_9_gram16_run0_eq

def box27136_9_gram16 : Tree 12 := .close 11 0x5031502153a752a775a35073704175bab7a371437130
private theorem box27136_9_gram16_checked : box27136_9_gram16.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box27136_9_gram16_run (by decide +kernel)

private def box27136_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram15_right.bind (run row27136Orientation.signs 2 0x75ba8273))).map Grid.toRows)
private def box27136_9_gram17_run0 : Option (Grid 12) := box27136_9_gram17_run0Rows.map Grid.ofRows
private theorem box27136_9_gram17_run0_eq : (box27136_9_gram15_right.bind (run row27136Orientation.signs 2 0x75ba8273)) = box27136_9_gram17_run0 := by decide +kernel

private theorem box27136_9_gram17_run : box27136_9_gram15_right.bind (run row27136Orientation.signs 2 0x75ba8273) = box27136_9_gram17_run0 :=
  box27136_9_gram17_run0_eq

private def box27136_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram17_run0 0 0 4 7 (-45797286288535) false).map Grid.toRows)
private def box27136_9_gram17_left : Option (Grid 12) := box27136_9_gram17_leftRows.map Grid.ofRows
private theorem box27136_9_gram17_left_eq : splitChild? row27136Orientation.signs box27136_9_gram17_run0 0 0 4 7 (-45797286288535) false = box27136_9_gram17_left := by decide +kernel

private def box27136_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram17_run0 0 0 4 7 (-45797286288535) true).map Grid.toRows)
private def box27136_9_gram17_right : Option (Grid 12) := box27136_9_gram17_rightRows.map Grid.ofRows
private theorem box27136_9_gram17_right_eq : splitChild? row27136Orientation.signs box27136_9_gram17_run0 0 0 4 7 (-45797286288535) true = box27136_9_gram17_right := by decide +kernel

private def box27136_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram17_left.bind (run row27136Orientation.signs 32 0xb96292818271b9a021808270a940b21090bab296b0a470a4a9749174a0749074ba538143b0438043978192818271a341a04121808270b498b398b1a59374a1749174b9a384738173807371437043978184719371827173417041a1978173714371a4a1947194a974))).map Grid.toRows)
private def box27136_9_gram18_run0 : Option (Grid 12) := box27136_9_gram18_run0Rows.map Grid.ofRows
private theorem box27136_9_gram18_run0_eq : (box27136_9_gram17_left.bind (run row27136Orientation.signs 32 0xb96292818271b9a021808270a940b21090bab296b0a470a4a9749174a0749074ba538143b0438043978192818271a341a04121808270b498b398b1a59374a1749174b9a384738173807371437043978184719371827173417041a1978173714371a4a1947194a974)) = box27136_9_gram18_run0 := by decide +kernel

private def box27136_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram18_run0.bind (run row27136Orientation.signs 20 0xb96292818271b9a021808270a940b21090bab296b0a470a4a9749174a0749074ba538143b0438043))).map Grid.toRows)
private def box27136_9_gram18_run32 : Option (Grid 12) := box27136_9_gram18_run32Rows.map Grid.ofRows
private theorem box27136_9_gram18_run32_eq : (box27136_9_gram18_run0.bind (run row27136Orientation.signs 20 0xb96292818271b9a021808270a940b21090bab296b0a470a4a9749174a0749074ba538143b0438043)) = box27136_9_gram18_run32 := by decide +kernel

private theorem box27136_9_gram18_run : box27136_9_gram17_left.bind (run row27136Orientation.signs 52 0xb96292818271b9a021808270a940b21090bab296b0a470a4a9749174a0749074ba538143b0438043978192818271a341a04121808270b498b398b1a59374a1749174b9a384738173807371437043978184719371827173417041a1978173714371a4a1947194a974) = box27136_9_gram18_run32 :=
  run_from_eq row27136Orientation.signs 32 20 0xb96292818271b9a021808270a940b21090bab296b0a470a4a9749174a0749074ba538143b0438043978192818271a341a04121808270b498b398b1a59374a1749174b9a384738173807371437043978184719371827173417041a1978173714371a4a1947194a974 box27136_9_gram18_run0_eq (box27136_9_gram18_run32_eq)

def box27136_9_gram18 : Tree 12 := .close 52 0xb96292818271b9a021808270a940b21090bab296b0a470a4a9749174a0749074ba538143b0438043978192818271a341a04121808270b498b398b1a59374a1749174b9a384738173807371437043978184719371827173417041a1978173714371a4a1947194a974
private theorem box27136_9_gram18_checked : box27136_9_gram18.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box27136_9_gram18_run (by decide +kernel)

private def box27136_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram17_right.bind (run row27136Orientation.signs 32 0x7320321070969074906276424231647042702130321097b8b7a864976074b9a3b79364926472764270329281427142319321a87064703270823021303210927671a5814380437692703292817541213032109174217454a3847382734273a0414231218042703270a84084303210429771a49374a17460742173a073807371437043))).map Grid.toRows)
private def box27136_9_gram19_run0 : Option (Grid 12) := box27136_9_gram19_run0Rows.map Grid.ofRows
private theorem box27136_9_gram19_run0_eq : (box27136_9_gram17_right.bind (run row27136Orientation.signs 32 0x7320321070969074906276424231647042702130321097b8b7a864976074b9a3b79364926472764270329281427142319321a87064703270823021303210927671a5814380437692703292817541213032109174217454a3847382734273a0414231218042703270a84084303210429771a49374a17460742173a073807371437043)) = box27136_9_gram19_run0 := by decide +kernel

private def box27136_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram19_run0.bind (run row27136Orientation.signs 32 0x7320321070969074906276424231647042702130321097b8b7a864976074b9a3b79364926472764270329281427142319321a87064703270823021303210927671a5))).map Grid.toRows)
private def box27136_9_gram19_run32 : Option (Grid 12) := box27136_9_gram19_run32Rows.map Grid.ofRows
private theorem box27136_9_gram19_run32_eq : (box27136_9_gram19_run0.bind (run row27136Orientation.signs 32 0x7320321070969074906276424231647042702130321097b8b7a864976074b9a3b79364926472764270329281427142319321a87064703270823021303210927671a5)) = box27136_9_gram19_run32 := by decide +kernel

private def box27136_9_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram19_run32.bind (run row27136Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27136_9_gram19_run64 : Option (Grid 12) := box27136_9_gram19_run64Rows.map Grid.ofRows
private theorem box27136_9_gram19_run64_eq : (box27136_9_gram19_run32.bind (run row27136Orientation.signs 1 0x7320)) = box27136_9_gram19_run64 := by decide +kernel

private theorem box27136_9_gram19_run : box27136_9_gram17_right.bind (run row27136Orientation.signs 65 0x7320321070969074906276424231647042702130321097b8b7a864976074b9a3b79364926472764270329281427142319321a87064703270823021303210927671a5814380437692703292817541213032109174217454a3847382734273a0414231218042703270a84084303210429771a49374a17460742173a073807371437043) = box27136_9_gram19_run64 :=
  run_from_eq row27136Orientation.signs 32 33 0x7320321070969074906276424231647042702130321097b8b7a864976074b9a3b79364926472764270329281427142319321a87064703270823021303210927671a5814380437692703292817541213032109174217454a3847382734273a0414231218042703270a84084303210429771a49374a17460742173a073807371437043 box27136_9_gram19_run0_eq (run_from_eq row27136Orientation.signs 32 1 0x7320321070969074906276424231647042702130321097b8b7a864976074b9a3b79364926472764270329281427142319321a87064703270823021303210927671a5 box27136_9_gram19_run32_eq (box27136_9_gram19_run64_eq))

def box27136_9_gram19 : Tree 12 := .close 65 0x7320321070969074906276424231647042702130321097b8b7a864976074b9a3b79364926472764270329281427142319321a87064703270823021303210927671a5814380437692703292817541213032109174217454a3847382734273a0414231218042703270a84084303210429771a49374a17460742173a073807371437043
private theorem box27136_9_gram19_checked : box27136_9_gram19.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box27136_9_gram19_run (by decide +kernel)

def box27136_9_gram17 : Tree 12 := .split 2 0x75ba8273 4 7 (-45797286288535) box27136_9_gram18 box27136_9_gram19
private theorem box27136_9_gram17_checked : box27136_9_gram17.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box27136_9_gram17_run box27136_9_gram17_left_eq box27136_9_gram17_right_eq box27136_9_gram18_checked box27136_9_gram19_checked

def box27136_9_gram15 : Tree 12 := .split 1 0xb051 3 7 (95040150798000) box27136_9_gram16 box27136_9_gram17
private theorem box27136_9_gram15_checked : box27136_9_gram15.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box27136_9_gram15_run box27136_9_gram15_left_eq box27136_9_gram15_right_eq box27136_9_gram16_checked box27136_9_gram17_checked

def box27136_9_gram5 : Tree 12 := .split 1 0xb783 4 7 (-68277165715155) box27136_9_gram6 box27136_9_gram15
private theorem box27136_9_gram5_checked : box27136_9_gram5.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box27136_9_gram5_run box27136_9_gram5_left_eq box27136_9_gram5_right_eq box27136_9_gram6_checked box27136_9_gram15_checked

def box27136_9_gram3 : Tree 12 := .split 3 0xb198b9a3a974 3 7 (72551732516032) box27136_9_gram4 box27136_9_gram5
private theorem box27136_9_gram3_checked : box27136_9_gram3.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27136_9_gram3_run box27136_9_gram3_left_eq box27136_9_gram3_right_eq box27136_9_gram4_checked box27136_9_gram5_checked

def box27136_9_gram1 : Tree 12 := .split 0 0x0 4 7 (-113236924568395) box27136_9_gram2 box27136_9_gram3
theorem box27136_9_gram1_checked : box27136_9_gram1.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27136_9_gram1_run box27136_9_gram1_left_eq box27136_9_gram1_right_eq box27136_9_gram2_checked box27136_9_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
