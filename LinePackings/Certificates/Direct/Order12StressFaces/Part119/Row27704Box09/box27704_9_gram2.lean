module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box09.Bounds

/-! # Gram checks for row 27704 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27704_9_gram2_run : box27704_9_gram1_left.bind (run row27704Orientation.signs 0 0x0) = box27704_9_gram1_left :=
  run_from_zero row27704Orientation.signs 0 box27704_9_gram1_left

private def box27704_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram1_left 0 0 0 8 (72551732516032) false).map Grid.toRows)
private def box27704_9_gram2_left : Option (Grid 12) := box27704_9_gram2_leftRows.map Grid.ofRows
private theorem box27704_9_gram2_left_eq : splitChild? row27704Orientation.signs box27704_9_gram1_left 0 0 0 8 (72551732516032) false = box27704_9_gram2_left := by decide +kernel

private def box27704_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram1_left 0 0 0 8 (72551732516032) true).map Grid.toRows)
private def box27704_9_gram2_right : Option (Grid 12) := box27704_9_gram2_rightRows.map Grid.ofRows
private theorem box27704_9_gram2_right_eq : splitChild? row27704Orientation.signs box27704_9_gram1_left 0 0 0 8 (72551732516032) true = box27704_9_gram2_right := by decide +kernel

private def box27704_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram2_left.bind (run row27704Orientation.signs 6 0x40818490b098b08340819180))).map Grid.toRows)
private def box27704_9_gram3_run0 : Option (Grid 12) := box27704_9_gram3_run0Rows.map Grid.ofRows
private theorem box27704_9_gram3_run0_eq : (box27704_9_gram2_left.bind (run row27704Orientation.signs 6 0x40818490b098b08340819180)) = box27704_9_gram3_run0 := by decide +kernel

private theorem box27704_9_gram3_run : box27704_9_gram2_left.bind (run row27704Orientation.signs 6 0x40818490b098b08340819180) = box27704_9_gram3_run0 :=
  box27704_9_gram3_run0_eq

private def box27704_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram3_run0 0 0 2 3 (55825170886728) false).map Grid.toRows)
private def box27704_9_gram3_left : Option (Grid 12) := box27704_9_gram3_leftRows.map Grid.ofRows
private theorem box27704_9_gram3_left_eq : splitChild? row27704Orientation.signs box27704_9_gram3_run0 0 0 2 3 (55825170886728) false = box27704_9_gram3_left := by decide +kernel

private def box27704_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram3_run0 0 0 2 3 (55825170886728) true).map Grid.toRows)
private def box27704_9_gram3_right : Option (Grid 12) := box27704_9_gram3_rightRows.map Grid.ofRows
private theorem box27704_9_gram3_right_eq : splitChild? row27704Orientation.signs box27704_9_gram3_run0 0 0 2 3 (55825170886728) true = box27704_9_gram3_right := by decide +kernel

private def box27704_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram3_left.bind (run row27704Orientation.signs 19 0x9540954185415410a0b5853295215021a1b552b3ba32b132b032a28782b652b6b26382302130))).map Grid.toRows)
private def box27704_9_gram4_run0 : Option (Grid 12) := box27704_9_gram4_run0Rows.map Grid.ofRows
private theorem box27704_9_gram4_run0_eq : (box27704_9_gram3_left.bind (run row27704Orientation.signs 19 0x9540954185415410a0b5853295215021a1b552b3ba32b132b032a28782b652b6b26382302130)) = box27704_9_gram4_run0 := by decide +kernel

private theorem box27704_9_gram4_run : box27704_9_gram3_left.bind (run row27704Orientation.signs 19 0x9540954185415410a0b5853295215021a1b552b3ba32b132b032a28782b652b6b26382302130) = box27704_9_gram4_run0 :=
  box27704_9_gram4_run0_eq

private def box27704_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram4_run0 0 0 0 8 (50063314234064) false).map Grid.toRows)
private def box27704_9_gram4_left : Option (Grid 12) := box27704_9_gram4_leftRows.map Grid.ofRows
private theorem box27704_9_gram4_left_eq : splitChild? row27704Orientation.signs box27704_9_gram4_run0 0 0 0 8 (50063314234064) false = box27704_9_gram4_left := by decide +kernel

private def box27704_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram4_run0 0 0 0 8 (50063314234064) true).map Grid.toRows)
private def box27704_9_gram4_right : Option (Grid 12) := box27704_9_gram4_rightRows.map Grid.ofRows
private theorem box27704_9_gram4_right_eq : splitChild? row27704Orientation.signs box27704_9_gram4_run0 0 0 0 8 (50063314234064) true = box27704_9_gram4_right := by decide +kernel

private def box27704_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram4_left.bind (run row27704Orientation.signs 32 0x42b842a7b4a582b4b453b482b451a251ba218490a4805480438042802180435052b8a28782b5a1b5a095ba858532b1325281a081408185418721502184909580548021808230))).map Grid.toRows)
private def box27704_9_gram5_run0 : Option (Grid 12) := box27704_9_gram5_run0Rows.map Grid.ofRows
private theorem box27704_9_gram5_run0_eq : (box27704_9_gram4_left.bind (run row27704Orientation.signs 32 0x42b842a7b4a582b4b453b482b451a251ba218490a4805480438042802180435052b8a28782b5a1b5a095ba858532b1325281a081408185418721502184909580548021808230)) = box27704_9_gram5_run0 := by decide +kernel

private def box27704_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram5_run0.bind (run row27704Orientation.signs 3 0x42b842a7b4a5))).map Grid.toRows)
private def box27704_9_gram5_run32 : Option (Grid 12) := box27704_9_gram5_run32Rows.map Grid.ofRows
private theorem box27704_9_gram5_run32_eq : (box27704_9_gram5_run0.bind (run row27704Orientation.signs 3 0x42b842a7b4a5)) = box27704_9_gram5_run32 := by decide +kernel

private theorem box27704_9_gram5_run : box27704_9_gram4_left.bind (run row27704Orientation.signs 35 0x42b842a7b4a582b4b453b482b451a251ba218490a4805480438042802180435052b8a28782b5a1b5a095ba858532b1325281a081408185418721502184909580548021808230) = box27704_9_gram5_run32 :=
  run_from_eq row27704Orientation.signs 32 3 0x42b842a7b4a582b4b453b482b451a251ba218490a4805480438042802180435052b8a28782b5a1b5a095ba858532b1325281a081408185418721502184909580548021808230 box27704_9_gram5_run0_eq (box27704_9_gram5_run32_eq)

def box27704_9_gram5 : Tree 12 := .close 35 0x42b842a7b4a582b4b453b482b451a251ba218490a4805480438042802180435052b8a28782b5a1b5a095ba858532b1325281a081408185418721502184909580548021808230
private theorem box27704_9_gram5_checked : box27704_9_gram5.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27704_9_gram5_run (by decide +kernel)

private def box27704_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram4_right.bind (run row27704Orientation.signs 32 0x42a782b4b08452b3b482428185415341a48043802180b450a2b882b4b08481938253b482ba32503252814281a081408185415341504154b08490438091802180b450ba85b08452b3819382535032408185415341504154b0849043809180b450b08452b38193b4828532503252814281408185415341504154b08490438091802180b450b08452b38253b482853250325281428140818541534154b0b08452b381938253b482a352854153415041502154b08490438091802180b450b08481938253b4828532b48152814281408185415041502142b08490b132b48191802180b4508253408185415410a095b08481934081b451504184909580918054108193b48140815041849091809083408184908130))).map Grid.toRows)
private def box27704_9_gram6_run0 : Option (Grid 12) := box27704_9_gram6_run0Rows.map Grid.ofRows
private theorem box27704_9_gram6_run0_eq : (box27704_9_gram4_right.bind (run row27704Orientation.signs 32 0x42a782b4b08452b3b482428185415341a48043802180b450a2b882b4b08481938253b482ba32503252814281a081408185415341504154b08490438091802180b450ba85b08452b3819382535032408185415341504154b0849043809180b450b08452b38193b4828532503252814281408185415341504154b08490438091802180b450b08452b38253b482853250325281428140818541534154b0b08452b381938253b482a352854153415041502154b08490438091802180b450b08481938253b4828532b48152814281408185415041502142b08490b132b48191802180b4508253408185415410a095b08481934081b451504184909580918054108193b48140815041849091809083408184908130)) = box27704_9_gram6_run0 := by decide +kernel

private def box27704_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram6_run0.bind (run row27704Orientation.signs 32 0x42a782b4b08452b3b482428185415341a48043802180b450a2b882b4b08481938253b482ba32503252814281a081408185415341504154b08490438091802180b450ba85b08452b3819382535032408185415341504154b0849043809180b450b08452b38193b4828532503252814281408185415341504154b08490438091802180b450b08452b38253b482853250325281428140818541534154b0b08452b381938253b482a352854153415041502154b08490438091802180b450b08481938253b4828532b48152814281408185415041))).map Grid.toRows)
private def box27704_9_gram6_run32 : Option (Grid 12) := box27704_9_gram6_run32Rows.map Grid.ofRows
private theorem box27704_9_gram6_run32_eq : (box27704_9_gram6_run0.bind (run row27704Orientation.signs 32 0x42a782b4b08452b3b482428185415341a48043802180b450a2b882b4b08481938253b482ba32503252814281a081408185415341504154b08490438091802180b450ba85b08452b3819382535032408185415341504154b0849043809180b450b08452b38193b4828532503252814281408185415341504154b08490438091802180b450b08452b38253b482853250325281428140818541534154b0b08452b381938253b482a352854153415041502154b08490438091802180b450b08481938253b4828532b48152814281408185415041)) = box27704_9_gram6_run32 := by decide +kernel

private def box27704_9_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram6_run32.bind (run row27704Orientation.signs 32 0x42a782b4b08452b3b482428185415341a48043802180b450a2b882b4b08481938253b482ba32503252814281a081408185415341504154b08490438091802180b450ba85b08452b3819382535032408185415341504154b0849043809180b450b08452b38193b4828532503252814281408185415341504154b08490438091802180b450b08452b38253b482853250325281))).map Grid.toRows)
private def box27704_9_gram6_run64 : Option (Grid 12) := box27704_9_gram6_run64Rows.map Grid.ofRows
private theorem box27704_9_gram6_run64_eq : (box27704_9_gram6_run32.bind (run row27704Orientation.signs 32 0x42a782b4b08452b3b482428185415341a48043802180b450a2b882b4b08481938253b482ba32503252814281a081408185415341504154b08490438091802180b450ba85b08452b3819382535032408185415341504154b0849043809180b450b08452b38193b4828532503252814281408185415341504154b08490438091802180b450b08452b38253b482853250325281)) = box27704_9_gram6_run64 := by decide +kernel

private def box27704_9_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram6_run64.bind (run row27704Orientation.signs 32 0x42a782b4b08452b3b482428185415341a48043802180b450a2b882b4b08481938253b482ba32503252814281a081408185415341504154b08490438091802180b450ba85b08452b381938253503240818541))).map Grid.toRows)
private def box27704_9_gram6_run96 : Option (Grid 12) := box27704_9_gram6_run96Rows.map Grid.ofRows
private theorem box27704_9_gram6_run96_eq : (box27704_9_gram6_run64.bind (run row27704Orientation.signs 32 0x42a782b4b08452b3b482428185415341a48043802180b450a2b882b4b08481938253b482ba32503252814281a081408185415341504154b08490438091802180b450ba85b08452b381938253503240818541)) = box27704_9_gram6_run96 := by decide +kernel

private def box27704_9_gram6_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram6_run96.bind (run row27704Orientation.signs 9 0x42a782b4b08452b3b482428185415341a480))).map Grid.toRows)
private def box27704_9_gram6_run128 : Option (Grid 12) := box27704_9_gram6_run128Rows.map Grid.ofRows
private theorem box27704_9_gram6_run128_eq : (box27704_9_gram6_run96.bind (run row27704Orientation.signs 9 0x42a782b4b08452b3b482428185415341a480)) = box27704_9_gram6_run128 := by decide +kernel

private theorem box27704_9_gram6_run : box27704_9_gram4_right.bind (run row27704Orientation.signs 137 0x42a782b4b08452b3b482428185415341a48043802180b450a2b882b4b08481938253b482ba32503252814281a081408185415341504154b08490438091802180b450ba85b08452b3819382535032408185415341504154b0849043809180b450b08452b38193b4828532503252814281408185415341504154b08490438091802180b450b08452b38253b482853250325281428140818541534154b0b08452b381938253b482a352854153415041502154b08490438091802180b450b08481938253b4828532b48152814281408185415041502142b08490b132b48191802180b4508253408185415410a095b08481934081b451504184909580918054108193b48140815041849091809083408184908130) = box27704_9_gram6_run128 :=
  run_from_eq row27704Orientation.signs 32 105 0x42a782b4b08452b3b482428185415341a48043802180b450a2b882b4b08481938253b482ba32503252814281a081408185415341504154b08490438091802180b450ba85b08452b3819382535032408185415341504154b0849043809180b450b08452b38193b4828532503252814281408185415341504154b08490438091802180b450b08452b38253b482853250325281428140818541534154b0b08452b381938253b482a352854153415041502154b08490438091802180b450b08481938253b4828532b48152814281408185415041502142b08490b132b48191802180b4508253408185415410a095b08481934081b451504184909580918054108193b48140815041849091809083408184908130 box27704_9_gram6_run0_eq (run_from_eq row27704Orientation.signs 32 73 0x42a782b4b08452b3b482428185415341a48043802180b450a2b882b4b08481938253b482ba32503252814281a081408185415341504154b08490438091802180b450ba85b08452b3819382535032408185415341504154b0849043809180b450b08452b38193b4828532503252814281408185415341504154b08490438091802180b450b08452b38253b482853250325281428140818541534154b0b08452b381938253b482a352854153415041502154b08490438091802180b450b08481938253b4828532b48152814281408185415041 box27704_9_gram6_run32_eq (run_from_eq row27704Orientation.signs 32 41 0x42a782b4b08452b3b482428185415341a48043802180b450a2b882b4b08481938253b482ba32503252814281a081408185415341504154b08490438091802180b450ba85b08452b3819382535032408185415341504154b0849043809180b450b08452b38193b4828532503252814281408185415341504154b08490438091802180b450b08452b38253b482853250325281 box27704_9_gram6_run64_eq (run_from_eq row27704Orientation.signs 32 9 0x42a782b4b08452b3b482428185415341a48043802180b450a2b882b4b08481938253b482ba32503252814281a081408185415341504154b08490438091802180b450ba85b08452b381938253503240818541 box27704_9_gram6_run96_eq (box27704_9_gram6_run128_eq))))

private def box27704_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram6_run128 0 0 2 3 (39571288874321) false).map Grid.toRows)
private def box27704_9_gram6_left : Option (Grid 12) := box27704_9_gram6_leftRows.map Grid.ofRows
private theorem box27704_9_gram6_left_eq : splitChild? row27704Orientation.signs box27704_9_gram6_run128 0 0 2 3 (39571288874321) false = box27704_9_gram6_left := by decide +kernel

private def box27704_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram6_run128 0 0 2 3 (39571288874321) true).map Grid.toRows)
private def box27704_9_gram6_right : Option (Grid 12) := box27704_9_gram6_rightRows.map Grid.ofRows
private theorem box27704_9_gram6_right_eq : splitChild? row27704Orientation.signs box27704_9_gram6_run128 0 0 2 3 (39571288874321) true = box27704_9_gram6_right := by decide +kernel

private def box27704_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram6_left.bind (run row27704Orientation.signs 6 0xb362b3525281b23082302130))).map Grid.toRows)
private def box27704_9_gram7_run0 : Option (Grid 12) := box27704_9_gram7_run0Rows.map Grid.ofRows
private theorem box27704_9_gram7_run0_eq : (box27704_9_gram6_left.bind (run row27704Orientation.signs 6 0xb362b3525281b23082302130)) = box27704_9_gram7_run0 := by decide +kernel

private theorem box27704_9_gram7_run : box27704_9_gram6_left.bind (run row27704Orientation.signs 6 0xb362b3525281b23082302130) = box27704_9_gram7_run0 :=
  box27704_9_gram7_run0_eq

def box27704_9_gram7 : Tree 12 := .close 6 0xb362b3525281b23082302130
private theorem box27704_9_gram7_checked : box27704_9_gram7.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box27704_9_gram7_run (by decide +kernel)

private def box27704_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram6_right.bind (run row27704Orientation.signs 4 0x40b5b482b03254b0))).map Grid.toRows)
private def box27704_9_gram8_run0 : Option (Grid 12) := box27704_9_gram8_run0Rows.map Grid.ofRows
private theorem box27704_9_gram8_run0_eq : (box27704_9_gram6_right.bind (run row27704Orientation.signs 4 0x40b5b482b03254b0)) = box27704_9_gram8_run0 := by decide +kernel

private theorem box27704_9_gram8_run : box27704_9_gram6_right.bind (run row27704Orientation.signs 4 0x40b5b482b03254b0) = box27704_9_gram8_run0 :=
  box27704_9_gram8_run0_eq

def box27704_9_gram8 : Tree 12 := .close 4 0x40b5b482b03254b0
private theorem box27704_9_gram8_checked : box27704_9_gram8.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box27704_9_gram8_run (by decide +kernel)

def box27704_9_gram6 : Tree 12 := .split 137 0x42a782b4b08452b3b482428185415341a48043802180b450a2b882b4b08481938253b482ba32503252814281a081408185415341504154b08490438091802180b450ba85b08452b3819382535032408185415341504154b0849043809180b450b08452b38193b4828532503252814281408185415341504154b08490438091802180b450b08452b38253b482853250325281428140818541534154b0b08452b381938253b482a352854153415041502154b08490438091802180b450b08481938253b4828532b48152814281408185415041502142b08490b132b48191802180b4508253408185415410a095b08481934081b451504184909580918054108193b48140815041849091809083408184908130 2 3 (39571288874321) box27704_9_gram7 box27704_9_gram8
private theorem box27704_9_gram6_checked : box27704_9_gram6.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box27704_9_gram6_run box27704_9_gram6_left_eq box27704_9_gram6_right_eq box27704_9_gram7_checked box27704_9_gram8_checked

def box27704_9_gram4 : Tree 12 := .split 19 0x9540954185415410a0b5853295215021a1b552b3ba32b132b032a28782b652b6b26382302130 0 8 (50063314234064) box27704_9_gram5 box27704_9_gram6
private theorem box27704_9_gram4_checked : box27704_9_gram4.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box27704_9_gram4_run box27704_9_gram4_left_eq box27704_9_gram4_right_eq box27704_9_gram5_checked box27704_9_gram6_checked

private def box27704_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram3_right.bind (run row27704Orientation.signs 9 0xba8161b2b13252b6b263b296613292312130))).map Grid.toRows)
private def box27704_9_gram9_run0 : Option (Grid 12) := box27704_9_gram9_run0Rows.map Grid.ofRows
private theorem box27704_9_gram9_run0_eq : (box27704_9_gram3_right.bind (run row27704Orientation.signs 9 0xba8161b2b13252b6b263b296613292312130)) = box27704_9_gram9_run0 := by decide +kernel

private theorem box27704_9_gram9_run : box27704_9_gram3_right.bind (run row27704Orientation.signs 9 0xba8161b2b13252b6b263b296613292312130) = box27704_9_gram9_run0 :=
  box27704_9_gram9_run0_eq

private def box27704_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram9_run0 0 0 0 8 (50063314234064) false).map Grid.toRows)
private def box27704_9_gram9_left : Option (Grid 12) := box27704_9_gram9_leftRows.map Grid.ofRows
private theorem box27704_9_gram9_left_eq : splitChild? row27704Orientation.signs box27704_9_gram9_run0 0 0 0 8 (50063314234064) false = box27704_9_gram9_left := by decide +kernel

private def box27704_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram9_run0 0 0 0 8 (50063314234064) true).map Grid.toRows)
private def box27704_9_gram9_right : Option (Grid 12) := box27704_9_gram9_rightRows.map Grid.ofRows
private theorem box27704_9_gram9_right_eq : splitChild? row27704Orientation.signs box27704_9_gram9_run0 0 0 0 8 (50063314234064) true = box27704_9_gram9_right := by decide +kernel

private def box27704_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram9_left.bind (run row27704Orientation.signs 12 0x8193ba814081849091807194819340818490918090834081))).map Grid.toRows)
private def box27704_9_gram10_run0 : Option (Grid 12) := box27704_9_gram10_run0Rows.map Grid.ofRows
private theorem box27704_9_gram10_run0_eq : (box27704_9_gram9_left.bind (run row27704Orientation.signs 12 0x8193ba814081849091807194819340818490918090834081)) = box27704_9_gram10_run0 := by decide +kernel

private theorem box27704_9_gram10_run : box27704_9_gram9_left.bind (run row27704Orientation.signs 12 0x8193ba814081849091807194819340818490918090834081) = box27704_9_gram10_run0 :=
  box27704_9_gram10_run0_eq

private def box27704_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram10_run0 0 0 2 3 (72079052899135) false).map Grid.toRows)
private def box27704_9_gram10_left : Option (Grid 12) := box27704_9_gram10_leftRows.map Grid.ofRows
private theorem box27704_9_gram10_left_eq : splitChild? row27704Orientation.signs box27704_9_gram10_run0 0 0 2 3 (72079052899135) false = box27704_9_gram10_left := by decide +kernel

private def box27704_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram10_run0 0 0 2 3 (72079052899135) true).map Grid.toRows)
private def box27704_9_gram10_right : Option (Grid 12) := box27704_9_gram10_rightRows.map Grid.ofRows
private theorem box27704_9_gram10_right_eq : splitChild? row27704Orientation.signs box27704_9_gram10_run0 0 0 2 3 (72079052899135) true = box27704_9_gram10_right := by decide +kernel

private def box27704_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram10_left.bind (run row27704Orientation.signs 18 0x42a74281a480a2b88296a081a0519231ba2186215021a287a1b552b3b263b13282302130))).map Grid.toRows)
private def box27704_9_gram11_run0 : Option (Grid 12) := box27704_9_gram11_run0Rows.map Grid.ofRows
private theorem box27704_9_gram11_run0_eq : (box27704_9_gram10_left.bind (run row27704Orientation.signs 18 0x42a74281a480a2b88296a081a0519231ba2186215021a287a1b552b3b263b13282302130)) = box27704_9_gram11_run0 := by decide +kernel

private theorem box27704_9_gram11_run : box27704_9_gram10_left.bind (run row27704Orientation.signs 18 0x42a74281a480a2b88296a081a0519231ba2186215021a287a1b552b3b263b13282302130) = box27704_9_gram11_run0 :=
  box27704_9_gram11_run0_eq

def box27704_9_gram11 : Tree 12 := .close 18 0x42a74281a480a2b88296a081a0519231ba2186215021a287a1b552b3b263b13282302130
private theorem box27704_9_gram11_checked : box27704_9_gram11.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box27704_9_gram11_run (by decide +kernel)

private def box27704_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram10_right.bind (run row27704Orientation.signs 32 0x842142a7a261a621a480a6b8a165a081a051ba21a62186215021a6b88296a165b132a6815261ba218621a6b8a2878296a1b5b263b132613292318721862182302130))).map Grid.toRows)
private def box27704_9_gram12_run0 : Option (Grid 12) := box27704_9_gram12_run0Rows.map Grid.ofRows
private theorem box27704_9_gram12_run0_eq : (box27704_9_gram10_right.bind (run row27704Orientation.signs 32 0x842142a7a261a621a480a6b8a165a081a051ba21a62186215021a6b88296a165b132a6815261ba218621a6b8a2878296a1b5b263b132613292318721862182302130)) = box27704_9_gram12_run0 := by decide +kernel

private def box27704_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram12_run0.bind (run row27704Orientation.signs 1 0x8421))).map Grid.toRows)
private def box27704_9_gram12_run32 : Option (Grid 12) := box27704_9_gram12_run32Rows.map Grid.ofRows
private theorem box27704_9_gram12_run32_eq : (box27704_9_gram12_run0.bind (run row27704Orientation.signs 1 0x8421)) = box27704_9_gram12_run32 := by decide +kernel

private theorem box27704_9_gram12_run : box27704_9_gram10_right.bind (run row27704Orientation.signs 33 0x842142a7a261a621a480a6b8a165a081a051ba21a62186215021a6b88296a165b132a6815261ba218621a6b8a2878296a1b5b263b132613292318721862182302130) = box27704_9_gram12_run32 :=
  run_from_eq row27704Orientation.signs 32 1 0x842142a7a261a621a480a6b8a165a081a051ba21a62186215021a6b88296a165b132a6815261ba218621a6b8a2878296a1b5b263b132613292318721862182302130 box27704_9_gram12_run0_eq (box27704_9_gram12_run32_eq)

def box27704_9_gram12 : Tree 12 := .close 33 0x842142a7a261a621a480a6b8a165a081a051ba21a62186215021a6b88296a165b132a6815261ba218621a6b8a2878296a1b5b263b132613292318721862182302130
private theorem box27704_9_gram12_checked : box27704_9_gram12.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box27704_9_gram12_run (by decide +kernel)

def box27704_9_gram10 : Tree 12 := .split 12 0x8193ba814081849091807194819340818490918090834081 2 3 (72079052899135) box27704_9_gram11 box27704_9_gram12
private theorem box27704_9_gram10_checked : box27704_9_gram10.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box27704_9_gram10_run box27704_9_gram10_left_eq box27704_9_gram10_right_eq box27704_9_gram11_checked box27704_9_gram12_checked

private def box27704_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram9_right.bind (run row27704Orientation.signs 12 0x4081504184908193b481408184909180b098908340818130))).map Grid.toRows)
private def box27704_9_gram13_run0 : Option (Grid 12) := box27704_9_gram13_run0Rows.map Grid.ofRows
private theorem box27704_9_gram13_run0_eq : (box27704_9_gram9_right.bind (run row27704Orientation.signs 12 0x4081504184908193b481408184909180b098908340818130)) = box27704_9_gram13_run0 := by decide +kernel

private theorem box27704_9_gram13_run : box27704_9_gram9_right.bind (run row27704Orientation.signs 12 0x4081504184908193b481408184909180b098908340818130) = box27704_9_gram13_run0 :=
  box27704_9_gram13_run0_eq

private def box27704_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram13_run0 0 0 2 3 (72079052899135) false).map Grid.toRows)
private def box27704_9_gram13_left : Option (Grid 12) := box27704_9_gram13_leftRows.map Grid.ofRows
private theorem box27704_9_gram13_left_eq : splitChild? row27704Orientation.signs box27704_9_gram13_run0 0 0 2 3 (72079052899135) false = box27704_9_gram13_left := by decide +kernel

private def box27704_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram13_run0 0 0 2 3 (72079052899135) true).map Grid.toRows)
private def box27704_9_gram13_right : Option (Grid 12) := box27704_9_gram13_rightRows.map Grid.ofRows
private theorem box27704_9_gram13_right_eq : splitChild? row27704Orientation.signs box27704_9_gram13_run0 0 0 2 3 (72079052899135) true = box27704_9_gram13_right := by decide +kernel

private def box27704_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram13_left.bind (run row27704Orientation.signs 21 0x42a7a281a480a1b5a095b182a081a0519541ba2154215021a287a1b5b26352638742b132428182302130))).map Grid.toRows)
private def box27704_9_gram14_run0 : Option (Grid 12) := box27704_9_gram14_run0Rows.map Grid.ofRows
private theorem box27704_9_gram14_run0_eq : (box27704_9_gram13_left.bind (run row27704Orientation.signs 21 0x42a7a281a480a1b5a095b182a081a0519541ba2154215021a287a1b5b26352638742b132428182302130)) = box27704_9_gram14_run0 := by decide +kernel

private theorem box27704_9_gram14_run : box27704_9_gram13_left.bind (run row27704Orientation.signs 21 0x42a7a281a480a1b5a095b182a081a0519541ba2154215021a287a1b5b26352638742b132428182302130) = box27704_9_gram14_run0 :=
  box27704_9_gram14_run0_eq

def box27704_9_gram14 : Tree 12 := .close 21 0x42a7a281a480a1b5a095b182a081a0519541ba2154215021a287a1b5b26352638742b132428182302130
private theorem box27704_9_gram14_checked : box27704_9_gram14.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box27704_9_gram14_run (by decide +kernel)

private def box27704_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram13_right.bind (run row27704Orientation.signs 32 0x21a5a285a27452b385b2a182a472a2815321a48052a8a1b5a274a082ba21a480a095a274a081a480a1b5a0b5b084ba81a081b45195418541952154215021a1b5b482b13252619283b2636132428182302130))).map Grid.toRows)
private def box27704_9_gram15_run0 : Option (Grid 12) := box27704_9_gram15_run0Rows.map Grid.ofRows
private theorem box27704_9_gram15_run0_eq : (box27704_9_gram13_right.bind (run row27704Orientation.signs 32 0x21a5a285a27452b385b2a182a472a2815321a48052a8a1b5a274a082ba21a480a095a274a081a480a1b5a0b5b084ba81a081b45195418541952154215021a1b5b482b13252619283b2636132428182302130)) = box27704_9_gram15_run0 := by decide +kernel

private def box27704_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram15_run0.bind (run row27704Orientation.signs 9 0x21a5a285a27452b385b2a182a472a2815321))).map Grid.toRows)
private def box27704_9_gram15_run32 : Option (Grid 12) := box27704_9_gram15_run32Rows.map Grid.ofRows
private theorem box27704_9_gram15_run32_eq : (box27704_9_gram15_run0.bind (run row27704Orientation.signs 9 0x21a5a285a27452b385b2a182a472a2815321)) = box27704_9_gram15_run32 := by decide +kernel

private theorem box27704_9_gram15_run : box27704_9_gram13_right.bind (run row27704Orientation.signs 41 0x21a5a285a27452b385b2a182a472a2815321a48052a8a1b5a274a082ba21a480a095a274a081a480a1b5a0b5b084ba81a081b45195418541952154215021a1b5b482b13252619283b2636132428182302130) = box27704_9_gram15_run32 :=
  run_from_eq row27704Orientation.signs 32 9 0x21a5a285a27452b385b2a182a472a2815321a48052a8a1b5a274a082ba21a480a095a274a081a480a1b5a0b5b084ba81a081b45195418541952154215021a1b5b482b13252619283b2636132428182302130 box27704_9_gram15_run0_eq (box27704_9_gram15_run32_eq)

def box27704_9_gram15 : Tree 12 := .close 41 0x21a5a285a27452b385b2a182a472a2815321a48052a8a1b5a274a082ba21a480a095a274a081a480a1b5a0b5b084ba81a081b45195418541952154215021a1b5b482b13252619283b2636132428182302130
private theorem box27704_9_gram15_checked : box27704_9_gram15.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box27704_9_gram15_run (by decide +kernel)

def box27704_9_gram13 : Tree 12 := .split 12 0x4081504184908193b481408184909180b098908340818130 2 3 (72079052899135) box27704_9_gram14 box27704_9_gram15
private theorem box27704_9_gram13_checked : box27704_9_gram13.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box27704_9_gram13_run box27704_9_gram13_left_eq box27704_9_gram13_right_eq box27704_9_gram14_checked box27704_9_gram15_checked

def box27704_9_gram9 : Tree 12 := .split 9 0xba8161b2b13252b6b263b296613292312130 0 8 (50063314234064) box27704_9_gram10 box27704_9_gram13
private theorem box27704_9_gram9_checked : box27704_9_gram9.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box27704_9_gram9_run box27704_9_gram9_left_eq box27704_9_gram9_right_eq box27704_9_gram10_checked box27704_9_gram13_checked

def box27704_9_gram3 : Tree 12 := .split 6 0x40818490b098b08340819180 2 3 (55825170886728) box27704_9_gram4 box27704_9_gram9
private theorem box27704_9_gram3_checked : box27704_9_gram3.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box27704_9_gram3_run box27704_9_gram3_left_eq box27704_9_gram3_right_eq box27704_9_gram4_checked box27704_9_gram9_checked

private def box27704_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram2_right.bind (run row27704Orientation.signs 1 0xa083))).map Grid.toRows)
private def box27704_9_gram16_run0 : Option (Grid 12) := box27704_9_gram16_run0Rows.map Grid.ofRows
private theorem box27704_9_gram16_run0_eq : (box27704_9_gram2_right.bind (run row27704Orientation.signs 1 0xa083)) = box27704_9_gram16_run0 := by decide +kernel

private theorem box27704_9_gram16_run : box27704_9_gram2_right.bind (run row27704Orientation.signs 1 0xa083) = box27704_9_gram16_run0 :=
  box27704_9_gram16_run0_eq

private def box27704_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram16_run0 0 0 2 3 (55825170886728) false).map Grid.toRows)
private def box27704_9_gram16_left : Option (Grid 12) := box27704_9_gram16_leftRows.map Grid.ofRows
private theorem box27704_9_gram16_left_eq : splitChild? row27704Orientation.signs box27704_9_gram16_run0 0 0 2 3 (55825170886728) false = box27704_9_gram16_left := by decide +kernel

private def box27704_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram16_run0 0 0 2 3 (55825170886728) true).map Grid.toRows)
private def box27704_9_gram16_right : Option (Grid 12) := box27704_9_gram16_rightRows.map Grid.ofRows
private theorem box27704_9_gram16_right_eq : splitChild? row27704Orientation.signs box27704_9_gram16_run0 0 0 2 3 (55825170886728) true = box27704_9_gram16_right := by decide +kernel

private def box27704_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram16_left.bind (run row27704Orientation.signs 7 0xba81502152b3b13252b6b2632130))).map Grid.toRows)
private def box27704_9_gram17_run0 : Option (Grid 12) := box27704_9_gram17_run0Rows.map Grid.ofRows
private theorem box27704_9_gram17_run0_eq : (box27704_9_gram16_left.bind (run row27704Orientation.signs 7 0xba81502152b3b13252b6b2632130)) = box27704_9_gram17_run0 := by decide +kernel

private theorem box27704_9_gram17_run : box27704_9_gram16_left.bind (run row27704Orientation.signs 7 0xba81502152b3b13252b6b2632130) = box27704_9_gram17_run0 :=
  box27704_9_gram17_run0_eq

private def box27704_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram17_run0 0 0 0 8 (95040150798000) false).map Grid.toRows)
private def box27704_9_gram17_left : Option (Grid 12) := box27704_9_gram17_leftRows.map Grid.ofRows
private theorem box27704_9_gram17_left_eq : splitChild? row27704Orientation.signs box27704_9_gram17_run0 0 0 0 8 (95040150798000) false = box27704_9_gram17_left := by decide +kernel

private def box27704_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram17_run0 0 0 0 8 (95040150798000) true).map Grid.toRows)
private def box27704_9_gram17_right : Option (Grid 12) := box27704_9_gram17_rightRows.map Grid.ofRows
private theorem box27704_9_gram17_right_eq : splitChild? row27704Orientation.signs box27704_9_gram17_run0 0 0 0 8 (95040150798000) true = box27704_9_gram17_right := by decide +kernel

private def box27704_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram17_left.bind (run row27704Orientation.signs 7 0x8541849054104081849090838130))).map Grid.toRows)
private def box27704_9_gram18_run0 : Option (Grid 12) := box27704_9_gram18_run0Rows.map Grid.ofRows
private theorem box27704_9_gram18_run0_eq : (box27704_9_gram17_left.bind (run row27704Orientation.signs 7 0x8541849054104081849090838130)) = box27704_9_gram18_run0 := by decide +kernel

private theorem box27704_9_gram18_run : box27704_9_gram17_left.bind (run row27704Orientation.signs 7 0x8541849054104081849090838130) = box27704_9_gram18_run0 :=
  box27704_9_gram18_run0_eq

private def box27704_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram18_run0 0 0 2 3 (39571288874321) false).map Grid.toRows)
private def box27704_9_gram18_left : Option (Grid 12) := box27704_9_gram18_leftRows.map Grid.ofRows
private theorem box27704_9_gram18_left_eq : splitChild? row27704Orientation.signs box27704_9_gram18_run0 0 0 2 3 (39571288874321) false = box27704_9_gram18_left := by decide +kernel

private def box27704_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram18_run0 0 0 2 3 (39571288874321) true).map Grid.toRows)
private def box27704_9_gram18_right : Option (Grid 12) := box27704_9_gram18_rightRows.map Grid.ofRows
private theorem box27704_9_gram18_right_eq : splitChild? row27704Orientation.signs box27704_9_gram18_run0 0 0 2 3 (39571288874321) true = box27704_9_gram18_right := by decide +kernel

private def box27704_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram18_left.bind (run row27704Orientation.signs 12 0x85b2853252818541541082b552b3b2635032823052302130))).map Grid.toRows)
private def box27704_9_gram19_run0 : Option (Grid 12) := box27704_9_gram19_run0Rows.map Grid.ofRows
private theorem box27704_9_gram19_run0_eq : (box27704_9_gram18_left.bind (run row27704Orientation.signs 12 0x85b2853252818541541082b552b3b2635032823052302130)) = box27704_9_gram19_run0 := by decide +kernel

private theorem box27704_9_gram19_run : box27704_9_gram18_left.bind (run row27704Orientation.signs 12 0x85b2853252818541541082b552b3b2635032823052302130) = box27704_9_gram19_run0 :=
  box27704_9_gram19_run0_eq

def box27704_9_gram19 : Tree 12 := .close 12 0x85b2853252818541541082b552b3b2635032823052302130
private theorem box27704_9_gram19_checked : box27704_9_gram19.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box27704_9_gram19_run (by decide +kernel)

private def box27704_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram18_right.bind (run row27704Orientation.signs 8 0x42a7a481a281a1b5b182428182302130))).map Grid.toRows)
private def box27704_9_gram20_run0 : Option (Grid 12) := box27704_9_gram20_run0Rows.map Grid.ofRows
private theorem box27704_9_gram20_run0_eq : (box27704_9_gram18_right.bind (run row27704Orientation.signs 8 0x42a7a481a281a1b5b182428182302130)) = box27704_9_gram20_run0 := by decide +kernel

private theorem box27704_9_gram20_run : box27704_9_gram18_right.bind (run row27704Orientation.signs 8 0x42a7a481a281a1b5b182428182302130) = box27704_9_gram20_run0 :=
  box27704_9_gram20_run0_eq

def box27704_9_gram20 : Tree 12 := .close 8 0x42a7a481a281a1b5b182428182302130
private theorem box27704_9_gram20_checked : box27704_9_gram20.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box27704_9_gram20_run (by decide +kernel)

def box27704_9_gram18 : Tree 12 := .split 7 0x8541849054104081849090838130 2 3 (39571288874321) box27704_9_gram19 box27704_9_gram20
private theorem box27704_9_gram18_checked : box27704_9_gram18.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box27704_9_gram18_run box27704_9_gram18_left_eq box27704_9_gram18_right_eq box27704_9_gram19_checked box27704_9_gram20_checked

private def box27704_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram17_right.bind (run row27704Orientation.signs 6 0x408190834281918082308130))).map Grid.toRows)
private def box27704_9_gram21_run0 : Option (Grid 12) := box27704_9_gram21_run0Rows.map Grid.ofRows
private theorem box27704_9_gram21_run0_eq : (box27704_9_gram17_right.bind (run row27704Orientation.signs 6 0x408190834281918082308130)) = box27704_9_gram21_run0 := by decide +kernel

private theorem box27704_9_gram21_run : box27704_9_gram17_right.bind (run row27704Orientation.signs 6 0x408190834281918082308130) = box27704_9_gram21_run0 :=
  box27704_9_gram21_run0_eq

private def box27704_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram21_run0 0 0 2 3 (39571288874321) false).map Grid.toRows)
private def box27704_9_gram21_left : Option (Grid 12) := box27704_9_gram21_leftRows.map Grid.ofRows
private theorem box27704_9_gram21_left_eq : splitChild? row27704Orientation.signs box27704_9_gram21_run0 0 0 2 3 (39571288874321) false = box27704_9_gram21_left := by decide +kernel

private def box27704_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram21_run0 0 0 2 3 (39571288874321) true).map Grid.toRows)
private def box27704_9_gram21_right : Option (Grid 12) := box27704_9_gram21_rightRows.map Grid.ofRows
private theorem box27704_9_gram21_right_eq : splitChild? row27704Orientation.signs box27704_9_gram21_run0 0 0 2 3 (39571288874321) true = box27704_9_gram21_right := by decide +kernel

private def box27704_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram21_left.bind (run row27704Orientation.signs 32 0xb420b09842a7b296a2b5ba8552b3b983928385b2b382b032a481b296a1b582b49283b263b382b182b950b45082509540b09842a752b3b263b382ba81a481a251854154b0b950b45082509540a1b5b053b482b132b0325032ba81b481b451b051854195215490954052b3b263b132503295414231952154219230823052302130))).map Grid.toRows)
private def box27704_9_gram22_run0 : Option (Grid 12) := box27704_9_gram22_run0Rows.map Grid.ofRows
private theorem box27704_9_gram22_run0_eq : (box27704_9_gram21_left.bind (run row27704Orientation.signs 32 0xb420b09842a7b296a2b5ba8552b3b983928385b2b382b032a481b296a1b582b49283b263b382b182b950b45082509540b09842a752b3b263b382ba81a481a251854154b0b950b45082509540a1b5b053b482b132b0325032ba81b481b451b051854195215490954052b3b263b132503295414231952154219230823052302130)) = box27704_9_gram22_run0 := by decide +kernel

private def box27704_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram22_run0.bind (run row27704Orientation.signs 32 0xb420b09842a7b296a2b5ba8552b3b983928385b2b382b032a481b296a1b582b49283b263b382b182b950b45082509540b09842a752b3b263b382ba81a481a251))).map Grid.toRows)
private def box27704_9_gram22_run32 : Option (Grid 12) := box27704_9_gram22_run32Rows.map Grid.ofRows
private theorem box27704_9_gram22_run32_eq : (box27704_9_gram22_run0.bind (run row27704Orientation.signs 32 0xb420b09842a7b296a2b5ba8552b3b983928385b2b382b032a481b296a1b582b49283b263b382b182b950b45082509540b09842a752b3b263b382ba81a481a251)) = box27704_9_gram22_run32 := by decide +kernel

private theorem box27704_9_gram22_run : box27704_9_gram21_left.bind (run row27704Orientation.signs 64 0xb420b09842a7b296a2b5ba8552b3b983928385b2b382b032a481b296a1b582b49283b263b382b182b950b45082509540b09842a752b3b263b382ba81a481a251854154b0b950b45082509540a1b5b053b482b132b0325032ba81b481b451b051854195215490954052b3b263b132503295414231952154219230823052302130) = box27704_9_gram22_run32 :=
  run_from_eq row27704Orientation.signs 32 32 0xb420b09842a7b296a2b5ba8552b3b983928385b2b382b032a481b296a1b582b49283b263b382b182b950b45082509540b09842a752b3b263b382ba81a481a251854154b0b950b45082509540a1b5b053b482b132b0325032ba81b481b451b051854195215490954052b3b263b132503295414231952154219230823052302130 box27704_9_gram22_run0_eq (box27704_9_gram22_run32_eq)

def box27704_9_gram22 : Tree 12 := .close 64 0xb420b09842a7b296a2b5ba8552b3b983928385b2b382b032a481b296a1b582b49283b263b382b182b950b45082509540b09842a752b3b263b382ba81a481a251854154b0b950b45082509540a1b5b053b482b132b0325032ba81b481b451b051854195215490954052b3b263b132503295414231952154219230823052302130
private theorem box27704_9_gram22_checked : box27704_9_gram22.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box27704_9_gram22_run (by decide +kernel)

private def box27704_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram21_right.bind (run row27704Orientation.signs 8 0x42a7a481a281a1b5b132428182302130))).map Grid.toRows)
private def box27704_9_gram23_run0 : Option (Grid 12) := box27704_9_gram23_run0Rows.map Grid.ofRows
private theorem box27704_9_gram23_run0_eq : (box27704_9_gram21_right.bind (run row27704Orientation.signs 8 0x42a7a481a281a1b5b132428182302130)) = box27704_9_gram23_run0 := by decide +kernel

private theorem box27704_9_gram23_run : box27704_9_gram21_right.bind (run row27704Orientation.signs 8 0x42a7a481a281a1b5b132428182302130) = box27704_9_gram23_run0 :=
  box27704_9_gram23_run0_eq

def box27704_9_gram23 : Tree 12 := .close 8 0x42a7a481a281a1b5b132428182302130
private theorem box27704_9_gram23_checked : box27704_9_gram23.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box27704_9_gram23_run (by decide +kernel)

def box27704_9_gram21 : Tree 12 := .split 6 0x408190834281918082308130 2 3 (39571288874321) box27704_9_gram22 box27704_9_gram23
private theorem box27704_9_gram21_checked : box27704_9_gram21.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box27704_9_gram21_run box27704_9_gram21_left_eq box27704_9_gram21_right_eq box27704_9_gram22_checked box27704_9_gram23_checked

def box27704_9_gram17 : Tree 12 := .split 7 0xba81502152b3b13252b6b2632130 0 8 (95040150798000) box27704_9_gram18 box27704_9_gram21
private theorem box27704_9_gram17_checked : box27704_9_gram17.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box27704_9_gram17_run box27704_9_gram17_left_eq box27704_9_gram17_right_eq box27704_9_gram18_checked box27704_9_gram21_checked

private def box27704_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram16_right.bind (run row27704Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27704_9_gram24_run0 : Option (Grid 12) := box27704_9_gram24_run0Rows.map Grid.ofRows
private theorem box27704_9_gram24_run0_eq : (box27704_9_gram16_right.bind (run row27704Orientation.signs 1 0x2130)) = box27704_9_gram24_run0 := by decide +kernel

private theorem box27704_9_gram24_run : box27704_9_gram16_right.bind (run row27704Orientation.signs 1 0x2130) = box27704_9_gram24_run0 :=
  box27704_9_gram24_run0_eq

private def box27704_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram24_run0 0 0 0 8 (95040150798000) false).map Grid.toRows)
private def box27704_9_gram24_left : Option (Grid 12) := box27704_9_gram24_leftRows.map Grid.ofRows
private theorem box27704_9_gram24_left_eq : splitChild? row27704Orientation.signs box27704_9_gram24_run0 0 0 0 8 (95040150798000) false = box27704_9_gram24_left := by decide +kernel

private def box27704_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram24_run0 0 0 0 8 (95040150798000) true).map Grid.toRows)
private def box27704_9_gram24_right : Option (Grid 12) := box27704_9_gram24_rightRows.map Grid.ofRows
private theorem box27704_9_gram24_right_eq : splitChild? row27704Orientation.signs box27704_9_gram24_run0 0 0 0 8 (95040150798000) true = box27704_9_gram24_right := by decide +kernel

private def box27704_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram24_left.bind (run row27704Orientation.signs 23 0xa49040818490a08140818490a1b5ba8161b2b1324081849052b6b263408184909180b29692839083408182308130))).map Grid.toRows)
private def box27704_9_gram25_run0 : Option (Grid 12) := box27704_9_gram25_run0Rows.map Grid.ofRows
private theorem box27704_9_gram25_run0_eq : (box27704_9_gram24_left.bind (run row27704Orientation.signs 23 0xa49040818490a08140818490a1b5ba8161b2b1324081849052b6b263408184909180b29692839083408182308130)) = box27704_9_gram25_run0 := by decide +kernel

private theorem box27704_9_gram25_run : box27704_9_gram24_left.bind (run row27704Orientation.signs 23 0xa49040818490a08140818490a1b5ba8161b2b1324081849052b6b263408184909180b29692839083408182308130) = box27704_9_gram25_run0 :=
  box27704_9_gram25_run0_eq

private def box27704_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram25_run0 0 0 2 3 (72079052899135) false).map Grid.toRows)
private def box27704_9_gram25_left : Option (Grid 12) := box27704_9_gram25_leftRows.map Grid.ofRows
private theorem box27704_9_gram25_left_eq : splitChild? row27704Orientation.signs box27704_9_gram25_run0 0 0 2 3 (72079052899135) false = box27704_9_gram25_left := by decide +kernel

private def box27704_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram25_run0 0 0 2 3 (72079052899135) true).map Grid.toRows)
private def box27704_9_gram25_right : Option (Grid 12) := box27704_9_gram25_rightRows.map Grid.ofRows
private theorem box27704_9_gram25_right_eq : splitChild? row27704Orientation.signs box27704_9_gram25_run0 0 0 2 3 (72079052899135) true = box27704_9_gram25_right := by decide +kernel

private def box27704_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram25_left.bind (run row27704Orientation.signs 17 0xa274a472a481a28142a7a1b5a274b132ba81a481a281a1b5b263b132428182302130))).map Grid.toRows)
private def box27704_9_gram26_run0 : Option (Grid 12) := box27704_9_gram26_run0Rows.map Grid.ofRows
private theorem box27704_9_gram26_run0_eq : (box27704_9_gram25_left.bind (run row27704Orientation.signs 17 0xa274a472a481a28142a7a1b5a274b132ba81a481a281a1b5b263b132428182302130)) = box27704_9_gram26_run0 := by decide +kernel

private theorem box27704_9_gram26_run : box27704_9_gram25_left.bind (run row27704Orientation.signs 17 0xa274a472a481a28142a7a1b5a274b132ba81a481a281a1b5b263b132428182302130) = box27704_9_gram26_run0 :=
  box27704_9_gram26_run0_eq

def box27704_9_gram26 : Tree 12 := .close 17 0xa274a472a481a28142a7a1b5a274b132ba81a481a281a1b5b263b132428182302130
private theorem box27704_9_gram26_checked : box27704_9_gram26.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box27704_9_gram26_run (by decide +kernel)

private def box27704_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram25_right.bind (run row27704Orientation.signs 32 0xa152a142a28142818241a48052a842a7a1b582a5a095a274a082a472ba81a28195418541952154215021a49052a842a7a1b5a274a082a472b132ba81a28152618541542142a7a1b5a2749283b2635263a472b1326132a281428182302130))).map Grid.toRows)
private def box27704_9_gram27_run0 : Option (Grid 12) := box27704_9_gram27_run0Rows.map Grid.ofRows
private theorem box27704_9_gram27_run0_eq : (box27704_9_gram25_right.bind (run row27704Orientation.signs 32 0xa152a142a28142818241a48052a842a7a1b582a5a095a274a082a472ba81a28195418541952154215021a49052a842a7a1b5a274a082a472b132ba81a28152618541542142a7a1b5a2749283b2635263a472b1326132a281428182302130)) = box27704_9_gram27_run0 := by decide +kernel

private def box27704_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram27_run0.bind (run row27704Orientation.signs 15 0xa152a142a28142818241a48052a842a7a1b582a5a095a274a082a472ba81))).map Grid.toRows)
private def box27704_9_gram27_run32 : Option (Grid 12) := box27704_9_gram27_run32Rows.map Grid.ofRows
private theorem box27704_9_gram27_run32_eq : (box27704_9_gram27_run0.bind (run row27704Orientation.signs 15 0xa152a142a28142818241a48052a842a7a1b582a5a095a274a082a472ba81)) = box27704_9_gram27_run32 := by decide +kernel

private theorem box27704_9_gram27_run : box27704_9_gram25_right.bind (run row27704Orientation.signs 47 0xa152a142a28142818241a48052a842a7a1b582a5a095a274a082a472ba81a28195418541952154215021a49052a842a7a1b5a274a082a472b132ba81a28152618541542142a7a1b5a2749283b2635263a472b1326132a281428182302130) = box27704_9_gram27_run32 :=
  run_from_eq row27704Orientation.signs 32 15 0xa152a142a28142818241a48052a842a7a1b582a5a095a274a082a472ba81a28195418541952154215021a49052a842a7a1b5a274a082a472b132ba81a28152618541542142a7a1b5a2749283b2635263a472b1326132a281428182302130 box27704_9_gram27_run0_eq (box27704_9_gram27_run32_eq)

def box27704_9_gram27 : Tree 12 := .close 47 0xa152a142a28142818241a48052a842a7a1b582a5a095a274a082a472ba81a28195418541952154215021a49052a842a7a1b5a274a082a472b132ba81a28152618541542142a7a1b5a2749283b2635263a472b1326132a281428182302130
private theorem box27704_9_gram27_checked : box27704_9_gram27.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box27704_9_gram27_run (by decide +kernel)

def box27704_9_gram25 : Tree 12 := .split 23 0xa49040818490a08140818490a1b5ba8161b2b1324081849052b6b263408184909180b29692839083408182308130 2 3 (72079052899135) box27704_9_gram26 box27704_9_gram27
private theorem box27704_9_gram25_checked : box27704_9_gram25.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box27704_9_gram25_run box27704_9_gram25_left_eq box27704_9_gram25_right_eq box27704_9_gram26_checked box27704_9_gram27_checked

private def box27704_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram24_right.bind (run row27704Orientation.signs 10 0x4081ba81b132b2639180b283a083908382308130))).map Grid.toRows)
private def box27704_9_gram28_run0 : Option (Grid 12) := box27704_9_gram28_run0Rows.map Grid.ofRows
private theorem box27704_9_gram28_run0_eq : (box27704_9_gram24_right.bind (run row27704Orientation.signs 10 0x4081ba81b132b2639180b283a083908382308130)) = box27704_9_gram28_run0 := by decide +kernel

private theorem box27704_9_gram28_run : box27704_9_gram24_right.bind (run row27704Orientation.signs 10 0x4081ba81b132b2639180b283a083908382308130) = box27704_9_gram28_run0 :=
  box27704_9_gram28_run0_eq

private def box27704_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram28_run0 0 0 2 3 (72079052899135) false).map Grid.toRows)
private def box27704_9_gram28_left : Option (Grid 12) := box27704_9_gram28_leftRows.map Grid.ofRows
private theorem box27704_9_gram28_left_eq : splitChild? row27704Orientation.signs box27704_9_gram28_run0 0 0 2 3 (72079052899135) false = box27704_9_gram28_left := by decide +kernel

private def box27704_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram28_run0 0 0 2 3 (72079052899135) true).map Grid.toRows)
private def box27704_9_gram28_right : Option (Grid 12) := box27704_9_gram28_rightRows.map Grid.ofRows
private theorem box27704_9_gram28_right_eq : splitChild? row27704Orientation.signs box27704_9_gram28_run0 0 0 2 3 (72079052899135) true = box27704_9_gram28_right := by decide +kernel

private def box27704_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram28_left.bind (run row27704Orientation.signs 12 0x42a7a472a481a281a1b5b132ba81b263b132428082302130))).map Grid.toRows)
private def box27704_9_gram29_run0 : Option (Grid 12) := box27704_9_gram29_run0Rows.map Grid.ofRows
private theorem box27704_9_gram29_run0_eq : (box27704_9_gram28_left.bind (run row27704Orientation.signs 12 0x42a7a472a481a281a1b5b132ba81b263b132428082302130)) = box27704_9_gram29_run0 := by decide +kernel

private theorem box27704_9_gram29_run : box27704_9_gram28_left.bind (run row27704Orientation.signs 12 0x42a7a472a481a281a1b5b132ba81b263b132428082302130) = box27704_9_gram29_run0 :=
  box27704_9_gram29_run0_eq

def box27704_9_gram29 : Tree 12 := .close 12 0x42a7a472a481a281a1b5b132ba81b263b132428082302130
private theorem box27704_9_gram29_checked : box27704_9_gram29.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box27704_9_gram29_run (by decide +kernel)

private def box27704_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram28_right.bind (run row27704Orientation.signs 32 0x817487a284a2a4727142a281824142a7a1b5a2747192a47297429142ba81a281a49042a7a1b5a082b132ba81a281a490a1b5a2839283b263a082b1324281a28082302130))).map Grid.toRows)
private def box27704_9_gram30_run0 : Option (Grid 12) := box27704_9_gram30_run0Rows.map Grid.ofRows
private theorem box27704_9_gram30_run0_eq : (box27704_9_gram28_right.bind (run row27704Orientation.signs 32 0x817487a284a2a4727142a281824142a7a1b5a2747192a47297429142ba81a281a49042a7a1b5a082b132ba81a281a490a1b5a2839283b263a082b1324281a28082302130)) = box27704_9_gram30_run0 := by decide +kernel

private def box27704_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram30_run0.bind (run row27704Orientation.signs 2 0x817487a2))).map Grid.toRows)
private def box27704_9_gram30_run32 : Option (Grid 12) := box27704_9_gram30_run32Rows.map Grid.ofRows
private theorem box27704_9_gram30_run32_eq : (box27704_9_gram30_run0.bind (run row27704Orientation.signs 2 0x817487a2)) = box27704_9_gram30_run32 := by decide +kernel

private theorem box27704_9_gram30_run : box27704_9_gram28_right.bind (run row27704Orientation.signs 34 0x817487a284a2a4727142a281824142a7a1b5a2747192a47297429142ba81a281a49042a7a1b5a082b132ba81a281a490a1b5a2839283b263a082b1324281a28082302130) = box27704_9_gram30_run32 :=
  run_from_eq row27704Orientation.signs 32 2 0x817487a284a2a4727142a281824142a7a1b5a2747192a47297429142ba81a281a49042a7a1b5a082b132ba81a281a490a1b5a2839283b263a082b1324281a28082302130 box27704_9_gram30_run0_eq (box27704_9_gram30_run32_eq)

def box27704_9_gram30 : Tree 12 := .close 34 0x817487a284a2a4727142a281824142a7a1b5a2747192a47297429142ba81a281a49042a7a1b5a082b132ba81a281a490a1b5a2839283b263a082b1324281a28082302130
private theorem box27704_9_gram30_checked : box27704_9_gram30.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box27704_9_gram30_run (by decide +kernel)

def box27704_9_gram28 : Tree 12 := .split 10 0x4081ba81b132b2639180b283a083908382308130 2 3 (72079052899135) box27704_9_gram29 box27704_9_gram30
private theorem box27704_9_gram28_checked : box27704_9_gram28.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box27704_9_gram28_run box27704_9_gram28_left_eq box27704_9_gram28_right_eq box27704_9_gram29_checked box27704_9_gram30_checked

def box27704_9_gram24 : Tree 12 := .split 1 0x2130 0 8 (95040150798000) box27704_9_gram25 box27704_9_gram28
private theorem box27704_9_gram24_checked : box27704_9_gram24.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box27704_9_gram24_run box27704_9_gram24_left_eq box27704_9_gram24_right_eq box27704_9_gram25_checked box27704_9_gram28_checked

def box27704_9_gram16 : Tree 12 := .split 1 0xa083 2 3 (55825170886728) box27704_9_gram17 box27704_9_gram24
private theorem box27704_9_gram16_checked : box27704_9_gram16.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27704_9_gram16_run box27704_9_gram16_left_eq box27704_9_gram16_right_eq box27704_9_gram17_checked box27704_9_gram24_checked

def box27704_9_gram2 : Tree 12 := .split 0 0x0 0 8 (72551732516032) box27704_9_gram3 box27704_9_gram16
theorem box27704_9_gram2_checked : box27704_9_gram2.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27704_9_gram2_run box27704_9_gram2_left_eq box27704_9_gram2_right_eq box27704_9_gram3_checked box27704_9_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
