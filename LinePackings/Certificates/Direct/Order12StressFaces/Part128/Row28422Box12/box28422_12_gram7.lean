module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box12.Bounds

/-! # Gram checks for row 28422 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28422_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram6_left.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box28422_12_gram7_run0 : Option (Grid 12) := box28422_12_gram7_run0Rows.map Grid.ofRows
private theorem box28422_12_gram7_run0_eq : (box28422_12_gram6_left.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_12_gram7_run0 := by decide +kernel

private theorem box28422_12_gram7_run : box28422_12_gram6_left.bind (run row28422Orientation.signs 1 0x97a4) = box28422_12_gram7_run0 :=
  box28422_12_gram7_run0_eq

private def box28422_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram7_run0 0 0 0 7 (163089952817594) false).map Grid.toRows)
private def box28422_12_gram7_left : Option (Grid 12) := box28422_12_gram7_leftRows.map Grid.ofRows
private theorem box28422_12_gram7_left_eq : splitChild? row28422Orientation.signs box28422_12_gram7_run0 0 0 0 7 (163089952817594) false = box28422_12_gram7_left := by decide +kernel

private def box28422_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram7_run0 0 0 0 7 (163089952817594) true).map Grid.toRows)
private def box28422_12_gram7_right : Option (Grid 12) := box28422_12_gram7_rightRows.map Grid.ofRows
private theorem box28422_12_gram7_right_eq : splitChild? row28422Orientation.signs box28422_12_gram7_run0 0 0 0 7 (163089952817594) true = box28422_12_gram7_right := by decide +kernel

private def box28422_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram7_left.bind (run row28422Orientation.signs 2 0x97817190))).map Grid.toRows)
private def box28422_12_gram8_run0 : Option (Grid 12) := box28422_12_gram8_run0Rows.map Grid.ofRows
private theorem box28422_12_gram8_run0_eq : (box28422_12_gram7_left.bind (run row28422Orientation.signs 2 0x97817190)) = box28422_12_gram8_run0 := by decide +kernel

private theorem box28422_12_gram8_run : box28422_12_gram7_left.bind (run row28422Orientation.signs 2 0x97817190) = box28422_12_gram8_run0 :=
  box28422_12_gram8_run0_eq

private def box28422_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram8_run0 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box28422_12_gram8_left : Option (Grid 12) := box28422_12_gram8_leftRows.map Grid.ofRows
private theorem box28422_12_gram8_left_eq : splitChild? row28422Orientation.signs box28422_12_gram8_run0 0 0 4 7 (-163089952817595) false = box28422_12_gram8_left := by decide +kernel

private def box28422_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram8_run0 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box28422_12_gram8_right : Option (Grid 12) := box28422_12_gram8_rightRows.map Grid.ofRows
private theorem box28422_12_gram8_right_eq : splitChild? row28422Orientation.signs box28422_12_gram8_run0 0 0 4 7 (-163089952817595) true = box28422_12_gram8_right := by decide +kernel

private def box28422_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram8_left.bind (run row28422Orientation.signs 2 0x948797a4))).map Grid.toRows)
private def box28422_12_gram9_run0 : Option (Grid 12) := box28422_12_gram9_run0Rows.map Grid.ofRows
private theorem box28422_12_gram9_run0_eq : (box28422_12_gram8_left.bind (run row28422Orientation.signs 2 0x948797a4)) = box28422_12_gram9_run0 := by decide +kernel

private theorem box28422_12_gram9_run : box28422_12_gram8_left.bind (run row28422Orientation.signs 2 0x948797a4) = box28422_12_gram9_run0 :=
  box28422_12_gram9_run0_eq

def box28422_12_gram9 : Tree 12 := .close 2 0x948797a4
private theorem box28422_12_gram9_checked : box28422_12_gram9.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box28422_12_gram9_run (by decide +kernel)

private def box28422_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram8_right.bind (run row28422Orientation.signs 32 0x98b1b9a0b1a5ba91b091b081ba51b051b9a0b1a550a3ba91ba51b1a5ba51ba90a190a097b1a5b084b481b451ba90a9409740a34070a9a097b1a5ba90a940974070a9a097b084b451b05150a354a1a091b481a190a9409740a34070a9a097b1a5a940a140a130a09797a4a9749740))).map Grid.toRows)
private def box28422_12_gram10_run0 : Option (Grid 12) := box28422_12_gram10_run0Rows.map Grid.ofRows
private theorem box28422_12_gram10_run0_eq : (box28422_12_gram8_right.bind (run row28422Orientation.signs 32 0x98b1b9a0b1a5ba91b091b081ba51b051b9a0b1a550a3ba91ba51b1a5ba51ba90a190a097b1a5b084b481b451ba90a9409740a34070a9a097b1a5ba90a940974070a9a097b084b451b05150a354a1a091b481a190a9409740a34070a9a097b1a5a940a140a130a09797a4a9749740)) = box28422_12_gram10_run0 := by decide +kernel

private def box28422_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram10_run0.bind (run row28422Orientation.signs 23 0x98b1b9a0b1a5ba91b091b081ba51b051b9a0b1a550a3ba91ba51b1a5ba51ba90a190a097b1a5b084b481b451ba90))).map Grid.toRows)
private def box28422_12_gram10_run32 : Option (Grid 12) := box28422_12_gram10_run32Rows.map Grid.ofRows
private theorem box28422_12_gram10_run32_eq : (box28422_12_gram10_run0.bind (run row28422Orientation.signs 23 0x98b1b9a0b1a5ba91b091b081ba51b051b9a0b1a550a3ba91ba51b1a5ba51ba90a190a097b1a5b084b481b451ba90)) = box28422_12_gram10_run32 := by decide +kernel

private theorem box28422_12_gram10_run : box28422_12_gram8_right.bind (run row28422Orientation.signs 55 0x98b1b9a0b1a5ba91b091b081ba51b051b9a0b1a550a3ba91ba51b1a5ba51ba90a190a097b1a5b084b481b451ba90a9409740a34070a9a097b1a5ba90a940974070a9a097b084b451b05150a354a1a091b481a190a9409740a34070a9a097b1a5a940a140a130a09797a4a9749740) = box28422_12_gram10_run32 :=
  run_from_eq row28422Orientation.signs 32 23 0x98b1b9a0b1a5ba91b091b081ba51b051b9a0b1a550a3ba91ba51b1a5ba51ba90a190a097b1a5b084b481b451ba90a9409740a34070a9a097b1a5ba90a940974070a9a097b084b451b05150a354a1a091b481a190a9409740a34070a9a097b1a5a940a140a130a09797a4a9749740 box28422_12_gram10_run0_eq (box28422_12_gram10_run32_eq)

def box28422_12_gram10 : Tree 12 := .close 55 0x98b1b9a0b1a5ba91b091b081ba51b051b9a0b1a550a3ba91ba51b1a5ba51ba90a190a097b1a5b084b481b451ba90a9409740a34070a9a097b1a5ba90a940974070a9a097b084b451b05150a354a1a091b481a190a9409740a34070a9a097b1a5a940a140a130a09797a4a9749740
private theorem box28422_12_gram10_checked : box28422_12_gram10.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box28422_12_gram10_run (by decide +kernel)

def box28422_12_gram8 : Tree 12 := .split 2 0x97817190 4 7 (-163089952817595) box28422_12_gram9 box28422_12_gram10
private theorem box28422_12_gram8_checked : box28422_12_gram8.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box28422_12_gram8_run box28422_12_gram8_left_eq box28422_12_gram8_right_eq box28422_12_gram9_checked box28422_12_gram10_checked

private def box28422_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram7_right.bind (run row28422Orientation.signs 1 0x7320))).map Grid.toRows)
private def box28422_12_gram11_run0 : Option (Grid 12) := box28422_12_gram11_run0Rows.map Grid.ofRows
private theorem box28422_12_gram11_run0_eq : (box28422_12_gram7_right.bind (run row28422Orientation.signs 1 0x7320)) = box28422_12_gram11_run0 := by decide +kernel

private theorem box28422_12_gram11_run : box28422_12_gram7_right.bind (run row28422Orientation.signs 1 0x7320) = box28422_12_gram11_run0 :=
  box28422_12_gram11_run0_eq

private def box28422_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram11_run0 0 0 4 7 (-156319315594559) false).map Grid.toRows)
private def box28422_12_gram11_left : Option (Grid 12) := box28422_12_gram11_leftRows.map Grid.ofRows
private theorem box28422_12_gram11_left_eq : splitChild? row28422Orientation.signs box28422_12_gram11_run0 0 0 4 7 (-156319315594559) false = box28422_12_gram11_left := by decide +kernel

private def box28422_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram11_run0 0 0 4 7 (-156319315594559) true).map Grid.toRows)
private def box28422_12_gram11_right : Option (Grid 12) := box28422_12_gram11_rightRows.map Grid.ofRows
private theorem box28422_12_gram11_right_eq : splitChild? row28422Orientation.signs box28422_12_gram11_run0 0 0 4 7 (-156319315594559) true = box28422_12_gram11_right := by decide +kernel

private def box28422_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram11_left.bind (run row28422Orientation.signs 1 0x8074))).map Grid.toRows)
private def box28422_12_gram12_run0 : Option (Grid 12) := box28422_12_gram12_run0Rows.map Grid.ofRows
private theorem box28422_12_gram12_run0_eq : (box28422_12_gram11_left.bind (run row28422Orientation.signs 1 0x8074)) = box28422_12_gram12_run0 := by decide +kernel

private theorem box28422_12_gram12_run : box28422_12_gram11_left.bind (run row28422Orientation.signs 1 0x8074) = box28422_12_gram12_run0 :=
  box28422_12_gram12_run0_eq

def box28422_12_gram12 : Tree 12 := .close 1 0x8074
private theorem box28422_12_gram12_checked : box28422_12_gram12.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box28422_12_gram12_run (by decide +kernel)

private def box28422_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram11_right.bind (run row28422Orientation.signs 4 0x9781719097a47184))).map Grid.toRows)
private def box28422_12_gram13_run0 : Option (Grid 12) := box28422_12_gram13_run0Rows.map Grid.ofRows
private theorem box28422_12_gram13_run0_eq : (box28422_12_gram11_right.bind (run row28422Orientation.signs 4 0x9781719097a47184)) = box28422_12_gram13_run0 := by decide +kernel

private theorem box28422_12_gram13_run : box28422_12_gram11_right.bind (run row28422Orientation.signs 4 0x9781719097a47184) = box28422_12_gram13_run0 :=
  box28422_12_gram13_run0_eq

private def box28422_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram13_run0 0 0 0 7 (185840251373117) false).map Grid.toRows)
private def box28422_12_gram13_left : Option (Grid 12) := box28422_12_gram13_leftRows.map Grid.ofRows
private theorem box28422_12_gram13_left_eq : splitChild? row28422Orientation.signs box28422_12_gram13_run0 0 0 0 7 (185840251373117) false = box28422_12_gram13_left := by decide +kernel

private def box28422_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram13_run0 0 0 0 7 (185840251373117) true).map Grid.toRows)
private def box28422_12_gram13_right : Option (Grid 12) := box28422_12_gram13_rightRows.map Grid.ofRows
private theorem box28422_12_gram13_right_eq : splitChild? row28422Orientation.signs box28422_12_gram13_run0 0 0 0 7 (185840251373117) true = box28422_12_gram13_right := by decide +kernel

private def box28422_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram13_left.bind (run row28422Orientation.signs 9 0xa097a0416390a190a940a097a97497817190))).map Grid.toRows)
private def box28422_12_gram14_run0 : Option (Grid 12) := box28422_12_gram14_run0Rows.map Grid.ofRows
private theorem box28422_12_gram14_run0_eq : (box28422_12_gram13_left.bind (run row28422Orientation.signs 9 0xa097a0416390a190a940a097a97497817190)) = box28422_12_gram14_run0 := by decide +kernel

private theorem box28422_12_gram14_run : box28422_12_gram13_left.bind (run row28422Orientation.signs 9 0xa097a0416390a190a940a097a97497817190) = box28422_12_gram14_run0 :=
  box28422_12_gram14_run0_eq

private def box28422_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram14_run0 0 0 4 7 (-136954335650554) false).map Grid.toRows)
private def box28422_12_gram14_left : Option (Grid 12) := box28422_12_gram14_leftRows.map Grid.ofRows
private theorem box28422_12_gram14_left_eq : splitChild? row28422Orientation.signs box28422_12_gram14_run0 0 0 4 7 (-136954335650554) false = box28422_12_gram14_left := by decide +kernel

private def box28422_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram14_run0 0 0 4 7 (-136954335650554) true).map Grid.toRows)
private def box28422_12_gram14_right : Option (Grid 12) := box28422_12_gram14_rightRows.map Grid.ofRows
private theorem box28422_12_gram14_right_eq : splitChild? row28422Orientation.signs box28422_12_gram14_run0 0 0 4 7 (-136954335650554) true = box28422_12_gram14_right := by decide +kernel

private def box28422_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram14_left.bind (run row28422Orientation.signs 32 0xb084b471b451b1a5ba906190a940a097b0515491509197819571a940a097718475a384939283b083978198715290a19092708270a940a09797a475a471a4718480743270a9407340))).map Grid.toRows)
private def box28422_12_gram15_run0 : Option (Grid 12) := box28422_12_gram15_run0Rows.map Grid.ofRows
private theorem box28422_12_gram15_run0_eq : (box28422_12_gram14_left.bind (run row28422Orientation.signs 32 0xb084b471b451b1a5ba906190a940a097b0515491509197819571a940a097718475a384939283b083978198715290a19092708270a940a09797a475a471a4718480743270a9407340)) = box28422_12_gram15_run0 := by decide +kernel

private def box28422_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram15_run0.bind (run row28422Orientation.signs 4 0xb084b471b451b1a5))).map Grid.toRows)
private def box28422_12_gram15_run32 : Option (Grid 12) := box28422_12_gram15_run32Rows.map Grid.ofRows
private theorem box28422_12_gram15_run32_eq : (box28422_12_gram15_run0.bind (run row28422Orientation.signs 4 0xb084b471b451b1a5)) = box28422_12_gram15_run32 := by decide +kernel

private theorem box28422_12_gram15_run : box28422_12_gram14_left.bind (run row28422Orientation.signs 36 0xb084b471b451b1a5ba906190a940a097b0515491509197819571a940a097718475a384939283b083978198715290a19092708270a940a09797a475a471a4718480743270a9407340) = box28422_12_gram15_run32 :=
  run_from_eq row28422Orientation.signs 32 4 0xb084b471b451b1a5ba906190a940a097b0515491509197819571a940a097718475a384939283b083978198715290a19092708270a940a09797a475a471a4718480743270a9407340 box28422_12_gram15_run0_eq (box28422_12_gram15_run32_eq)

private def box28422_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram15_run32 0 0 0 7 (174465102095355) false).map Grid.toRows)
private def box28422_12_gram15_left : Option (Grid 12) := box28422_12_gram15_leftRows.map Grid.ofRows
private theorem box28422_12_gram15_left_eq : splitChild? row28422Orientation.signs box28422_12_gram15_run32 0 0 0 7 (174465102095355) false = box28422_12_gram15_left := by decide +kernel

private def box28422_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram15_run32 0 0 0 7 (174465102095355) true).map Grid.toRows)
private def box28422_12_gram15_right : Option (Grid 12) := box28422_12_gram15_rightRows.map Grid.ofRows
private theorem box28422_12_gram15_right_eq : splitChild? row28422Orientation.signs box28422_12_gram15_run32 0 0 0 7 (174465102095355) true = box28422_12_gram15_right := by decide +kernel

private def box28422_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram15_left.bind (run row28422Orientation.signs 32 0x75a475915491957197517190972075a995b692b665737632b981b971537163a998a7b296a6b5b1a575a3a8938193ba51ba90a190a940a34098a76597a097b1a5b08495a375a3a893a6927692a0919571b4715371b451b051b9a092a0ba90a940a340a697b1a5b084a174a07475a384939283a27382738073769254915091b781987195715371ba90719092708270327097407340))).map Grid.toRows)
private def box28422_12_gram16_run0 : Option (Grid 12) := box28422_12_gram16_run0Rows.map Grid.ofRows
private theorem box28422_12_gram16_run0_eq : (box28422_12_gram15_left.bind (run row28422Orientation.signs 32 0x75a475915491957197517190972075a995b692b665737632b981b971537163a998a7b296a6b5b1a575a3a8938193ba51ba90a190a940a34098a76597a097b1a5b08495a375a3a893a6927692a0919571b4715371b451b051b9a092a0ba90a940a340a697b1a5b084a174a07475a384939283a27382738073769254915091b781987195715371ba90719092708270327097407340)) = box28422_12_gram16_run0 := by decide +kernel

private def box28422_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram16_run0.bind (run row28422Orientation.signs 32 0x75a475915491957197517190972075a995b692b665737632b981b971537163a998a7b296a6b5b1a575a3a8938193ba51ba90a190a940a34098a76597a097b1a5b08495a375a3a893a6927692a0919571b4715371))).map Grid.toRows)
private def box28422_12_gram16_run32 : Option (Grid 12) := box28422_12_gram16_run32Rows.map Grid.ofRows
private theorem box28422_12_gram16_run32_eq : (box28422_12_gram16_run0.bind (run row28422Orientation.signs 32 0x75a475915491957197517190972075a995b692b665737632b981b971537163a998a7b296a6b5b1a575a3a8938193ba51ba90a190a940a34098a76597a097b1a5b08495a375a3a893a6927692a0919571b4715371)) = box28422_12_gram16_run32 := by decide +kernel

private def box28422_12_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram16_run32.bind (run row28422Orientation.signs 10 0x75a475915491957197517190972075a995b692b6))).map Grid.toRows)
private def box28422_12_gram16_run64 : Option (Grid 12) := box28422_12_gram16_run64Rows.map Grid.ofRows
private theorem box28422_12_gram16_run64_eq : (box28422_12_gram16_run32.bind (run row28422Orientation.signs 10 0x75a475915491957197517190972075a995b692b6)) = box28422_12_gram16_run64 := by decide +kernel

private theorem box28422_12_gram16_run : box28422_12_gram15_left.bind (run row28422Orientation.signs 74 0x75a475915491957197517190972075a995b692b665737632b981b971537163a998a7b296a6b5b1a575a3a8938193ba51ba90a190a940a34098a76597a097b1a5b08495a375a3a893a6927692a0919571b4715371b451b051b9a092a0ba90a940a340a697b1a5b084a174a07475a384939283a27382738073769254915091b781987195715371ba90719092708270327097407340) = box28422_12_gram16_run64 :=
  run_from_eq row28422Orientation.signs 32 42 0x75a475915491957197517190972075a995b692b665737632b981b971537163a998a7b296a6b5b1a575a3a8938193ba51ba90a190a940a34098a76597a097b1a5b08495a375a3a893a6927692a0919571b4715371b451b051b9a092a0ba90a940a340a697b1a5b084a174a07475a384939283a27382738073769254915091b781987195715371ba90719092708270327097407340 box28422_12_gram16_run0_eq (run_from_eq row28422Orientation.signs 32 10 0x75a475915491957197517190972075a995b692b665737632b981b971537163a998a7b296a6b5b1a575a3a8938193ba51ba90a190a940a34098a76597a097b1a5b08495a375a3a893a6927692a0919571b4715371 box28422_12_gram16_run32_eq (box28422_12_gram16_run64_eq))

def box28422_12_gram16 : Tree 12 := .close 74 0x75a475915491957197517190972075a995b692b665737632b981b971537163a998a7b296a6b5b1a575a3a8938193ba51ba90a190a940a34098a76597a097b1a5b08495a375a3a893a6927692a0919571b4715371b451b051b9a092a0ba90a940a340a697b1a5b084a174a07475a384939283a27382738073769254915091b781987195715371ba90719092708270327097407340
private theorem box28422_12_gram16_checked : box28422_12_gram16.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box28422_12_gram16_run (by decide +kernel)

private def box28422_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram15_right.bind (run row28422Orientation.signs 32 0xb162b251b19021b86197b296b1a5b08484937632b091b9819781b4816371b45192a0ba90b490b940a94098a76197a087b1a57184b084a8938493819352737632b091a091b4715371b451ba90a190a94098a76397a097b1a5b08475a3a8938493928321735491b7819571b47163715371b4517621ba9071908270a940213098a76197a097b1a57184b084807475a3a893849381939783a2738273217376925491978198719571ba90719092703270974073407320))).map Grid.toRows)
private def box28422_12_gram17_run0 : Option (Grid 12) := box28422_12_gram17_run0Rows.map Grid.ofRows
private theorem box28422_12_gram17_run0_eq : (box28422_12_gram15_right.bind (run row28422Orientation.signs 32 0xb162b251b19021b86197b296b1a5b08484937632b091b9819781b4816371b45192a0ba90b490b940a94098a76197a087b1a57184b084a8938493819352737632b091a091b4715371b451ba90a190a94098a76397a097b1a5b08475a3a8938493928321735491b7819571b47163715371b4517621ba9071908270a940213098a76197a097b1a57184b084807475a3a893849381939783a2738273217376925491978198719571ba90719092703270974073407320)) = box28422_12_gram17_run0 := by decide +kernel

private def box28422_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram17_run0.bind (run row28422Orientation.signs 32 0xb162b251b19021b86197b296b1a5b08484937632b091b9819781b4816371b45192a0ba90b490b940a94098a76197a087b1a57184b084a8938493819352737632b091a091b4715371b451ba90a190a94098a76397a097b1a5b08475a3a8938493928321735491b7819571b47163715371b4517621))).map Grid.toRows)
private def box28422_12_gram17_run32 : Option (Grid 12) := box28422_12_gram17_run32Rows.map Grid.ofRows
private theorem box28422_12_gram17_run32_eq : (box28422_12_gram17_run0.bind (run row28422Orientation.signs 32 0xb162b251b19021b86197b296b1a5b08484937632b091b9819781b4816371b45192a0ba90b490b940a94098a76197a087b1a57184b084a8938493819352737632b091a091b4715371b451ba90a190a94098a76397a097b1a5b08475a3a8938493928321735491b7819571b47163715371b4517621)) = box28422_12_gram17_run32 := by decide +kernel

private def box28422_12_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram17_run32.bind (run row28422Orientation.signs 26 0xb162b251b19021b86197b296b1a5b08484937632b091b9819781b4816371b45192a0ba90b490b940a94098a76197a087b1a57184))).map Grid.toRows)
private def box28422_12_gram17_run64 : Option (Grid 12) := box28422_12_gram17_run64Rows.map Grid.ofRows
private theorem box28422_12_gram17_run64_eq : (box28422_12_gram17_run32.bind (run row28422Orientation.signs 26 0xb162b251b19021b86197b296b1a5b08484937632b091b9819781b4816371b45192a0ba90b490b940a94098a76197a087b1a57184)) = box28422_12_gram17_run64 := by decide +kernel

private theorem box28422_12_gram17_run : box28422_12_gram15_right.bind (run row28422Orientation.signs 90 0xb162b251b19021b86197b296b1a5b08484937632b091b9819781b4816371b45192a0ba90b490b940a94098a76197a087b1a57184b084a8938493819352737632b091a091b4715371b451ba90a190a94098a76397a097b1a5b08475a3a8938493928321735491b7819571b47163715371b4517621ba9071908270a940213098a76197a097b1a57184b084807475a3a893849381939783a2738273217376925491978198719571ba90719092703270974073407320) = box28422_12_gram17_run64 :=
  run_from_eq row28422Orientation.signs 32 58 0xb162b251b19021b86197b296b1a5b08484937632b091b9819781b4816371b45192a0ba90b490b940a94098a76197a087b1a57184b084a8938493819352737632b091a091b4715371b451ba90a190a94098a76397a097b1a5b08475a3a8938493928321735491b7819571b47163715371b4517621ba9071908270a940213098a76197a097b1a57184b084807475a3a893849381939783a2738273217376925491978198719571ba90719092703270974073407320 box28422_12_gram17_run0_eq (run_from_eq row28422Orientation.signs 32 26 0xb162b251b19021b86197b296b1a5b08484937632b091b9819781b4816371b45192a0ba90b490b940a94098a76197a087b1a57184b084a8938493819352737632b091a091b4715371b451ba90a190a94098a76397a097b1a5b08475a3a8938493928321735491b7819571b47163715371b4517621 box28422_12_gram17_run32_eq (box28422_12_gram17_run64_eq))

def box28422_12_gram17 : Tree 12 := .close 90 0xb162b251b19021b86197b296b1a5b08484937632b091b9819781b4816371b45192a0ba90b490b940a94098a76197a087b1a57184b084a8938493819352737632b091a091b4715371b451ba90a190a94098a76397a097b1a5b08475a3a8938493928321735491b7819571b47163715371b4517621ba9071908270a940213098a76197a097b1a57184b084807475a3a893849381939783a2738273217376925491978198719571ba90719092703270974073407320
private theorem box28422_12_gram17_checked : box28422_12_gram17.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box28422_12_gram17_run (by decide +kernel)

def box28422_12_gram15 : Tree 12 := .split 36 0xb084b471b451b1a5ba906190a940a097b0515491509197819571a940a097718475a384939283b083978198715290a19092708270a940a09797a475a471a4718480743270a9407340 0 7 (174465102095355) box28422_12_gram16 box28422_12_gram17
private theorem box28422_12_gram15_checked : box28422_12_gram15.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box28422_12_gram15_run box28422_12_gram15_left_eq box28422_12_gram15_right_eq box28422_12_gram16_checked box28422_12_gram17_checked

private def box28422_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram14_right.bind (run row28422Orientation.signs 32 0xb451b05163a9a697a940a09750a36493619354a1a190a940a34063a9a697a09775a454a1a09142315290a9402130b1a5a174a0747692719092704270327097407340))).map Grid.toRows)
private def box28422_12_gram18_run0 : Option (Grid 12) := box28422_12_gram18_run0Rows.map Grid.ofRows
private theorem box28422_12_gram18_run0_eq : (box28422_12_gram14_right.bind (run row28422Orientation.signs 32 0xb451b05163a9a697a940a09750a36493619354a1a190a940a34063a9a697a09775a454a1a09142315290a9402130b1a5a174a0747692719092704270327097407340)) = box28422_12_gram18_run0 := by decide +kernel

private def box28422_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram18_run0.bind (run row28422Orientation.signs 1 0xb451))).map Grid.toRows)
private def box28422_12_gram18_run32 : Option (Grid 12) := box28422_12_gram18_run32Rows.map Grid.ofRows
private theorem box28422_12_gram18_run32_eq : (box28422_12_gram18_run0.bind (run row28422Orientation.signs 1 0xb451)) = box28422_12_gram18_run32 := by decide +kernel

private theorem box28422_12_gram18_run : box28422_12_gram14_right.bind (run row28422Orientation.signs 33 0xb451b05163a9a697a940a09750a36493619354a1a190a940a34063a9a697a09775a454a1a09142315290a9402130b1a5a174a0747692719092704270327097407340) = box28422_12_gram18_run32 :=
  run_from_eq row28422Orientation.signs 32 1 0xb451b05163a9a697a940a09750a36493619354a1a190a940a34063a9a697a09775a454a1a09142315290a9402130b1a5a174a0747692719092704270327097407340 box28422_12_gram18_run0_eq (box28422_12_gram18_run32_eq)

private def box28422_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram18_run32 0 0 0 7 (174465102095355) false).map Grid.toRows)
private def box28422_12_gram18_left : Option (Grid 12) := box28422_12_gram18_leftRows.map Grid.ofRows
private theorem box28422_12_gram18_left_eq : splitChild? row28422Orientation.signs box28422_12_gram18_run32 0 0 0 7 (174465102095355) false = box28422_12_gram18_left := by decide +kernel

private def box28422_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram18_run32 0 0 0 7 (174465102095355) true).map Grid.toRows)
private def box28422_12_gram18_right : Option (Grid 12) := box28422_12_gram18_rightRows.map Grid.ofRows
private theorem box28422_12_gram18_right_eq : splitChild? row28422Orientation.signs box28422_12_gram18_run32 0 0 0 7 (174465102095355) true = box28422_12_gram18_right := by decide +kernel

private def box28422_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram18_left.bind (run row28422Orientation.signs 32 0x1053537250725391509175a995b65296927665a352a3a273a65395716571b9a0a690a940a340a6976397a2976197a097b08775a360727632b78171909270327097407340))).map Grid.toRows)
private def box28422_12_gram19_run0 : Option (Grid 12) := box28422_12_gram19_run0Rows.map Grid.ofRows
private theorem box28422_12_gram19_run0_eq : (box28422_12_gram18_left.bind (run row28422Orientation.signs 32 0x1053537250725391509175a995b65296927665a352a3a273a65395716571b9a0a690a940a340a6976397a2976197a097b08775a360727632b78171909270327097407340)) = box28422_12_gram19_run0 := by decide +kernel

private def box28422_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram19_run0.bind (run row28422Orientation.signs 2 0x10535372))).map Grid.toRows)
private def box28422_12_gram19_run32 : Option (Grid 12) := box28422_12_gram19_run32Rows.map Grid.ofRows
private theorem box28422_12_gram19_run32_eq : (box28422_12_gram19_run0.bind (run row28422Orientation.signs 2 0x10535372)) = box28422_12_gram19_run32 := by decide +kernel

private theorem box28422_12_gram19_run : box28422_12_gram18_left.bind (run row28422Orientation.signs 34 0x1053537250725391509175a995b65296927665a352a3a273a65395716571b9a0a690a940a340a6976397a2976197a097b08775a360727632b78171909270327097407340) = box28422_12_gram19_run32 :=
  run_from_eq row28422Orientation.signs 32 2 0x1053537250725391509175a995b65296927665a352a3a273a65395716571b9a0a690a940a340a6976397a2976197a097b08775a360727632b78171909270327097407340 box28422_12_gram19_run0_eq (box28422_12_gram19_run32_eq)

def box28422_12_gram19 : Tree 12 := .close 34 0x1053537250725391509175a995b65296927665a352a3a273a65395716571b9a0a690a940a340a6976397a2976197a097b08775a360727632b78171909270327097407340
private theorem box28422_12_gram19_checked : box28422_12_gram19.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box28422_12_gram19_run (by decide +kernel)

private def box28422_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram18_right.bind (run row28422Orientation.signs 32 0x70b2b062b091b78160a9a097b2969276a6b5b1a565a3a6537632b981b971ba51ba90a690a19063a9b796a6b5b1a56072b06276326571b061b9a0ba90a94063a96197a0976097b1a560727632b061a651b051ba90a940a340a697659763976197a097b1a5b08475a350a3607276329571b471ba90a190a940a34063a9a697a097b08475a3849380737642b7819871b471719092704270327097407340))).map Grid.toRows)
private def box28422_12_gram20_run0 : Option (Grid 12) := box28422_12_gram20_run0Rows.map Grid.ofRows
private theorem box28422_12_gram20_run0_eq : (box28422_12_gram18_right.bind (run row28422Orientation.signs 32 0x70b2b062b091b78160a9a097b2969276a6b5b1a565a3a6537632b981b971ba51ba90a690a19063a9b796a6b5b1a56072b06276326571b061b9a0ba90a94063a96197a0976097b1a560727632b061a651b051ba90a940a340a697659763976197a097b1a5b08475a350a3607276329571b471ba90a190a940a34063a9a697a097b08475a3849380737642b7819871b471719092704270327097407340)) = box28422_12_gram20_run0 := by decide +kernel

private def box28422_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram20_run0.bind (run row28422Orientation.signs 32 0x70b2b062b091b78160a9a097b2969276a6b5b1a565a3a6537632b981b971ba51ba90a690a19063a9b796a6b5b1a56072b06276326571b061b9a0ba90a94063a96197a0976097b1a560727632b061a651b051ba90a940a340a6976597))).map Grid.toRows)
private def box28422_12_gram20_run32 : Option (Grid 12) := box28422_12_gram20_run32Rows.map Grid.ofRows
private theorem box28422_12_gram20_run32_eq : (box28422_12_gram20_run0.bind (run row28422Orientation.signs 32 0x70b2b062b091b78160a9a097b2969276a6b5b1a565a3a6537632b981b971ba51ba90a690a19063a9b796a6b5b1a56072b06276326571b061b9a0ba90a94063a96197a0976097b1a560727632b061a651b051ba90a940a340a6976597)) = box28422_12_gram20_run32 := by decide +kernel

private def box28422_12_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram20_run32.bind (run row28422Orientation.signs 14 0x70b2b062b091b78160a9a097b2969276a6b5b1a565a3a6537632b981))).map Grid.toRows)
private def box28422_12_gram20_run64 : Option (Grid 12) := box28422_12_gram20_run64Rows.map Grid.ofRows
private theorem box28422_12_gram20_run64_eq : (box28422_12_gram20_run32.bind (run row28422Orientation.signs 14 0x70b2b062b091b78160a9a097b2969276a6b5b1a565a3a6537632b981)) = box28422_12_gram20_run64 := by decide +kernel

private theorem box28422_12_gram20_run : box28422_12_gram18_right.bind (run row28422Orientation.signs 78 0x70b2b062b091b78160a9a097b2969276a6b5b1a565a3a6537632b981b971ba51ba90a690a19063a9b796a6b5b1a56072b06276326571b061b9a0ba90a94063a96197a0976097b1a560727632b061a651b051ba90a940a340a697659763976197a097b1a5b08475a350a3607276329571b471ba90a190a940a34063a9a697a097b08475a3849380737642b7819871b471719092704270327097407340) = box28422_12_gram20_run64 :=
  run_from_eq row28422Orientation.signs 32 46 0x70b2b062b091b78160a9a097b2969276a6b5b1a565a3a6537632b981b971ba51ba90a690a19063a9b796a6b5b1a56072b06276326571b061b9a0ba90a94063a96197a0976097b1a560727632b061a651b051ba90a940a340a697659763976197a097b1a5b08475a350a3607276329571b471ba90a190a940a34063a9a697a097b08475a3849380737642b7819871b471719092704270327097407340 box28422_12_gram20_run0_eq (run_from_eq row28422Orientation.signs 32 14 0x70b2b062b091b78160a9a097b2969276a6b5b1a565a3a6537632b981b971ba51ba90a690a19063a9b796a6b5b1a56072b06276326571b061b9a0ba90a94063a96197a0976097b1a560727632b061a651b051ba90a940a340a6976597 box28422_12_gram20_run32_eq (box28422_12_gram20_run64_eq))

def box28422_12_gram20 : Tree 12 := .close 78 0x70b2b062b091b78160a9a097b2969276a6b5b1a565a3a6537632b981b971ba51ba90a690a19063a9b796a6b5b1a56072b06276326571b061b9a0ba90a94063a96197a0976097b1a560727632b061a651b051ba90a940a340a697659763976197a097b1a5b08475a350a3607276329571b471ba90a190a940a34063a9a697a097b08475a3849380737642b7819871b471719092704270327097407340
private theorem box28422_12_gram20_checked : box28422_12_gram20.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box28422_12_gram20_run (by decide +kernel)

def box28422_12_gram18 : Tree 12 := .split 33 0xb451b05163a9a697a940a09750a36493619354a1a190a940a34063a9a697a09775a454a1a09142315290a9402130b1a5a174a0747692719092704270327097407340 0 7 (174465102095355) box28422_12_gram19 box28422_12_gram20
private theorem box28422_12_gram18_checked : box28422_12_gram18.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box28422_12_gram18_run box28422_12_gram18_left_eq box28422_12_gram18_right_eq box28422_12_gram19_checked box28422_12_gram20_checked

def box28422_12_gram14 : Tree 12 := .split 9 0xa097a0416390a190a940a097a97497817190 4 7 (-136954335650554) box28422_12_gram15 box28422_12_gram18
private theorem box28422_12_gram14_checked : box28422_12_gram14.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box28422_12_gram14_run box28422_12_gram14_left_eq box28422_12_gram14_right_eq box28422_12_gram15_checked box28422_12_gram18_checked

private def box28422_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram13_right.bind (run row28422Orientation.signs 7 0x8074978382703270974073407320))).map Grid.toRows)
private def box28422_12_gram21_run0 : Option (Grid 12) := box28422_12_gram21_run0Rows.map Grid.ofRows
private theorem box28422_12_gram21_run0_eq : (box28422_12_gram13_right.bind (run row28422Orientation.signs 7 0x8074978382703270974073407320)) = box28422_12_gram21_run0 := by decide +kernel

private theorem box28422_12_gram21_run : box28422_12_gram13_right.bind (run row28422Orientation.signs 7 0x8074978382703270974073407320) = box28422_12_gram21_run0 :=
  box28422_12_gram21_run0_eq

private def box28422_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram21_run0 0 0 4 7 (-136954335650554) false).map Grid.toRows)
private def box28422_12_gram21_left : Option (Grid 12) := box28422_12_gram21_leftRows.map Grid.ofRows
private theorem box28422_12_gram21_left_eq : splitChild? row28422Orientation.signs box28422_12_gram21_run0 0 0 4 7 (-136954335650554) false = box28422_12_gram21_left := by decide +kernel

private def box28422_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram21_run0 0 0 4 7 (-136954335650554) true).map Grid.toRows)
private def box28422_12_gram21_right : Option (Grid 12) := box28422_12_gram21_rightRows.map Grid.ofRows
private theorem box28422_12_gram21_right_eq : splitChild? row28422Orientation.signs box28422_12_gram21_run0 0 0 4 7 (-136954335650554) true = box28422_12_gram21_right := by decide +kernel

private def box28422_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram21_left.bind (run row28422Orientation.signs 1 0x7043))).map Grid.toRows)
private def box28422_12_gram22_run0 : Option (Grid 12) := box28422_12_gram22_run0Rows.map Grid.ofRows
private theorem box28422_12_gram22_run0_eq : (box28422_12_gram21_left.bind (run row28422Orientation.signs 1 0x7043)) = box28422_12_gram22_run0 := by decide +kernel

private theorem box28422_12_gram22_run : box28422_12_gram21_left.bind (run row28422Orientation.signs 1 0x7043) = box28422_12_gram22_run0 :=
  box28422_12_gram22_run0_eq

def box28422_12_gram22 : Tree 12 := .close 1 0x7043
private theorem box28422_12_gram22_checked : box28422_12_gram22.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box28422_12_gram22_run (by decide +kernel)

private def box28422_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram21_right.bind (run row28422Orientation.signs 6 0x63906190509195a39283a974))).map Grid.toRows)
private def box28422_12_gram23_run0 : Option (Grid 12) := box28422_12_gram23_run0Rows.map Grid.ofRows
private theorem box28422_12_gram23_run0_eq : (box28422_12_gram21_right.bind (run row28422Orientation.signs 6 0x63906190509195a39283a974)) = box28422_12_gram23_run0 := by decide +kernel

private theorem box28422_12_gram23_run : box28422_12_gram21_right.bind (run row28422Orientation.signs 6 0x63906190509195a39283a974) = box28422_12_gram23_run0 :=
  box28422_12_gram23_run0_eq

private def box28422_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram23_run0 0 0 0 7 (197215400650878) false).map Grid.toRows)
private def box28422_12_gram23_left : Option (Grid 12) := box28422_12_gram23_leftRows.map Grid.ofRows
private theorem box28422_12_gram23_left_eq : splitChild? row28422Orientation.signs box28422_12_gram23_run0 0 0 0 7 (197215400650878) false = box28422_12_gram23_left := by decide +kernel

private def box28422_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram23_run0 0 0 0 7 (197215400650878) true).map Grid.toRows)
private def box28422_12_gram23_right : Option (Grid 12) := box28422_12_gram23_rightRows.map Grid.ofRows
private theorem box28422_12_gram23_right_eq : splitChild? row28422Orientation.signs box28422_12_gram23_run0 0 0 0 7 (197215400650878) true = box28422_12_gram23_right := by decide +kernel

private def box28422_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram23_left.bind (run row28422Orientation.signs 13 0xb05150919571423171302130a09775a375904270327097407340))).map Grid.toRows)
private def box28422_12_gram24_run0 : Option (Grid 12) := box28422_12_gram24_run0Rows.map Grid.ofRows
private theorem box28422_12_gram24_run0_eq : (box28422_12_gram23_left.bind (run row28422Orientation.signs 13 0xb05150919571423171302130a09775a375904270327097407340)) = box28422_12_gram24_run0 := by decide +kernel

private theorem box28422_12_gram24_run : box28422_12_gram23_left.bind (run row28422Orientation.signs 13 0xb05150919571423171302130a09775a375904270327097407340) = box28422_12_gram24_run0 :=
  box28422_12_gram24_run0_eq

private def box28422_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram24_run0 0 0 4 7 (-127271845678552) false).map Grid.toRows)
private def box28422_12_gram24_left : Option (Grid 12) := box28422_12_gram24_leftRows.map Grid.ofRows
private theorem box28422_12_gram24_left_eq : splitChild? row28422Orientation.signs box28422_12_gram24_run0 0 0 4 7 (-127271845678552) false = box28422_12_gram24_left := by decide +kernel

private def box28422_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_12_gram24_run0 0 0 4 7 (-127271845678552) true).map Grid.toRows)
private def box28422_12_gram24_right : Option (Grid 12) := box28422_12_gram24_rightRows.map Grid.ofRows
private theorem box28422_12_gram24_right_eq : splitChild? row28422Orientation.signs box28422_12_gram24_run0 0 0 4 7 (-127271845678552) true = box28422_12_gram24_right := by decide +kernel

private def box28422_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram24_left.bind (run row28422Orientation.signs 32 0xb062b05252915091b281827152616021921021b86197b2969576b1a575a352a3b98376326571637153718271b321ba902130921032106197b296b1a5b084849376325261b451b921ba9021309210321098a765976397b296b1a5b084a893b43254919571b0517621b9a0ba90a190a940713021309210421032106197b084a074807475a3849381939873a273217397437692b43250919571b471537192719731974073407140))).map Grid.toRows)
private def box28422_12_gram25_run0 : Option (Grid 12) := box28422_12_gram25_run0Rows.map Grid.ofRows
private theorem box28422_12_gram25_run0_eq : (box28422_12_gram24_left.bind (run row28422Orientation.signs 32 0xb062b05252915091b281827152616021921021b86197b2969576b1a575a352a3b98376326571637153718271b321ba902130921032106197b296b1a5b084849376325261b451b921ba9021309210321098a765976397b296b1a5b084a893b43254919571b0517621b9a0ba90a190a940713021309210421032106197b084a074807475a3849381939873a273217397437692b43250919571b471537192719731974073407140)) = box28422_12_gram25_run0 := by decide +kernel

private def box28422_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram25_run0.bind (run row28422Orientation.signs 32 0xb062b05252915091b281827152616021921021b86197b2969576b1a575a352a3b98376326571637153718271b321ba902130921032106197b296b1a5b084849376325261b451b921ba9021309210321098a765976397b296b1a5b084a893b43254919571b051))).map Grid.toRows)
private def box28422_12_gram25_run32 : Option (Grid 12) := box28422_12_gram25_run32Rows.map Grid.ofRows
private theorem box28422_12_gram25_run32_eq : (box28422_12_gram25_run0.bind (run row28422Orientation.signs 32 0xb062b05252915091b281827152616021921021b86197b2969576b1a575a352a3b98376326571637153718271b321ba902130921032106197b296b1a5b084849376325261b451b921ba9021309210321098a765976397b296b1a5b084a893b43254919571b051)) = box28422_12_gram25_run32 := by decide +kernel

private def box28422_12_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram25_run32.bind (run row28422Orientation.signs 19 0xb062b05252915091b281827152616021921021b86197b2969576b1a575a352a3b98376326571))).map Grid.toRows)
private def box28422_12_gram25_run64 : Option (Grid 12) := box28422_12_gram25_run64Rows.map Grid.ofRows
private theorem box28422_12_gram25_run64_eq : (box28422_12_gram25_run32.bind (run row28422Orientation.signs 19 0xb062b05252915091b281827152616021921021b86197b2969576b1a575a352a3b98376326571)) = box28422_12_gram25_run64 := by decide +kernel

private theorem box28422_12_gram25_run : box28422_12_gram24_left.bind (run row28422Orientation.signs 83 0xb062b05252915091b281827152616021921021b86197b2969576b1a575a352a3b98376326571637153718271b321ba902130921032106197b296b1a5b084849376325261b451b921ba9021309210321098a765976397b296b1a5b084a893b43254919571b0517621b9a0ba90a190a940713021309210421032106197b084a074807475a3849381939873a273217397437692b43250919571b471537192719731974073407140) = box28422_12_gram25_run64 :=
  run_from_eq row28422Orientation.signs 32 51 0xb062b05252915091b281827152616021921021b86197b2969576b1a575a352a3b98376326571637153718271b321ba902130921032106197b296b1a5b084849376325261b451b921ba9021309210321098a765976397b296b1a5b084a893b43254919571b0517621b9a0ba90a190a940713021309210421032106197b084a074807475a3849381939873a273217397437692b43250919571b471537192719731974073407140 box28422_12_gram25_run0_eq (run_from_eq row28422Orientation.signs 32 19 0xb062b05252915091b281827152616021921021b86197b2969576b1a575a352a3b98376326571637153718271b321ba902130921032106197b296b1a5b084849376325261b451b921ba9021309210321098a765976397b296b1a5b084a893b43254919571b051 box28422_12_gram25_run32_eq (box28422_12_gram25_run64_eq))

def box28422_12_gram25 : Tree 12 := .close 83 0xb062b05252915091b281827152616021921021b86197b2969576b1a575a352a3b98376326571637153718271b321ba902130921032106197b296b1a5b084849376325261b451b921ba9021309210321098a765976397b296b1a5b084a893b43254919571b0517621b9a0ba90a190a940713021309210421032106197b084a074807475a3849381939873a273217397437692b43250919571b471537192719731974073407140
private theorem box28422_12_gram25_checked : box28422_12_gram25.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box28422_12_gram25_run (by decide +kernel)

private def box28422_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram24_right.bind (run row28422Orientation.signs 32 0x21b8b296b1a5b981b9a0ba90b1a5b084b091b471b061b451b9a0ba906197b1a560727642b0515041ba90a190a9406497b084a0748493928321737692b432549198719571b47182719270427097407140))).map Grid.toRows)
private def box28422_12_gram26_run0 : Option (Grid 12) := box28422_12_gram26_run0Rows.map Grid.ofRows
private theorem box28422_12_gram26_run0_eq : (box28422_12_gram24_right.bind (run row28422Orientation.signs 32 0x21b8b296b1a5b981b9a0ba90b1a5b084b091b471b061b451b9a0ba906197b1a560727642b0515041ba90a190a9406497b084a0748493928321737692b432549198719571b47182719270427097407140)) = box28422_12_gram26_run0 := by decide +kernel

private def box28422_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram26_run0.bind (run row28422Orientation.signs 8 0x21b8b296b1a5b981b9a0ba90b1a5b084))).map Grid.toRows)
private def box28422_12_gram26_run32 : Option (Grid 12) := box28422_12_gram26_run32Rows.map Grid.ofRows
private theorem box28422_12_gram26_run32_eq : (box28422_12_gram26_run0.bind (run row28422Orientation.signs 8 0x21b8b296b1a5b981b9a0ba90b1a5b084)) = box28422_12_gram26_run32 := by decide +kernel

private theorem box28422_12_gram26_run : box28422_12_gram24_right.bind (run row28422Orientation.signs 40 0x21b8b296b1a5b981b9a0ba90b1a5b084b091b471b061b451b9a0ba906197b1a560727642b0515041ba90a190a9406497b084a0748493928321737692b432549198719571b47182719270427097407140) = box28422_12_gram26_run32 :=
  run_from_eq row28422Orientation.signs 32 8 0x21b8b296b1a5b981b9a0ba90b1a5b084b091b471b061b451b9a0ba906197b1a560727642b0515041ba90a190a9406497b084a0748493928321737692b432549198719571b47182719270427097407140 box28422_12_gram26_run0_eq (box28422_12_gram26_run32_eq)

def box28422_12_gram26 : Tree 12 := .close 40 0x21b8b296b1a5b981b9a0ba90b1a5b084b091b471b061b451b9a0ba906197b1a560727642b0515041ba90a190a9406497b084a0748493928321737692b432549198719571b47182719270427097407140
private theorem box28422_12_gram26_checked : box28422_12_gram26.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box28422_12_gram26_run (by decide +kernel)

def box28422_12_gram24 : Tree 12 := .split 13 0xb05150919571423171302130a09775a375904270327097407340 4 7 (-127271845678552) box28422_12_gram25 box28422_12_gram26
private theorem box28422_12_gram24_checked : box28422_12_gram24.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box28422_12_gram24_run box28422_12_gram24_left_eq box28422_12_gram24_right_eq box28422_12_gram25_checked box28422_12_gram26_checked

private def box28422_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_12_gram23_right.bind (run row28422Orientation.signs 32 0x7196617575a39743714376326571537171903270a340734063976197a097a974a37475a374939743714376927032973175909270327097407340743071307320))).map Grid.toRows)
private def box28422_12_gram27_run0 : Option (Grid 12) := box28422_12_gram27_run0Rows.map Grid.ofRows
private theorem box28422_12_gram27_run0_eq : (box28422_12_gram23_right.bind (run row28422Orientation.signs 32 0x7196617575a39743714376326571537171903270a340734063976197a097a974a37475a374939743714376927032973175909270327097407340743071307320)) = box28422_12_gram27_run0 := by decide +kernel

private theorem box28422_12_gram27_run : box28422_12_gram23_right.bind (run row28422Orientation.signs 32 0x7196617575a39743714376326571537171903270a340734063976197a097a974a37475a374939743714376927032973175909270327097407340743071307320) = box28422_12_gram27_run0 :=
  box28422_12_gram27_run0_eq

def box28422_12_gram27 : Tree 12 := .close 32 0x7196617575a39743714376326571537171903270a340734063976197a097a974a37475a374939743714376927032973175909270327097407340743071307320
private theorem box28422_12_gram27_checked : box28422_12_gram27.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box28422_12_gram27_run (by decide +kernel)

def box28422_12_gram23 : Tree 12 := .split 6 0x63906190509195a39283a974 0 7 (197215400650878) box28422_12_gram24 box28422_12_gram27
private theorem box28422_12_gram23_checked : box28422_12_gram23.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box28422_12_gram23_run box28422_12_gram23_left_eq box28422_12_gram23_right_eq box28422_12_gram24_checked box28422_12_gram27_checked

def box28422_12_gram21 : Tree 12 := .split 7 0x8074978382703270974073407320 4 7 (-136954335650554) box28422_12_gram22 box28422_12_gram23
private theorem box28422_12_gram21_checked : box28422_12_gram21.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box28422_12_gram21_run box28422_12_gram21_left_eq box28422_12_gram21_right_eq box28422_12_gram22_checked box28422_12_gram23_checked

def box28422_12_gram13 : Tree 12 := .split 4 0x9781719097a47184 0 7 (185840251373117) box28422_12_gram14 box28422_12_gram21
private theorem box28422_12_gram13_checked : box28422_12_gram13.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box28422_12_gram13_run box28422_12_gram13_left_eq box28422_12_gram13_right_eq box28422_12_gram14_checked box28422_12_gram21_checked

def box28422_12_gram11 : Tree 12 := .split 1 0x7320 4 7 (-156319315594559) box28422_12_gram12 box28422_12_gram13
private theorem box28422_12_gram11_checked : box28422_12_gram11.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box28422_12_gram11_run box28422_12_gram11_left_eq box28422_12_gram11_right_eq box28422_12_gram12_checked box28422_12_gram13_checked

def box28422_12_gram7 : Tree 12 := .split 1 0x97a4 0 7 (163089952817594) box28422_12_gram8 box28422_12_gram11
theorem box28422_12_gram7_checked : box28422_12_gram7.checkToFrom row28422Orientation.signs (fun _ => false) box28422_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box28422_12_gram7_run box28422_12_gram7_left_eq box28422_12_gram7_right_eq box28422_12_gram8_checked box28422_12_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
