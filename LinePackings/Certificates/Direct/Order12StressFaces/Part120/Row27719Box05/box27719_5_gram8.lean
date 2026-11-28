module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box05.Bounds

/-! # Gram checks for row 27719 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_5_gram8_run : box27719_5_gram0_right.bind (run row27719Orientation.signs 0 0x0) = box27719_5_gram0_right :=
  run_from_zero row27719Orientation.signs 0 box27719_5_gram0_right

private def box27719_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram0_right 0 0 1 6 (114756288986714) false).map Grid.toRows)
private def box27719_5_gram8_left : Option (Grid 12) := box27719_5_gram8_leftRows.map Grid.ofRows
private theorem box27719_5_gram8_left_eq : splitChild? row27719Orientation.signs box27719_5_gram0_right 0 0 1 6 (114756288986714) false = box27719_5_gram8_left := by decide +kernel

private def box27719_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram0_right 0 0 1 6 (114756288986714) true).map Grid.toRows)
private def box27719_5_gram8_right : Option (Grid 12) := box27719_5_gram8_rightRows.map Grid.ofRows
private theorem box27719_5_gram8_right_eq : splitChild? row27719Orientation.signs box27719_5_gram0_right 0 0 1 6 (114756288986714) true = box27719_5_gram8_right := by decide +kernel

private def box27719_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram8_left.bind (run row27719Orientation.signs 1 0x5061))).map Grid.toRows)
private def box27719_5_gram9_run0 : Option (Grid 12) := box27719_5_gram9_run0Rows.map Grid.ofRows
private theorem box27719_5_gram9_run0_eq : (box27719_5_gram8_left.bind (run row27719Orientation.signs 1 0x5061)) = box27719_5_gram9_run0 := by decide +kernel

private theorem box27719_5_gram9_run : box27719_5_gram8_left.bind (run row27719Orientation.signs 1 0x5061) = box27719_5_gram9_run0 :=
  box27719_5_gram9_run0_eq

private def box27719_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram9_run0 0 0 0 6 (159249262494504) false).map Grid.toRows)
private def box27719_5_gram9_left : Option (Grid 12) := box27719_5_gram9_leftRows.map Grid.ofRows
private theorem box27719_5_gram9_left_eq : splitChild? row27719Orientation.signs box27719_5_gram9_run0 0 0 0 6 (159249262494504) false = box27719_5_gram9_left := by decide +kernel

private def box27719_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram9_run0 0 0 0 6 (159249262494504) true).map Grid.toRows)
private def box27719_5_gram9_right : Option (Grid 12) := box27719_5_gram9_rightRows.map Grid.ofRows
private theorem box27719_5_gram9_right_eq : splitChild? row27719Orientation.signs box27719_5_gram9_run0 0 0 0 6 (159249262494504) true = box27719_5_gram9_right := by decide +kernel

private def box27719_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram9_left.bind (run row27719Orientation.signs 1 0xb065))).map Grid.toRows)
private def box27719_5_gram10_run0 : Option (Grid 12) := box27719_5_gram10_run0Rows.map Grid.ofRows
private theorem box27719_5_gram10_run0_eq : (box27719_5_gram9_left.bind (run row27719Orientation.signs 1 0xb065)) = box27719_5_gram10_run0 := by decide +kernel

private theorem box27719_5_gram10_run : box27719_5_gram9_left.bind (run row27719Orientation.signs 1 0xb065) = box27719_5_gram10_run0 :=
  box27719_5_gram10_run0_eq

private def box27719_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram10_run0 0 0 1 6 (69132184190016) false).map Grid.toRows)
private def box27719_5_gram10_left : Option (Grid 12) := box27719_5_gram10_leftRows.map Grid.ofRows
private theorem box27719_5_gram10_left_eq : splitChild? row27719Orientation.signs box27719_5_gram10_run0 0 0 1 6 (69132184190016) false = box27719_5_gram10_left := by decide +kernel

private def box27719_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram10_run0 0 0 1 6 (69132184190016) true).map Grid.toRows)
private def box27719_5_gram10_right : Option (Grid 12) := box27719_5_gram10_rightRows.map Grid.ofRows
private theorem box27719_5_gram10_right_eq : splitChild? row27719Orientation.signs box27719_5_gram10_run0 0 0 1 6 (69132184190016) true = box27719_5_gram10_right := by decide +kernel

private def box27719_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram10_left.bind (run row27719Orientation.signs 6 0xa983a386a186a165ba616310))).map Grid.toRows)
private def box27719_5_gram11_run0 : Option (Grid 12) := box27719_5_gram11_run0Rows.map Grid.ofRows
private theorem box27719_5_gram11_run0_eq : (box27719_5_gram10_left.bind (run row27719Orientation.signs 6 0xa983a386a186a165ba616310)) = box27719_5_gram11_run0 := by decide +kernel

private theorem box27719_5_gram11_run : box27719_5_gram10_left.bind (run row27719Orientation.signs 6 0xa983a386a186a165ba616310) = box27719_5_gram11_run0 :=
  box27719_5_gram11_run0_eq

private def box27719_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram11_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box27719_5_gram11_left : Option (Grid 12) := box27719_5_gram11_leftRows.map Grid.ofRows
private theorem box27719_5_gram11_left_eq : splitChild? row27719Orientation.signs box27719_5_gram11_run0 0 0 0 6 (135871644451701) false = box27719_5_gram11_left := by decide +kernel

private def box27719_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram11_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box27719_5_gram11_right : Option (Grid 12) := box27719_5_gram11_rightRows.map Grid.ofRows
private theorem box27719_5_gram11_right_eq : splitChild? row27719Orientation.signs box27719_5_gram11_run0 0 0 0 6 (135871644451701) true = box27719_5_gram11_right := by decide +kernel

private def box27719_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram11_left.bind (run row27719Orientation.signs 9 0x1063613063b9b3a8b3a5ba6596a3a6536310))).map Grid.toRows)
private def box27719_5_gram12_run0 : Option (Grid 12) := box27719_5_gram12_run0Rows.map Grid.ofRows
private theorem box27719_5_gram12_run0_eq : (box27719_5_gram11_left.bind (run row27719Orientation.signs 9 0x1063613063b9b3a8b3a5ba6596a3a6536310)) = box27719_5_gram12_run0 := by decide +kernel

private theorem box27719_5_gram12_run : box27719_5_gram11_left.bind (run row27719Orientation.signs 9 0x1063613063b9b3a8b3a5ba6596a3a6536310) = box27719_5_gram12_run0 :=
  box27719_5_gram12_run0_eq

def box27719_5_gram12 : Tree 12 := .close 9 0x1063613063b9b3a8b3a5ba6596a3a6536310
private theorem box27719_5_gram12_checked : box27719_5_gram12.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box27719_5_gram12_run (by decide +kernel)

private def box27719_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram11_right.bind (run row27719Orientation.signs 32 0xb162b24042a740b2b490a490a94042a7a95340b2a472a49042a7a386a953a49063b9a386b36596a3a953a9b063b9a2b596a3a983a051b32142b0b4903210b3a852b6a386ba65a653b062b2615261b061506121606310))).map Grid.toRows)
private def box27719_5_gram13_run0 : Option (Grid 12) := box27719_5_gram13_run0Rows.map Grid.ofRows
private theorem box27719_5_gram13_run0_eq : (box27719_5_gram11_right.bind (run row27719Orientation.signs 32 0xb162b24042a740b2b490a490a94042a7a95340b2a472a49042a7a386a953a49063b9a386b36596a3a953a9b063b9a2b596a3a983a051b32142b0b4903210b3a852b6a386ba65a653b062b2615261b061506121606310)) = box27719_5_gram13_run0 := by decide +kernel

private def box27719_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram13_run0.bind (run row27719Orientation.signs 11 0xb162b24042a740b2b490a490a94042a7a95340b2a472))).map Grid.toRows)
private def box27719_5_gram13_run32 : Option (Grid 12) := box27719_5_gram13_run32Rows.map Grid.ofRows
private theorem box27719_5_gram13_run32_eq : (box27719_5_gram13_run0.bind (run row27719Orientation.signs 11 0xb162b24042a740b2b490a490a94042a7a95340b2a472)) = box27719_5_gram13_run32 := by decide +kernel

private theorem box27719_5_gram13_run : box27719_5_gram11_right.bind (run row27719Orientation.signs 43 0xb162b24042a740b2b490a490a94042a7a95340b2a472a49042a7a386a953a49063b9a386b36596a3a953a9b063b9a2b596a3a983a051b32142b0b4903210b3a852b6a386ba65a653b062b2615261b061506121606310) = box27719_5_gram13_run32 :=
  run_from_eq row27719Orientation.signs 32 11 0xb162b24042a740b2b490a490a94042a7a95340b2a472a49042a7a386a953a49063b9a386b36596a3a953a9b063b9a2b596a3a983a051b32142b0b4903210b3a852b6a386ba65a653b062b2615261b061506121606310 box27719_5_gram13_run0_eq (box27719_5_gram13_run32_eq)

def box27719_5_gram13 : Tree 12 := .close 43 0xb162b24042a740b2b490a490a94042a7a95340b2a472a49042a7a386a953a49063b9a386b36596a3a953a9b063b9a2b596a3a983a051b32142b0b4903210b3a852b6a386ba65a653b062b2615261b061506121606310
private theorem box27719_5_gram13_checked : box27719_5_gram13.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box27719_5_gram13_run (by decide +kernel)

def box27719_5_gram11 : Tree 12 := .split 6 0xa983a386a186a165ba616310 0 6 (135871644451701) box27719_5_gram12 box27719_5_gram13
private theorem box27719_5_gram11_checked : box27719_5_gram11.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box27719_5_gram11_run box27719_5_gram11_left_eq box27719_5_gram11_right_eq box27719_5_gram12_checked box27719_5_gram13_checked

private def box27719_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram10_right.bind (run row27719Orientation.signs 13 0x648184b986b184b16451b490549082b6b165b261b06150612160))).map Grid.toRows)
private def box27719_5_gram14_run0 : Option (Grid 12) := box27719_5_gram14_run0Rows.map Grid.ofRows
private theorem box27719_5_gram14_run0_eq : (box27719_5_gram10_right.bind (run row27719Orientation.signs 13 0x648184b986b184b16451b490549082b6b165b261b06150612160)) = box27719_5_gram14_run0 := by decide +kernel

private theorem box27719_5_gram14_run : box27719_5_gram10_right.bind (run row27719Orientation.signs 13 0x648184b986b184b16451b490549082b6b165b261b06150612160) = box27719_5_gram14_run0 :=
  box27719_5_gram14_run0_eq

private def box27719_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram14_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box27719_5_gram14_left : Option (Grid 12) := box27719_5_gram14_leftRows.map Grid.ofRows
private theorem box27719_5_gram14_left_eq : splitChild? row27719Orientation.signs box27719_5_gram14_run0 0 0 0 6 (135871644451701) false = box27719_5_gram14_left := by decide +kernel

private def box27719_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram14_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box27719_5_gram14_right : Option (Grid 12) := box27719_5_gram14_rightRows.map Grid.ofRows
private theorem box27719_5_gram14_right_eq : splitChild? row27719Orientation.signs box27719_5_gram14_run0 0 0 0 6 (135871644451701) true = box27719_5_gram14_right := by decide +kernel

private def box27719_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram14_left.bind (run row27719Orientation.signs 21 0x6031613063b9b3a8b365ba639653b361613063b9a3b8b3a8b3a5ba6596a3a983ba61a386a186a6536310))).map Grid.toRows)
private def box27719_5_gram15_run0 : Option (Grid 12) := box27719_5_gram15_run0Rows.map Grid.ofRows
private theorem box27719_5_gram15_run0_eq : (box27719_5_gram14_left.bind (run row27719Orientation.signs 21 0x6031613063b9b3a8b365ba639653b361613063b9a3b8b3a8b3a5ba6596a3a983ba61a386a186a6536310)) = box27719_5_gram15_run0 := by decide +kernel

private theorem box27719_5_gram15_run : box27719_5_gram14_left.bind (run row27719Orientation.signs 21 0x6031613063b9b3a8b365ba639653b361613063b9a3b8b3a8b3a5ba6596a3a983ba61a386a186a6536310) = box27719_5_gram15_run0 :=
  box27719_5_gram15_run0_eq

def box27719_5_gram15 : Tree 12 := .close 21 0x6031613063b9b3a8b365ba639653b361613063b9a3b8b3a8b3a5ba6596a3a983ba61a386a186a6536310
private theorem box27719_5_gram15_checked : box27719_5_gram15.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box27719_5_gram15_run (by decide +kernel)

private def box27719_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram14_right.bind (run row27719Orientation.signs 6 0x84b164b1b490a386b0616310))).map Grid.toRows)
private def box27719_5_gram16_run0 : Option (Grid 12) := box27719_5_gram16_run0Rows.map Grid.ofRows
private theorem box27719_5_gram16_run0_eq : (box27719_5_gram14_right.bind (run row27719Orientation.signs 6 0x84b164b1b490a386b0616310)) = box27719_5_gram16_run0 := by decide +kernel

private theorem box27719_5_gram16_run : box27719_5_gram14_right.bind (run row27719Orientation.signs 6 0x84b164b1b490a386b0616310) = box27719_5_gram16_run0 :=
  box27719_5_gram16_run0_eq

private def box27719_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram16_run0 0 0 1 6 (91944236588365) false).map Grid.toRows)
private def box27719_5_gram16_left : Option (Grid 12) := box27719_5_gram16_leftRows.map Grid.ofRows
private theorem box27719_5_gram16_left_eq : splitChild? row27719Orientation.signs box27719_5_gram16_run0 0 0 1 6 (91944236588365) false = box27719_5_gram16_left := by decide +kernel

private def box27719_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram16_run0 0 0 1 6 (91944236588365) true).map Grid.toRows)
private def box27719_5_gram16_right : Option (Grid 12) := box27719_5_gram16_rightRows.map Grid.ofRows
private theorem box27719_5_gram16_right_eq : splitChild? row27719Orientation.signs box27719_5_gram16_run0 0 0 1 6 (91944236588365) true = box27719_5_gram16_right := by decide +kernel

private def box27719_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram16_left.bind (run row27719Orientation.signs 16 0x42a7a486a2b584b164b142b1b261b490ba65b165a653ba615261b06121606310))).map Grid.toRows)
private def box27719_5_gram17_run0 : Option (Grid 12) := box27719_5_gram17_run0Rows.map Grid.ofRows
private theorem box27719_5_gram17_run0_eq : (box27719_5_gram16_left.bind (run row27719Orientation.signs 16 0x42a7a486a2b584b164b142b1b261b490ba65b165a653ba615261b06121606310)) = box27719_5_gram17_run0 := by decide +kernel

private theorem box27719_5_gram17_run : box27719_5_gram16_left.bind (run row27719Orientation.signs 16 0x42a7a486a2b584b164b142b1b261b490ba65b165a653ba615261b06121606310) = box27719_5_gram17_run0 :=
  box27719_5_gram17_run0_eq

def box27719_5_gram17 : Tree 12 := .close 16 0x42a7a486a2b584b164b142b1b261b490ba65b165a653ba615261b06121606310
private theorem box27719_5_gram17_checked : box27719_5_gram17.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box27719_5_gram17_run (by decide +kernel)

private def box27719_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram16_right.bind (run row27719Orientation.signs 29 0xa28787a68764a263764286b184b164b182b142b1b261b490325042a7a486a386b165b0655263a653a25386b1648152613261b061506121606310))).map Grid.toRows)
private def box27719_5_gram18_run0 : Option (Grid 12) := box27719_5_gram18_run0Rows.map Grid.ofRows
private theorem box27719_5_gram18_run0_eq : (box27719_5_gram16_right.bind (run row27719Orientation.signs 29 0xa28787a68764a263764286b184b164b182b142b1b261b490325042a7a486a386b165b0655263a653a25386b1648152613261b061506121606310)) = box27719_5_gram18_run0 := by decide +kernel

private theorem box27719_5_gram18_run : box27719_5_gram16_right.bind (run row27719Orientation.signs 29 0xa28787a68764a263764286b184b164b182b142b1b261b490325042a7a486a386b165b0655263a653a25386b1648152613261b061506121606310) = box27719_5_gram18_run0 :=
  box27719_5_gram18_run0_eq

def box27719_5_gram18 : Tree 12 := .close 29 0xa28787a68764a263764286b184b164b182b142b1b261b490325042a7a486a386b165b0655263a653a25386b1648152613261b061506121606310
private theorem box27719_5_gram18_checked : box27719_5_gram18.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box27719_5_gram18_run (by decide +kernel)

def box27719_5_gram16 : Tree 12 := .split 6 0x84b164b1b490a386b0616310 1 6 (91944236588365) box27719_5_gram17 box27719_5_gram18
private theorem box27719_5_gram16_checked : box27719_5_gram16.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box27719_5_gram16_run box27719_5_gram16_left_eq box27719_5_gram16_right_eq box27719_5_gram17_checked box27719_5_gram18_checked

def box27719_5_gram14 : Tree 12 := .split 13 0x648184b986b184b16451b490549082b6b165b261b06150612160 0 6 (135871644451701) box27719_5_gram15 box27719_5_gram16
private theorem box27719_5_gram14_checked : box27719_5_gram14.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box27719_5_gram14_run box27719_5_gram14_left_eq box27719_5_gram14_right_eq box27719_5_gram15_checked box27719_5_gram16_checked

def box27719_5_gram10 : Tree 12 := .split 1 0xb065 1 6 (69132184190016) box27719_5_gram11 box27719_5_gram14
private theorem box27719_5_gram10_checked : box27719_5_gram10.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box27719_5_gram10_run box27719_5_gram10_left_eq box27719_5_gram10_right_eq box27719_5_gram11_checked box27719_5_gram14_checked

private def box27719_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram9_right.bind (run row27719Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27719_5_gram19_run0 : Option (Grid 12) := box27719_5_gram19_run0Rows.map Grid.ofRows
private theorem box27719_5_gram19_run0_eq : (box27719_5_gram9_right.bind (run row27719Orientation.signs 1 0x6120)) = box27719_5_gram19_run0 := by decide +kernel

private theorem box27719_5_gram19_run : box27719_5_gram9_right.bind (run row27719Orientation.signs 1 0x6120) = box27719_5_gram19_run0 :=
  box27719_5_gram19_run0_eq

private def box27719_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram19_run0 0 0 1 6 (70346808568598) false).map Grid.toRows)
private def box27719_5_gram19_left : Option (Grid 12) := box27719_5_gram19_leftRows.map Grid.ofRows
private theorem box27719_5_gram19_left_eq : splitChild? row27719Orientation.signs box27719_5_gram19_run0 0 0 1 6 (70346808568598) false = box27719_5_gram19_left := by decide +kernel

private def box27719_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram19_run0 0 0 1 6 (70346808568598) true).map Grid.toRows)
private def box27719_5_gram19_right : Option (Grid 12) := box27719_5_gram19_rightRows.map Grid.ofRows
private theorem box27719_5_gram19_right_eq : splitChild? row27719Orientation.signs box27719_5_gram19_run0 0 0 1 6 (70346808568598) true = box27719_5_gram19_right := by decide +kernel

private def box27719_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram19_left.bind (run row27719Orientation.signs 32 0x602121b0b065b261602121b0b065b261602121b0b065b261602121b0b065b261602121b0b261b06121b0b1a5ba61b261a05121b082b6a186a165b065b261b061506163512160))).map Grid.toRows)
private def box27719_5_gram20_run0 : Option (Grid 12) := box27719_5_gram20_run0Rows.map Grid.ofRows
private theorem box27719_5_gram20_run0_eq : (box27719_5_gram19_left.bind (run row27719Orientation.signs 32 0x602121b0b065b261602121b0b065b261602121b0b065b261602121b0b065b261602121b0b261b06121b0b1a5ba61b261a05121b082b6a186a165b065b261b061506163512160)) = box27719_5_gram20_run0 := by decide +kernel

private def box27719_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram20_run0.bind (run row27719Orientation.signs 3 0x602121b0b065))).map Grid.toRows)
private def box27719_5_gram20_run32 : Option (Grid 12) := box27719_5_gram20_run32Rows.map Grid.ofRows
private theorem box27719_5_gram20_run32_eq : (box27719_5_gram20_run0.bind (run row27719Orientation.signs 3 0x602121b0b065)) = box27719_5_gram20_run32 := by decide +kernel

private theorem box27719_5_gram20_run : box27719_5_gram19_left.bind (run row27719Orientation.signs 35 0x602121b0b065b261602121b0b065b261602121b0b065b261602121b0b065b261602121b0b261b06121b0b1a5ba61b261a05121b082b6a186a165b065b261b061506163512160) = box27719_5_gram20_run32 :=
  run_from_eq row27719Orientation.signs 32 3 0x602121b0b065b261602121b0b065b261602121b0b065b261602121b0b065b261602121b0b261b06121b0b1a5ba61b261a05121b082b6a186a165b065b261b061506163512160 box27719_5_gram20_run0_eq (box27719_5_gram20_run32_eq)

private def box27719_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram20_run32 0 0 0 6 (181767469389691) false).map Grid.toRows)
private def box27719_5_gram20_left : Option (Grid 12) := box27719_5_gram20_leftRows.map Grid.ofRows
private theorem box27719_5_gram20_left_eq : splitChild? row27719Orientation.signs box27719_5_gram20_run32 0 0 0 6 (181767469389691) false = box27719_5_gram20_left := by decide +kernel

private def box27719_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram20_run32 0 0 0 6 (181767469389691) true).map Grid.toRows)
private def box27719_5_gram20_right : Option (Grid 12) := box27719_5_gram20_rightRows.map Grid.ofRows
private theorem box27719_5_gram20_right_eq : splitChild? row27719Orientation.signs box27719_5_gram20_run32 0 0 0 6 (181767469389691) true = box27719_5_gram20_right := by decide +kernel

private theorem box27719_5_gram21_run : box27719_5_gram20_left.bind (run row27719Orientation.signs 0 0x0) = box27719_5_gram20_left :=
  run_from_zero row27719Orientation.signs 0 box27719_5_gram20_left

private def box27719_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram20_left 0 0 1 6 (48142068359540) false).map Grid.toRows)
private def box27719_5_gram21_left : Option (Grid 12) := box27719_5_gram21_leftRows.map Grid.ofRows
private theorem box27719_5_gram21_left_eq : splitChild? row27719Orientation.signs box27719_5_gram20_left 0 0 1 6 (48142068359540) false = box27719_5_gram21_left := by decide +kernel

private def box27719_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram20_left 0 0 1 6 (48142068359540) true).map Grid.toRows)
private def box27719_5_gram21_right : Option (Grid 12) := box27719_5_gram21_rightRows.map Grid.ofRows
private theorem box27719_5_gram21_right_eq : splitChild? row27719Orientation.signs box27719_5_gram20_left 0 0 1 6 (48142068359540) true = box27719_5_gram21_right := by decide +kernel

private def box27719_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram21_left.bind (run row27719Orientation.signs 16 0xb42042a7a2b5ba65a653a4b0b490531052b6b065a065b2615261506163512160))).map Grid.toRows)
private def box27719_5_gram22_run0 : Option (Grid 12) := box27719_5_gram22_run0Rows.map Grid.ofRows
private theorem box27719_5_gram22_run0_eq : (box27719_5_gram21_left.bind (run row27719Orientation.signs 16 0xb42042a7a2b5ba65a653a4b0b490531052b6b065a065b2615261506163512160)) = box27719_5_gram22_run0 := by decide +kernel

private theorem box27719_5_gram22_run : box27719_5_gram21_left.bind (run row27719Orientation.signs 16 0xb42042a7a2b5ba65a653a4b0b490531052b6b065a065b2615261506163512160) = box27719_5_gram22_run0 :=
  box27719_5_gram22_run0_eq

def box27719_5_gram22 : Tree 12 := .close 16 0xb42042a7a2b5ba65a653a4b0b490531052b6b065a065b2615261506163512160
private theorem box27719_5_gram22_checked : box27719_5_gram22.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box27719_5_gram22_run (by decide +kernel)

private def box27719_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram21_right.bind (run row27719Orientation.signs 32 0xa274a283a472a490a940321042a7a283a953a47282b142b1b261a261a251a051a9b0a4b021b0b4903210a386a186a983816386b1ba61b2615261b061a05121b0a386a186b165b2613261b061506121606310))).map Grid.toRows)
private def box27719_5_gram23_run0 : Option (Grid 12) := box27719_5_gram23_run0Rows.map Grid.ofRows
private theorem box27719_5_gram23_run0_eq : (box27719_5_gram21_right.bind (run row27719Orientation.signs 32 0xa274a283a472a490a940321042a7a283a953a47282b142b1b261a261a251a051a9b0a4b021b0b4903210a386a186a983816386b1ba61b2615261b061a05121b0a386a186b165b2613261b061506121606310)) = box27719_5_gram23_run0 := by decide +kernel

private def box27719_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram23_run0.bind (run row27719Orientation.signs 9 0xa274a283a472a490a940321042a7a283a953))).map Grid.toRows)
private def box27719_5_gram23_run32 : Option (Grid 12) := box27719_5_gram23_run32Rows.map Grid.ofRows
private theorem box27719_5_gram23_run32_eq : (box27719_5_gram23_run0.bind (run row27719Orientation.signs 9 0xa274a283a472a490a940321042a7a283a953)) = box27719_5_gram23_run32 := by decide +kernel

private theorem box27719_5_gram23_run : box27719_5_gram21_right.bind (run row27719Orientation.signs 41 0xa274a283a472a490a940321042a7a283a953a47282b142b1b261a261a251a051a9b0a4b021b0b4903210a386a186a983816386b1ba61b2615261b061a05121b0a386a186b165b2613261b061506121606310) = box27719_5_gram23_run32 :=
  run_from_eq row27719Orientation.signs 32 9 0xa274a283a472a490a940321042a7a283a953a47282b142b1b261a261a251a051a9b0a4b021b0b4903210a386a186a983816386b1ba61b2615261b061a05121b0a386a186b165b2613261b061506121606310 box27719_5_gram23_run0_eq (box27719_5_gram23_run32_eq)

def box27719_5_gram23 : Tree 12 := .close 41 0xa274a283a472a490a940321042a7a283a953a47282b142b1b261a261a251a051a9b0a4b021b0b4903210a386a186a983816386b1ba61b2615261b061a05121b0a386a186b165b2613261b061506121606310
private theorem box27719_5_gram23_checked : box27719_5_gram23.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box27719_5_gram23_run (by decide +kernel)

def box27719_5_gram21 : Tree 12 := .split 0 0x0 1 6 (48142068359540) box27719_5_gram22 box27719_5_gram23
private theorem box27719_5_gram21_checked : box27719_5_gram21.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box27719_5_gram21_run box27719_5_gram21_left_eq box27719_5_gram21_right_eq box27719_5_gram22_checked box27719_5_gram23_checked

private def box27719_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram20_right.bind (run row27719Orientation.signs 29 0xb42121b0b49042a7a28382b142b140b1b2613261b0616021a4b021b0b49063103210a386b165b065816386b1b261b06150616021216061206310))).map Grid.toRows)
private def box27719_5_gram24_run0 : Option (Grid 12) := box27719_5_gram24_run0Rows.map Grid.ofRows
private theorem box27719_5_gram24_run0_eq : (box27719_5_gram20_right.bind (run row27719Orientation.signs 29 0xb42121b0b49042a7a28382b142b140b1b2613261b0616021a4b021b0b49063103210a386b165b065816386b1b261b06150616021216061206310)) = box27719_5_gram24_run0 := by decide +kernel

private theorem box27719_5_gram24_run : box27719_5_gram20_right.bind (run row27719Orientation.signs 29 0xb42121b0b49042a7a28382b142b140b1b2613261b0616021a4b021b0b49063103210a386b165b065816386b1b261b06150616021216061206310) = box27719_5_gram24_run0 :=
  box27719_5_gram24_run0_eq

def box27719_5_gram24 : Tree 12 := .close 29 0xb42121b0b49042a7a28382b142b140b1b2613261b0616021a4b021b0b49063103210a386b165b065816386b1b261b06150616021216061206310
private theorem box27719_5_gram24_checked : box27719_5_gram24.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box27719_5_gram24_run (by decide +kernel)

def box27719_5_gram20 : Tree 12 := .split 35 0x602121b0b065b261602121b0b065b261602121b0b065b261602121b0b065b261602121b0b261b06121b0b1a5ba61b261a05121b082b6a186a165b065b261b061506163512160 0 6 (181767469389691) box27719_5_gram21 box27719_5_gram24
private theorem box27719_5_gram20_checked : box27719_5_gram20.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box27719_5_gram20_run box27719_5_gram20_left_eq box27719_5_gram20_right_eq box27719_5_gram21_checked box27719_5_gram24_checked

private def box27719_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram19_right.bind (run row27719Orientation.signs 6 0x82b6b165b065b26150612160))).map Grid.toRows)
private def box27719_5_gram25_run0 : Option (Grid 12) := box27719_5_gram25_run0Rows.map Grid.ofRows
private theorem box27719_5_gram25_run0_eq : (box27719_5_gram19_right.bind (run row27719Orientation.signs 6 0x82b6b165b065b26150612160)) = box27719_5_gram25_run0 := by decide +kernel

private theorem box27719_5_gram25_run : box27719_5_gram19_right.bind (run row27719Orientation.signs 6 0x82b6b165b065b26150612160) = box27719_5_gram25_run0 :=
  box27719_5_gram25_run0_eq

private def box27719_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram25_run0 0 0 0 6 (182626880537307) false).map Grid.toRows)
private def box27719_5_gram25_left : Option (Grid 12) := box27719_5_gram25_leftRows.map Grid.ofRows
private theorem box27719_5_gram25_left_eq : splitChild? row27719Orientation.signs box27719_5_gram25_run0 0 0 0 6 (182626880537307) false = box27719_5_gram25_left := by decide +kernel

private def box27719_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram25_run0 0 0 0 6 (182626880537307) true).map Grid.toRows)
private def box27719_5_gram25_right : Option (Grid 12) := box27719_5_gram25_rightRows.map Grid.ofRows
private theorem box27719_5_gram25_right_eq : splitChild? row27719Orientation.signs box27719_5_gram25_run0 0 0 0 6 (182626880537307) true = box27719_5_gram25_right := by decide +kernel

private def box27719_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram25_left.bind (run row27719Orientation.signs 6 0x84b184b964b2b490b261b061))).map Grid.toRows)
private def box27719_5_gram26_run0 : Option (Grid 12) := box27719_5_gram26_run0Rows.map Grid.ofRows
private theorem box27719_5_gram26_run0_eq : (box27719_5_gram25_left.bind (run row27719Orientation.signs 6 0x84b184b964b2b490b261b061)) = box27719_5_gram26_run0 := by decide +kernel

private theorem box27719_5_gram26_run : box27719_5_gram25_left.bind (run row27719Orientation.signs 6 0x84b184b964b2b490b261b061) = box27719_5_gram26_run0 :=
  box27719_5_gram26_run0_eq

private def box27719_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram26_run0 0 0 1 6 (92551548777656) false).map Grid.toRows)
private def box27719_5_gram26_left : Option (Grid 12) := box27719_5_gram26_leftRows.map Grid.ofRows
private theorem box27719_5_gram26_left_eq : splitChild? row27719Orientation.signs box27719_5_gram26_run0 0 0 1 6 (92551548777656) false = box27719_5_gram26_left := by decide +kernel

private def box27719_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram26_run0 0 0 1 6 (92551548777656) true).map Grid.toRows)
private def box27719_5_gram26_right : Option (Grid 12) := box27719_5_gram26_rightRows.map Grid.ofRows
private theorem box27719_5_gram26_right_eq : splitChild? row27719Orientation.signs box27719_5_gram26_run0 0 0 1 6 (92551548777656) true = box27719_5_gram26_right := by decide +kernel

private def box27719_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram26_left.bind (run row27719Orientation.signs 19 0x42a7a486a28386b184b164b182b142b16481b26121b0b4903210a386b165b261b06121606310))).map Grid.toRows)
private def box27719_5_gram27_run0 : Option (Grid 12) := box27719_5_gram27_run0Rows.map Grid.ofRows
private theorem box27719_5_gram27_run0_eq : (box27719_5_gram26_left.bind (run row27719Orientation.signs 19 0x42a7a486a28386b184b164b182b142b16481b26121b0b4903210a386b165b261b06121606310)) = box27719_5_gram27_run0 := by decide +kernel

private theorem box27719_5_gram27_run : box27719_5_gram26_left.bind (run row27719Orientation.signs 19 0x42a7a486a28386b184b164b182b142b16481b26121b0b4903210a386b165b261b06121606310) = box27719_5_gram27_run0 :=
  box27719_5_gram27_run0_eq

def box27719_5_gram27 : Tree 12 := .close 19 0x42a7a486a28386b184b164b182b142b16481b26121b0b4903210a386b165b261b06121606310
private theorem box27719_5_gram27_checked : box27719_5_gram27.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box27719_5_gram27_run (by decide +kernel)

private def box27719_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram26_right.bind (run row27719Orientation.signs 15 0x42a7a486a25386b184b164b142b16481b490a386b1655261b06121606310))).map Grid.toRows)
private def box27719_5_gram28_run0 : Option (Grid 12) := box27719_5_gram28_run0Rows.map Grid.ofRows
private theorem box27719_5_gram28_run0_eq : (box27719_5_gram26_right.bind (run row27719Orientation.signs 15 0x42a7a486a25386b184b164b142b16481b490a386b1655261b06121606310)) = box27719_5_gram28_run0 := by decide +kernel

private theorem box27719_5_gram28_run : box27719_5_gram26_right.bind (run row27719Orientation.signs 15 0x42a7a486a25386b184b164b142b16481b490a386b1655261b06121606310) = box27719_5_gram28_run0 :=
  box27719_5_gram28_run0_eq

def box27719_5_gram28 : Tree 12 := .close 15 0x42a7a486a25386b184b164b142b16481b490a386b1655261b06121606310
private theorem box27719_5_gram28_checked : box27719_5_gram28.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box27719_5_gram28_run (by decide +kernel)

def box27719_5_gram26 : Tree 12 := .split 6 0x84b184b964b2b490b261b061 1 6 (92551548777656) box27719_5_gram27 box27719_5_gram28
private theorem box27719_5_gram26_checked : box27719_5_gram26.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box27719_5_gram26_run box27719_5_gram26_left_eq box27719_5_gram26_right_eq box27719_5_gram27_checked box27719_5_gram28_checked

private theorem box27719_5_gram29_run : box27719_5_gram25_right.bind (run row27719Orientation.signs 0 0x0) = box27719_5_gram25_right :=
  run_from_zero row27719Orientation.signs 0 box27719_5_gram25_right

private def box27719_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram25_right 0 0 1 6 (92551548777656) false).map Grid.toRows)
private def box27719_5_gram29_left : Option (Grid 12) := box27719_5_gram29_leftRows.map Grid.ofRows
private theorem box27719_5_gram29_left_eq : splitChild? row27719Orientation.signs box27719_5_gram25_right 0 0 1 6 (92551548777656) false = box27719_5_gram29_left := by decide +kernel

private def box27719_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram25_right 0 0 1 6 (92551548777656) true).map Grid.toRows)
private def box27719_5_gram29_right : Option (Grid 12) := box27719_5_gram29_rightRows.map Grid.ofRows
private theorem box27719_5_gram29_right_eq : splitChild? row27719Orientation.signs box27719_5_gram25_right 0 0 1 6 (92551548777656) true = box27719_5_gram29_right := by decide +kernel

private def box27719_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram29_left.bind (run row27719Orientation.signs 32 0x42a7a493a263a953a940321043b9a386a983a47286b143b142b1a251a051b321632121b0b4903210a386a186b493a263816386b143b15261b061b32121b03210a386b165b2613261b061506121606310))).map Grid.toRows)
private def box27719_5_gram30_run0 : Option (Grid 12) := box27719_5_gram30_run0Rows.map Grid.ofRows
private theorem box27719_5_gram30_run0_eq : (box27719_5_gram29_left.bind (run row27719Orientation.signs 32 0x42a7a493a263a953a940321043b9a386a983a47286b143b142b1a251a051b321632121b0b4903210a386a186b493a263816386b143b15261b061b32121b03210a386b165b2613261b061506121606310)) = box27719_5_gram30_run0 := by decide +kernel

private def box27719_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram30_run0.bind (run row27719Orientation.signs 8 0x42a7a493a263a953a940321043b9a386))).map Grid.toRows)
private def box27719_5_gram30_run32 : Option (Grid 12) := box27719_5_gram30_run32Rows.map Grid.ofRows
private theorem box27719_5_gram30_run32_eq : (box27719_5_gram30_run0.bind (run row27719Orientation.signs 8 0x42a7a493a263a953a940321043b9a386)) = box27719_5_gram30_run32 := by decide +kernel

private theorem box27719_5_gram30_run : box27719_5_gram29_left.bind (run row27719Orientation.signs 40 0x42a7a493a263a953a940321043b9a386a983a47286b143b142b1a251a051b321632121b0b4903210a386a186b493a263816386b143b15261b061b32121b03210a386b165b2613261b061506121606310) = box27719_5_gram30_run32 :=
  run_from_eq row27719Orientation.signs 32 8 0x42a7a493a263a953a940321043b9a386a983a47286b143b142b1a251a051b321632121b0b4903210a386a186b493a263816386b143b15261b061b32121b03210a386b165b2613261b061506121606310 box27719_5_gram30_run0_eq (box27719_5_gram30_run32_eq)

def box27719_5_gram30 : Tree 12 := .close 40 0x42a7a493a263a953a940321043b9a386a983a47286b143b142b1a251a051b321632121b0b4903210a386a186b493a263816386b143b15261b061b32121b03210a386b165b2613261b061506121606310
private theorem box27719_5_gram30_checked : box27719_5_gram30.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box27719_5_gram30_run (by decide +kernel)

private def box27719_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram29_right.bind (run row27719Orientation.signs 19 0x42a7a486a26384b164b142b1b490321084b9b0616451b4905490a386b165b061506121606310))).map Grid.toRows)
private def box27719_5_gram31_run0 : Option (Grid 12) := box27719_5_gram31_run0Rows.map Grid.ofRows
private theorem box27719_5_gram31_run0_eq : (box27719_5_gram29_right.bind (run row27719Orientation.signs 19 0x42a7a486a26384b164b142b1b490321084b9b0616451b4905490a386b165b061506121606310)) = box27719_5_gram31_run0 := by decide +kernel

private theorem box27719_5_gram31_run : box27719_5_gram29_right.bind (run row27719Orientation.signs 19 0x42a7a486a26384b164b142b1b490321084b9b0616451b4905490a386b165b061506121606310) = box27719_5_gram31_run0 :=
  box27719_5_gram31_run0_eq

def box27719_5_gram31 : Tree 12 := .close 19 0x42a7a486a26384b164b142b1b490321084b9b0616451b4905490a386b165b061506121606310
private theorem box27719_5_gram31_checked : box27719_5_gram31.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box27719_5_gram31_run (by decide +kernel)

def box27719_5_gram29 : Tree 12 := .split 0 0x0 1 6 (92551548777656) box27719_5_gram30 box27719_5_gram31
private theorem box27719_5_gram29_checked : box27719_5_gram29.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box27719_5_gram29_run box27719_5_gram29_left_eq box27719_5_gram29_right_eq box27719_5_gram30_checked box27719_5_gram31_checked

def box27719_5_gram25 : Tree 12 := .split 6 0x82b6b165b065b26150612160 0 6 (182626880537307) box27719_5_gram26 box27719_5_gram29
private theorem box27719_5_gram25_checked : box27719_5_gram25.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box27719_5_gram25_run box27719_5_gram25_left_eq box27719_5_gram25_right_eq box27719_5_gram26_checked box27719_5_gram29_checked

def box27719_5_gram19 : Tree 12 := .split 1 0x6120 1 6 (70346808568598) box27719_5_gram20 box27719_5_gram25
private theorem box27719_5_gram19_checked : box27719_5_gram19.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box27719_5_gram19_run box27719_5_gram19_left_eq box27719_5_gram19_right_eq box27719_5_gram20_checked box27719_5_gram25_checked

def box27719_5_gram9 : Tree 12 := .split 1 0x5061 0 6 (159249262494504) box27719_5_gram10 box27719_5_gram19
private theorem box27719_5_gram9_checked : box27719_5_gram9.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box27719_5_gram9_run box27719_5_gram9_left_eq box27719_5_gram9_right_eq box27719_5_gram10_checked box27719_5_gram19_checked

private theorem box27719_5_gram32_run : box27719_5_gram8_right.bind (run row27719Orientation.signs 0 0x0) = box27719_5_gram8_right :=
  run_from_zero row27719Orientation.signs 0 box27719_5_gram8_right

private def box27719_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram8_right 0 0 0 6 (159249262494504) false).map Grid.toRows)
private def box27719_5_gram32_left : Option (Grid 12) := box27719_5_gram32_leftRows.map Grid.ofRows
private theorem box27719_5_gram32_left_eq : splitChild? row27719Orientation.signs box27719_5_gram8_right 0 0 0 6 (159249262494504) false = box27719_5_gram32_left := by decide +kernel

private def box27719_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram8_right 0 0 0 6 (159249262494504) true).map Grid.toRows)
private def box27719_5_gram32_right : Option (Grid 12) := box27719_5_gram32_rightRows.map Grid.ofRows
private theorem box27719_5_gram32_right_eq : splitChild? row27719Orientation.signs box27719_5_gram8_right 0 0 0 6 (159249262494504) true = box27719_5_gram32_right := by decide +kernel

private theorem box27719_5_gram33_run : box27719_5_gram32_left.bind (run row27719Orientation.signs 0 0x0) = box27719_5_gram32_left :=
  run_from_zero row27719Orientation.signs 0 box27719_5_gram32_left

private def box27719_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram32_left 0 0 1 6 (160380393783412) false).map Grid.toRows)
private def box27719_5_gram33_left : Option (Grid 12) := box27719_5_gram33_leftRows.map Grid.ofRows
private theorem box27719_5_gram33_left_eq : splitChild? row27719Orientation.signs box27719_5_gram32_left 0 0 1 6 (160380393783412) false = box27719_5_gram33_left := by decide +kernel

private def box27719_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram32_left 0 0 1 6 (160380393783412) true).map Grid.toRows)
private def box27719_5_gram33_right : Option (Grid 12) := box27719_5_gram33_rightRows.map Grid.ofRows
private theorem box27719_5_gram33_right_eq : splitChild? row27719Orientation.signs box27719_5_gram32_left 0 0 1 6 (160380393783412) true = box27719_5_gram33_right := by decide +kernel

private def box27719_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram33_left.bind (run row27719Orientation.signs 10 0x84b954b1b0616451b4905490b165b06580615061))).map Grid.toRows)
private def box27719_5_gram34_run0 : Option (Grid 12) := box27719_5_gram34_run0Rows.map Grid.ofRows
private theorem box27719_5_gram34_run0_eq : (box27719_5_gram33_left.bind (run row27719Orientation.signs 10 0x84b954b1b0616451b4905490b165b06580615061)) = box27719_5_gram34_run0 := by decide +kernel

private theorem box27719_5_gram34_run : box27719_5_gram33_left.bind (run row27719Orientation.signs 10 0x84b954b1b0616451b4905490b165b06580615061) = box27719_5_gram34_run0 :=
  box27719_5_gram34_run0_eq

private def box27719_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram34_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box27719_5_gram34_left : Option (Grid 12) := box27719_5_gram34_leftRows.map Grid.ofRows
private theorem box27719_5_gram34_left_eq : splitChild? row27719Orientation.signs box27719_5_gram34_run0 0 0 0 6 (135871644451701) false = box27719_5_gram34_left := by decide +kernel

private def box27719_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram34_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box27719_5_gram34_right : Option (Grid 12) := box27719_5_gram34_rightRows.map Grid.ofRows
private theorem box27719_5_gram34_right_eq : splitChild? row27719Orientation.signs box27719_5_gram34_run0 0 0 0 6 (135871644451701) true = box27719_5_gram34_right := by decide +kernel

private def box27719_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram34_left.bind (run row27719Orientation.signs 27 0x642042a7a486a274a463a2636420321042a7a486a26384b164b142b1b261b490213064103210a386b265a65340b1b061526021606310))).map Grid.toRows)
private def box27719_5_gram35_run0 : Option (Grid 12) := box27719_5_gram35_run0Rows.map Grid.ofRows
private theorem box27719_5_gram35_run0_eq : (box27719_5_gram34_left.bind (run row27719Orientation.signs 27 0x642042a7a486a274a463a2636420321042a7a486a26384b164b142b1b261b490213064103210a386b265a65340b1b061526021606310)) = box27719_5_gram35_run0 := by decide +kernel

private theorem box27719_5_gram35_run : box27719_5_gram34_left.bind (run row27719Orientation.signs 27 0x642042a7a486a274a463a2636420321042a7a486a26384b164b142b1b261b490213064103210a386b265a65340b1b061526021606310) = box27719_5_gram35_run0 :=
  box27719_5_gram35_run0_eq

def box27719_5_gram35 : Tree 12 := .close 27 0x642042a7a486a274a463a2636420321042a7a486a26384b164b142b1b261b490213064103210a386b265a65340b1b061526021606310
private theorem box27719_5_gram35_checked : box27719_5_gram35.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram34_left = true :=
  Tree.checkToFrom_close_eq box27719_5_gram35_run (by decide +kernel)

private def box27719_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram34_right.bind (run row27719Orientation.signs 25 0x42a7a48684b164b16481b490406284b1b49042a7a4864062648142a7a48684b164b1b490b083a2633250a386b36552606310))).map Grid.toRows)
private def box27719_5_gram36_run0 : Option (Grid 12) := box27719_5_gram36_run0Rows.map Grid.ofRows
private theorem box27719_5_gram36_run0_eq : (box27719_5_gram34_right.bind (run row27719Orientation.signs 25 0x42a7a48684b164b16481b490406284b1b49042a7a4864062648142a7a48684b164b1b490b083a2633250a386b36552606310)) = box27719_5_gram36_run0 := by decide +kernel

private theorem box27719_5_gram36_run : box27719_5_gram34_right.bind (run row27719Orientation.signs 25 0x42a7a48684b164b16481b490406284b1b49042a7a4864062648142a7a48684b164b1b490b083a2633250a386b36552606310) = box27719_5_gram36_run0 :=
  box27719_5_gram36_run0_eq

private def box27719_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram36_run0 0 0 1 6 (137568341385063) false).map Grid.toRows)
private def box27719_5_gram36_left : Option (Grid 12) := box27719_5_gram36_leftRows.map Grid.ofRows
private theorem box27719_5_gram36_left_eq : splitChild? row27719Orientation.signs box27719_5_gram36_run0 0 0 1 6 (137568341385063) false = box27719_5_gram36_left := by decide +kernel

private def box27719_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram36_run0 0 0 1 6 (137568341385063) true).map Grid.toRows)
private def box27719_5_gram36_right : Option (Grid 12) := box27719_5_gram36_rightRows.map Grid.ofRows
private theorem box27719_5_gram36_right_eq : splitChild? row27719Orientation.signs box27719_5_gram36_run0 0 0 1 6 (137568341385063) true = box27719_5_gram36_right := by decide +kernel

private def box27719_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram36_left.bind (run row27719Orientation.signs 9 0x6041642042a7a486406264b142b1b2612160))).map Grid.toRows)
private def box27719_5_gram37_run0 : Option (Grid 12) := box27719_5_gram37_run0Rows.map Grid.ofRows
private theorem box27719_5_gram37_run0_eq : (box27719_5_gram36_left.bind (run row27719Orientation.signs 9 0x6041642042a7a486406264b142b1b2612160)) = box27719_5_gram37_run0 := by decide +kernel

private theorem box27719_5_gram37_run : box27719_5_gram36_left.bind (run row27719Orientation.signs 9 0x6041642042a7a486406264b142b1b2612160) = box27719_5_gram37_run0 :=
  box27719_5_gram37_run0_eq

def box27719_5_gram37 : Tree 12 := .close 9 0x6041642042a7a486406264b142b1b2612160
private theorem box27719_5_gram37_checked : box27719_5_gram37.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram36_left = true :=
  Tree.checkToFrom_close_eq box27719_5_gram37_run (by decide +kernel)

private def box27719_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram36_right.bind (run row27719Orientation.signs 9 0x64515460642042a7a486a263406264b16310))).map Grid.toRows)
private def box27719_5_gram38_run0 : Option (Grid 12) := box27719_5_gram38_run0Rows.map Grid.ofRows
private theorem box27719_5_gram38_run0_eq : (box27719_5_gram36_right.bind (run row27719Orientation.signs 9 0x64515460642042a7a486a263406264b16310)) = box27719_5_gram38_run0 := by decide +kernel

private theorem box27719_5_gram38_run : box27719_5_gram36_right.bind (run row27719Orientation.signs 9 0x64515460642042a7a486a263406264b16310) = box27719_5_gram38_run0 :=
  box27719_5_gram38_run0_eq

def box27719_5_gram38 : Tree 12 := .close 9 0x64515460642042a7a486a263406264b16310
private theorem box27719_5_gram38_checked : box27719_5_gram38.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram36_right = true :=
  Tree.checkToFrom_close_eq box27719_5_gram38_run (by decide +kernel)

def box27719_5_gram36 : Tree 12 := .split 25 0x42a7a48684b164b16481b490406284b1b49042a7a4864062648142a7a48684b164b1b490b083a2633250a386b36552606310 1 6 (137568341385063) box27719_5_gram37 box27719_5_gram38
private theorem box27719_5_gram36_checked : box27719_5_gram36.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram34_right = true :=
  Tree.checkToFrom_split_eq box27719_5_gram36_run box27719_5_gram36_left_eq box27719_5_gram36_right_eq box27719_5_gram37_checked box27719_5_gram38_checked

def box27719_5_gram34 : Tree 12 := .split 10 0x84b954b1b0616451b4905490b165b06580615061 0 6 (135871644451701) box27719_5_gram35 box27719_5_gram36
private theorem box27719_5_gram34_checked : box27719_5_gram34.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram33_left = true :=
  Tree.checkToFrom_split_eq box27719_5_gram34_run box27719_5_gram34_left_eq box27719_5_gram34_right_eq box27719_5_gram35_checked box27719_5_gram36_checked

private def box27719_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram33_right.bind (run row27719Orientation.signs 32 0x43212130321042a743a6a486a386a47621b4a263a472764284b164514251b490b2402130642054206320321042a752b6a486b26521b4a263b042645142513250b24021306420542042a752b6a486b265a2633250b240642042a752b6a486b265a2633250b240642042a752b6a486a2633250b240642042a7a486b265a26352633250642042a7a486a26352633250642042a7a486a263526384b16451b490325084b9526354b1b041b49054903210a386b165b065506121606310))).map Grid.toRows)
private def box27719_5_gram39_run0 : Option (Grid 12) := box27719_5_gram39_run0Rows.map Grid.ofRows
private theorem box27719_5_gram39_run0_eq : (box27719_5_gram33_right.bind (run row27719Orientation.signs 32 0x43212130321042a743a6a486a386a47621b4a263a472764284b164514251b490b2402130642054206320321042a752b6a486b26521b4a263b042645142513250b24021306420542042a752b6a486b265a2633250b240642042a752b6a486b265a2633250b240642042a752b6a486a2633250b240642042a7a486b265a26352633250642042a7a486a26352633250642042a7a486a263526384b16451b490325084b9526354b1b041b49054903210a386b165b065506121606310)) = box27719_5_gram39_run0 := by decide +kernel

private def box27719_5_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram39_run0.bind (run row27719Orientation.signs 32 0x43212130321042a743a6a486a386a47621b4a263a472764284b164514251b490b2402130642054206320321042a752b6a486b26521b4a263b042645142513250b24021306420542042a752b6a486b265a2633250b240642042a752b6a486b265a2633250b240642042a752b6a486a2633250b240642042a7a486))).map Grid.toRows)
private def box27719_5_gram39_run32 : Option (Grid 12) := box27719_5_gram39_run32Rows.map Grid.ofRows
private theorem box27719_5_gram39_run32_eq : (box27719_5_gram39_run0.bind (run row27719Orientation.signs 32 0x43212130321042a743a6a486a386a47621b4a263a472764284b164514251b490b2402130642054206320321042a752b6a486b26521b4a263b042645142513250b24021306420542042a752b6a486b265a2633250b240642042a752b6a486b265a2633250b240642042a752b6a486a2633250b240642042a7a486)) = box27719_5_gram39_run32 := by decide +kernel

private def box27719_5_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram39_run32.bind (run row27719Orientation.signs 29 0x43212130321042a743a6a486a386a47621b4a263a472764284b164514251b490b2402130642054206320321042a752b6a486b26521b4a263b042))).map Grid.toRows)
private def box27719_5_gram39_run64 : Option (Grid 12) := box27719_5_gram39_run64Rows.map Grid.ofRows
private theorem box27719_5_gram39_run64_eq : (box27719_5_gram39_run32.bind (run row27719Orientation.signs 29 0x43212130321042a743a6a486a386a47621b4a263a472764284b164514251b490b2402130642054206320321042a752b6a486b26521b4a263b042)) = box27719_5_gram39_run64 := by decide +kernel

private theorem box27719_5_gram39_run : box27719_5_gram33_right.bind (run row27719Orientation.signs 93 0x43212130321042a743a6a486a386a47621b4a263a472764284b164514251b490b2402130642054206320321042a752b6a486b26521b4a263b042645142513250b24021306420542042a752b6a486b265a2633250b240642042a752b6a486b265a2633250b240642042a752b6a486a2633250b240642042a7a486b265a26352633250642042a7a486a26352633250642042a7a486a263526384b16451b490325084b9526354b1b041b49054903210a386b165b065506121606310) = box27719_5_gram39_run64 :=
  run_from_eq row27719Orientation.signs 32 61 0x43212130321042a743a6a486a386a47621b4a263a472764284b164514251b490b2402130642054206320321042a752b6a486b26521b4a263b042645142513250b24021306420542042a752b6a486b265a2633250b240642042a752b6a486b265a2633250b240642042a752b6a486a2633250b240642042a7a486b265a26352633250642042a7a486a26352633250642042a7a486a263526384b16451b490325084b9526354b1b041b49054903210a386b165b065506121606310 box27719_5_gram39_run0_eq (run_from_eq row27719Orientation.signs 32 29 0x43212130321042a743a6a486a386a47621b4a263a472764284b164514251b490b2402130642054206320321042a752b6a486b26521b4a263b042645142513250b24021306420542042a752b6a486b265a2633250b240642042a752b6a486b265a2633250b240642042a752b6a486a2633250b240642042a7a486 box27719_5_gram39_run32_eq (box27719_5_gram39_run64_eq))

def box27719_5_gram39 : Tree 12 := .close 93 0x43212130321042a743a6a486a386a47621b4a263a472764284b164514251b490b2402130642054206320321042a752b6a486b26521b4a263b042645142513250b24021306420542042a752b6a486b265a2633250b240642042a752b6a486b265a2633250b240642042a752b6a486a2633250b240642042a7a486b265a26352633250642042a7a486a26352633250642042a7a486a263526384b16451b490325084b9526354b1b041b49054903210a386b165b065506121606310
private theorem box27719_5_gram39_checked : box27719_5_gram39.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box27719_5_gram39_run (by decide +kernel)

def box27719_5_gram33 : Tree 12 := .split 0 0x0 1 6 (160380393783412) box27719_5_gram34 box27719_5_gram39
private theorem box27719_5_gram33_checked : box27719_5_gram33.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box27719_5_gram33_run box27719_5_gram33_left_eq box27719_5_gram33_right_eq box27719_5_gram34_checked box27719_5_gram39_checked

private def box27719_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram32_right.bind (run row27719Orientation.signs 3 0xa3b8b3656310))).map Grid.toRows)
private def box27719_5_gram40_run0 : Option (Grid 12) := box27719_5_gram40_run0Rows.map Grid.ofRows
private theorem box27719_5_gram40_run0_eq : (box27719_5_gram32_right.bind (run row27719Orientation.signs 3 0xa3b8b3656310)) = box27719_5_gram40_run0 := by decide +kernel

private theorem box27719_5_gram40_run : box27719_5_gram32_right.bind (run row27719Orientation.signs 3 0xa3b8b3656310) = box27719_5_gram40_run0 :=
  box27719_5_gram40_run0_eq

private def box27719_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram40_run0 0 0 1 6 (160380393783412) false).map Grid.toRows)
private def box27719_5_gram40_left : Option (Grid 12) := box27719_5_gram40_leftRows.map Grid.ofRows
private theorem box27719_5_gram40_left_eq : splitChild? row27719Orientation.signs box27719_5_gram40_run0 0 0 1 6 (160380393783412) false = box27719_5_gram40_left := by decide +kernel

private def box27719_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram40_run0 0 0 1 6 (160380393783412) true).map Grid.toRows)
private def box27719_5_gram40_right : Option (Grid 12) := box27719_5_gram40_rightRows.map Grid.ofRows
private theorem box27719_5_gram40_right_eq : splitChild? row27719Orientation.signs box27719_5_gram40_run0 0 0 1 6 (160380393783412) true = box27719_5_gram40_right := by decide +kernel

private def box27719_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram40_left.bind (run row27719Orientation.signs 1 0xb165))).map Grid.toRows)
private def box27719_5_gram41_run0 : Option (Grid 12) := box27719_5_gram41_run0Rows.map Grid.ofRows
private theorem box27719_5_gram41_run0_eq : (box27719_5_gram40_left.bind (run row27719Orientation.signs 1 0xb165)) = box27719_5_gram41_run0 := by decide +kernel

private theorem box27719_5_gram41_run : box27719_5_gram40_left.bind (run row27719Orientation.signs 1 0xb165) = box27719_5_gram41_run0 :=
  box27719_5_gram41_run0_eq

private def box27719_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram41_run0 0 0 0 6 (182626880537307) false).map Grid.toRows)
private def box27719_5_gram41_left : Option (Grid 12) := box27719_5_gram41_leftRows.map Grid.ofRows
private theorem box27719_5_gram41_left_eq : splitChild? row27719Orientation.signs box27719_5_gram41_run0 0 0 0 6 (182626880537307) false = box27719_5_gram41_left := by decide +kernel

private def box27719_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram41_run0 0 0 0 6 (182626880537307) true).map Grid.toRows)
private def box27719_5_gram41_right : Option (Grid 12) := box27719_5_gram41_rightRows.map Grid.ofRows
private theorem box27719_5_gram41_right_eq : splitChild? row27719Orientation.signs box27719_5_gram41_run0 0 0 0 6 (182626880537307) true = box27719_5_gram41_right := by decide +kernel

private def box27719_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram41_left.bind (run row27719Orientation.signs 5 0x64515490b06550612160))).map Grid.toRows)
private def box27719_5_gram42_run0 : Option (Grid 12) := box27719_5_gram42_run0Rows.map Grid.ofRows
private theorem box27719_5_gram42_run0_eq : (box27719_5_gram41_left.bind (run row27719Orientation.signs 5 0x64515490b06550612160)) = box27719_5_gram42_run0 := by decide +kernel

private theorem box27719_5_gram42_run : box27719_5_gram41_left.bind (run row27719Orientation.signs 5 0x64515490b06550612160) = box27719_5_gram42_run0 :=
  box27719_5_gram42_run0_eq

private def box27719_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram42_run0 0 0 1 6 (137568341385063) false).map Grid.toRows)
private def box27719_5_gram42_left : Option (Grid 12) := box27719_5_gram42_leftRows.map Grid.ofRows
private theorem box27719_5_gram42_left_eq : splitChild? row27719Orientation.signs box27719_5_gram42_run0 0 0 1 6 (137568341385063) false = box27719_5_gram42_left := by decide +kernel

private def box27719_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram42_run0 0 0 1 6 (137568341385063) true).map Grid.toRows)
private def box27719_5_gram42_right : Option (Grid 12) := box27719_5_gram42_rightRows.map Grid.ofRows
private theorem box27719_5_gram42_right_eq : splitChild? row27719Orientation.signs box27719_5_gram42_run0 0 0 1 6 (137568341385063) true = box27719_5_gram42_right := by decide +kernel

private def box27719_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram42_left.bind (run row27719Orientation.signs 16 0x42a7a463a26364b142b1b261b490325043b9a386b365b1655261b06121606310))).map Grid.toRows)
private def box27719_5_gram43_run0 : Option (Grid 12) := box27719_5_gram43_run0Rows.map Grid.ofRows
private theorem box27719_5_gram43_run0_eq : (box27719_5_gram42_left.bind (run row27719Orientation.signs 16 0x42a7a463a26364b142b1b261b490325043b9a386b365b1655261b06121606310)) = box27719_5_gram43_run0 := by decide +kernel

private theorem box27719_5_gram43_run : box27719_5_gram42_left.bind (run row27719Orientation.signs 16 0x42a7a463a26364b142b1b261b490325043b9a386b365b1655261b06121606310) = box27719_5_gram43_run0 :=
  box27719_5_gram43_run0_eq

def box27719_5_gram43 : Tree 12 := .close 16 0x42a7a463a26364b142b1b261b490325043b9a386b365b1655261b06121606310
private theorem box27719_5_gram43_checked : box27719_5_gram43.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram42_left = true :=
  Tree.checkToFrom_close_eq box27719_5_gram43_run (by decide +kernel)

private def box27719_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram42_right.bind (run row27719Orientation.signs 14 0x42a7a463a26364b142b1b261b4903250a386b165b065526150616310))).map Grid.toRows)
private def box27719_5_gram44_run0 : Option (Grid 12) := box27719_5_gram44_run0Rows.map Grid.ofRows
private theorem box27719_5_gram44_run0_eq : (box27719_5_gram42_right.bind (run row27719Orientation.signs 14 0x42a7a463a26364b142b1b261b4903250a386b165b065526150616310)) = box27719_5_gram44_run0 := by decide +kernel

private theorem box27719_5_gram44_run : box27719_5_gram42_right.bind (run row27719Orientation.signs 14 0x42a7a463a26364b142b1b261b4903250a386b165b065526150616310) = box27719_5_gram44_run0 :=
  box27719_5_gram44_run0_eq

def box27719_5_gram44 : Tree 12 := .close 14 0x42a7a463a26364b142b1b261b4903250a386b165b065526150616310
private theorem box27719_5_gram44_checked : box27719_5_gram44.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box27719_5_gram44_run (by decide +kernel)

def box27719_5_gram42 : Tree 12 := .split 5 0x64515490b06550612160 1 6 (137568341385063) box27719_5_gram43 box27719_5_gram44
private theorem box27719_5_gram42_checked : box27719_5_gram42.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram41_left = true :=
  Tree.checkToFrom_split_eq box27719_5_gram42_run box27719_5_gram42_left_eq box27719_5_gram42_right_eq box27719_5_gram43_checked box27719_5_gram44_checked

private def box27719_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram41_right.bind (run row27719Orientation.signs 2 0xb0655061))).map Grid.toRows)
private def box27719_5_gram45_run0 : Option (Grid 12) := box27719_5_gram45_run0Rows.map Grid.ofRows
private theorem box27719_5_gram45_run0_eq : (box27719_5_gram41_right.bind (run row27719Orientation.signs 2 0xb0655061)) = box27719_5_gram45_run0 := by decide +kernel

private theorem box27719_5_gram45_run : box27719_5_gram41_right.bind (run row27719Orientation.signs 2 0xb0655061) = box27719_5_gram45_run0 :=
  box27719_5_gram45_run0_eq

private def box27719_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram45_run0 0 0 1 6 (137568341385063) false).map Grid.toRows)
private def box27719_5_gram45_left : Option (Grid 12) := box27719_5_gram45_leftRows.map Grid.ofRows
private theorem box27719_5_gram45_left_eq : splitChild? row27719Orientation.signs box27719_5_gram45_run0 0 0 1 6 (137568341385063) false = box27719_5_gram45_left := by decide +kernel

private def box27719_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram45_run0 0 0 1 6 (137568341385063) true).map Grid.toRows)
private def box27719_5_gram45_right : Option (Grid 12) := box27719_5_gram45_rightRows.map Grid.ofRows
private theorem box27719_5_gram45_right_eq : splitChild? row27719Orientation.signs box27719_5_gram45_run0 0 0 1 6 (137568341385063) true = box27719_5_gram45_right := by decide +kernel

private def box27719_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram45_left.bind (run row27719Orientation.signs 17 0x42a7a486a26384b164b142b184b9a386b2616451b49054903210b165b06121606310))).map Grid.toRows)
private def box27719_5_gram46_run0 : Option (Grid 12) := box27719_5_gram46_run0Rows.map Grid.ofRows
private theorem box27719_5_gram46_run0_eq : (box27719_5_gram45_left.bind (run row27719Orientation.signs 17 0x42a7a486a26384b164b142b184b9a386b2616451b49054903210b165b06121606310)) = box27719_5_gram46_run0 := by decide +kernel

private theorem box27719_5_gram46_run : box27719_5_gram45_left.bind (run row27719Orientation.signs 17 0x42a7a486a26384b164b142b184b9a386b2616451b49054903210b165b06121606310) = box27719_5_gram46_run0 :=
  box27719_5_gram46_run0_eq

def box27719_5_gram46 : Tree 12 := .close 17 0x42a7a486a26384b164b142b184b9a386b2616451b49054903210b165b06121606310
private theorem box27719_5_gram46_checked : box27719_5_gram46.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram45_left = true :=
  Tree.checkToFrom_close_eq box27719_5_gram46_run (by decide +kernel)

private def box27719_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram45_right.bind (run row27719Orientation.signs 21 0xb241b421b24042a7a463a26364b142b1b261b0616451b49054903250a386b1655261b061506121606310))).map Grid.toRows)
private def box27719_5_gram47_run0 : Option (Grid 12) := box27719_5_gram47_run0Rows.map Grid.ofRows
private theorem box27719_5_gram47_run0_eq : (box27719_5_gram45_right.bind (run row27719Orientation.signs 21 0xb241b421b24042a7a463a26364b142b1b261b0616451b49054903250a386b1655261b061506121606310)) = box27719_5_gram47_run0 := by decide +kernel

private theorem box27719_5_gram47_run : box27719_5_gram45_right.bind (run row27719Orientation.signs 21 0xb241b421b24042a7a463a26364b142b1b261b0616451b49054903250a386b1655261b061506121606310) = box27719_5_gram47_run0 :=
  box27719_5_gram47_run0_eq

def box27719_5_gram47 : Tree 12 := .close 21 0xb241b421b24042a7a463a26364b142b1b261b0616451b49054903250a386b1655261b061506121606310
private theorem box27719_5_gram47_checked : box27719_5_gram47.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram45_right = true :=
  Tree.checkToFrom_close_eq box27719_5_gram47_run (by decide +kernel)

def box27719_5_gram45 : Tree 12 := .split 2 0xb0655061 1 6 (137568341385063) box27719_5_gram46 box27719_5_gram47
private theorem box27719_5_gram45_checked : box27719_5_gram45.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram41_right = true :=
  Tree.checkToFrom_split_eq box27719_5_gram45_run box27719_5_gram45_left_eq box27719_5_gram45_right_eq box27719_5_gram46_checked box27719_5_gram47_checked

def box27719_5_gram41 : Tree 12 := .split 1 0xb165 0 6 (182626880537307) box27719_5_gram42 box27719_5_gram45
private theorem box27719_5_gram41_checked : box27719_5_gram41.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram40_left = true :=
  Tree.checkToFrom_split_eq box27719_5_gram41_run box27719_5_gram41_left_eq box27719_5_gram41_right_eq box27719_5_gram42_checked box27719_5_gram45_checked

private def box27719_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram40_right.bind (run row27719Orientation.signs 3 0x54b1b1655061))).map Grid.toRows)
private def box27719_5_gram48_run0 : Option (Grid 12) := box27719_5_gram48_run0Rows.map Grid.ofRows
private theorem box27719_5_gram48_run0_eq : (box27719_5_gram40_right.bind (run row27719Orientation.signs 3 0x54b1b1655061)) = box27719_5_gram48_run0 := by decide +kernel

private theorem box27719_5_gram48_run : box27719_5_gram40_right.bind (run row27719Orientation.signs 3 0x54b1b1655061) = box27719_5_gram48_run0 :=
  box27719_5_gram48_run0_eq

private def box27719_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram48_run0 0 0 0 6 (182626880537307) false).map Grid.toRows)
private def box27719_5_gram48_left : Option (Grid 12) := box27719_5_gram48_leftRows.map Grid.ofRows
private theorem box27719_5_gram48_left_eq : splitChild? row27719Orientation.signs box27719_5_gram48_run0 0 0 0 6 (182626880537307) false = box27719_5_gram48_left := by decide +kernel

private def box27719_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram48_run0 0 0 0 6 (182626880537307) true).map Grid.toRows)
private def box27719_5_gram48_right : Option (Grid 12) := box27719_5_gram48_rightRows.map Grid.ofRows
private theorem box27719_5_gram48_right_eq : splitChild? row27719Orientation.signs box27719_5_gram48_run0 0 0 0 6 (182626880537307) true = box27719_5_gram48_right := by decide +kernel

private def box27719_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram48_left.bind (run row27719Orientation.signs 9 0x32505263325054905260a386b06550616310))).map Grid.toRows)
private def box27719_5_gram49_run0 : Option (Grid 12) := box27719_5_gram49_run0Rows.map Grid.ofRows
private theorem box27719_5_gram49_run0_eq : (box27719_5_gram48_left.bind (run row27719Orientation.signs 9 0x32505263325054905260a386b06550616310)) = box27719_5_gram49_run0 := by decide +kernel

private theorem box27719_5_gram49_run : box27719_5_gram48_left.bind (run row27719Orientation.signs 9 0x32505263325054905260a386b06550616310) = box27719_5_gram49_run0 :=
  box27719_5_gram49_run0_eq

private def box27719_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram49_run0 0 0 1 6 (183192446181761) false).map Grid.toRows)
private def box27719_5_gram49_left : Option (Grid 12) := box27719_5_gram49_leftRows.map Grid.ofRows
private theorem box27719_5_gram49_left_eq : splitChild? row27719Orientation.signs box27719_5_gram49_run0 0 0 1 6 (183192446181761) false = box27719_5_gram49_left := by decide +kernel

private def box27719_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram49_run0 0 0 1 6 (183192446181761) true).map Grid.toRows)
private def box27719_5_gram49_right : Option (Grid 12) := box27719_5_gram49_rightRows.map Grid.ofRows
private theorem box27719_5_gram49_right_eq : splitChild? row27719Orientation.signs box27719_5_gram49_run0 0 0 1 6 (183192446181761) true = box27719_5_gram49_right := by decide +kernel

private def box27719_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram49_left.bind (run row27719Orientation.signs 22 0x42a7a476a274a463a263a472764264b1b49042603250642042a7a386b165a463a2635263b061506164516310))).map Grid.toRows)
private def box27719_5_gram50_run0 : Option (Grid 12) := box27719_5_gram50_run0Rows.map Grid.ofRows
private theorem box27719_5_gram50_run0_eq : (box27719_5_gram49_left.bind (run row27719Orientation.signs 22 0x42a7a476a274a463a263a472764264b1b49042603250642042a7a386b165a463a2635263b061506164516310)) = box27719_5_gram50_run0 := by decide +kernel

private theorem box27719_5_gram50_run : box27719_5_gram49_left.bind (run row27719Orientation.signs 22 0x42a7a476a274a463a263a472764264b1b49042603250642042a7a386b165a463a2635263b061506164516310) = box27719_5_gram50_run0 :=
  box27719_5_gram50_run0_eq

def box27719_5_gram50 : Tree 12 := .close 22 0x42a7a476a274a463a263a472764264b1b49042603250642042a7a386b165a463a2635263b061506164516310
private theorem box27719_5_gram50_checked : box27719_5_gram50.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram49_left = true :=
  Tree.checkToFrom_close_eq box27719_5_gram50_run (by decide +kernel)

private def box27719_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram49_right.bind (run row27719Orientation.signs 15 0x642042a7a463a263645132506420542042a7a463a2635263506164516310))).map Grid.toRows)
private def box27719_5_gram51_run0 : Option (Grid 12) := box27719_5_gram51_run0Rows.map Grid.ofRows
private theorem box27719_5_gram51_run0_eq : (box27719_5_gram49_right.bind (run row27719Orientation.signs 15 0x642042a7a463a263645132506420542042a7a463a2635263506164516310)) = box27719_5_gram51_run0 := by decide +kernel

private theorem box27719_5_gram51_run : box27719_5_gram49_right.bind (run row27719Orientation.signs 15 0x642042a7a463a263645132506420542042a7a463a2635263506164516310) = box27719_5_gram51_run0 :=
  box27719_5_gram51_run0_eq

def box27719_5_gram51 : Tree 12 := .close 15 0x642042a7a463a263645132506420542042a7a463a2635263506164516310
private theorem box27719_5_gram51_checked : box27719_5_gram51.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram49_right = true :=
  Tree.checkToFrom_close_eq box27719_5_gram51_run (by decide +kernel)

def box27719_5_gram49 : Tree 12 := .split 9 0x32505263325054905260a386b06550616310 1 6 (183192446181761) box27719_5_gram50 box27719_5_gram51
private theorem box27719_5_gram49_checked : box27719_5_gram49.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram48_left = true :=
  Tree.checkToFrom_split_eq box27719_5_gram49_run box27719_5_gram49_left_eq box27719_5_gram49_right_eq box27719_5_gram50_checked box27719_5_gram51_checked

private def box27719_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram48_right.bind (run row27719Orientation.signs 6 0xb06550625263321021606310))).map Grid.toRows)
private def box27719_5_gram52_run0 : Option (Grid 12) := box27719_5_gram52_run0Rows.map Grid.ofRows
private theorem box27719_5_gram52_run0_eq : (box27719_5_gram48_right.bind (run row27719Orientation.signs 6 0xb06550625263321021606310)) = box27719_5_gram52_run0 := by decide +kernel

private theorem box27719_5_gram52_run : box27719_5_gram48_right.bind (run row27719Orientation.signs 6 0xb06550625263321021606310) = box27719_5_gram52_run0 :=
  box27719_5_gram52_run0_eq

private def box27719_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram52_run0 0 0 1 6 (183192446181761) false).map Grid.toRows)
private def box27719_5_gram52_left : Option (Grid 12) := box27719_5_gram52_leftRows.map Grid.ofRows
private theorem box27719_5_gram52_left_eq : splitChild? row27719Orientation.signs box27719_5_gram52_run0 0 0 1 6 (183192446181761) false = box27719_5_gram52_left := by decide +kernel

private def box27719_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_5_gram52_run0 0 0 1 6 (183192446181761) true).map Grid.toRows)
private def box27719_5_gram52_right : Option (Grid 12) := box27719_5_gram52_rightRows.map Grid.ofRows
private theorem box27719_5_gram52_right_eq : splitChild? row27719Orientation.signs box27719_5_gram52_run0 0 0 1 6 (183192446181761) true = box27719_5_gram52_right := by decide +kernel

private def box27719_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram52_left.bind (run row27719Orientation.signs 18 0x642042a7a486a26384b1b490325084b9b0616451b4905490b410a386b165b06150616310))).map Grid.toRows)
private def box27719_5_gram53_run0 : Option (Grid 12) := box27719_5_gram53_run0Rows.map Grid.ofRows
private theorem box27719_5_gram53_run0_eq : (box27719_5_gram52_left.bind (run row27719Orientation.signs 18 0x642042a7a486a26384b1b490325084b9b0616451b4905490b410a386b165b06150616310)) = box27719_5_gram53_run0 := by decide +kernel

private theorem box27719_5_gram53_run : box27719_5_gram52_left.bind (run row27719Orientation.signs 18 0x642042a7a486a26384b1b490325084b9b0616451b4905490b410a386b165b06150616310) = box27719_5_gram53_run0 :=
  box27719_5_gram53_run0_eq

def box27719_5_gram53 : Tree 12 := .close 18 0x642042a7a486a26384b1b490325084b9b0616451b4905490b410a386b165b06150616310
private theorem box27719_5_gram53_checked : box27719_5_gram53.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram52_left = true :=
  Tree.checkToFrom_close_eq box27719_5_gram53_run (by decide +kernel)

private def box27719_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram52_right.bind (run row27719Orientation.signs 32 0x604264514251642042a7a48684b154b16451b49084b990535062b052b0515321b4905490b265b065a26352635062321021655263b4103210a386b1652165b06550616310))).map Grid.toRows)
private def box27719_5_gram54_run0 : Option (Grid 12) := box27719_5_gram54_run0Rows.map Grid.ofRows
private theorem box27719_5_gram54_run0_eq : (box27719_5_gram52_right.bind (run row27719Orientation.signs 32 0x604264514251642042a7a48684b154b16451b49084b990535062b052b0515321b4905490b265b065a26352635062321021655263b4103210a386b1652165b06550616310)) = box27719_5_gram54_run0 := by decide +kernel

private def box27719_5_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_5_gram54_run0.bind (run row27719Orientation.signs 2 0x60426451))).map Grid.toRows)
private def box27719_5_gram54_run32 : Option (Grid 12) := box27719_5_gram54_run32Rows.map Grid.ofRows
private theorem box27719_5_gram54_run32_eq : (box27719_5_gram54_run0.bind (run row27719Orientation.signs 2 0x60426451)) = box27719_5_gram54_run32 := by decide +kernel

private theorem box27719_5_gram54_run : box27719_5_gram52_right.bind (run row27719Orientation.signs 34 0x604264514251642042a7a48684b154b16451b49084b990535062b052b0515321b4905490b265b065a26352635062321021655263b4103210a386b1652165b06550616310) = box27719_5_gram54_run32 :=
  run_from_eq row27719Orientation.signs 32 2 0x604264514251642042a7a48684b154b16451b49084b990535062b052b0515321b4905490b265b065a26352635062321021655263b4103210a386b1652165b06550616310 box27719_5_gram54_run0_eq (box27719_5_gram54_run32_eq)

def box27719_5_gram54 : Tree 12 := .close 34 0x604264514251642042a7a48684b154b16451b49084b990535062b052b0515321b4905490b265b065a26352635062321021655263b4103210a386b1652165b06550616310
private theorem box27719_5_gram54_checked : box27719_5_gram54.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram52_right = true :=
  Tree.checkToFrom_close_eq box27719_5_gram54_run (by decide +kernel)

def box27719_5_gram52 : Tree 12 := .split 6 0xb06550625263321021606310 1 6 (183192446181761) box27719_5_gram53 box27719_5_gram54
private theorem box27719_5_gram52_checked : box27719_5_gram52.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram48_right = true :=
  Tree.checkToFrom_split_eq box27719_5_gram52_run box27719_5_gram52_left_eq box27719_5_gram52_right_eq box27719_5_gram53_checked box27719_5_gram54_checked

def box27719_5_gram48 : Tree 12 := .split 3 0x54b1b1655061 0 6 (182626880537307) box27719_5_gram49 box27719_5_gram52
private theorem box27719_5_gram48_checked : box27719_5_gram48.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram40_right = true :=
  Tree.checkToFrom_split_eq box27719_5_gram48_run box27719_5_gram48_left_eq box27719_5_gram48_right_eq box27719_5_gram49_checked box27719_5_gram52_checked

def box27719_5_gram40 : Tree 12 := .split 3 0xa3b8b3656310 1 6 (160380393783412) box27719_5_gram41 box27719_5_gram48
private theorem box27719_5_gram40_checked : box27719_5_gram40.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box27719_5_gram40_run box27719_5_gram40_left_eq box27719_5_gram40_right_eq box27719_5_gram41_checked box27719_5_gram48_checked

def box27719_5_gram32 : Tree 12 := .split 0 0x0 0 6 (159249262494504) box27719_5_gram33 box27719_5_gram40
private theorem box27719_5_gram32_checked : box27719_5_gram32.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box27719_5_gram32_run box27719_5_gram32_left_eq box27719_5_gram32_right_eq box27719_5_gram33_checked box27719_5_gram40_checked

def box27719_5_gram8 : Tree 12 := .split 0 0x0 1 6 (114756288986714) box27719_5_gram9 box27719_5_gram32
theorem box27719_5_gram8_checked : box27719_5_gram8.checkToFrom row27719Orientation.signs (fun _ => false) box27719_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27719_5_gram8_run box27719_5_gram8_left_eq box27719_5_gram8_right_eq box27719_5_gram9_checked box27719_5_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
