module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.Bounds

/-! # Gram checks for row 6980 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram26_left.bind (run row6980Orientation.signs 8 0xb062b28682707251652121707251217086737063815376517251))).map Grid.toRows)
private def box6980_12_gram27_run0 : Option (Grid 12) := box6980_12_gram27_run0Rows.map Grid.ofRows
private theorem box6980_12_gram27_run0_eq : (box6980_12_gram26_left.bind (run row6980Orientation.signs 8 0xb062b28682707251652121707251217086737063815376517251)) = box6980_12_gram27_run0 := by decide +kernel

private def box6980_12_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram27_run0.bind (run row6980Orientation.signs 5 0xb062b286827072516521))).map Grid.toRows)
private def box6980_12_gram27_run8 : Option (Grid 12) := box6980_12_gram27_run8Rows.map Grid.ofRows
private theorem box6980_12_gram27_run8_eq : (box6980_12_gram27_run0.bind (run row6980Orientation.signs 5 0xb062b286827072516521)) = box6980_12_gram27_run8 := by decide +kernel

private theorem box6980_12_gram27_run : box6980_12_gram26_left.bind (run row6980Orientation.signs 13 0xb062b28682707251652121707251217086737063815376517251) = box6980_12_gram27_run8 :=
  run_from_eq row6980Orientation.signs 8 5 0xb062b28682707251652121707251217086737063815376517251 box6980_12_gram27_run0_eq (box6980_12_gram27_run8_eq)

private def box6980_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram27_run8 0 0 3 4 (48406508664365) false).map Grid.toRows)
private def box6980_12_gram27_left : Option (Grid 12) := box6980_12_gram27_leftRows.map Grid.ofRows
private theorem box6980_12_gram27_left_eq : splitChild? row6980Orientation.signs box6980_12_gram27_run8 0 0 3 4 (48406508664365) false = box6980_12_gram27_left := by decide +kernel

private def box6980_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram27_run8 0 0 3 4 (48406508664365) true).map Grid.toRows)
private def box6980_12_gram27_right : Option (Grid 12) := box6980_12_gram27_rightRows.map Grid.ofRows
private theorem box6980_12_gram27_right_eq : splitChild? row6980Orientation.signs box6980_12_gram27_run8 0 0 3 4 (48406508664365) true = box6980_12_gram27_right := by decide +kernel

private def box6980_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram27_left.bind (run row6980Orientation.signs 1 0x4031))).map Grid.toRows)
private def box6980_12_gram28_run0 : Option (Grid 12) := box6980_12_gram28_run0Rows.map Grid.ofRows
private theorem box6980_12_gram28_run0_eq : (box6980_12_gram27_left.bind (run row6980Orientation.signs 1 0x4031)) = box6980_12_gram28_run0 := by decide +kernel

private theorem box6980_12_gram28_run : box6980_12_gram27_left.bind (run row6980Orientation.signs 1 0x4031) = box6980_12_gram28_run0 :=
  box6980_12_gram28_run0_eq

private def box6980_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram28_run0 0 0 3 5 (-90264767596414) false).map Grid.toRows)
private def box6980_12_gram28_left : Option (Grid 12) := box6980_12_gram28_leftRows.map Grid.ofRows
private theorem box6980_12_gram28_left_eq : splitChild? row6980Orientation.signs box6980_12_gram28_run0 0 0 3 5 (-90264767596414) false = box6980_12_gram28_left := by decide +kernel

private def box6980_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram28_run0 0 0 3 5 (-90264767596414) true).map Grid.toRows)
private def box6980_12_gram28_right : Option (Grid 12) := box6980_12_gram28_rightRows.map Grid.ofRows
private theorem box6980_12_gram28_right_eq : splitChild? row6980Orientation.signs box6980_12_gram28_run0 0 0 3 5 (-90264767596414) true = box6980_12_gram28_right := by decide +kernel

private def box6980_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram28_left.bind (run row6980Orientation.signs 8 0xa270a571a071a174748372518431743180312170b5867183716370638753765381536153))).map Grid.toRows)
private def box6980_12_gram29_run0 : Option (Grid 12) := box6980_12_gram29_run0Rows.map Grid.ofRows
private theorem box6980_12_gram29_run0_eq : (box6980_12_gram28_left.bind (run row6980Orientation.signs 8 0xa270a571a071a174748372518431743180312170b5867183716370638753765381536153)) = box6980_12_gram29_run0 := by decide +kernel

private def box6980_12_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram29_run0.bind (run row6980Orientation.signs 8 0xa270a571a071a174748372518431743180312170))).map Grid.toRows)
private def box6980_12_gram29_run8 : Option (Grid 12) := box6980_12_gram29_run8Rows.map Grid.ofRows
private theorem box6980_12_gram29_run8_eq : (box6980_12_gram29_run0.bind (run row6980Orientation.signs 8 0xa270a571a071a174748372518431743180312170)) = box6980_12_gram29_run8 := by decide +kernel

private def box6980_12_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram29_run8.bind (run row6980Orientation.signs 2 0xa270a571))).map Grid.toRows)
private def box6980_12_gram29_run16 : Option (Grid 12) := box6980_12_gram29_run16Rows.map Grid.ofRows
private theorem box6980_12_gram29_run16_eq : (box6980_12_gram29_run8.bind (run row6980Orientation.signs 2 0xa270a571)) = box6980_12_gram29_run16 := by decide +kernel

private theorem box6980_12_gram29_run : box6980_12_gram28_left.bind (run row6980Orientation.signs 18 0xa270a571a071a174748372518431743180312170b5867183716370638753765381536153) = box6980_12_gram29_run16 :=
  run_from_eq row6980Orientation.signs 8 10 0xa270a571a071a174748372518431743180312170b5867183716370638753765381536153 box6980_12_gram29_run0_eq (run_from_eq row6980Orientation.signs 8 2 0xa270a571a071a174748372518431743180312170 box6980_12_gram29_run8_eq (box6980_12_gram29_run16_eq))

private def box6980_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram29_run16 0 0 1 5 (-21925974751056) false).map Grid.toRows)
private def box6980_12_gram29_left : Option (Grid 12) := box6980_12_gram29_leftRows.map Grid.ofRows
private theorem box6980_12_gram29_left_eq : splitChild? row6980Orientation.signs box6980_12_gram29_run16 0 0 1 5 (-21925974751056) false = box6980_12_gram29_left := by decide +kernel

private def box6980_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram29_run16 0 0 1 5 (-21925974751056) true).map Grid.toRows)
private def box6980_12_gram29_right : Option (Grid 12) := box6980_12_gram29_rightRows.map Grid.ofRows
private theorem box6980_12_gram29_right_eq : splitChild? row6980Orientation.signs box6980_12_gram29_run16 0 0 1 5 (-21925974751056) true = box6980_12_gram29_right := by decide +kernel

private def box6980_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram29_left.bind (run row6980Orientation.signs 8 0xa870b286a086b562b06232516521a870827021704230b286a072a0713261a651725182702170a2b6b286b376a875a174748386737063a571a6517651725184318031652182702170a17471837063815376517251))).map Grid.toRows)
private def box6980_12_gram30_run0 : Option (Grid 12) := box6980_12_gram30_run0Rows.map Grid.ofRows
private theorem box6980_12_gram30_run0_eq : (box6980_12_gram29_left.bind (run row6980Orientation.signs 8 0xa870b286a086b562b06232516521a870827021704230b286a072a0713261a651725182702170a2b6b286b376a875a174748386737063a571a6517651725184318031652182702170a17471837063815376517251)) = box6980_12_gram30_run0 := by decide +kernel

private def box6980_12_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram30_run0.bind (run row6980Orientation.signs 8 0xa870b286a086b562b06232516521a870827021704230b286a072a0713261a651725182702170a2b6b286b376a875a174748386737063a571a65176517251843180316521))).map Grid.toRows)
private def box6980_12_gram30_run8 : Option (Grid 12) := box6980_12_gram30_run8Rows.map Grid.ofRows
private theorem box6980_12_gram30_run8_eq : (box6980_12_gram30_run0.bind (run row6980Orientation.signs 8 0xa870b286a086b562b06232516521a870827021704230b286a072a0713261a651725182702170a2b6b286b376a875a174748386737063a571a65176517251843180316521)) = box6980_12_gram30_run8 := by decide +kernel

private def box6980_12_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram30_run8.bind (run row6980Orientation.signs 8 0xa870b286a086b562b06232516521a870827021704230b286a072a0713261a651725182702170a2b6b286b376a875a17474838673))).map Grid.toRows)
private def box6980_12_gram30_run16 : Option (Grid 12) := box6980_12_gram30_run16Rows.map Grid.ofRows
private theorem box6980_12_gram30_run16_eq : (box6980_12_gram30_run8.bind (run row6980Orientation.signs 8 0xa870b286a086b562b06232516521a870827021704230b286a072a0713261a651725182702170a2b6b286b376a875a17474838673)) = box6980_12_gram30_run16 := by decide +kernel

private def box6980_12_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram30_run16.bind (run row6980Orientation.signs 8 0xa870b286a086b562b06232516521a870827021704230b286a072a0713261a65172518270))).map Grid.toRows)
private def box6980_12_gram30_run24 : Option (Grid 12) := box6980_12_gram30_run24Rows.map Grid.ofRows
private theorem box6980_12_gram30_run24_eq : (box6980_12_gram30_run16.bind (run row6980Orientation.signs 8 0xa870b286a086b562b06232516521a870827021704230b286a072a0713261a65172518270)) = box6980_12_gram30_run24 := by decide +kernel

private def box6980_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram30_run24.bind (run row6980Orientation.signs 8 0xa870b286a086b562b06232516521a87082702170))).map Grid.toRows)
private def box6980_12_gram30_run32 : Option (Grid 12) := box6980_12_gram30_run32Rows.map Grid.ofRows
private theorem box6980_12_gram30_run32_eq : (box6980_12_gram30_run24.bind (run row6980Orientation.signs 8 0xa870b286a086b562b06232516521a87082702170)) = box6980_12_gram30_run32 := by decide +kernel

private def box6980_12_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram30_run32.bind (run row6980Orientation.signs 2 0xa870b286))).map Grid.toRows)
private def box6980_12_gram30_run40 : Option (Grid 12) := box6980_12_gram30_run40Rows.map Grid.ofRows
private theorem box6980_12_gram30_run40_eq : (box6980_12_gram30_run32.bind (run row6980Orientation.signs 2 0xa870b286)) = box6980_12_gram30_run40 := by decide +kernel

private theorem box6980_12_gram30_run : box6980_12_gram29_left.bind (run row6980Orientation.signs 42 0xa870b286a086b562b06232516521a870827021704230b286a072a0713261a651725182702170a2b6b286b376a875a174748386737063a571a6517651725184318031652182702170a17471837063815376517251) = box6980_12_gram30_run40 :=
  run_from_eq row6980Orientation.signs 8 34 0xa870b286a086b562b06232516521a870827021704230b286a072a0713261a651725182702170a2b6b286b376a875a174748386737063a571a6517651725184318031652182702170a17471837063815376517251 box6980_12_gram30_run0_eq (run_from_eq row6980Orientation.signs 8 26 0xa870b286a086b562b06232516521a870827021704230b286a072a0713261a651725182702170a2b6b286b376a875a174748386737063a571a65176517251843180316521 box6980_12_gram30_run8_eq (run_from_eq row6980Orientation.signs 8 18 0xa870b286a086b562b06232516521a870827021704230b286a072a0713261a651725182702170a2b6b286b376a875a17474838673 box6980_12_gram30_run16_eq (run_from_eq row6980Orientation.signs 8 10 0xa870b286a086b562b06232516521a870827021704230b286a072a0713261a65172518270 box6980_12_gram30_run24_eq (run_from_eq row6980Orientation.signs 8 2 0xa870b286a086b562b06232516521a87082702170 box6980_12_gram30_run32_eq (box6980_12_gram30_run40_eq)))))

private def box6980_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram30_run40 0 0 3 4 (37497335074411) false).map Grid.toRows)
private def box6980_12_gram30_left : Option (Grid 12) := box6980_12_gram30_leftRows.map Grid.ofRows
private theorem box6980_12_gram30_left_eq : splitChild? row6980Orientation.signs box6980_12_gram30_run40 0 0 3 4 (37497335074411) false = box6980_12_gram30_left := by decide +kernel

private def box6980_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram30_run40 0 0 3 4 (37497335074411) true).map Grid.toRows)
private def box6980_12_gram30_right : Option (Grid 12) := box6980_12_gram30_rightRows.map Grid.ofRows
private theorem box6980_12_gram30_right_eq : splitChild? row6980Orientation.signs box6980_12_gram30_run40 0 0 3 4 (37497335074411) true = box6980_12_gram30_right := by decide +kernel

private def box6980_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram30_left.bind (run row6980Orientation.signs 8 0xa24142a7a2b6a1b6b1a4a154a172b162b2a1a5715471a271a651b45174a0a2b6a086b165b1a4a1745473b432b5a1a65174a0a87042a7a2b6a086b1a4b162a671a571a071a1747483b143b4324251743154314031))).map Grid.toRows)
private def box6980_12_gram31_run0 : Option (Grid 12) := box6980_12_gram31_run0Rows.map Grid.ofRows
private theorem box6980_12_gram31_run0_eq : (box6980_12_gram30_left.bind (run row6980Orientation.signs 8 0xa24142a7a2b6a1b6b1a4a154a172b162b2a1a5715471a271a651b45174a0a2b6a086b165b1a4a1745473b432b5a1a65174a0a87042a7a2b6a086b1a4b162a671a571a071a1747483b143b4324251743154314031)) = box6980_12_gram31_run0 := by decide +kernel

private def box6980_12_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram31_run0.bind (run row6980Orientation.signs 8 0xa24142a7a2b6a1b6b1a4a154a172b162b2a1a5715471a271a651b45174a0a2b6a086b165b1a4a1745473b432b5a1a65174a0a87042a7a2b6a086b1a4b162a671a571a071))).map Grid.toRows)
private def box6980_12_gram31_run8 : Option (Grid 12) := box6980_12_gram31_run8Rows.map Grid.ofRows
private theorem box6980_12_gram31_run8_eq : (box6980_12_gram31_run0.bind (run row6980Orientation.signs 8 0xa24142a7a2b6a1b6b1a4a154a172b162b2a1a5715471a271a651b45174a0a2b6a086b165b1a4a1745473b432b5a1a65174a0a87042a7a2b6a086b1a4b162a671a571a071)) = box6980_12_gram31_run8 := by decide +kernel

private def box6980_12_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram31_run8.bind (run row6980Orientation.signs 8 0xa24142a7a2b6a1b6b1a4a154a172b162b2a1a5715471a271a651b45174a0a2b6a086b165b1a4a1745473b432b5a1a65174a0a870))).map Grid.toRows)
private def box6980_12_gram31_run16 : Option (Grid 12) := box6980_12_gram31_run16Rows.map Grid.ofRows
private theorem box6980_12_gram31_run16_eq : (box6980_12_gram31_run8.bind (run row6980Orientation.signs 8 0xa24142a7a2b6a1b6b1a4a154a172b162b2a1a5715471a271a651b45174a0a2b6a086b165b1a4a1745473b432b5a1a65174a0a870)) = box6980_12_gram31_run16 := by decide +kernel

private def box6980_12_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram31_run16.bind (run row6980Orientation.signs 8 0xa24142a7a2b6a1b6b1a4a154a172b162b2a1a5715471a271a651b45174a0a2b6a086b165))).map Grid.toRows)
private def box6980_12_gram31_run24 : Option (Grid 12) := box6980_12_gram31_run24Rows.map Grid.ofRows
private theorem box6980_12_gram31_run24_eq : (box6980_12_gram31_run16.bind (run row6980Orientation.signs 8 0xa24142a7a2b6a1b6b1a4a154a172b162b2a1a5715471a271a651b45174a0a2b6a086b165)) = box6980_12_gram31_run24 := by decide +kernel

private def box6980_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram31_run24.bind (run row6980Orientation.signs 8 0xa24142a7a2b6a1b6b1a4a154a172b162b2a1a571))).map Grid.toRows)
private def box6980_12_gram31_run32 : Option (Grid 12) := box6980_12_gram31_run32Rows.map Grid.ofRows
private theorem box6980_12_gram31_run32_eq : (box6980_12_gram31_run24.bind (run row6980Orientation.signs 8 0xa24142a7a2b6a1b6b1a4a154a172b162b2a1a571)) = box6980_12_gram31_run32 := by decide +kernel

private def box6980_12_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram31_run32.bind (run row6980Orientation.signs 2 0xa24142a7))).map Grid.toRows)
private def box6980_12_gram31_run40 : Option (Grid 12) := box6980_12_gram31_run40Rows.map Grid.ofRows
private theorem box6980_12_gram31_run40_eq : (box6980_12_gram31_run32.bind (run row6980Orientation.signs 2 0xa24142a7)) = box6980_12_gram31_run40 := by decide +kernel

private theorem box6980_12_gram31_run : box6980_12_gram30_left.bind (run row6980Orientation.signs 42 0xa24142a7a2b6a1b6b1a4a154a172b162b2a1a5715471a271a651b45174a0a2b6a086b165b1a4a1745473b432b5a1a65174a0a87042a7a2b6a086b1a4b162a671a571a071a1747483b143b4324251743154314031) = box6980_12_gram31_run40 :=
  run_from_eq row6980Orientation.signs 8 34 0xa24142a7a2b6a1b6b1a4a154a172b162b2a1a5715471a271a651b45174a0a2b6a086b165b1a4a1745473b432b5a1a65174a0a87042a7a2b6a086b1a4b162a671a571a071a1747483b143b4324251743154314031 box6980_12_gram31_run0_eq (run_from_eq row6980Orientation.signs 8 26 0xa24142a7a2b6a1b6b1a4a154a172b162b2a1a5715471a271a651b45174a0a2b6a086b165b1a4a1745473b432b5a1a65174a0a87042a7a2b6a086b1a4b162a671a571a071 box6980_12_gram31_run8_eq (run_from_eq row6980Orientation.signs 8 18 0xa24142a7a2b6a1b6b1a4a154a172b162b2a1a5715471a271a651b45174a0a2b6a086b165b1a4a1745473b432b5a1a65174a0a870 box6980_12_gram31_run16_eq (run_from_eq row6980Orientation.signs 8 10 0xa24142a7a2b6a1b6b1a4a154a172b162b2a1a5715471a271a651b45174a0a2b6a086b165 box6980_12_gram31_run24_eq (run_from_eq row6980Orientation.signs 8 2 0xa24142a7a2b6a1b6b1a4a154a172b162b2a1a571 box6980_12_gram31_run32_eq (box6980_12_gram31_run40_eq)))))

def box6980_12_gram31 : Tree 12 := .close 42 0xa24142a7a2b6a1b6b1a4a154a172b162b2a1a5715471a271a651b45174a0a2b6a086b165b1a4a1745473b432b5a1a65174a0a87042a7a2b6a086b1a4b162a671a571a071a1747483b143b4324251743154314031
private theorem box6980_12_gram31_checked : box6980_12_gram31.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box6980_12_gram31_run (by decide +kernel)

private def box6980_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram30_right.bind (run row6980Orientation.signs 8 0x64b99685954364515431b4705486938474836451843140315421))).map Grid.toRows)
private def box6980_12_gram32_run0 : Option (Grid 12) := box6980_12_gram32_run0Rows.map Grid.ofRows
private theorem box6980_12_gram32_run0_eq : (box6980_12_gram30_right.bind (run row6980Orientation.signs 8 0x64b99685954364515431b4705486938474836451843140315421)) = box6980_12_gram32_run0 := by decide +kernel

private def box6980_12_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram32_run0.bind (run row6980Orientation.signs 5 0x64b99685954364515431))).map Grid.toRows)
private def box6980_12_gram32_run8 : Option (Grid 12) := box6980_12_gram32_run8Rows.map Grid.ofRows
private theorem box6980_12_gram32_run8_eq : (box6980_12_gram32_run0.bind (run row6980Orientation.signs 5 0x64b99685954364515431)) = box6980_12_gram32_run8 := by decide +kernel

private theorem box6980_12_gram32_run : box6980_12_gram30_right.bind (run row6980Orientation.signs 13 0x64b99685954364515431b4705486938474836451843140315421) = box6980_12_gram32_run8 :=
  run_from_eq row6980Orientation.signs 8 5 0x64b99685954364515431b4705486938474836451843140315421 box6980_12_gram32_run0_eq (box6980_12_gram32_run8_eq)

def box6980_12_gram32 : Tree 12 := .close 13 0x64b99685954364515431b4705486938474836451843140315421
private theorem box6980_12_gram32_checked : box6980_12_gram32.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box6980_12_gram32_run (by decide +kernel)

def box6980_12_gram30 : Tree 12 := .split 42 0xa870b286a086b562b06232516521a870827021704230b286a072a0713261a651725182702170a2b6b286b376a875a174748386737063a571a6517651725184318031652182702170a17471837063815376517251 3 4 (37497335074411) box6980_12_gram31 box6980_12_gram32
private theorem box6980_12_gram30_checked : box6980_12_gram30.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box6980_12_gram30_run box6980_12_gram30_left_eq box6980_12_gram30_right_eq box6980_12_gram31_checked box6980_12_gram32_checked

private def box6980_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram29_right.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461a651a870a086a176b165a174867371637063b562a571a071a651765164517251652174215421a87021704230a174a87371637063a372a072a571a271a07132617651725160312170a2b6a376a17471636153b152a65176517251543150316521))).map Grid.toRows)
private def box6980_12_gram33_run0 : Option (Grid 12) := box6980_12_gram33_run0Rows.map Grid.ofRows
private theorem box6980_12_gram33_run0_eq : (box6980_12_gram29_right.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461a651a870a086a176b165a174867371637063b562a571a071a651765164517251652174215421a87021704230a174a87371637063a372a072a571a271a07132617651725160312170a2b6a376a17471636153b152a65176517251543150316521)) = box6980_12_gram33_run0 := by decide +kernel

private def box6980_12_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_run0.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461a651a870a086a176b165a174867371637063b562a571a071a651765164517251652174215421a87021704230a174a87371637063a372a072a571a271a07132617651725160312170a2b6a376a1747163))).map Grid.toRows)
private def box6980_12_gram33_run8 : Option (Grid 12) := box6980_12_gram33_run8Rows.map Grid.ofRows
private theorem box6980_12_gram33_run8_eq : (box6980_12_gram33_run0.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461a651a870a086a176b165a174867371637063b562a571a071a651765164517251652174215421a87021704230a174a87371637063a372a072a571a271a07132617651725160312170a2b6a376a1747163)) = box6980_12_gram33_run8 := by decide +kernel

private def box6980_12_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_run8.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461a651a870a086a176b165a174867371637063b562a571a071a651765164517251652174215421a87021704230a174a87371637063a372a072a571a271a0713261))).map Grid.toRows)
private def box6980_12_gram33_run16 : Option (Grid 12) := box6980_12_gram33_run16Rows.map Grid.ofRows
private theorem box6980_12_gram33_run16_eq : (box6980_12_gram33_run8.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461a651a870a086a176b165a174867371637063b562a571a071a651765164517251652174215421a87021704230a174a87371637063a372a072a571a271a0713261)) = box6980_12_gram33_run16 := by decide +kernel

private def box6980_12_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_run16.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461a651a870a086a176b165a174867371637063b562a571a071a651765164517251652174215421a87021704230a174a873))).map Grid.toRows)
private def box6980_12_gram33_run24 : Option (Grid 12) := box6980_12_gram33_run24Rows.map Grid.ofRows
private theorem box6980_12_gram33_run24_eq : (box6980_12_gram33_run16.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461a651a870a086a176b165a174867371637063b562a571a071a651765164517251652174215421a87021704230a174a873)) = box6980_12_gram33_run24 := by decide +kernel

private def box6980_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_run24.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461a651a870a086a176b165a174867371637063b562a571a071a651765164517251))).map Grid.toRows)
private def box6980_12_gram33_run32 : Option (Grid 12) := box6980_12_gram33_run32Rows.map Grid.ofRows
private theorem box6980_12_gram33_run32_eq : (box6980_12_gram33_run24.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461a651a870a086a176b165a174867371637063b562a571a071a651765164517251)) = box6980_12_gram33_run32 := by decide +kernel

private def box6980_12_gram33_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_run32.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461a651a870a086a176b165a17486737163))).map Grid.toRows)
private def box6980_12_gram33_run40 : Option (Grid 12) := box6980_12_gram33_run40Rows.map Grid.ofRows
private theorem box6980_12_gram33_run40_eq : (box6980_12_gram33_run32.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461a651a870a086a176b165a17486737163)) = box6980_12_gram33_run40 := by decide +kernel

private def box6980_12_gram33_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_run40.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461))).map Grid.toRows)
private def box6980_12_gram33_run48 : Option (Grid 12) := box6980_12_gram33_run48Rows.map Grid.ofRows
private theorem box6980_12_gram33_run48_eq : (box6980_12_gram33_run40.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461)) = box6980_12_gram33_run48 := by decide +kernel

private def box6980_12_gram33_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_run48.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a6517251425132516521))).map Grid.toRows)
private def box6980_12_gram33_run56 : Option (Grid 12) := box6980_12_gram33_run56Rows.map Grid.ofRows
private theorem box6980_12_gram33_run56_eq : (box6980_12_gram33_run48.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a6517251425132516521)) = box6980_12_gram33_run56 := by decide +kernel

private def box6980_12_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_run56.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376))).map Grid.toRows)
private def box6980_12_gram33_run64 : Option (Grid 12) := box6980_12_gram33_run64Rows.map Grid.ofRows
private theorem box6980_12_gram33_run64_eq : (box6980_12_gram33_run56.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376)) = box6980_12_gram33_run64 := by decide +kernel

private def box6980_12_gram33_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_run64.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a6517651))).map Grid.toRows)
private def box6980_12_gram33_run72 : Option (Grid 12) := box6980_12_gram33_run72Rows.map Grid.ofRows
private theorem box6980_12_gram33_run72_eq : (box6980_12_gram33_run64.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a6517651)) = box6980_12_gram33_run72 := by decide +kernel

private def box6980_12_gram33_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_run72.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063))).map Grid.toRows)
private def box6980_12_gram33_run80 : Option (Grid 12) := box6980_12_gram33_run80Rows.map Grid.ofRows
private theorem box6980_12_gram33_run80_eq : (box6980_12_gram33_run72.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063)) = box6980_12_gram33_run80 := by decide +kernel

private def box6980_12_gram33_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_run80.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286))).map Grid.toRows)
private def box6980_12_gram33_run88 : Option (Grid 12) := box6980_12_gram33_run88Rows.map Grid.ofRows
private theorem box6980_12_gram33_run88_eq : (box6980_12_gram33_run80.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286)) = box6980_12_gram33_run88 := by decide +kernel

private def box6980_12_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_run88.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a651))).map Grid.toRows)
private def box6980_12_gram33_run96 : Option (Grid 12) := box6980_12_gram33_run96Rows.map Grid.ofRows
private theorem box6980_12_gram33_run96_eq : (box6980_12_gram33_run88.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a651)) = box6980_12_gram33_run96 := by decide +kernel

private def box6980_12_gram33_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_run96.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174))).map Grid.toRows)
private def box6980_12_gram33_run104 : Option (Grid 12) := box6980_12_gram33_run104Rows.map Grid.ofRows
private theorem box6980_12_gram33_run104_eq : (box6980_12_gram33_run96.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174)) = box6980_12_gram33_run104 := by decide +kernel

private def box6980_12_gram33_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_run104.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a8708270))).map Grid.toRows)
private def box6980_12_gram33_run112 : Option (Grid 12) := box6980_12_gram33_run112Rows.map Grid.ofRows
private theorem box6980_12_gram33_run112_eq : (box6980_12_gram33_run104.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a8708270)) = box6980_12_gram33_run112 := by decide +kernel

private def box6980_12_gram33_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_run112.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651))).map Grid.toRows)
private def box6980_12_gram33_run120 : Option (Grid 12) := box6980_12_gram33_run120Rows.map Grid.ofRows
private theorem box6980_12_gram33_run120_eq : (box6980_12_gram33_run112.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651)) = box6980_12_gram33_run120 := by decide +kernel

private def box6980_12_gram33_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_run120.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4))).map Grid.toRows)
private def box6980_12_gram33_run128 : Option (Grid 12) := box6980_12_gram33_run128Rows.map Grid.ofRows
private theorem box6980_12_gram33_run128_eq : (box6980_12_gram33_run120.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4)) = box6980_12_gram33_run128 := by decide +kernel

private def box6980_12_gram33_run136Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_run128.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651))).map Grid.toRows)
private def box6980_12_gram33_run136 : Option (Grid 12) := box6980_12_gram33_run136Rows.map Grid.ofRows
private theorem box6980_12_gram33_run136_eq : (box6980_12_gram33_run128.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651)) = box6980_12_gram33_run136 := by decide +kernel

private def box6980_12_gram33_run144Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_run136.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165))).map Grid.toRows)
private def box6980_12_gram33_run144 : Option (Grid 12) := box6980_12_gram33_run144Rows.map Grid.ofRows
private theorem box6980_12_gram33_run144_eq : (box6980_12_gram33_run136.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165)) = box6980_12_gram33_run144 := by decide +kernel

private def box6980_12_gram33_run152Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_run144.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172))).map Grid.toRows)
private def box6980_12_gram33_run152 : Option (Grid 12) := box6980_12_gram33_run152Rows.map Grid.ofRows
private theorem box6980_12_gram33_run152_eq : (box6980_12_gram33_run144.bind (run row6980Orientation.signs 8 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172)) = box6980_12_gram33_run152 := by decide +kernel

private def box6980_12_gram33_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_run152.bind (run row6980Orientation.signs 4 0x64baa2b6b430b365))).map Grid.toRows)
private def box6980_12_gram33_run160 : Option (Grid 12) := box6980_12_gram33_run160Rows.map Grid.ofRows
private theorem box6980_12_gram33_run160_eq : (box6980_12_gram33_run152.bind (run row6980Orientation.signs 4 0x64baa2b6b430b365)) = box6980_12_gram33_run160 := by decide +kernel

private theorem box6980_12_gram33_run : box6980_12_gram29_right.bind (run row6980Orientation.signs 164 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461a651a870a086a176b165a174867371637063b562a571a071a651765164517251652174215421a87021704230a174a87371637063a372a072a571a271a07132617651725160312170a2b6a376a17471636153b152a65176517251543150316521) = box6980_12_gram33_run160 :=
  run_from_eq row6980Orientation.signs 8 156 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461a651a870a086a176b165a174867371637063b562a571a071a651765164517251652174215421a87021704230a174a87371637063a372a072a571a271a07132617651725160312170a2b6a376a17471636153b152a65176517251543150316521 box6980_12_gram33_run0_eq (run_from_eq row6980Orientation.signs 8 148 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461a651a870a086a176b165a174867371637063b562a571a071a651765164517251652174215421a87021704230a174a87371637063a372a072a571a271a07132617651725160312170a2b6a376a1747163 box6980_12_gram33_run8_eq (run_from_eq row6980Orientation.signs 8 140 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461a651a870a086a176b165a174867371637063b562a571a071a651765164517251652174215421a87021704230a174a87371637063a372a072a571a271a0713261 box6980_12_gram33_run16_eq (run_from_eq row6980Orientation.signs 8 132 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461a651a870a086a176b165a174867371637063b562a571a071a651765164517251652174215421a87021704230a174a873 box6980_12_gram33_run24_eq (run_from_eq row6980Orientation.signs 8 124 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461a651a870a086a176b165a174867371637063b562a571a071a651765164517251 box6980_12_gram33_run32_eq (run_from_eq row6980Orientation.signs 8 116 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461a651a870a086a176b165a17486737163 box6980_12_gram33_run40_eq (run_from_eq row6980Orientation.signs 8 108 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461 box6980_12_gram33_run48_eq (run_from_eq row6980Orientation.signs 8 100 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a6517251425132516521 box6980_12_gram33_run56_eq (run_from_eq row6980Orientation.signs 8 92 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376 box6980_12_gram33_run64_eq (run_from_eq row6980Orientation.signs 8 84 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a6517651 box6980_12_gram33_run72_eq (run_from_eq row6980Orientation.signs 8 76 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063 box6980_12_gram33_run80_eq (run_from_eq row6980Orientation.signs 8 68 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286 box6980_12_gram33_run88_eq (run_from_eq row6980Orientation.signs 8 60 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a651 box6980_12_gram33_run96_eq (run_from_eq row6980Orientation.signs 8 52 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174 box6980_12_gram33_run104_eq (run_from_eq row6980Orientation.signs 8 44 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a8708270 box6980_12_gram33_run112_eq (run_from_eq row6980Orientation.signs 8 36 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651 box6980_12_gram33_run120_eq (run_from_eq row6980Orientation.signs 8 28 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4 box6980_12_gram33_run128_eq (run_from_eq row6980Orientation.signs 8 20 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651 box6980_12_gram33_run136_eq (run_from_eq row6980Orientation.signs 8 12 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165 box6980_12_gram33_run144_eq (run_from_eq row6980Orientation.signs 8 4 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172 box6980_12_gram33_run152_eq (box6980_12_gram33_run160_eq))))))))))))))))))))

private def box6980_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram33_run160 0 0 3 4 (37497335074411) false).map Grid.toRows)
private def box6980_12_gram33_left : Option (Grid 12) := box6980_12_gram33_leftRows.map Grid.ofRows
private theorem box6980_12_gram33_left_eq : splitChild? row6980Orientation.signs box6980_12_gram33_run160 0 0 3 4 (37497335074411) false = box6980_12_gram33_left := by decide +kernel

private def box6980_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram33_run160 0 0 3 4 (37497335074411) true).map Grid.toRows)
private def box6980_12_gram33_right : Option (Grid 12) := box6980_12_gram33_rightRows.map Grid.ofRows
private theorem box6980_12_gram33_right_eq : splitChild? row6980Orientation.signs box6980_12_gram33_run160 0 0 3 4 (37497335074411) true = box6980_12_gram33_right := by decide +kernel

private def box6980_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_left.bind (run row6980Orientation.signs 5 0x71a47483a17284618431))).map Grid.toRows)
private def box6980_12_gram34_run0 : Option (Grid 12) := box6980_12_gram34_run0Rows.map Grid.ofRows
private theorem box6980_12_gram34_run0_eq : (box6980_12_gram33_left.bind (run row6980Orientation.signs 5 0x71a47483a17284618431)) = box6980_12_gram34_run0 := by decide +kernel

private theorem box6980_12_gram34_run : box6980_12_gram33_left.bind (run row6980Orientation.signs 5 0x71a47483a17284618431) = box6980_12_gram34_run0 :=
  box6980_12_gram34_run0_eq

def box6980_12_gram34 : Tree 12 := .close 5 0x71a47483a17284618431
private theorem box6980_12_gram34_checked : box6980_12_gram34.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box6980_12_gram34_run (by decide +kernel)

private def box6980_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram33_right.bind (run row6980Orientation.signs 4 0x6541543154214230))).map Grid.toRows)
private def box6980_12_gram35_run0 : Option (Grid 12) := box6980_12_gram35_run0Rows.map Grid.ofRows
private theorem box6980_12_gram35_run0_eq : (box6980_12_gram33_right.bind (run row6980Orientation.signs 4 0x6541543154214230)) = box6980_12_gram35_run0 := by decide +kernel

private theorem box6980_12_gram35_run : box6980_12_gram33_right.bind (run row6980Orientation.signs 4 0x6541543154214230) = box6980_12_gram35_run0 :=
  box6980_12_gram35_run0_eq

def box6980_12_gram35 : Tree 12 := .close 4 0x6541543154214230
private theorem box6980_12_gram35_checked : box6980_12_gram35.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box6980_12_gram35_run (by decide +kernel)

def box6980_12_gram33 : Tree 12 := .split 164 0x64baa2b6b430b365b5a1a571a651b351b165b1a4a174a172b5a1a571b451b05174a0a2b6a086b165b1a4a174a172b062b5a1a571a071a651b45174a0a870a2b6b286a086b165b1a4a174a172b562b432b5a1a571a071a651b351725132516521542174a0a870827021704230a2b6b286a086b165b1a4a174a172b562b432b5a1a571a0713261a6517251652174a0a87082702170a2b6b286a086b376b165b1a4a174867371637063a172b562b432b5a1a571a071a651765174a0a87082704230a2b6b286a086b376b1a4a1743261a651725142513251652174a0a87082702170a086a571a071b461a651a870a086a176b165a174867371637063b562a571a071a651765164517251652174215421a87021704230a174a87371637063a372a072a571a271a07132617651725160312170a2b6a376a17471636153b152a65176517251543150316521 3 4 (37497335074411) box6980_12_gram34 box6980_12_gram35
private theorem box6980_12_gram33_checked : box6980_12_gram33.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box6980_12_gram33_run box6980_12_gram33_left_eq box6980_12_gram33_right_eq box6980_12_gram34_checked box6980_12_gram35_checked

def box6980_12_gram29 : Tree 12 := .split 18 0xa270a571a071a174748372518431743180312170b5867183716370638753765381536153 1 5 (-21925974751056) box6980_12_gram30 box6980_12_gram33
private theorem box6980_12_gram29_checked : box6980_12_gram29.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box6980_12_gram29_run box6980_12_gram29_left_eq box6980_12_gram29_right_eq box6980_12_gram30_checked box6980_12_gram33_checked

private def box6980_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram28_right.bind (run row6980Orientation.signs 8 0xb286a0718270b586a1747063875376538153))).map Grid.toRows)
private def box6980_12_gram36_run0 : Option (Grid 12) := box6980_12_gram36_run0Rows.map Grid.ofRows
private theorem box6980_12_gram36_run0_eq : (box6980_12_gram28_right.bind (run row6980Orientation.signs 8 0xb286a0718270b586a1747063875376538153)) = box6980_12_gram36_run0 := by decide +kernel

private def box6980_12_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram36_run0.bind (run row6980Orientation.signs 1 0xb286))).map Grid.toRows)
private def box6980_12_gram36_run8 : Option (Grid 12) := box6980_12_gram36_run8Rows.map Grid.ofRows
private theorem box6980_12_gram36_run8_eq : (box6980_12_gram36_run0.bind (run row6980Orientation.signs 1 0xb286)) = box6980_12_gram36_run8 := by decide +kernel

private theorem box6980_12_gram36_run : box6980_12_gram28_right.bind (run row6980Orientation.signs 9 0xb286a0718270b586a1747063875376538153) = box6980_12_gram36_run8 :=
  run_from_eq row6980Orientation.signs 8 1 0xb286a0718270b586a1747063875376538153 box6980_12_gram36_run0_eq (box6980_12_gram36_run8_eq)

private def box6980_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram36_run8 0 0 1 5 (-21925974751056) false).map Grid.toRows)
private def box6980_12_gram36_left : Option (Grid 12) := box6980_12_gram36_leftRows.map Grid.ofRows
private theorem box6980_12_gram36_left_eq : splitChild? row6980Orientation.signs box6980_12_gram36_run8 0 0 1 5 (-21925974751056) false = box6980_12_gram36_left := by decide +kernel

private def box6980_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram36_run8 0 0 1 5 (-21925974751056) true).map Grid.toRows)
private def box6980_12_gram36_right : Option (Grid 12) := box6980_12_gram36_rightRows.map Grid.ofRows
private theorem box6980_12_gram36_right_eq : splitChild? row6980Orientation.signs box6980_12_gram36_run8 0 0 1 5 (-21925974751056) true = box6980_12_gram36_right := by decide +kernel

private def box6980_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram36_left.bind (run row6980Orientation.signs 8 0x82659143b062725132516521217072512170725181537153))).map Grid.toRows)
private def box6980_12_gram37_run0 : Option (Grid 12) := box6980_12_gram37_run0Rows.map Grid.ofRows
private theorem box6980_12_gram37_run0_eq : (box6980_12_gram36_left.bind (run row6980Orientation.signs 8 0x82659143b062725132516521217072512170725181537153)) = box6980_12_gram37_run0 := by decide +kernel

private def box6980_12_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram37_run0.bind (run row6980Orientation.signs 4 0x82659143b0627251))).map Grid.toRows)
private def box6980_12_gram37_run8 : Option (Grid 12) := box6980_12_gram37_run8Rows.map Grid.ofRows
private theorem box6980_12_gram37_run8_eq : (box6980_12_gram37_run0.bind (run row6980Orientation.signs 4 0x82659143b0627251)) = box6980_12_gram37_run8 := by decide +kernel

private theorem box6980_12_gram37_run : box6980_12_gram36_left.bind (run row6980Orientation.signs 12 0x82659143b062725132516521217072512170725181537153) = box6980_12_gram37_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0x82659143b062725132516521217072512170725181537153 box6980_12_gram37_run0_eq (box6980_12_gram37_run8_eq)

private def box6980_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram37_run8 0 0 3 4 (37497335074411) false).map Grid.toRows)
private def box6980_12_gram37_left : Option (Grid 12) := box6980_12_gram37_leftRows.map Grid.ofRows
private theorem box6980_12_gram37_left_eq : splitChild? row6980Orientation.signs box6980_12_gram37_run8 0 0 3 4 (37497335074411) false = box6980_12_gram37_left := by decide +kernel

private def box6980_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram37_run8 0 0 3 4 (37497335074411) true).map Grid.toRows)
private def box6980_12_gram37_right : Option (Grid 12) := box6980_12_gram37_rightRows.map Grid.ofRows
private theorem box6980_12_gram37_right_eq : splitChild? row6980Orientation.signs box6980_12_gram37_run8 0 0 3 4 (37497335074411) true = box6980_12_gram37_right := by decide +kernel

private def box6980_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram37_left.bind (run row6980Orientation.signs 8 0xa270a571542164304230a17474838431743154314031))).map Grid.toRows)
private def box6980_12_gram38_run0 : Option (Grid 12) := box6980_12_gram38_run0Rows.map Grid.ofRows
private theorem box6980_12_gram38_run0_eq : (box6980_12_gram37_left.bind (run row6980Orientation.signs 8 0xa270a571542164304230a17474838431743154314031)) = box6980_12_gram38_run0 := by decide +kernel

private def box6980_12_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram38_run0.bind (run row6980Orientation.signs 3 0xa270a5715421))).map Grid.toRows)
private def box6980_12_gram38_run8 : Option (Grid 12) := box6980_12_gram38_run8Rows.map Grid.ofRows
private theorem box6980_12_gram38_run8_eq : (box6980_12_gram38_run0.bind (run row6980Orientation.signs 3 0xa270a5715421)) = box6980_12_gram38_run8 := by decide +kernel

private theorem box6980_12_gram38_run : box6980_12_gram37_left.bind (run row6980Orientation.signs 11 0xa270a571542164304230a17474838431743154314031) = box6980_12_gram38_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0xa270a571542164304230a17474838431743154314031 box6980_12_gram38_run0_eq (box6980_12_gram38_run8_eq)

private def box6980_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram38_run8 0 0 3 5 (-84119406288863) false).map Grid.toRows)
private def box6980_12_gram38_left : Option (Grid 12) := box6980_12_gram38_leftRows.map Grid.ofRows
private theorem box6980_12_gram38_left_eq : splitChild? row6980Orientation.signs box6980_12_gram38_run8 0 0 3 5 (-84119406288863) false = box6980_12_gram38_left := by decide +kernel

private def box6980_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram38_run8 0 0 3 5 (-84119406288863) true).map Grid.toRows)
private def box6980_12_gram38_right : Option (Grid 12) := box6980_12_gram38_rightRows.map Grid.ofRows
private theorem box6980_12_gram38_right_eq : splitChild? row6980Orientation.signs box6980_12_gram38_run8 0 0 3 5 (-84119406288863) true = box6980_12_gram38_right := by decide +kernel

private def box6980_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram38_left.bind (run row6980Orientation.signs 8 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6b286a086a876a176b365b165b1a4a1747483a8737653b143a372b562b432a671a571a271a071a651a2517251425132518431743180316521a87082702170b586b286b376a376a174748371836083867370638753765374538153715361535431))).map Grid.toRows)
private def box6980_12_gram39_run0 : Option (Grid 12) := box6980_12_gram39_run0Rows.map Grid.ofRows
private theorem box6980_12_gram39_run0_eq : (box6980_12_gram38_left.bind (run row6980Orientation.signs 8 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6b286a086a876a176b365b165b1a4a1747483a8737653b143a372b562b432a671a571a271a071a651a2517251425132518431743180316521a87082702170b586b286b376a376a174748371836083867370638753765374538153715361535431)) = box6980_12_gram39_run0 := by decide +kernel

private def box6980_12_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram39_run0.bind (run row6980Orientation.signs 8 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6b286a086a876a176b365b165b1a4a1747483a8737653b143a372b562b432a671a571a271a071a651a2517251425132518431743180316521a87082702170b586b286b376a376a1747483718360838673))).map Grid.toRows)
private def box6980_12_gram39_run8 : Option (Grid 12) := box6980_12_gram39_run8Rows.map Grid.ofRows
private theorem box6980_12_gram39_run8_eq : (box6980_12_gram39_run0.bind (run row6980Orientation.signs 8 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6b286a086a876a176b365b165b1a4a1747483a8737653b143a372b562b432a671a571a271a071a651a2517251425132518431743180316521a87082702170b586b286b376a376a1747483718360838673)) = box6980_12_gram39_run8 := by decide +kernel

private def box6980_12_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram39_run8.bind (run row6980Orientation.signs 8 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6b286a086a876a176b365b165b1a4a1747483a8737653b143a372b562b432a671a571a271a071a651a2517251425132518431743180316521a87082702170b586))).map Grid.toRows)
private def box6980_12_gram39_run16 : Option (Grid 12) := box6980_12_gram39_run16Rows.map Grid.ofRows
private theorem box6980_12_gram39_run16_eq : (box6980_12_gram39_run8.bind (run row6980Orientation.signs 8 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6b286a086a876a176b365b165b1a4a1747483a8737653b143a372b562b432a671a571a271a071a651a2517251425132518431743180316521a87082702170b586)) = box6980_12_gram39_run16 := by decide +kernel

private def box6980_12_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram39_run16.bind (run row6980Orientation.signs 8 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6b286a086a876a176b365b165b1a4a1747483a8737653b143a372b562b432a671a571a271a071a651a251725142513251))).map Grid.toRows)
private def box6980_12_gram39_run24 : Option (Grid 12) := box6980_12_gram39_run24Rows.map Grid.ofRows
private theorem box6980_12_gram39_run24_eq : (box6980_12_gram39_run16.bind (run row6980Orientation.signs 8 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6b286a086a876a176b365b165b1a4a1747483a8737653b143a372b562b432a671a571a271a071a651a251725142513251)) = box6980_12_gram39_run24 := by decide +kernel

private def box6980_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram39_run24.bind (run row6980Orientation.signs 8 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6b286a086a876a176b365b165b1a4a1747483a8737653b143a372b562b432a671))).map Grid.toRows)
private def box6980_12_gram39_run32 : Option (Grid 12) := box6980_12_gram39_run32Rows.map Grid.ofRows
private theorem box6980_12_gram39_run32_eq : (box6980_12_gram39_run24.bind (run row6980Orientation.signs 8 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6b286a086a876a176b365b165b1a4a1747483a8737653b143a372b562b432a671)) = box6980_12_gram39_run32 := by decide +kernel

private def box6980_12_gram39_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram39_run32.bind (run row6980Orientation.signs 8 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6b286a086a876a176b365b165b1a4a174))).map Grid.toRows)
private def box6980_12_gram39_run40 : Option (Grid 12) := box6980_12_gram39_run40Rows.map Grid.ofRows
private theorem box6980_12_gram39_run40_eq : (box6980_12_gram39_run32.bind (run row6980Orientation.signs 8 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6b286a086a876a176b365b165b1a4a174)) = box6980_12_gram39_run40 := by decide +kernel

private def box6980_12_gram39_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram39_run40.bind (run row6980Orientation.signs 8 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6))).map Grid.toRows)
private def box6980_12_gram39_run48 : Option (Grid 12) := box6980_12_gram39_run48Rows.map Grid.ofRows
private theorem box6980_12_gram39_run48_eq : (box6980_12_gram39_run40.bind (run row6980Orientation.signs 8 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6)) = box6980_12_gram39_run48 := by decide +kernel

private def box6980_12_gram39_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram39_run48.bind (run row6980Orientation.signs 8 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1))).map Grid.toRows)
private def box6980_12_gram39_run56 : Option (Grid 12) := box6980_12_gram39_run56Rows.map Grid.ofRows
private theorem box6980_12_gram39_run56_eq : (box6980_12_gram39_run48.bind (run row6980Orientation.signs 8 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1)) = box6980_12_gram39_run56 := by decide +kernel

private def box6980_12_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram39_run56.bind (run row6980Orientation.signs 6 0x70627641742174a0217064ba))).map Grid.toRows)
private def box6980_12_gram39_run64 : Option (Grid 12) := box6980_12_gram39_run64Rows.map Grid.ofRows
private theorem box6980_12_gram39_run64_eq : (box6980_12_gram39_run56.bind (run row6980Orientation.signs 6 0x70627641742174a0217064ba)) = box6980_12_gram39_run64 := by decide +kernel

private theorem box6980_12_gram39_run : box6980_12_gram38_left.bind (run row6980Orientation.signs 70 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6b286a086a876a176b365b165b1a4a1747483a8737653b143a372b562b432a671a571a271a071a651a2517251425132518431743180316521a87082702170b586b286b376a376a174748371836083867370638753765374538153715361535431) = box6980_12_gram39_run64 :=
  run_from_eq row6980Orientation.signs 8 62 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6b286a086a876a176b365b165b1a4a1747483a8737653b143a372b562b432a671a571a271a071a651a2517251425132518431743180316521a87082702170b586b286b376a376a174748371836083867370638753765374538153715361535431 box6980_12_gram39_run0_eq (run_from_eq row6980Orientation.signs 8 54 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6b286a086a876a176b365b165b1a4a1747483a8737653b143a372b562b432a671a571a271a071a651a2517251425132518431743180316521a87082702170b586b286b376a376a1747483718360838673 box6980_12_gram39_run8_eq (run_from_eq row6980Orientation.signs 8 46 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6b286a086a876a176b365b165b1a4a1747483a8737653b143a372b562b432a671a571a271a071a651a2517251425132518431743180316521a87082702170b586 box6980_12_gram39_run16_eq (run_from_eq row6980Orientation.signs 8 38 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6b286a086a876a176b365b165b1a4a1747483a8737653b143a372b562b432a671a571a271a071a651a251725142513251 box6980_12_gram39_run24_eq (run_from_eq row6980Orientation.signs 8 30 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6b286a086a876a176b365b165b1a4a1747483a8737653b143a372b562b432a671 box6980_12_gram39_run32_eq (run_from_eq row6980Orientation.signs 8 22 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6b286a086a876a176b365b165b1a4a174 box6980_12_gram39_run40_eq (run_from_eq row6980Orientation.signs 8 14 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6 box6980_12_gram39_run48_eq (run_from_eq row6980Orientation.signs 8 6 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1 box6980_12_gram39_run56_eq (box6980_12_gram39_run64_eq))))))))

def box6980_12_gram39 : Tree 12 := .close 70 0x70627641742174a0217064ba42a7a2b6a086b476b24374a2b432b2a1a271a071a651a870423064ba42a7a2b6b286a086a876a176b365b165b1a4a1747483a8737653b143a372b562b432a671a571a271a071a651a2517251425132518431743180316521a87082702170b586b286b376a376a174748371836083867370638753765374538153715361535431
private theorem box6980_12_gram39_checked : box6980_12_gram39.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box6980_12_gram39_run (by decide +kernel)

private def box6980_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram38_right.bind (run row6980Orientation.signs 8 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562b432a571a071a65165215421a87021704230321064bab286a1747483a8736153a372b432a571a271a071a651a2517251425132518431743180316521827021704230b376a1747483718360838673706387537653815371536153605232515031))).map Grid.toRows)
private def box6980_12_gram40_run0 : Option (Grid 12) := box6980_12_gram40_run0Rows.map Grid.ofRows
private theorem box6980_12_gram40_run0_eq : (box6980_12_gram38_right.bind (run row6980Orientation.signs 8 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562b432a571a071a65165215421a87021704230321064bab286a1747483a8736153a372b432a571a271a071a651a2517251425132518431743180316521827021704230b376a1747483718360838673706387537653815371536153605232515031)) = box6980_12_gram40_run0 := by decide +kernel

private def box6980_12_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram40_run0.bind (run row6980Orientation.signs 8 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562b432a571a071a65165215421a87021704230321064bab286a1747483a8736153a372b432a571a271a071a651a2517251425132518431743180316521827021704230b376a17474837183608386737063))).map Grid.toRows)
private def box6980_12_gram40_run8 : Option (Grid 12) := box6980_12_gram40_run8Rows.map Grid.ofRows
private theorem box6980_12_gram40_run8_eq : (box6980_12_gram40_run0.bind (run row6980Orientation.signs 8 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562b432a571a071a65165215421a87021704230321064bab286a1747483a8736153a372b432a571a271a071a651a2517251425132518431743180316521827021704230b376a17474837183608386737063)) = box6980_12_gram40_run8 := by decide +kernel

private def box6980_12_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram40_run8.bind (run row6980Orientation.signs 8 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562b432a571a071a65165215421a87021704230321064bab286a1747483a8736153a372b432a571a271a071a651a251725142513251843174318031652182702170))).map Grid.toRows)
private def box6980_12_gram40_run16 : Option (Grid 12) := box6980_12_gram40_run16Rows.map Grid.ofRows
private theorem box6980_12_gram40_run16_eq : (box6980_12_gram40_run8.bind (run row6980Orientation.signs 8 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562b432a571a071a65165215421a87021704230321064bab286a1747483a8736153a372b432a571a271a071a651a251725142513251843174318031652182702170)) = box6980_12_gram40_run16 := by decide +kernel

private def box6980_12_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram40_run16.bind (run row6980Orientation.signs 8 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562b432a571a071a65165215421a87021704230321064bab286a1747483a8736153a372b432a571a271a071a651a2517251))).map Grid.toRows)
private def box6980_12_gram40_run24 : Option (Grid 12) := box6980_12_gram40_run24Rows.map Grid.ofRows
private theorem box6980_12_gram40_run24_eq : (box6980_12_gram40_run16.bind (run row6980Orientation.signs 8 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562b432a571a071a65165215421a87021704230321064bab286a1747483a8736153a372b432a571a271a071a651a2517251)) = box6980_12_gram40_run24 := by decide +kernel

private def box6980_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram40_run24.bind (run row6980Orientation.signs 8 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562b432a571a071a65165215421a87021704230321064bab286a1747483a8736153))).map Grid.toRows)
private def box6980_12_gram40_run32 : Option (Grid 12) := box6980_12_gram40_run32Rows.map Grid.ofRows
private theorem box6980_12_gram40_run32_eq : (box6980_12_gram40_run24.bind (run row6980Orientation.signs 8 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562b432a571a071a65165215421a87021704230321064bab286a1747483a8736153)) = box6980_12_gram40_run32 := by decide +kernel

private def box6980_12_gram40_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram40_run32.bind (run row6980Orientation.signs 8 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562b432a571a071a65165215421a8702170))).map Grid.toRows)
private def box6980_12_gram40_run40 : Option (Grid 12) := box6980_12_gram40_run40Rows.map Grid.ofRows
private theorem box6980_12_gram40_run40_eq : (box6980_12_gram40_run32.bind (run row6980Orientation.signs 8 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562b432a571a071a65165215421a8702170)) = box6980_12_gram40_run40 := by decide +kernel

private def box6980_12_gram40_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram40_run40.bind (run row6980Orientation.signs 8 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562))).map Grid.toRows)
private def box6980_12_gram40_run48 : Option (Grid 12) := box6980_12_gram40_run48Rows.map Grid.ofRows
private theorem box6980_12_gram40_run48_eq : (box6980_12_gram40_run40.bind (run row6980Orientation.signs 8 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562)) = box6980_12_gram40_run48 := by decide +kernel

private def box6980_12_gram40_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram40_run48.bind (run row6980Orientation.signs 8 0xa274a26474634263a6517251325174a0))).map Grid.toRows)
private def box6980_12_gram40_run56 : Option (Grid 12) := box6980_12_gram40_run56Rows.map Grid.ofRows
private theorem box6980_12_gram40_run56_eq : (box6980_12_gram40_run48.bind (run row6980Orientation.signs 8 0xa274a26474634263a6517251325174a0)) = box6980_12_gram40_run56 := by decide +kernel

private theorem box6980_12_gram40_run : box6980_12_gram38_right.bind (run row6980Orientation.signs 64 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562b432a571a071a65165215421a87021704230321064bab286a1747483a8736153a372b432a571a271a071a651a2517251425132518431743180316521827021704230b376a1747483718360838673706387537653815371536153605232515031) = box6980_12_gram40_run56 :=
  run_from_eq row6980Orientation.signs 8 56 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562b432a571a071a65165215421a87021704230321064bab286a1747483a8736153a372b432a571a271a071a651a2517251425132518431743180316521827021704230b376a1747483718360838673706387537653815371536153605232515031 box6980_12_gram40_run0_eq (run_from_eq row6980Orientation.signs 8 48 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562b432a571a071a65165215421a87021704230321064bab286a1747483a8736153a372b432a571a271a071a651a2517251425132518431743180316521827021704230b376a17474837183608386737063 box6980_12_gram40_run8_eq (run_from_eq row6980Orientation.signs 8 40 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562b432a571a071a65165215421a87021704230321064bab286a1747483a8736153a372b432a571a271a071a651a251725142513251843174318031652182702170 box6980_12_gram40_run16_eq (run_from_eq row6980Orientation.signs 8 32 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562b432a571a071a65165215421a87021704230321064bab286a1747483a8736153a372b432a571a271a071a651a2517251 box6980_12_gram40_run24_eq (run_from_eq row6980Orientation.signs 8 24 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562b432a571a071a65165215421a87021704230321064bab286a1747483a8736153 box6980_12_gram40_run32_eq (run_from_eq row6980Orientation.signs 8 16 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562b432a571a071a65165215421a8702170 box6980_12_gram40_run40_eq (run_from_eq row6980Orientation.signs 8 8 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562 box6980_12_gram40_run48_eq (box6980_12_gram40_run56_eq)))))))

def box6980_12_gram40 : Tree 12 := .close 64 0xa274a26474634263a6517251325174a064baa2b6a086b476b46576536453b562b432a571a071a65165215421a87021704230321064bab286a1747483a8736153a372b432a571a271a071a651a2517251425132518431743180316521827021704230b376a1747483718360838673706387537653815371536153605232515031
private theorem box6980_12_gram40_checked : box6980_12_gram40.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box6980_12_gram40_run (by decide +kernel)

def box6980_12_gram38 : Tree 12 := .split 11 0xa270a571542164304230a17474838431743154314031 3 5 (-84119406288863) box6980_12_gram39 box6980_12_gram40
private theorem box6980_12_gram38_checked : box6980_12_gram38.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box6980_12_gram38_run box6980_12_gram38_left_eq box6980_12_gram38_right_eq box6980_12_gram39_checked box6980_12_gram40_checked

private def box6980_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram37_right.bind (run row6980Orientation.signs 8 0x64b996859673954397426451b4704230549842989785928593847451954184315431403154214230))).map Grid.toRows)
private def box6980_12_gram41_run0 : Option (Grid 12) := box6980_12_gram41_run0Rows.map Grid.ofRows
private theorem box6980_12_gram41_run0_eq : (box6980_12_gram37_right.bind (run row6980Orientation.signs 8 0x64b996859673954397426451b4704230549842989785928593847451954184315431403154214230)) = box6980_12_gram41_run0 := by decide +kernel

private def box6980_12_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram41_run0.bind (run row6980Orientation.signs 8 0x64b996859673954397426451b47042305498429897859285))).map Grid.toRows)
private def box6980_12_gram41_run8 : Option (Grid 12) := box6980_12_gram41_run8Rows.map Grid.ofRows
private theorem box6980_12_gram41_run8_eq : (box6980_12_gram41_run0.bind (run row6980Orientation.signs 8 0x64b996859673954397426451b47042305498429897859285)) = box6980_12_gram41_run8 := by decide +kernel

private def box6980_12_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram41_run8.bind (run row6980Orientation.signs 4 0x64b9968596739543))).map Grid.toRows)
private def box6980_12_gram41_run16 : Option (Grid 12) := box6980_12_gram41_run16Rows.map Grid.ofRows
private theorem box6980_12_gram41_run16_eq : (box6980_12_gram41_run8.bind (run row6980Orientation.signs 4 0x64b9968596739543)) = box6980_12_gram41_run16 := by decide +kernel

private theorem box6980_12_gram41_run : box6980_12_gram37_right.bind (run row6980Orientation.signs 20 0x64b996859673954397426451b4704230549842989785928593847451954184315431403154214230) = box6980_12_gram41_run16 :=
  run_from_eq row6980Orientation.signs 8 12 0x64b996859673954397426451b4704230549842989785928593847451954184315431403154214230 box6980_12_gram41_run0_eq (run_from_eq row6980Orientation.signs 8 4 0x64b996859673954397426451b47042305498429897859285 box6980_12_gram41_run8_eq (box6980_12_gram41_run16_eq))

def box6980_12_gram41 : Tree 12 := .close 20 0x64b996859673954397426451b4704230549842989785928593847451954184315431403154214230
private theorem box6980_12_gram41_checked : box6980_12_gram41.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box6980_12_gram41_run (by decide +kernel)

def box6980_12_gram37 : Tree 12 := .split 12 0x82659143b062725132516521217072512170725181537153 3 4 (37497335074411) box6980_12_gram38 box6980_12_gram41
private theorem box6980_12_gram37_checked : box6980_12_gram37.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box6980_12_gram37_run box6980_12_gram37_left_eq box6980_12_gram37_right_eq box6980_12_gram38_checked box6980_12_gram41_checked

private def box6980_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram36_right.bind (run row6980Orientation.signs 8 0x3251b376b16576535072b562b06265212170b286b162b1527251a2708270217071536153725160515031))).map Grid.toRows)
private def box6980_12_gram42_run0 : Option (Grid 12) := box6980_12_gram42_run0Rows.map Grid.ofRows
private theorem box6980_12_gram42_run0_eq : (box6980_12_gram36_right.bind (run row6980Orientation.signs 8 0x3251b376b16576535072b562b06265212170b286b162b1527251a2708270217071536153725160515031)) = box6980_12_gram42_run0 := by decide +kernel

private def box6980_12_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram42_run0.bind (run row6980Orientation.signs 8 0x3251b376b16576535072b562b06265212170b286b162b1527251))).map Grid.toRows)
private def box6980_12_gram42_run8 : Option (Grid 12) := box6980_12_gram42_run8Rows.map Grid.ofRows
private theorem box6980_12_gram42_run8_eq : (box6980_12_gram42_run0.bind (run row6980Orientation.signs 8 0x3251b376b16576535072b562b06265212170b286b162b1527251)) = box6980_12_gram42_run8 := by decide +kernel

private def box6980_12_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram42_run8.bind (run row6980Orientation.signs 5 0x3251b376b16576535072))).map Grid.toRows)
private def box6980_12_gram42_run16 : Option (Grid 12) := box6980_12_gram42_run16Rows.map Grid.ofRows
private theorem box6980_12_gram42_run16_eq : (box6980_12_gram42_run8.bind (run row6980Orientation.signs 5 0x3251b376b16576535072)) = box6980_12_gram42_run16 := by decide +kernel

private theorem box6980_12_gram42_run : box6980_12_gram36_right.bind (run row6980Orientation.signs 21 0x3251b376b16576535072b562b06265212170b286b162b1527251a2708270217071536153725160515031) = box6980_12_gram42_run16 :=
  run_from_eq row6980Orientation.signs 8 13 0x3251b376b16576535072b562b06265212170b286b162b1527251a2708270217071536153725160515031 box6980_12_gram42_run0_eq (run_from_eq row6980Orientation.signs 8 5 0x3251b376b16576535072b562b06265212170b286b162b1527251 box6980_12_gram42_run8_eq (box6980_12_gram42_run16_eq))

private def box6980_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram42_run16 0 0 3 4 (37497335074411) false).map Grid.toRows)
private def box6980_12_gram42_left : Option (Grid 12) := box6980_12_gram42_leftRows.map Grid.ofRows
private theorem box6980_12_gram42_left_eq : splitChild? row6980Orientation.signs box6980_12_gram42_run16 0 0 3 4 (37497335074411) false = box6980_12_gram42_left := by decide +kernel

private def box6980_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram42_run16 0 0 3 4 (37497335074411) true).map Grid.toRows)
private def box6980_12_gram42_right : Option (Grid 12) := box6980_12_gram42_rightRows.map Grid.ofRows
private theorem box6980_12_gram42_right_eq : splitChild? row6980Orientation.signs box6980_12_gram42_run16 0 0 3 4 (37497335074411) true = box6980_12_gram42_right := by decide +kernel

private def box6980_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram42_left.bind (run row6980Orientation.signs 8 0xa571643042305410a174748342518431743154314031))).map Grid.toRows)
private def box6980_12_gram43_run0 : Option (Grid 12) := box6980_12_gram43_run0Rows.map Grid.ofRows
private theorem box6980_12_gram43_run0_eq : (box6980_12_gram42_left.bind (run row6980Orientation.signs 8 0xa571643042305410a174748342518431743154314031)) = box6980_12_gram43_run0 := by decide +kernel

private def box6980_12_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram43_run0.bind (run row6980Orientation.signs 3 0xa57164304230))).map Grid.toRows)
private def box6980_12_gram43_run8 : Option (Grid 12) := box6980_12_gram43_run8Rows.map Grid.ofRows
private theorem box6980_12_gram43_run8_eq : (box6980_12_gram43_run0.bind (run row6980Orientation.signs 3 0xa57164304230)) = box6980_12_gram43_run8 := by decide +kernel

private theorem box6980_12_gram43_run : box6980_12_gram42_left.bind (run row6980Orientation.signs 11 0xa571643042305410a174748342518431743154314031) = box6980_12_gram43_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0xa571643042305410a174748342518431743154314031 box6980_12_gram43_run0_eq (box6980_12_gram43_run8_eq)

private def box6980_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram43_run8 0 0 3 5 (-84119406288863) false).map Grid.toRows)
private def box6980_12_gram43_left : Option (Grid 12) := box6980_12_gram43_leftRows.map Grid.ofRows
private theorem box6980_12_gram43_left_eq : splitChild? row6980Orientation.signs box6980_12_gram43_run8 0 0 3 5 (-84119406288863) false = box6980_12_gram43_left := by decide +kernel

private def box6980_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram43_run8 0 0 3 5 (-84119406288863) true).map Grid.toRows)
private def box6980_12_gram43_right : Option (Grid 12) := box6980_12_gram43_rightRows.map Grid.ofRows
private theorem box6980_12_gram43_right_eq : splitChild? row6980Orientation.signs box6980_12_gram43_run8 0 0 3 5 (-84119406288863) true = box6980_12_gram43_right := by decide +kernel

private def box6980_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram43_left.bind (run row6980Orientation.signs 8 0x71a4746376536521217064baa176b4655483a6737653a372b562b432b5a1a571a2716451a251725142513251843165212170b1a4a174748370638753765374538153715361535431))).map Grid.toRows)
private def box6980_12_gram44_run0 : Option (Grid 12) := box6980_12_gram44_run0Rows.map Grid.ofRows
private theorem box6980_12_gram44_run0_eq : (box6980_12_gram43_left.bind (run row6980Orientation.signs 8 0x71a4746376536521217064baa176b4655483a6737653a372b562b432b5a1a571a2716451a251725142513251843165212170b1a4a174748370638753765374538153715361535431)) = box6980_12_gram44_run0 := by decide +kernel

private def box6980_12_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram44_run0.bind (run row6980Orientation.signs 8 0x71a4746376536521217064baa176b4655483a6737653a372b562b432b5a1a571a2716451a251725142513251843165212170b1a4a1747483))).map Grid.toRows)
private def box6980_12_gram44_run8 : Option (Grid 12) := box6980_12_gram44_run8Rows.map Grid.ofRows
private theorem box6980_12_gram44_run8_eq : (box6980_12_gram44_run0.bind (run row6980Orientation.signs 8 0x71a4746376536521217064baa176b4655483a6737653a372b562b432b5a1a571a2716451a251725142513251843165212170b1a4a1747483)) = box6980_12_gram44_run8 := by decide +kernel

private def box6980_12_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram44_run8.bind (run row6980Orientation.signs 8 0x71a4746376536521217064baa176b4655483a6737653a372b562b432b5a1a571a2716451a2517251))).map Grid.toRows)
private def box6980_12_gram44_run16 : Option (Grid 12) := box6980_12_gram44_run16Rows.map Grid.ofRows
private theorem box6980_12_gram44_run16_eq : (box6980_12_gram44_run8.bind (run row6980Orientation.signs 8 0x71a4746376536521217064baa176b4655483a6737653a372b562b432b5a1a571a2716451a2517251)) = box6980_12_gram44_run16 := by decide +kernel

private def box6980_12_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram44_run16.bind (run row6980Orientation.signs 8 0x71a4746376536521217064baa176b4655483a6737653a372))).map Grid.toRows)
private def box6980_12_gram44_run24 : Option (Grid 12) := box6980_12_gram44_run24Rows.map Grid.ofRows
private theorem box6980_12_gram44_run24_eq : (box6980_12_gram44_run16.bind (run row6980Orientation.signs 8 0x71a4746376536521217064baa176b4655483a6737653a372)) = box6980_12_gram44_run24 := by decide +kernel

private def box6980_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram44_run24.bind (run row6980Orientation.signs 4 0x71a4746376536521))).map Grid.toRows)
private def box6980_12_gram44_run32 : Option (Grid 12) := box6980_12_gram44_run32Rows.map Grid.ofRows
private theorem box6980_12_gram44_run32_eq : (box6980_12_gram44_run24.bind (run row6980Orientation.signs 4 0x71a4746376536521)) = box6980_12_gram44_run32 := by decide +kernel

private theorem box6980_12_gram44_run : box6980_12_gram43_left.bind (run row6980Orientation.signs 36 0x71a4746376536521217064baa176b4655483a6737653a372b562b432b5a1a571a2716451a251725142513251843165212170b1a4a174748370638753765374538153715361535431) = box6980_12_gram44_run32 :=
  run_from_eq row6980Orientation.signs 8 28 0x71a4746376536521217064baa176b4655483a6737653a372b562b432b5a1a571a2716451a251725142513251843165212170b1a4a174748370638753765374538153715361535431 box6980_12_gram44_run0_eq (run_from_eq row6980Orientation.signs 8 20 0x71a4746376536521217064baa176b4655483a6737653a372b562b432b5a1a571a2716451a251725142513251843165212170b1a4a1747483 box6980_12_gram44_run8_eq (run_from_eq row6980Orientation.signs 8 12 0x71a4746376536521217064baa176b4655483a6737653a372b562b432b5a1a571a2716451a2517251 box6980_12_gram44_run16_eq (run_from_eq row6980Orientation.signs 8 4 0x71a4746376536521217064baa176b4655483a6737653a372 box6980_12_gram44_run24_eq (box6980_12_gram44_run32_eq))))

def box6980_12_gram44 : Tree 12 := .close 36 0x71a4746376536521217064baa176b4655483a6737653a372b562b432b5a1a571a2716451a251725142513251843165212170b1a4a174748370638753765374538153715361535431
private theorem box6980_12_gram44_checked : box6980_12_gram44.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box6980_12_gram44_run (by decide +kernel)

private def box6980_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram43_right.bind (run row6980Orientation.signs 8 0x764174a064baa086b46571a4a05474635463406376535072b562a571a651725165215421a8702170423064bab476a176b465a1747483a873a6737653a372a571a271a071b4516451a25172513251843174318031603165215421217064304230b586b1a4a1747483867370638753765374538153715361536052b43232515031))).map Grid.toRows)
private def box6980_12_gram45_run0 : Option (Grid 12) := box6980_12_gram45_run0Rows.map Grid.ofRows
private theorem box6980_12_gram45_run0_eq : (box6980_12_gram43_right.bind (run row6980Orientation.signs 8 0x764174a064baa086b46571a4a05474635463406376535072b562a571a651725165215421a8702170423064bab476a176b465a1747483a873a6737653a372a571a271a071b4516451a25172513251843174318031603165215421217064304230b586b1a4a1747483867370638753765374538153715361536052b43232515031)) = box6980_12_gram45_run0 := by decide +kernel

private def box6980_12_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram45_run0.bind (run row6980Orientation.signs 8 0x764174a064baa086b46571a4a05474635463406376535072b562a571a651725165215421a8702170423064bab476a176b465a1747483a873a6737653a372a571a271a071b4516451a25172513251843174318031603165215421217064304230b586b1a4a17474838673706387537653))).map Grid.toRows)
private def box6980_12_gram45_run8 : Option (Grid 12) := box6980_12_gram45_run8Rows.map Grid.ofRows
private theorem box6980_12_gram45_run8_eq : (box6980_12_gram45_run0.bind (run row6980Orientation.signs 8 0x764174a064baa086b46571a4a05474635463406376535072b562a571a651725165215421a8702170423064bab476a176b465a1747483a873a6737653a372a571a271a071b4516451a25172513251843174318031603165215421217064304230b586b1a4a17474838673706387537653)) = box6980_12_gram45_run8 := by decide +kernel

private def box6980_12_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram45_run8.bind (run row6980Orientation.signs 8 0x764174a064baa086b46571a4a05474635463406376535072b562a571a651725165215421a8702170423064bab476a176b465a1747483a873a6737653a372a571a271a071b4516451a25172513251843174318031603165215421217064304230))).map Grid.toRows)
private def box6980_12_gram45_run16 : Option (Grid 12) := box6980_12_gram45_run16Rows.map Grid.ofRows
private theorem box6980_12_gram45_run16_eq : (box6980_12_gram45_run8.bind (run row6980Orientation.signs 8 0x764174a064baa086b46571a4a05474635463406376535072b562a571a651725165215421a8702170423064bab476a176b465a1747483a873a6737653a372a571a271a071b4516451a25172513251843174318031603165215421217064304230)) = box6980_12_gram45_run16 := by decide +kernel

private def box6980_12_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram45_run16.bind (run row6980Orientation.signs 8 0x764174a064baa086b46571a4a05474635463406376535072b562a571a651725165215421a8702170423064bab476a176b465a1747483a873a6737653a372a571a271a071b4516451a251725132518431))).map Grid.toRows)
private def box6980_12_gram45_run24 : Option (Grid 12) := box6980_12_gram45_run24Rows.map Grid.ofRows
private theorem box6980_12_gram45_run24_eq : (box6980_12_gram45_run16.bind (run row6980Orientation.signs 8 0x764174a064baa086b46571a4a05474635463406376535072b562a571a651725165215421a8702170423064bab476a176b465a1747483a873a6737653a372a571a271a071b4516451a251725132518431)) = box6980_12_gram45_run24 := by decide +kernel

private def box6980_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram45_run24.bind (run row6980Orientation.signs 8 0x764174a064baa086b46571a4a05474635463406376535072b562a571a651725165215421a8702170423064bab476a176b465a1747483a873a6737653a372a571))).map Grid.toRows)
private def box6980_12_gram45_run32 : Option (Grid 12) := box6980_12_gram45_run32Rows.map Grid.ofRows
private theorem box6980_12_gram45_run32_eq : (box6980_12_gram45_run24.bind (run row6980Orientation.signs 8 0x764174a064baa086b46571a4a05474635463406376535072b562a571a651725165215421a8702170423064bab476a176b465a1747483a873a6737653a372a571)) = box6980_12_gram45_run32 := by decide +kernel

private def box6980_12_gram45_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram45_run32.bind (run row6980Orientation.signs 8 0x764174a064baa086b46571a4a05474635463406376535072b562a571a651725165215421a8702170423064bab476a176))).map Grid.toRows)
private def box6980_12_gram45_run40 : Option (Grid 12) := box6980_12_gram45_run40Rows.map Grid.ofRows
private theorem box6980_12_gram45_run40_eq : (box6980_12_gram45_run32.bind (run row6980Orientation.signs 8 0x764174a064baa086b46571a4a05474635463406376535072b562a571a651725165215421a8702170423064bab476a176)) = box6980_12_gram45_run40 := by decide +kernel

private def box6980_12_gram45_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram45_run40.bind (run row6980Orientation.signs 8 0x764174a064baa086b46571a4a05474635463406376535072b562a571a6517251))).map Grid.toRows)
private def box6980_12_gram45_run48 : Option (Grid 12) := box6980_12_gram45_run48Rows.map Grid.ofRows
private theorem box6980_12_gram45_run48_eq : (box6980_12_gram45_run40.bind (run row6980Orientation.signs 8 0x764174a064baa086b46571a4a05474635463406376535072b562a571a6517251)) = box6980_12_gram45_run48 := by decide +kernel

private def box6980_12_gram45_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram45_run48.bind (run row6980Orientation.signs 8 0x764174a064baa086b46571a4a0547463))).map Grid.toRows)
private def box6980_12_gram45_run56 : Option (Grid 12) := box6980_12_gram45_run56Rows.map Grid.ofRows
private theorem box6980_12_gram45_run56_eq : (box6980_12_gram45_run48.bind (run row6980Orientation.signs 8 0x764174a064baa086b46571a4a0547463)) = box6980_12_gram45_run56 := by decide +kernel

private theorem box6980_12_gram45_run : box6980_12_gram43_right.bind (run row6980Orientation.signs 64 0x764174a064baa086b46571a4a05474635463406376535072b562a571a651725165215421a8702170423064bab476a176b465a1747483a873a6737653a372a571a271a071b4516451a25172513251843174318031603165215421217064304230b586b1a4a1747483867370638753765374538153715361536052b43232515031) = box6980_12_gram45_run56 :=
  run_from_eq row6980Orientation.signs 8 56 0x764174a064baa086b46571a4a05474635463406376535072b562a571a651725165215421a8702170423064bab476a176b465a1747483a873a6737653a372a571a271a071b4516451a25172513251843174318031603165215421217064304230b586b1a4a1747483867370638753765374538153715361536052b43232515031 box6980_12_gram45_run0_eq (run_from_eq row6980Orientation.signs 8 48 0x764174a064baa086b46571a4a05474635463406376535072b562a571a651725165215421a8702170423064bab476a176b465a1747483a873a6737653a372a571a271a071b4516451a25172513251843174318031603165215421217064304230b586b1a4a17474838673706387537653 box6980_12_gram45_run8_eq (run_from_eq row6980Orientation.signs 8 40 0x764174a064baa086b46571a4a05474635463406376535072b562a571a651725165215421a8702170423064bab476a176b465a1747483a873a6737653a372a571a271a071b4516451a25172513251843174318031603165215421217064304230 box6980_12_gram45_run16_eq (run_from_eq row6980Orientation.signs 8 32 0x764174a064baa086b46571a4a05474635463406376535072b562a571a651725165215421a8702170423064bab476a176b465a1747483a873a6737653a372a571a271a071b4516451a251725132518431 box6980_12_gram45_run24_eq (run_from_eq row6980Orientation.signs 8 24 0x764174a064baa086b46571a4a05474635463406376535072b562a571a651725165215421a8702170423064bab476a176b465a1747483a873a6737653a372a571 box6980_12_gram45_run32_eq (run_from_eq row6980Orientation.signs 8 16 0x764174a064baa086b46571a4a05474635463406376535072b562a571a651725165215421a8702170423064bab476a176 box6980_12_gram45_run40_eq (run_from_eq row6980Orientation.signs 8 8 0x764174a064baa086b46571a4a05474635463406376535072b562a571a6517251 box6980_12_gram45_run48_eq (box6980_12_gram45_run56_eq)))))))

def box6980_12_gram45 : Tree 12 := .close 64 0x764174a064baa086b46571a4a05474635463406376535072b562a571a651725165215421a8702170423064bab476a176b465a1747483a873a6737653a372a571a271a071b4516451a25172513251843174318031603165215421217064304230b586b1a4a1747483867370638753765374538153715361536052b43232515031
private theorem box6980_12_gram45_checked : box6980_12_gram45.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box6980_12_gram45_run (by decide +kernel)

def box6980_12_gram43 : Tree 12 := .split 11 0xa571643042305410a174748342518431743154314031 3 5 (-84119406288863) box6980_12_gram44 box6980_12_gram45
private theorem box6980_12_gram43_checked : box6980_12_gram43.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram42_left = true :=
  Tree.checkToFrom_split_eq box6980_12_gram43_run box6980_12_gram43_left_eq box6980_12_gram43_right_eq box6980_12_gram44_checked box6980_12_gram45_checked

private def box6980_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram42_right.bind (run row6980Orientation.signs 8 0x64b99685b465954364515431b47093847483548384314031))).map Grid.toRows)
private def box6980_12_gram46_run0 : Option (Grid 12) := box6980_12_gram46_run0Rows.map Grid.ofRows
private theorem box6980_12_gram46_run0_eq : (box6980_12_gram42_right.bind (run row6980Orientation.signs 8 0x64b99685b465954364515431b47093847483548384314031)) = box6980_12_gram46_run0 := by decide +kernel

private def box6980_12_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram46_run0.bind (run row6980Orientation.signs 4 0x64b99685b4659543))).map Grid.toRows)
private def box6980_12_gram46_run8 : Option (Grid 12) := box6980_12_gram46_run8Rows.map Grid.ofRows
private theorem box6980_12_gram46_run8_eq : (box6980_12_gram46_run0.bind (run row6980Orientation.signs 4 0x64b99685b4659543)) = box6980_12_gram46_run8 := by decide +kernel

private theorem box6980_12_gram46_run : box6980_12_gram42_right.bind (run row6980Orientation.signs 12 0x64b99685b465954364515431b47093847483548384314031) = box6980_12_gram46_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0x64b99685b465954364515431b47093847483548384314031 box6980_12_gram46_run0_eq (box6980_12_gram46_run8_eq)

def box6980_12_gram46 : Tree 12 := .close 12 0x64b99685b465954364515431b47093847483548384314031
private theorem box6980_12_gram46_checked : box6980_12_gram46.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box6980_12_gram46_run (by decide +kernel)

def box6980_12_gram42 : Tree 12 := .split 21 0x3251b376b16576535072b562b06265212170b286b162b1527251a2708270217071536153725160515031 3 4 (37497335074411) box6980_12_gram43 box6980_12_gram46
private theorem box6980_12_gram42_checked : box6980_12_gram42.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box6980_12_gram42_run box6980_12_gram42_left_eq box6980_12_gram42_right_eq box6980_12_gram43_checked box6980_12_gram46_checked

def box6980_12_gram36 : Tree 12 := .split 9 0xb286a0718270b586a1747063875376538153 1 5 (-21925974751056) box6980_12_gram37 box6980_12_gram42
private theorem box6980_12_gram36_checked : box6980_12_gram36.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box6980_12_gram36_run box6980_12_gram36_left_eq box6980_12_gram36_right_eq box6980_12_gram37_checked box6980_12_gram42_checked

def box6980_12_gram28 : Tree 12 := .split 1 0x4031 3 5 (-90264767596414) box6980_12_gram29 box6980_12_gram36
private theorem box6980_12_gram28_checked : box6980_12_gram28.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box6980_12_gram28_run box6980_12_gram28_left_eq box6980_12_gram28_right_eq box6980_12_gram29_checked box6980_12_gram36_checked

private def box6980_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram27_right.bind (run row6980Orientation.signs 6 0x914393845483904384314031))).map Grid.toRows)
private def box6980_12_gram47_run0 : Option (Grid 12) := box6980_12_gram47_run0Rows.map Grid.ofRows
private theorem box6980_12_gram47_run0_eq : (box6980_12_gram27_right.bind (run row6980Orientation.signs 6 0x914393845483904384314031)) = box6980_12_gram47_run0 := by decide +kernel

private theorem box6980_12_gram47_run : box6980_12_gram27_right.bind (run row6980Orientation.signs 6 0x914393845483904384314031) = box6980_12_gram47_run0 :=
  box6980_12_gram47_run0_eq

private def box6980_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram47_run0 0 0 3 5 (-90264767596414) false).map Grid.toRows)
private def box6980_12_gram47_left : Option (Grid 12) := box6980_12_gram47_leftRows.map Grid.ofRows
private theorem box6980_12_gram47_left_eq : splitChild? row6980Orientation.signs box6980_12_gram47_run0 0 0 3 5 (-90264767596414) false = box6980_12_gram47_left := by decide +kernel

private def box6980_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram47_run0 0 0 3 5 (-90264767596414) true).map Grid.toRows)
private def box6980_12_gram47_right : Option (Grid 12) := box6980_12_gram47_rightRows.map Grid.ofRows
private theorem box6980_12_gram47_right_eq : splitChild? row6980Orientation.signs box6980_12_gram47_run0 0 0 3 5 (-90264767596414) true = box6980_12_gram47_right := by decide +kernel

private def box6980_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram47_left.bind (run row6980Orientation.signs 8 0x64b9b476968595436451542164b9429896859385928582659543547184316521b470827021709386968571838673716370638753765374538153615395415431))).map Grid.toRows)
private def box6980_12_gram48_run0 : Option (Grid 12) := box6980_12_gram48_run0Rows.map Grid.ofRows
private theorem box6980_12_gram48_run0_eq : (box6980_12_gram47_left.bind (run row6980Orientation.signs 8 0x64b9b476968595436451542164b9429896859385928582659543547184316521b470827021709386968571838673716370638753765374538153615395415431)) = box6980_12_gram48_run0 := by decide +kernel

private def box6980_12_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram48_run0.bind (run row6980Orientation.signs 8 0x64b9b476968595436451542164b9429896859385928582659543547184316521b4708270217093869685718386737163))).map Grid.toRows)
private def box6980_12_gram48_run8 : Option (Grid 12) := box6980_12_gram48_run8Rows.map Grid.ofRows
private theorem box6980_12_gram48_run8_eq : (box6980_12_gram48_run0.bind (run row6980Orientation.signs 8 0x64b9b476968595436451542164b9429896859385928582659543547184316521b4708270217093869685718386737163)) = box6980_12_gram48_run8 := by decide +kernel

private def box6980_12_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram48_run8.bind (run row6980Orientation.signs 8 0x64b9b476968595436451542164b9429896859385928582659543547184316521))).map Grid.toRows)
private def box6980_12_gram48_run16 : Option (Grid 12) := box6980_12_gram48_run16Rows.map Grid.ofRows
private theorem box6980_12_gram48_run16_eq : (box6980_12_gram48_run8.bind (run row6980Orientation.signs 8 0x64b9b476968595436451542164b9429896859385928582659543547184316521)) = box6980_12_gram48_run16 := by decide +kernel

private def box6980_12_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram48_run16.bind (run row6980Orientation.signs 8 0x64b9b476968595436451542164b94298))).map Grid.toRows)
private def box6980_12_gram48_run24 : Option (Grid 12) := box6980_12_gram48_run24Rows.map Grid.ofRows
private theorem box6980_12_gram48_run24_eq : (box6980_12_gram48_run16.bind (run row6980Orientation.signs 8 0x64b9b476968595436451542164b94298)) = box6980_12_gram48_run24 := by decide +kernel

private theorem box6980_12_gram48_run : box6980_12_gram47_left.bind (run row6980Orientation.signs 32 0x64b9b476968595436451542164b9429896859385928582659543547184316521b470827021709386968571838673716370638753765374538153615395415431) = box6980_12_gram48_run24 :=
  run_from_eq row6980Orientation.signs 8 24 0x64b9b476968595436451542164b9429896859385928582659543547184316521b470827021709386968571838673716370638753765374538153615395415431 box6980_12_gram48_run0_eq (run_from_eq row6980Orientation.signs 8 16 0x64b9b476968595436451542164b9429896859385928582659543547184316521b4708270217093869685718386737163 box6980_12_gram48_run8_eq (run_from_eq row6980Orientation.signs 8 8 0x64b9b476968595436451542164b9429896859385928582659543547184316521 box6980_12_gram48_run16_eq (box6980_12_gram48_run24_eq)))

def box6980_12_gram48 : Tree 12 := .close 32 0x64b9b476968595436451542164b9429896859385928582659543547184316521b470827021709386968571838673716370638753765374538153615395415431
private theorem box6980_12_gram48_checked : box6980_12_gram48.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box6980_12_gram48_run (by decide +kernel)

private def box6980_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram47_right.bind (run row6980Orientation.signs 8 0x905454939543904390724052974250425461645172519041423064ba5498429897859385928582659543a651325184316521b4708270427021709385a574a17454737063875376537453815371536153954154315031))).map Grid.toRows)
private def box6980_12_gram49_run0 : Option (Grid 12) := box6980_12_gram49_run0Rows.map Grid.ofRows
private theorem box6980_12_gram49_run0_eq : (box6980_12_gram47_right.bind (run row6980Orientation.signs 8 0x905454939543904390724052974250425461645172519041423064ba5498429897859385928582659543a651325184316521b4708270427021709385a574a17454737063875376537453815371536153954154315031)) = box6980_12_gram49_run0 := by decide +kernel

private def box6980_12_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram49_run0.bind (run row6980Orientation.signs 8 0x905454939543904390724052974250425461645172519041423064ba5498429897859385928582659543a651325184316521b4708270427021709385a574a174547370638753))).map Grid.toRows)
private def box6980_12_gram49_run8 : Option (Grid 12) := box6980_12_gram49_run8Rows.map Grid.ofRows
private theorem box6980_12_gram49_run8_eq : (box6980_12_gram49_run0.bind (run row6980Orientation.signs 8 0x905454939543904390724052974250425461645172519041423064ba5498429897859385928582659543a651325184316521b4708270427021709385a574a174547370638753)) = box6980_12_gram49_run8 := by decide +kernel

private def box6980_12_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram49_run8.bind (run row6980Orientation.signs 8 0x905454939543904390724052974250425461645172519041423064ba5498429897859385928582659543a651325184316521b4708270))).map Grid.toRows)
private def box6980_12_gram49_run16 : Option (Grid 12) := box6980_12_gram49_run16Rows.map Grid.ofRows
private theorem box6980_12_gram49_run16_eq : (box6980_12_gram49_run8.bind (run row6980Orientation.signs 8 0x905454939543904390724052974250425461645172519041423064ba5498429897859385928582659543a651325184316521b4708270)) = box6980_12_gram49_run16 := by decide +kernel

private def box6980_12_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram49_run16.bind (run row6980Orientation.signs 8 0x905454939543904390724052974250425461645172519041423064ba54984298978593859285))).map Grid.toRows)
private def box6980_12_gram49_run24 : Option (Grid 12) := box6980_12_gram49_run24Rows.map Grid.ofRows
private theorem box6980_12_gram49_run24_eq : (box6980_12_gram49_run16.bind (run row6980Orientation.signs 8 0x905454939543904390724052974250425461645172519041423064ba54984298978593859285)) = box6980_12_gram49_run24 := by decide +kernel

private def box6980_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram49_run24.bind (run row6980Orientation.signs 8 0x90545493954390439072405297425042546164517251))).map Grid.toRows)
private def box6980_12_gram49_run32 : Option (Grid 12) := box6980_12_gram49_run32Rows.map Grid.ofRows
private theorem box6980_12_gram49_run32_eq : (box6980_12_gram49_run24.bind (run row6980Orientation.signs 8 0x90545493954390439072405297425042546164517251)) = box6980_12_gram49_run32 := by decide +kernel

private def box6980_12_gram49_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram49_run32.bind (run row6980Orientation.signs 3 0x905454939543))).map Grid.toRows)
private def box6980_12_gram49_run40 : Option (Grid 12) := box6980_12_gram49_run40Rows.map Grid.ofRows
private theorem box6980_12_gram49_run40_eq : (box6980_12_gram49_run32.bind (run row6980Orientation.signs 3 0x905454939543)) = box6980_12_gram49_run40 := by decide +kernel

private theorem box6980_12_gram49_run : box6980_12_gram47_right.bind (run row6980Orientation.signs 43 0x905454939543904390724052974250425461645172519041423064ba5498429897859385928582659543a651325184316521b4708270427021709385a574a17454737063875376537453815371536153954154315031) = box6980_12_gram49_run40 :=
  run_from_eq row6980Orientation.signs 8 35 0x905454939543904390724052974250425461645172519041423064ba5498429897859385928582659543a651325184316521b4708270427021709385a574a17454737063875376537453815371536153954154315031 box6980_12_gram49_run0_eq (run_from_eq row6980Orientation.signs 8 27 0x905454939543904390724052974250425461645172519041423064ba5498429897859385928582659543a651325184316521b4708270427021709385a574a174547370638753 box6980_12_gram49_run8_eq (run_from_eq row6980Orientation.signs 8 19 0x905454939543904390724052974250425461645172519041423064ba5498429897859385928582659543a651325184316521b4708270 box6980_12_gram49_run16_eq (run_from_eq row6980Orientation.signs 8 11 0x905454939543904390724052974250425461645172519041423064ba54984298978593859285 box6980_12_gram49_run24_eq (run_from_eq row6980Orientation.signs 8 3 0x90545493954390439072405297425042546164517251 box6980_12_gram49_run32_eq (box6980_12_gram49_run40_eq)))))

def box6980_12_gram49 : Tree 12 := .close 43 0x905454939543904390724052974250425461645172519041423064ba5498429897859385928582659543a651325184316521b4708270427021709385a574a17454737063875376537453815371536153954154315031
private theorem box6980_12_gram49_checked : box6980_12_gram49.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box6980_12_gram49_run (by decide +kernel)

def box6980_12_gram47 : Tree 12 := .split 6 0x914393845483904384314031 3 5 (-90264767596414) box6980_12_gram48 box6980_12_gram49
private theorem box6980_12_gram47_checked : box6980_12_gram47.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box6980_12_gram47_run box6980_12_gram47_left_eq box6980_12_gram47_right_eq box6980_12_gram48_checked box6980_12_gram49_checked

def box6980_12_gram27 : Tree 12 := .split 13 0xb062b28682707251652121707251217086737063815376517251 3 4 (48406508664365) box6980_12_gram28 box6980_12_gram47
theorem box6980_12_gram27_checked : box6980_12_gram27.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box6980_12_gram27_run box6980_12_gram27_left_eq box6980_12_gram27_right_eq box6980_12_gram28_checked box6980_12_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
