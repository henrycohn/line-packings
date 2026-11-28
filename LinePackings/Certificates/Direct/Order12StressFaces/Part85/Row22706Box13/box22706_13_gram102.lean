module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.Bounds

/-! # Gram checks for row 22706 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram101_left.bind (run row22706Orientation.signs 18 0xb2a6b083a253a6403210a395a095649095406052a351a05180514051a321215065405310))).map Grid.toRows)
private def box22706_13_gram102_run0 : Option (Grid 12) := box22706_13_gram102_run0Rows.map Grid.ofRows
private theorem box22706_13_gram102_run0_eq : (box22706_13_gram101_left.bind (run row22706Orientation.signs 18 0xb2a6b083a253a6403210a395a095649095406052a351a05180514051a321215065405310)) = box22706_13_gram102_run0 := by decide +kernel

private theorem box22706_13_gram102_run : box22706_13_gram101_left.bind (run row22706Orientation.signs 18 0xb2a6b083a253a6403210a395a095649095406052a351a05180514051a321215065405310) = box22706_13_gram102_run0 :=
  box22706_13_gram102_run0_eq

private def box22706_13_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram102_run0 0 0 4 5 (140801111092006) false).map Grid.toRows)
private def box22706_13_gram102_left : Option (Grid 12) := box22706_13_gram102_leftRows.map Grid.ofRows
private theorem box22706_13_gram102_left_eq : splitChild? row22706Orientation.signs box22706_13_gram102_run0 0 0 4 5 (140801111092006) false = box22706_13_gram102_left := by decide +kernel

private def box22706_13_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram102_run0 0 0 4 5 (140801111092006) true).map Grid.toRows)
private def box22706_13_gram102_right : Option (Grid 12) := box22706_13_gram102_rightRows.map Grid.ofRows
private theorem box22706_13_gram102_right_eq : splitChild? row22706Orientation.signs box22706_13_gram102_run0 0 0 4 5 (140801111092006) true = box22706_13_gram102_right := by decide +kernel

private def box22706_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram102_left.bind (run row22706Orientation.signs 32 0x60b4b064b08364b0b4a06490b34060b4b064b08364b0b4a06490b34060b4b064b08364b0b4a0b340b064b083b4a0b340b064b083b4a0b340b064b083b4a0b340b064b083b4a0b340b064b083b4a0b340b064b083b3a2b4a0b2a6b0838053b3a2a640b2a6a253a351a051b460a640a395a154a054435140519541))).map Grid.toRows)
private def box22706_13_gram103_run0 : Option (Grid 12) := box22706_13_gram103_run0Rows.map Grid.ofRows
private theorem box22706_13_gram103_run0_eq : (box22706_13_gram102_left.bind (run row22706Orientation.signs 32 0x60b4b064b08364b0b4a06490b34060b4b064b08364b0b4a06490b34060b4b064b08364b0b4a0b340b064b083b4a0b340b064b083b4a0b340b064b083b4a0b340b064b083b4a0b340b064b083b4a0b340b064b083b3a2b4a0b2a6b0838053b3a2a640b2a6a253a351a051b460a640a395a154a054435140519541)) = box22706_13_gram103_run0 := by decide +kernel

private def box22706_13_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram103_run0.bind (run row22706Orientation.signs 29 0x60b4b064b08364b0b4a06490b34060b4b064b08364b0b4a06490b34060b4b064b08364b0b4a0b340b064b083b4a0b340b064b083b4a0b340b064))).map Grid.toRows)
private def box22706_13_gram103_run32 : Option (Grid 12) := box22706_13_gram103_run32Rows.map Grid.ofRows
private theorem box22706_13_gram103_run32_eq : (box22706_13_gram103_run0.bind (run row22706Orientation.signs 29 0x60b4b064b08364b0b4a06490b34060b4b064b08364b0b4a06490b34060b4b064b08364b0b4a0b340b064b083b4a0b340b064b083b4a0b340b064)) = box22706_13_gram103_run32 := by decide +kernel

private theorem box22706_13_gram103_run : box22706_13_gram102_left.bind (run row22706Orientation.signs 61 0x60b4b064b08364b0b4a06490b34060b4b064b08364b0b4a06490b34060b4b064b08364b0b4a0b340b064b083b4a0b340b064b083b4a0b340b064b083b4a0b340b064b083b4a0b340b064b083b4a0b340b064b083b3a2b4a0b2a6b0838053b3a2a640b2a6a253a351a051b460a640a395a154a054435140519541) = box22706_13_gram103_run32 :=
  run_from_eq row22706Orientation.signs 32 29 0x60b4b064b08364b0b4a06490b34060b4b064b08364b0b4a06490b34060b4b064b08364b0b4a0b340b064b083b4a0b340b064b083b4a0b340b064b083b4a0b340b064b083b4a0b340b064b083b4a0b340b064b083b3a2b4a0b2a6b0838053b3a2a640b2a6a253a351a051b460a640a395a154a054435140519541 box22706_13_gram103_run0_eq (box22706_13_gram103_run32_eq)

private def box22706_13_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram103_run32 0 0 0 5 (184839285027344) false).map Grid.toRows)
private def box22706_13_gram103_left : Option (Grid 12) := box22706_13_gram103_leftRows.map Grid.ofRows
private theorem box22706_13_gram103_left_eq : splitChild? row22706Orientation.signs box22706_13_gram103_run32 0 0 0 5 (184839285027344) false = box22706_13_gram103_left := by decide +kernel

private def box22706_13_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram103_run32 0 0 0 5 (184839285027344) true).map Grid.toRows)
private def box22706_13_gram103_right : Option (Grid 12) := box22706_13_gram103_rightRows.map Grid.ofRows
private theorem box22706_13_gram103_right_eq : splitChild? row22706Orientation.signs box22706_13_gram103_run32 0 0 0 5 (184839285027344) true = box22706_13_gram103_right := by decide +kernel

private def box22706_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram103_left.bind (run row22706Orientation.signs 21 0xb064b083605264b0b4a064906540b34090b660b4b06460524351a051405164b0b4a06490b460b9405310))).map Grid.toRows)
private def box22706_13_gram104_run0 : Option (Grid 12) := box22706_13_gram104_run0Rows.map Grid.ofRows
private theorem box22706_13_gram104_run0_eq : (box22706_13_gram103_left.bind (run row22706Orientation.signs 21 0xb064b083605264b0b4a064906540b34090b660b4b06460524351a051405164b0b4a06490b460b9405310)) = box22706_13_gram104_run0 := by decide +kernel

private theorem box22706_13_gram104_run : box22706_13_gram103_left.bind (run row22706Orientation.signs 21 0xb064b083605264b0b4a064906540b34090b660b4b06460524351a051405164b0b4a06490b460b9405310) = box22706_13_gram104_run0 :=
  box22706_13_gram104_run0_eq

def box22706_13_gram104 : Tree 12 := .close 21 0xb064b083605264b0b4a064906540b34090b660b4b06460524351a051405164b0b4a06490b460b9405310
private theorem box22706_13_gram104_checked : box22706_13_gram104.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram103_left = true :=
  Tree.checkToFrom_close_eq box22706_13_gram104_run (by decide +kernel)

private def box22706_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram103_right.bind (run row22706Orientation.signs 27 0x642042b660b4b08364b0b4a06490b460b340b24090b660b4b064b083425360524351a051405164b0b4a064903250b9406540b3405310))).map Grid.toRows)
private def box22706_13_gram105_run0 : Option (Grid 12) := box22706_13_gram105_run0Rows.map Grid.ofRows
private theorem box22706_13_gram105_run0_eq : (box22706_13_gram103_right.bind (run row22706Orientation.signs 27 0x642042b660b4b08364b0b4a06490b460b340b24090b660b4b064b083425360524351a051405164b0b4a064903250b9406540b3405310)) = box22706_13_gram105_run0 := by decide +kernel

private theorem box22706_13_gram105_run : box22706_13_gram103_right.bind (run row22706Orientation.signs 27 0x642042b660b4b08364b0b4a06490b460b340b24090b660b4b064b083425360524351a051405164b0b4a064903250b9406540b3405310) = box22706_13_gram105_run0 :=
  box22706_13_gram105_run0_eq

def box22706_13_gram105 : Tree 12 := .close 27 0x642042b660b4b08364b0b4a06490b460b340b24090b660b4b064b083425360524351a051405164b0b4a064903250b9406540b3405310
private theorem box22706_13_gram105_checked : box22706_13_gram105.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram103_right = true :=
  Tree.checkToFrom_close_eq box22706_13_gram105_run (by decide +kernel)

def box22706_13_gram103 : Tree 12 := .split 61 0x60b4b064b08364b0b4a06490b34060b4b064b08364b0b4a06490b34060b4b064b08364b0b4a0b340b064b083b4a0b340b064b083b4a0b340b064b083b4a0b340b064b083b4a0b340b064b083b4a0b340b064b083b3a2b4a0b2a6b0838053b3a2a640b2a6a253a351a051b460a640a395a154a054435140519541 0 5 (184839285027344) box22706_13_gram104 box22706_13_gram105
private theorem box22706_13_gram103_checked : box22706_13_gram103.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram102_left = true :=
  Tree.checkToFrom_split_eq box22706_13_gram103_run box22706_13_gram103_left_eq box22706_13_gram103_right_eq box22706_13_gram104_checked box22706_13_gram105_checked

private def box22706_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram102_right.bind (run row22706Orientation.signs 32 0x642042b660b4b08364b0b4a06490b460b340b24090b660b4b064b083605264b0b4a0b9406540b34060b4b064b08364b0b4a0b340b064b08364b0b4a0b340b064b083b4a0b340b064b0834253b4a0b340b064b083b3a2b4a0b264b064b083b3a2b042b4a0b2a6b083a2538053b3a2a351b460a6403240a395a095a154a0544253435140519541))).map Grid.toRows)
private def box22706_13_gram106_run0 : Option (Grid 12) := box22706_13_gram106_run0Rows.map Grid.ofRows
private theorem box22706_13_gram106_run0_eq : (box22706_13_gram102_right.bind (run row22706Orientation.signs 32 0x642042b660b4b08364b0b4a06490b460b340b24090b660b4b064b083605264b0b4a0b9406540b34060b4b064b08364b0b4a0b340b064b08364b0b4a0b340b064b083b4a0b340b064b0834253b4a0b340b064b083b3a2b4a0b264b064b083b3a2b042b4a0b2a6b083a2538053b3a2a351b460a6403240a395a095a154a0544253435140519541)) = box22706_13_gram106_run0 := by decide +kernel

private def box22706_13_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram106_run0.bind (run row22706Orientation.signs 32 0x642042b660b4b08364b0b4a06490b460b340b24090b660b4b064b083605264b0b4a0b9406540b34060b4b064b08364b0b4a0b340b064b08364b0b4a0b340b064b083b4a0b340))).map Grid.toRows)
private def box22706_13_gram106_run32 : Option (Grid 12) := box22706_13_gram106_run32Rows.map Grid.ofRows
private theorem box22706_13_gram106_run32_eq : (box22706_13_gram106_run0.bind (run row22706Orientation.signs 32 0x642042b660b4b08364b0b4a06490b460b340b24090b660b4b064b083605264b0b4a0b9406540b34060b4b064b08364b0b4a0b340b064b08364b0b4a0b340b064b083b4a0b340)) = box22706_13_gram106_run32 := by decide +kernel

private def box22706_13_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram106_run32.bind (run row22706Orientation.signs 3 0x642042b660b4))).map Grid.toRows)
private def box22706_13_gram106_run64 : Option (Grid 12) := box22706_13_gram106_run64Rows.map Grid.ofRows
private theorem box22706_13_gram106_run64_eq : (box22706_13_gram106_run32.bind (run row22706Orientation.signs 3 0x642042b660b4)) = box22706_13_gram106_run64 := by decide +kernel

private theorem box22706_13_gram106_run : box22706_13_gram102_right.bind (run row22706Orientation.signs 67 0x642042b660b4b08364b0b4a06490b460b340b24090b660b4b064b083605264b0b4a0b9406540b34060b4b064b08364b0b4a0b340b064b08364b0b4a0b340b064b083b4a0b340b064b0834253b4a0b340b064b083b3a2b4a0b264b064b083b3a2b042b4a0b2a6b083a2538053b3a2a351b460a6403240a395a095a154a0544253435140519541) = box22706_13_gram106_run64 :=
  run_from_eq row22706Orientation.signs 32 35 0x642042b660b4b08364b0b4a06490b460b340b24090b660b4b064b083605264b0b4a0b9406540b34060b4b064b08364b0b4a0b340b064b08364b0b4a0b340b064b083b4a0b340b064b0834253b4a0b340b064b083b3a2b4a0b264b064b083b3a2b042b4a0b2a6b083a2538053b3a2a351b460a6403240a395a095a154a0544253435140519541 box22706_13_gram106_run0_eq (run_from_eq row22706Orientation.signs 32 3 0x642042b660b4b08364b0b4a06490b460b340b24090b660b4b064b083605264b0b4a0b9406540b34060b4b064b08364b0b4a0b340b064b08364b0b4a0b340b064b083b4a0b340 box22706_13_gram106_run32_eq (box22706_13_gram106_run64_eq))

def box22706_13_gram106 : Tree 12 := .close 67 0x642042b660b4b08364b0b4a06490b460b340b24090b660b4b064b083605264b0b4a0b9406540b34060b4b064b08364b0b4a0b340b064b08364b0b4a0b340b064b083b4a0b340b064b0834253b4a0b340b064b083b3a2b4a0b264b064b083b3a2b042b4a0b2a6b083a2538053b3a2a351b460a6403240a395a095a154a0544253435140519541
private theorem box22706_13_gram106_checked : box22706_13_gram106.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram102_right = true :=
  Tree.checkToFrom_close_eq box22706_13_gram106_run (by decide +kernel)

def box22706_13_gram102 : Tree 12 := .split 18 0xb2a6b083a253a6403210a395a095649095406052a351a05180514051a321215065405310 4 5 (140801111092006) box22706_13_gram103 box22706_13_gram106
theorem box22706_13_gram102_checked : box22706_13_gram102.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram101_left = true :=
  Tree.checkToFrom_split_eq box22706_13_gram102_run box22706_13_gram102_left_eq box22706_13_gram102_right_eq box22706_13_gram103_checked box22706_13_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
