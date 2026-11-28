module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

/-! # Gram checks for row 36653 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_11_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram544_right.bind (run row36653Orientation.signs 6 0x438040834380326060834083))).map Grid.toRows)
private def box36653_11_gram612_run0 : Option (Grid 11) := box36653_11_gram612_run0Rows.map Grid.ofRows
private theorem box36653_11_gram612_run0_eq : (box36653_11_gram544_right.bind (run row36653Orientation.signs 6 0x438040834380326060834083)) = box36653_11_gram612_run0 := by decide +kernel

private theorem box36653_11_gram612_run : box36653_11_gram544_right.bind (run row36653Orientation.signs 6 0x438040834380326060834083) = box36653_11_gram612_run0 :=
  box36653_11_gram612_run0_eq

private def box36653_11_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram612_run0 0 0 5 8 (-49660330265027) false).map Grid.toRows)
private def box36653_11_gram612_left : Option (Grid 11) := box36653_11_gram612_leftRows.map Grid.ofRows
private theorem box36653_11_gram612_left_eq : splitChild? row36653Orientation.signs box36653_11_gram612_run0 0 0 5 8 (-49660330265027) false = box36653_11_gram612_left := by decide +kernel

private def box36653_11_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram612_run0 0 0 5 8 (-49660330265027) true).map Grid.toRows)
private def box36653_11_gram612_right : Option (Grid 11) := box36653_11_gram612_rightRows.map Grid.ofRows
private theorem box36653_11_gram612_right_eq : splitChild? row36653Orientation.signs box36653_11_gram612_run0 0 0 5 8 (-49660330265027) true = box36653_11_gram612_right := by decide +kernel

private def box36653_11_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram612_left.bind (run row36653Orientation.signs 3 0x326060526580))).map Grid.toRows)
private def box36653_11_gram613_run0 : Option (Grid 11) := box36653_11_gram613_run0Rows.map Grid.ofRows
private theorem box36653_11_gram613_run0_eq : (box36653_11_gram612_left.bind (run row36653Orientation.signs 3 0x326060526580)) = box36653_11_gram613_run0 := by decide +kernel

private theorem box36653_11_gram613_run : box36653_11_gram612_left.bind (run row36653Orientation.signs 3 0x326060526580) = box36653_11_gram613_run0 :=
  box36653_11_gram613_run0_eq

private def box36653_11_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram613_run0 0 0 0 5 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram613_left : Option (Grid 11) := box36653_11_gram613_leftRows.map Grid.ofRows
private theorem box36653_11_gram613_left_eq : splitChild? row36653Orientation.signs box36653_11_gram613_run0 0 0 0 5 (174423483979417) false = box36653_11_gram613_left := by decide +kernel

private def box36653_11_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram613_run0 0 0 0 5 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram613_right : Option (Grid 11) := box36653_11_gram613_rightRows.map Grid.ofRows
private theorem box36653_11_gram613_right_eq : splitChild? row36653Orientation.signs box36653_11_gram613_run0 0 0 0 5 (174423483979417) true = box36653_11_gram613_right := by decide +kernel

private def box36653_11_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram613_left.bind (run row36653Orientation.signs 8 0x61846430813065206120312060524051215054105310))).map Grid.toRows)
private def box36653_11_gram614_run0 : Option (Grid 11) := box36653_11_gram614_run0Rows.map Grid.ofRows
private theorem box36653_11_gram614_run0_eq : (box36653_11_gram613_left.bind (run row36653Orientation.signs 8 0x61846430813065206120312060524051215054105310)) = box36653_11_gram614_run0 := by decide +kernel

private def box36653_11_gram614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram614_run0.bind (run row36653Orientation.signs 3 0x618464308130))).map Grid.toRows)
private def box36653_11_gram614_run8 : Option (Grid 11) := box36653_11_gram614_run8Rows.map Grid.ofRows
private theorem box36653_11_gram614_run8_eq : (box36653_11_gram614_run0.bind (run row36653Orientation.signs 3 0x618464308130)) = box36653_11_gram614_run8 := by decide +kernel

private theorem box36653_11_gram614_run : box36653_11_gram613_left.bind (run row36653Orientation.signs 11 0x61846430813065206120312060524051215054105310) = box36653_11_gram614_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x61846430813065206120312060524051215054105310 box36653_11_gram614_run0_eq (box36653_11_gram614_run8_eq)

private def box36653_11_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram614_run8 0 0 0 8 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram614_left : Option (Grid 11) := box36653_11_gram614_leftRows.map Grid.ofRows
private theorem box36653_11_gram614_left_eq : splitChild? row36653Orientation.signs box36653_11_gram614_run8 0 0 0 8 (174423483979417) false = box36653_11_gram614_left := by decide +kernel

private def box36653_11_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram614_run8 0 0 0 8 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram614_right : Option (Grid 11) := box36653_11_gram614_rightRows.map Grid.ofRows
private theorem box36653_11_gram614_right_eq : splitChild? row36653Orientation.signs box36653_11_gram614_run8 0 0 0 8 (174423483979417) true = box36653_11_gram614_right := by decide +kernel

private def box36653_11_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram614_left.bind (run row36653Orientation.signs 8 0x106565848564605454634063645361536543614350626052405165315431436031606520532053a8a3546143605232614051653154314380536031606520612053a8a3546543614360524051438053406520541053a8a384618440836052643143803180))).map Grid.toRows)
private def box36653_11_gram615_run0 : Option (Grid 11) := box36653_11_gram615_run0Rows.map Grid.ofRows
private theorem box36653_11_gram615_run0_eq : (box36653_11_gram614_left.bind (run row36653Orientation.signs 8 0x106565848564605454634063645361536543614350626052405165315431436031606520532053a8a3546143605232614051653154314380536031606520612053a8a3546543614360524051438053406520541053a8a384618440836052643143803180)) = box36653_11_gram615_run0 := by decide +kernel

private def box36653_11_gram615_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram615_run0.bind (run row36653Orientation.signs 8 0x106565848564605454634063645361536543614350626052405165315431436031606520532053a8a3546143605232614051653154314380536031606520612053a8a35465436143605240514380534065205410))).map Grid.toRows)
private def box36653_11_gram615_run8 : Option (Grid 11) := box36653_11_gram615_run8Rows.map Grid.ofRows
private theorem box36653_11_gram615_run8_eq : (box36653_11_gram615_run0.bind (run row36653Orientation.signs 8 0x106565848564605454634063645361536543614350626052405165315431436031606520532053a8a3546143605232614051653154314380536031606520612053a8a35465436143605240514380534065205410)) = box36653_11_gram615_run8 := by decide +kernel

private def box36653_11_gram615_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram615_run8.bind (run row36653Orientation.signs 8 0x106565848564605454634063645361536543614350626052405165315431436031606520532053a8a3546143605232614051653154314380536031606520612053a8a354))).map Grid.toRows)
private def box36653_11_gram615_run16 : Option (Grid 11) := box36653_11_gram615_run16Rows.map Grid.ofRows
private theorem box36653_11_gram615_run16_eq : (box36653_11_gram615_run8.bind (run row36653Orientation.signs 8 0x106565848564605454634063645361536543614350626052405165315431436031606520532053a8a3546143605232614051653154314380536031606520612053a8a354)) = box36653_11_gram615_run16 := by decide +kernel

private def box36653_11_gram615_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram615_run16.bind (run row36653Orientation.signs 8 0x106565848564605454634063645361536543614350626052405165315431436031606520532053a8a35461436052326140516531))).map Grid.toRows)
private def box36653_11_gram615_run24 : Option (Grid 11) := box36653_11_gram615_run24Rows.map Grid.ofRows
private theorem box36653_11_gram615_run24_eq : (box36653_11_gram615_run16.bind (run row36653Orientation.signs 8 0x106565848564605454634063645361536543614350626052405165315431436031606520532053a8a35461436052326140516531)) = box36653_11_gram615_run24 := by decide +kernel

private def box36653_11_gram615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram615_run24.bind (run row36653Orientation.signs 8 0x106565848564605454634063645361536543614350626052405165315431436031606520))).map Grid.toRows)
private def box36653_11_gram615_run32 : Option (Grid 11) := box36653_11_gram615_run32Rows.map Grid.ofRows
private theorem box36653_11_gram615_run32_eq : (box36653_11_gram615_run24.bind (run row36653Orientation.signs 8 0x106565848564605454634063645361536543614350626052405165315431436031606520)) = box36653_11_gram615_run32 := by decide +kernel

private def box36653_11_gram615_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram615_run32.bind (run row36653Orientation.signs 8 0x1065658485646054546340636453615365436143))).map Grid.toRows)
private def box36653_11_gram615_run40 : Option (Grid 11) := box36653_11_gram615_run40Rows.map Grid.ofRows
private theorem box36653_11_gram615_run40_eq : (box36653_11_gram615_run32.bind (run row36653Orientation.signs 8 0x1065658485646054546340636453615365436143)) = box36653_11_gram615_run40 := by decide +kernel

private def box36653_11_gram615_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram615_run40.bind (run row36653Orientation.signs 2 0x10656584))).map Grid.toRows)
private def box36653_11_gram615_run48 : Option (Grid 11) := box36653_11_gram615_run48Rows.map Grid.ofRows
private theorem box36653_11_gram615_run48_eq : (box36653_11_gram615_run40.bind (run row36653Orientation.signs 2 0x10656584)) = box36653_11_gram615_run48 := by decide +kernel

private theorem box36653_11_gram615_run : box36653_11_gram614_left.bind (run row36653Orientation.signs 50 0x106565848564605454634063645361536543614350626052405165315431436031606520532053a8a3546143605232614051653154314380536031606520612053a8a3546543614360524051438053406520541053a8a384618440836052643143803180) = box36653_11_gram615_run48 :=
  run_from_eq row36653Orientation.signs 8 42 0x106565848564605454634063645361536543614350626052405165315431436031606520532053a8a3546143605232614051653154314380536031606520612053a8a3546543614360524051438053406520541053a8a384618440836052643143803180 box36653_11_gram615_run0_eq (run_from_eq row36653Orientation.signs 8 34 0x106565848564605454634063645361536543614350626052405165315431436031606520532053a8a3546143605232614051653154314380536031606520612053a8a35465436143605240514380534065205410 box36653_11_gram615_run8_eq (run_from_eq row36653Orientation.signs 8 26 0x106565848564605454634063645361536543614350626052405165315431436031606520532053a8a3546143605232614051653154314380536031606520612053a8a354 box36653_11_gram615_run16_eq (run_from_eq row36653Orientation.signs 8 18 0x106565848564605454634063645361536543614350626052405165315431436031606520532053a8a35461436052326140516531 box36653_11_gram615_run24_eq (run_from_eq row36653Orientation.signs 8 10 0x106565848564605454634063645361536543614350626052405165315431436031606520 box36653_11_gram615_run32_eq (run_from_eq row36653Orientation.signs 8 2 0x1065658485646054546340636453615365436143 box36653_11_gram615_run40_eq (box36653_11_gram615_run48_eq))))))

def box36653_11_gram615 : Tree 11 := .close 50 0x106565848564605454634063645361536543614350626052405165315431436031606520532053a8a3546143605232614051653154314380536031606520612053a8a3546543614360524051438053406520541053a8a384618440836052643143803180
private theorem box36653_11_gram615_checked : box36653_11_gram615.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram614_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram615_run (by decide +kernel)

private def box36653_11_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram614_right.bind (run row36653Orientation.signs 8 0x63414360316061206184605264316580438031808130))).map Grid.toRows)
private def box36653_11_gram616_run0 : Option (Grid 11) := box36653_11_gram616_run0Rows.map Grid.ofRows
private theorem box36653_11_gram616_run0_eq : (box36653_11_gram614_right.bind (run row36653Orientation.signs 8 0x63414360316061206184605264316580438031808130)) = box36653_11_gram616_run0 := by decide +kernel

private def box36653_11_gram616_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram616_run0.bind (run row36653Orientation.signs 3 0x634143603160))).map Grid.toRows)
private def box36653_11_gram616_run8 : Option (Grid 11) := box36653_11_gram616_run8Rows.map Grid.ofRows
private theorem box36653_11_gram616_run8_eq : (box36653_11_gram616_run0.bind (run row36653Orientation.signs 3 0x634143603160)) = box36653_11_gram616_run8 := by decide +kernel

private theorem box36653_11_gram616_run : box36653_11_gram614_right.bind (run row36653Orientation.signs 11 0x63414360316061206184605264316580438031808130) = box36653_11_gram616_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x63414360316061206184605264316580438031808130 box36653_11_gram616_run0_eq (box36653_11_gram616_run8_eq)

def box36653_11_gram616 : Tree 11 := .close 11 0x63414360316061206184605264316580438031808130
private theorem box36653_11_gram616_checked : box36653_11_gram616.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram614_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram616_run (by decide +kernel)

def box36653_11_gram614 : Tree 11 := .split 11 0x61846430813065206120312060524051215054105310 0 8 (174423483979417) box36653_11_gram615 box36653_11_gram616
private theorem box36653_11_gram614_checked : box36653_11_gram614.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram613_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram614_run box36653_11_gram614_left_eq box36653_11_gram614_right_eq box36653_11_gram615_checked box36653_11_gram616_checked

private def box36653_11_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram613_right.bind (run row36653Orientation.signs 8 0x5410548640636453605240515341504154314380536031606520651053a854866184a3544063815360524051643154314380536031608130652061203120651053a86184a35460524051438053603260a3406430813065206120312054104085a084a0546052405165802150652053205410))).map Grid.toRows)
private def box36653_11_gram617_run0 : Option (Grid 11) := box36653_11_gram617_run0Rows.map Grid.ofRows
private theorem box36653_11_gram617_run0_eq : (box36653_11_gram613_right.bind (run row36653Orientation.signs 8 0x5410548640636453605240515341504154314380536031606520651053a854866184a3544063815360524051643154314380536031608130652061203120651053a86184a35460524051438053603260a3406430813065206120312054104085a084a0546052405165802150652053205410)) = box36653_11_gram617_run0 := by decide +kernel

private def box36653_11_gram617_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram617_run0.bind (run row36653Orientation.signs 8 0x5410548640636453605240515341504154314380536031606520651053a854866184a3544063815360524051643154314380536031608130652061203120651053a86184a35460524051438053603260a3406430813065206120312054104085a084))).map Grid.toRows)
private def box36653_11_gram617_run8 : Option (Grid 11) := box36653_11_gram617_run8Rows.map Grid.ofRows
private theorem box36653_11_gram617_run8_eq : (box36653_11_gram617_run0.bind (run row36653Orientation.signs 8 0x5410548640636453605240515341504154314380536031606520651053a854866184a3544063815360524051643154314380536031608130652061203120651053a86184a35460524051438053603260a3406430813065206120312054104085a084)) = box36653_11_gram617_run8 := by decide +kernel

private def box36653_11_gram617_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram617_run8.bind (run row36653Orientation.signs 8 0x5410548640636453605240515341504154314380536031606520651053a854866184a3544063815360524051643154314380536031608130652061203120651053a86184a35460524051438053603260a340))).map Grid.toRows)
private def box36653_11_gram617_run16 : Option (Grid 11) := box36653_11_gram617_run16Rows.map Grid.ofRows
private theorem box36653_11_gram617_run16_eq : (box36653_11_gram617_run8.bind (run row36653Orientation.signs 8 0x5410548640636453605240515341504154314380536031606520651053a854866184a3544063815360524051643154314380536031608130652061203120651053a86184a35460524051438053603260a340)) = box36653_11_gram617_run16 := by decide +kernel

private def box36653_11_gram617_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram617_run16.bind (run row36653Orientation.signs 8 0x5410548640636453605240515341504154314380536031606520651053a854866184a3544063815360524051643154314380536031608130652061203120651053a8))).map Grid.toRows)
private def box36653_11_gram617_run24 : Option (Grid 11) := box36653_11_gram617_run24Rows.map Grid.ofRows
private theorem box36653_11_gram617_run24_eq : (box36653_11_gram617_run16.bind (run row36653Orientation.signs 8 0x5410548640636453605240515341504154314380536031606520651053a854866184a3544063815360524051643154314380536031608130652061203120651053a8)) = box36653_11_gram617_run24 := by decide +kernel

private def box36653_11_gram617_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram617_run24.bind (run row36653Orientation.signs 8 0x5410548640636453605240515341504154314380536031606520651053a854866184a3544063815360524051643154314380))).map Grid.toRows)
private def box36653_11_gram617_run32 : Option (Grid 11) := box36653_11_gram617_run32Rows.map Grid.ofRows
private theorem box36653_11_gram617_run32_eq : (box36653_11_gram617_run24.bind (run row36653Orientation.signs 8 0x5410548640636453605240515341504154314380536031606520651053a854866184a3544063815360524051643154314380)) = box36653_11_gram617_run32 := by decide +kernel

private def box36653_11_gram617_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram617_run32.bind (run row36653Orientation.signs 8 0x5410548640636453605240515341504154314380536031606520651053a854866184))).map Grid.toRows)
private def box36653_11_gram617_run40 : Option (Grid 11) := box36653_11_gram617_run40Rows.map Grid.ofRows
private theorem box36653_11_gram617_run40_eq : (box36653_11_gram617_run32.bind (run row36653Orientation.signs 8 0x5410548640636453605240515341504154314380536031606520651053a854866184)) = box36653_11_gram617_run40 := by decide +kernel

private def box36653_11_gram617_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram617_run40.bind (run row36653Orientation.signs 8 0x541054864063645360524051534150415431))).map Grid.toRows)
private def box36653_11_gram617_run48 : Option (Grid 11) := box36653_11_gram617_run48Rows.map Grid.ofRows
private theorem box36653_11_gram617_run48_eq : (box36653_11_gram617_run40.bind (run row36653Orientation.signs 8 0x541054864063645360524051534150415431)) = box36653_11_gram617_run48 := by decide +kernel

private def box36653_11_gram617_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram617_run48.bind (run row36653Orientation.signs 1 0x5410))).map Grid.toRows)
private def box36653_11_gram617_run56 : Option (Grid 11) := box36653_11_gram617_run56Rows.map Grid.ofRows
private theorem box36653_11_gram617_run56_eq : (box36653_11_gram617_run48.bind (run row36653Orientation.signs 1 0x5410)) = box36653_11_gram617_run56 := by decide +kernel

private theorem box36653_11_gram617_run : box36653_11_gram613_right.bind (run row36653Orientation.signs 57 0x5410548640636453605240515341504154314380536031606520651053a854866184a3544063815360524051643154314380536031608130652061203120651053a86184a35460524051438053603260a3406430813065206120312054104085a084a0546052405165802150652053205410) = box36653_11_gram617_run56 :=
  run_from_eq row36653Orientation.signs 8 49 0x5410548640636453605240515341504154314380536031606520651053a854866184a3544063815360524051643154314380536031608130652061203120651053a86184a35460524051438053603260a3406430813065206120312054104085a084a0546052405165802150652053205410 box36653_11_gram617_run0_eq (run_from_eq row36653Orientation.signs 8 41 0x5410548640636453605240515341504154314380536031606520651053a854866184a3544063815360524051643154314380536031608130652061203120651053a86184a35460524051438053603260a3406430813065206120312054104085a084 box36653_11_gram617_run8_eq (run_from_eq row36653Orientation.signs 8 33 0x5410548640636453605240515341504154314380536031606520651053a854866184a3544063815360524051643154314380536031608130652061203120651053a86184a35460524051438053603260a340 box36653_11_gram617_run16_eq (run_from_eq row36653Orientation.signs 8 25 0x5410548640636453605240515341504154314380536031606520651053a854866184a3544063815360524051643154314380536031608130652061203120651053a8 box36653_11_gram617_run24_eq (run_from_eq row36653Orientation.signs 8 17 0x5410548640636453605240515341504154314380536031606520651053a854866184a3544063815360524051643154314380 box36653_11_gram617_run32_eq (run_from_eq row36653Orientation.signs 8 9 0x5410548640636453605240515341504154314380536031606520651053a854866184 box36653_11_gram617_run40_eq (run_from_eq row36653Orientation.signs 8 1 0x541054864063645360524051534150415431 box36653_11_gram617_run48_eq (box36653_11_gram617_run56_eq)))))))

def box36653_11_gram617 : Tree 11 := .close 57 0x5410548640636453605240515341504154314380536031606520651053a854866184a3544063815360524051643154314380536031608130652061203120651053a86184a35460524051438053603260a3406430813065206120312054104085a084a0546052405165802150652053205410
private theorem box36653_11_gram617_checked : box36653_11_gram617.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram613_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram617_run (by decide +kernel)

def box36653_11_gram613 : Tree 11 := .split 3 0x326060526580 0 5 (174423483979417) box36653_11_gram614 box36653_11_gram617
private theorem box36653_11_gram613_checked : box36653_11_gram613.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram612_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram613_run box36653_11_gram613_left_eq box36653_11_gram613_right_eq box36653_11_gram614_checked box36653_11_gram617_checked

private def box36653_11_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram612_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_11_gram618_run0 : Option (Grid 11) := box36653_11_gram618_run0Rows.map Grid.ofRows
private theorem box36653_11_gram618_run0_eq : (box36653_11_gram612_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_11_gram618_run0 := by decide +kernel

private theorem box36653_11_gram618_run : box36653_11_gram612_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_11_gram618_run0 :=
  box36653_11_gram618_run0_eq

private def box36653_11_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram618_run0 0 0 0 5 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram618_left : Option (Grid 11) := box36653_11_gram618_leftRows.map Grid.ofRows
private theorem box36653_11_gram618_left_eq : splitChild? row36653Orientation.signs box36653_11_gram618_run0 0 0 0 5 (174423483979417) false = box36653_11_gram618_left := by decide +kernel

private def box36653_11_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram618_run0 0 0 0 5 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram618_right : Option (Grid 11) := box36653_11_gram618_rightRows.map Grid.ofRows
private theorem box36653_11_gram618_right_eq : splitChild? row36653Orientation.signs box36653_11_gram618_run0 0 0 0 5 (174423483979417) true = box36653_11_gram618_right := by decide +kernel

private def box36653_11_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram618_left.bind (run row36653Orientation.signs 8 0x40515410618464834083438553408130612031205410438540512150534053205410))).map Grid.toRows)
private def box36653_11_gram619_run0 : Option (Grid 11) := box36653_11_gram619_run0Rows.map Grid.ofRows
private theorem box36653_11_gram619_run0_eq : (box36653_11_gram618_left.bind (run row36653Orientation.signs 8 0x40515410618464834083438553408130612031205410438540512150534053205410)) = box36653_11_gram619_run0 := by decide +kernel

private def box36653_11_gram619_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram619_run0.bind (run row36653Orientation.signs 8 0x405154106184648340834385534081306120))).map Grid.toRows)
private def box36653_11_gram619_run8 : Option (Grid 11) := box36653_11_gram619_run8Rows.map Grid.ofRows
private theorem box36653_11_gram619_run8_eq : (box36653_11_gram619_run0.bind (run row36653Orientation.signs 8 0x405154106184648340834385534081306120)) = box36653_11_gram619_run8 := by decide +kernel

private def box36653_11_gram619_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram619_run8.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_11_gram619_run16 : Option (Grid 11) := box36653_11_gram619_run16Rows.map Grid.ofRows
private theorem box36653_11_gram619_run16_eq : (box36653_11_gram619_run8.bind (run row36653Orientation.signs 1 0x4051)) = box36653_11_gram619_run16 := by decide +kernel

private theorem box36653_11_gram619_run : box36653_11_gram618_left.bind (run row36653Orientation.signs 17 0x40515410618464834083438553408130612031205410438540512150534053205410) = box36653_11_gram619_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x40515410618464834083438553408130612031205410438540512150534053205410 box36653_11_gram619_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x405154106184648340834385534081306120 box36653_11_gram619_run8_eq (box36653_11_gram619_run16_eq))

private def box36653_11_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram619_run16 0 0 0 8 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram619_left : Option (Grid 11) := box36653_11_gram619_leftRows.map Grid.ofRows
private theorem box36653_11_gram619_left_eq : splitChild? row36653Orientation.signs box36653_11_gram619_run16 0 0 0 8 (174423483979417) false = box36653_11_gram619_left := by decide +kernel

private def box36653_11_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram619_run16 0 0 0 8 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram619_right : Option (Grid 11) := box36653_11_gram619_rightRows.map Grid.ofRows
private theorem box36653_11_gram619_right_eq : splitChild? row36653Orientation.signs box36653_11_gram619_run16 0 0 0 8 (174423483979417) true = box36653_11_gram619_right := by decide +kernel

private def box36653_11_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram619_left.bind (run row36653Orientation.signs 8 0x652065106143605243803160652065104063614360526431438065844083658240516431438082305410618440836431438031808130))).map Grid.toRows)
private def box36653_11_gram620_run0 : Option (Grid 11) := box36653_11_gram620_run0Rows.map Grid.ofRows
private theorem box36653_11_gram620_run0_eq : (box36653_11_gram619_left.bind (run row36653Orientation.signs 8 0x652065106143605243803160652065104063614360526431438065844083658240516431438082305410618440836431438031808130)) = box36653_11_gram620_run0 := by decide +kernel

private def box36653_11_gram620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram620_run0.bind (run row36653Orientation.signs 8 0x6520651061436052438031606520651040636143605264314380658440836582405164314380))).map Grid.toRows)
private def box36653_11_gram620_run8 : Option (Grid 11) := box36653_11_gram620_run8Rows.map Grid.ofRows
private theorem box36653_11_gram620_run8_eq : (box36653_11_gram620_run0.bind (run row36653Orientation.signs 8 0x6520651061436052438031606520651040636143605264314380658440836582405164314380)) = box36653_11_gram620_run8 := by decide +kernel

private def box36653_11_gram620_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram620_run8.bind (run row36653Orientation.signs 8 0x65206510614360524380316065206510406361436052))).map Grid.toRows)
private def box36653_11_gram620_run16 : Option (Grid 11) := box36653_11_gram620_run16Rows.map Grid.ofRows
private theorem box36653_11_gram620_run16_eq : (box36653_11_gram620_run8.bind (run row36653Orientation.signs 8 0x65206510614360524380316065206510406361436052)) = box36653_11_gram620_run16 := by decide +kernel

private def box36653_11_gram620_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram620_run16.bind (run row36653Orientation.signs 3 0x652065106143))).map Grid.toRows)
private def box36653_11_gram620_run24 : Option (Grid 11) := box36653_11_gram620_run24Rows.map Grid.ofRows
private theorem box36653_11_gram620_run24_eq : (box36653_11_gram620_run16.bind (run row36653Orientation.signs 3 0x652065106143)) = box36653_11_gram620_run24 := by decide +kernel

private theorem box36653_11_gram620_run : box36653_11_gram619_left.bind (run row36653Orientation.signs 27 0x652065106143605243803160652065104063614360526431438065844083658240516431438082305410618440836431438031808130) = box36653_11_gram620_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x652065106143605243803160652065104063614360526431438065844083658240516431438082305410618440836431438031808130 box36653_11_gram620_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x6520651061436052438031606520651040636143605264314380658440836582405164314380 box36653_11_gram620_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x65206510614360524380316065206510406361436052 box36653_11_gram620_run16_eq (box36653_11_gram620_run24_eq)))

def box36653_11_gram620 : Tree 11 := .close 27 0x652065106143605243803160652065104063614360526431438065844083658240516431438082305410618440836431438031808130
private theorem box36653_11_gram620_checked : box36653_11_gram620.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram619_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram620_run (by decide +kernel)

private def box36653_11_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram619_right.bind (run row36653Orientation.signs 8 0x6120614360526531316065206120438553a4a3546143605243806520532054103210658461846083408364316580438031808130))).map Grid.toRows)
private def box36653_11_gram621_run0 : Option (Grid 11) := box36653_11_gram621_run0Rows.map Grid.ofRows
private theorem box36653_11_gram621_run0_eq : (box36653_11_gram619_right.bind (run row36653Orientation.signs 8 0x6120614360526531316065206120438553a4a3546143605243806520532054103210658461846083408364316580438031808130)) = box36653_11_gram621_run0 := by decide +kernel

private def box36653_11_gram621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram621_run0.bind (run row36653Orientation.signs 8 0x6120614360526531316065206120438553a4a35461436052438065205320541032106584))).map Grid.toRows)
private def box36653_11_gram621_run8 : Option (Grid 11) := box36653_11_gram621_run8Rows.map Grid.ofRows
private theorem box36653_11_gram621_run8_eq : (box36653_11_gram621_run0.bind (run row36653Orientation.signs 8 0x6120614360526531316065206120438553a4a35461436052438065205320541032106584)) = box36653_11_gram621_run8 := by decide +kernel

private def box36653_11_gram621_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram621_run8.bind (run row36653Orientation.signs 8 0x6120614360526531316065206120438553a4a354))).map Grid.toRows)
private def box36653_11_gram621_run16 : Option (Grid 11) := box36653_11_gram621_run16Rows.map Grid.ofRows
private theorem box36653_11_gram621_run16_eq : (box36653_11_gram621_run8.bind (run row36653Orientation.signs 8 0x6120614360526531316065206120438553a4a354)) = box36653_11_gram621_run16 := by decide +kernel

private def box36653_11_gram621_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram621_run16.bind (run row36653Orientation.signs 2 0x61206143))).map Grid.toRows)
private def box36653_11_gram621_run24 : Option (Grid 11) := box36653_11_gram621_run24Rows.map Grid.ofRows
private theorem box36653_11_gram621_run24_eq : (box36653_11_gram621_run16.bind (run row36653Orientation.signs 2 0x61206143)) = box36653_11_gram621_run24 := by decide +kernel

private theorem box36653_11_gram621_run : box36653_11_gram619_right.bind (run row36653Orientation.signs 26 0x6120614360526531316065206120438553a4a3546143605243806520532054103210658461846083408364316580438031808130) = box36653_11_gram621_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x6120614360526531316065206120438553a4a3546143605243806520532054103210658461846083408364316580438031808130 box36653_11_gram621_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x6120614360526531316065206120438553a4a35461436052438065205320541032106584 box36653_11_gram621_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x6120614360526531316065206120438553a4a354 box36653_11_gram621_run16_eq (box36653_11_gram621_run24_eq)))

def box36653_11_gram621 : Tree 11 := .close 26 0x6120614360526531316065206120438553a4a3546143605243806520532054103210658461846083408364316580438031808130
private theorem box36653_11_gram621_checked : box36653_11_gram621.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram619_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram621_run (by decide +kernel)

def box36653_11_gram619 : Tree 11 := .split 17 0x40515410618464834083438553408130612031205410438540512150534053205410 0 8 (174423483979417) box36653_11_gram620 box36653_11_gram621
private theorem box36653_11_gram619_checked : box36653_11_gram619.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram618_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram619_run box36653_11_gram619_left_eq box36653_11_gram619_right_eq box36653_11_gram620_checked box36653_11_gram621_checked

private def box36653_11_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram618_right.bind (run row36653Orientation.signs 8 0x604360524051504154315360436031606520548664854385658440636143605253603160643065205410658461844083605240516431438565846184643153405410438561844083654340516431534054104385618440836453405153405410438540515340532054103210438540834051438031805340813061203120541040512150652053205410))).map Grid.toRows)
private def box36653_11_gram622_run0 : Option (Grid 11) := box36653_11_gram622_run0Rows.map Grid.ofRows
private theorem box36653_11_gram622_run0_eq : (box36653_11_gram618_right.bind (run row36653Orientation.signs 8 0x604360524051504154315360436031606520548664854385658440636143605253603160643065205410658461844083605240516431438565846184643153405410438561844083654340516431534054104385618440836453405153405410438540515340532054103210438540834051438031805340813061203120541040512150652053205410)) = box36653_11_gram622_run0 := by decide +kernel

private def box36653_11_gram622_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram622_run0.bind (run row36653Orientation.signs 8 0x6043605240515041543153604360316065205486648543856584406361436052536031606430652054106584618440836052405164314385658461846431534054104385618440836543405164315340541043856184408364534051534054104385405153405320541032104385408340514380318053408130))).map Grid.toRows)
private def box36653_11_gram622_run8 : Option (Grid 11) := box36653_11_gram622_run8Rows.map Grid.ofRows
private theorem box36653_11_gram622_run8_eq : (box36653_11_gram622_run0.bind (run row36653Orientation.signs 8 0x6043605240515041543153604360316065205486648543856584406361436052536031606430652054106584618440836052405164314385658461846431534054104385618440836543405164315340541043856184408364534051534054104385405153405320541032104385408340514380318053408130)) = box36653_11_gram622_run8 := by decide +kernel

private def box36653_11_gram622_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram622_run8.bind (run row36653Orientation.signs 8 0x60436052405150415431536043603160652054866485438565844063614360525360316064306520541065846184408360524051643143856584618464315340541043856184408365434051643153405410438561844083645340515340541043854051534053205410))).map Grid.toRows)
private def box36653_11_gram622_run16 : Option (Grid 11) := box36653_11_gram622_run16Rows.map Grid.ofRows
private theorem box36653_11_gram622_run16_eq : (box36653_11_gram622_run8.bind (run row36653Orientation.signs 8 0x60436052405150415431536043603160652054866485438565844063614360525360316064306520541065846184408360524051643143856584618464315340541043856184408365434051643153405410438561844083645340515340541043854051534053205410)) = box36653_11_gram622_run16 := by decide +kernel

private def box36653_11_gram622_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram622_run16.bind (run row36653Orientation.signs 8 0x604360524051504154315360436031606520548664854385658440636143605253603160643065205410658461844083605240516431438565846184643153405410438561844083654340516431534054104385618440836453))).map Grid.toRows)
private def box36653_11_gram622_run24 : Option (Grid 11) := box36653_11_gram622_run24Rows.map Grid.ofRows
private theorem box36653_11_gram622_run24_eq : (box36653_11_gram622_run16.bind (run row36653Orientation.signs 8 0x604360524051504154315360436031606520548664854385658440636143605253603160643065205410658461844083605240516431438565846184643153405410438561844083654340516431534054104385618440836453)) = box36653_11_gram622_run24 := by decide +kernel

private def box36653_11_gram622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram622_run24.bind (run row36653Orientation.signs 8 0x6043605240515041543153604360316065205486648543856584406361436052536031606430652054106584618440836052405164314385658461846431534054104385618440836543))).map Grid.toRows)
private def box36653_11_gram622_run32 : Option (Grid 11) := box36653_11_gram622_run32Rows.map Grid.ofRows
private theorem box36653_11_gram622_run32_eq : (box36653_11_gram622_run24.bind (run row36653Orientation.signs 8 0x6043605240515041543153604360316065205486648543856584406361436052536031606430652054106584618440836052405164314385658461846431534054104385618440836543)) = box36653_11_gram622_run32 := by decide +kernel

private def box36653_11_gram622_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram622_run32.bind (run row36653Orientation.signs 8 0x60436052405150415431536043603160652054866485438565844063614360525360316064306520541065846184408360524051643143856584))).map Grid.toRows)
private def box36653_11_gram622_run40 : Option (Grid 11) := box36653_11_gram622_run40Rows.map Grid.ofRows
private theorem box36653_11_gram622_run40_eq : (box36653_11_gram622_run32.bind (run row36653Orientation.signs 8 0x60436052405150415431536043603160652054866485438565844063614360525360316064306520541065846184408360524051643143856584)) = box36653_11_gram622_run40 := by decide +kernel

private def box36653_11_gram622_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram622_run40.bind (run row36653Orientation.signs 8 0x604360524051504154315360436031606520548664854385658440636143605253603160643065205410))).map Grid.toRows)
private def box36653_11_gram622_run48 : Option (Grid 11) := box36653_11_gram622_run48Rows.map Grid.ofRows
private theorem box36653_11_gram622_run48_eq : (box36653_11_gram622_run40.bind (run row36653Orientation.signs 8 0x604360524051504154315360436031606520548664854385658440636143605253603160643065205410)) = box36653_11_gram622_run48 := by decide +kernel

private def box36653_11_gram622_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram622_run48.bind (run row36653Orientation.signs 8 0x6043605240515041543153604360316065205486648543856584))).map Grid.toRows)
private def box36653_11_gram622_run56 : Option (Grid 11) := box36653_11_gram622_run56Rows.map Grid.ofRows
private theorem box36653_11_gram622_run56_eq : (box36653_11_gram622_run48.bind (run row36653Orientation.signs 8 0x6043605240515041543153604360316065205486648543856584)) = box36653_11_gram622_run56 := by decide +kernel

private def box36653_11_gram622_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram622_run56.bind (run row36653Orientation.signs 5 0x60436052405150415431))).map Grid.toRows)
private def box36653_11_gram622_run64 : Option (Grid 11) := box36653_11_gram622_run64Rows.map Grid.ofRows
private theorem box36653_11_gram622_run64_eq : (box36653_11_gram622_run56.bind (run row36653Orientation.signs 5 0x60436052405150415431)) = box36653_11_gram622_run64 := by decide +kernel

private theorem box36653_11_gram622_run : box36653_11_gram618_right.bind (run row36653Orientation.signs 69 0x604360524051504154315360436031606520548664854385658440636143605253603160643065205410658461844083605240516431438565846184643153405410438561844083654340516431534054104385618440836453405153405410438540515340532054103210438540834051438031805340813061203120541040512150652053205410) = box36653_11_gram622_run64 :=
  run_from_eq row36653Orientation.signs 8 61 0x604360524051504154315360436031606520548664854385658440636143605253603160643065205410658461844083605240516431438565846184643153405410438561844083654340516431534054104385618440836453405153405410438540515340532054103210438540834051438031805340813061203120541040512150652053205410 box36653_11_gram622_run0_eq (run_from_eq row36653Orientation.signs 8 53 0x6043605240515041543153604360316065205486648543856584406361436052536031606430652054106584618440836052405164314385658461846431534054104385618440836543405164315340541043856184408364534051534054104385405153405320541032104385408340514380318053408130 box36653_11_gram622_run8_eq (run_from_eq row36653Orientation.signs 8 45 0x60436052405150415431536043603160652054866485438565844063614360525360316064306520541065846184408360524051643143856584618464315340541043856184408365434051643153405410438561844083645340515340541043854051534053205410 box36653_11_gram622_run16_eq (run_from_eq row36653Orientation.signs 8 37 0x604360524051504154315360436031606520548664854385658440636143605253603160643065205410658461844083605240516431438565846184643153405410438561844083654340516431534054104385618440836453 box36653_11_gram622_run24_eq (run_from_eq row36653Orientation.signs 8 29 0x6043605240515041543153604360316065205486648543856584406361436052536031606430652054106584618440836052405164314385658461846431534054104385618440836543 box36653_11_gram622_run32_eq (run_from_eq row36653Orientation.signs 8 21 0x60436052405150415431536043603160652054866485438565844063614360525360316064306520541065846184408360524051643143856584 box36653_11_gram622_run40_eq (run_from_eq row36653Orientation.signs 8 13 0x604360524051504154315360436031606520548664854385658440636143605253603160643065205410 box36653_11_gram622_run48_eq (run_from_eq row36653Orientation.signs 8 5 0x6043605240515041543153604360316065205486648543856584 box36653_11_gram622_run56_eq (box36653_11_gram622_run64_eq))))))))

def box36653_11_gram622 : Tree 11 := .close 69 0x604360524051504154315360436031606520548664854385658440636143605253603160643065205410658461844083605240516431438565846184643153405410438561844083654340516431534054104385618440836453405153405410438540515340532054103210438540834051438031805340813061203120541040512150652053205410
private theorem box36653_11_gram622_checked : box36653_11_gram622.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram618_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram622_run (by decide +kernel)

def box36653_11_gram618 : Tree 11 := .split 1 0x53a8 0 5 (174423483979417) box36653_11_gram619 box36653_11_gram622
private theorem box36653_11_gram618_checked : box36653_11_gram618.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram612_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram618_run box36653_11_gram618_left_eq box36653_11_gram618_right_eq box36653_11_gram619_checked box36653_11_gram622_checked

def box36653_11_gram612 : Tree 11 := .split 6 0x438040834380326060834083 5 8 (-49660330265027) box36653_11_gram613 box36653_11_gram618
theorem box36653_11_gram612_checked : box36653_11_gram612.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram544_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram612_run box36653_11_gram612_left_eq box36653_11_gram612_right_eq box36653_11_gram613_checked box36653_11_gram618_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
