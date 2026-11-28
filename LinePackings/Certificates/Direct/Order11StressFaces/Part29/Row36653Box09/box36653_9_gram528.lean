module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

/-! # Gram checks for row 36653 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_9_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram460_right.bind (run row36653Orientation.signs 8 0xa0844083405143805410405154104083405143803260541060834083))).map Grid.toRows)
private def box36653_9_gram528_run0 : Option (Grid 11) := box36653_9_gram528_run0Rows.map Grid.ofRows
private theorem box36653_9_gram528_run0_eq : (box36653_9_gram460_right.bind (run row36653Orientation.signs 8 0xa0844083405143805410405154104083405143803260541060834083)) = box36653_9_gram528_run0 := by decide +kernel

private def box36653_9_gram528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram528_run0.bind (run row36653Orientation.signs 6 0xa08440834051438054104051))).map Grid.toRows)
private def box36653_9_gram528_run8 : Option (Grid 11) := box36653_9_gram528_run8Rows.map Grid.ofRows
private theorem box36653_9_gram528_run8_eq : (box36653_9_gram528_run0.bind (run row36653Orientation.signs 6 0xa08440834051438054104051)) = box36653_9_gram528_run8 := by decide +kernel

private theorem box36653_9_gram528_run : box36653_9_gram460_right.bind (run row36653Orientation.signs 14 0xa0844083405143805410405154104083405143803260541060834083) = box36653_9_gram528_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa0844083405143805410405154104083405143803260541060834083 box36653_9_gram528_run0_eq (box36653_9_gram528_run8_eq)

private def box36653_9_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram528_run8 0 0 5 8 (-47626367285480) false).map Grid.toRows)
private def box36653_9_gram528_left : Option (Grid 11) := box36653_9_gram528_leftRows.map Grid.ofRows
private theorem box36653_9_gram528_left_eq : splitChild? row36653Orientation.signs box36653_9_gram528_run8 0 0 5 8 (-47626367285480) false = box36653_9_gram528_left := by decide +kernel

private def box36653_9_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram528_run8 0 0 5 8 (-47626367285480) true).map Grid.toRows)
private def box36653_9_gram528_right : Option (Grid 11) := box36653_9_gram528_rightRows.map Grid.ofRows
private theorem box36653_9_gram528_right_eq : splitChild? row36653Orientation.signs box36653_9_gram528_run8 0 0 5 8 (-47626367285480) true = box36653_9_gram528_right := by decide +kernel

private theorem box36653_9_gram529_run : box36653_9_gram528_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram528_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram528_left

private def box36653_9_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram528_left 0 0 0 5 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram529_left : Option (Grid 11) := box36653_9_gram529_leftRows.map Grid.ofRows
private theorem box36653_9_gram529_left_eq : splitChild? row36653Orientation.signs box36653_9_gram528_left 0 0 0 5 (173368048372834) false = box36653_9_gram529_left := by decide +kernel

private def box36653_9_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram528_left 0 0 0 5 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram529_right : Option (Grid 11) := box36653_9_gram529_rightRows.map Grid.ofRows
private theorem box36653_9_gram529_right_eq : splitChild? row36653Orientation.signs box36653_9_gram528_left 0 0 0 5 (173368048372834) true = box36653_9_gram529_right := by decide +kernel

private def box36653_9_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram529_left.bind (run row36653Orientation.signs 4 0x4051215053205410))).map Grid.toRows)
private def box36653_9_gram530_run0 : Option (Grid 11) := box36653_9_gram530_run0Rows.map Grid.ofRows
private theorem box36653_9_gram530_run0_eq : (box36653_9_gram529_left.bind (run row36653Orientation.signs 4 0x4051215053205410)) = box36653_9_gram530_run0 := by decide +kernel

private theorem box36653_9_gram530_run : box36653_9_gram529_left.bind (run row36653Orientation.signs 4 0x4051215053205410) = box36653_9_gram530_run0 :=
  box36653_9_gram530_run0_eq

private def box36653_9_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram530_run0 0 0 0 8 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram530_left : Option (Grid 11) := box36653_9_gram530_leftRows.map Grid.ofRows
private theorem box36653_9_gram530_left_eq : splitChild? row36653Orientation.signs box36653_9_gram530_run0 0 0 0 8 (173368048372834) false = box36653_9_gram530_left := by decide +kernel

private def box36653_9_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram530_run0 0 0 0 8 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram530_right : Option (Grid 11) := box36653_9_gram530_rightRows.map Grid.ofRows
private theorem box36653_9_gram530_right_eq : splitChild? row36653Orientation.signs box36653_9_gram530_run0 0 0 0 8 (173368048372834) true = box36653_9_gram530_right := by decide +kernel

private def box36653_9_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram530_left.bind (run row36653Orientation.signs 8 0x50415463406360524380536065204063654360526520541053a8a354408365436052405143805340541053a8a384408365804380))).map Grid.toRows)
private def box36653_9_gram531_run0 : Option (Grid 11) := box36653_9_gram531_run0Rows.map Grid.ofRows
private theorem box36653_9_gram531_run0_eq : (box36653_9_gram530_left.bind (run row36653Orientation.signs 8 0x50415463406360524380536065204063654360526520541053a8a354408365436052405143805340541053a8a384408365804380)) = box36653_9_gram531_run0 := by decide +kernel

private def box36653_9_gram531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram531_run0.bind (run row36653Orientation.signs 8 0x50415463406360524380536065204063654360526520541053a8a3544083654360524051))).map Grid.toRows)
private def box36653_9_gram531_run8 : Option (Grid 11) := box36653_9_gram531_run8Rows.map Grid.ofRows
private theorem box36653_9_gram531_run8_eq : (box36653_9_gram531_run0.bind (run row36653Orientation.signs 8 0x50415463406360524380536065204063654360526520541053a8a3544083654360524051)) = box36653_9_gram531_run8 := by decide +kernel

private def box36653_9_gram531_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram531_run8.bind (run row36653Orientation.signs 8 0x5041546340636052438053606520406365436052))).map Grid.toRows)
private def box36653_9_gram531_run16 : Option (Grid 11) := box36653_9_gram531_run16Rows.map Grid.ofRows
private theorem box36653_9_gram531_run16_eq : (box36653_9_gram531_run8.bind (run row36653Orientation.signs 8 0x5041546340636052438053606520406365436052)) = box36653_9_gram531_run16 := by decide +kernel

private def box36653_9_gram531_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram531_run16.bind (run row36653Orientation.signs 2 0x50415463))).map Grid.toRows)
private def box36653_9_gram531_run24 : Option (Grid 11) := box36653_9_gram531_run24Rows.map Grid.ofRows
private theorem box36653_9_gram531_run24_eq : (box36653_9_gram531_run16.bind (run row36653Orientation.signs 2 0x50415463)) = box36653_9_gram531_run24 := by decide +kernel

private theorem box36653_9_gram531_run : box36653_9_gram530_left.bind (run row36653Orientation.signs 26 0x50415463406360524380536065204063654360526520541053a8a354408365436052405143805340541053a8a384408365804380) = box36653_9_gram531_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x50415463406360524380536065204063654360526520541053a8a354408365436052405143805340541053a8a384408365804380 box36653_9_gram531_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x50415463406360524380536065204063654360526520541053a8a3544083654360524051 box36653_9_gram531_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x5041546340636052438053606520406365436052 box36653_9_gram531_run16_eq (box36653_9_gram531_run24_eq)))

def box36653_9_gram531 : Tree 11 := .close 26 0x50415463406360524380536065204063654360526520541053a8a354408365436052405143805340541053a8a384408365804380
private theorem box36653_9_gram531_checked : box36653_9_gram531.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram530_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram531_run (by decide +kernel)

private def box36653_9_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram530_right.bind (run row36653Orientation.signs 8 0x631063a8a685316553a4a354a6436143605253604360316065205410618464834063615260526580438081508120))).map Grid.toRows)
private def box36653_9_gram532_run0 : Option (Grid 11) := box36653_9_gram532_run0Rows.map Grid.ofRows
private theorem box36653_9_gram532_run0_eq : (box36653_9_gram530_right.bind (run row36653Orientation.signs 8 0x631063a8a685316553a4a354a6436143605253604360316065205410618464834063615260526580438081508120)) = box36653_9_gram532_run0 := by decide +kernel

private def box36653_9_gram532_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram532_run0.bind (run row36653Orientation.signs 8 0x631063a8a685316553a4a354a64361436052536043603160652054106184))).map Grid.toRows)
private def box36653_9_gram532_run8 : Option (Grid 11) := box36653_9_gram532_run8Rows.map Grid.ofRows
private theorem box36653_9_gram532_run8_eq : (box36653_9_gram532_run0.bind (run row36653Orientation.signs 8 0x631063a8a685316553a4a354a64361436052536043603160652054106184)) = box36653_9_gram532_run8 := by decide +kernel

private def box36653_9_gram532_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram532_run8.bind (run row36653Orientation.signs 7 0x631063a8a685316553a4a354a643))).map Grid.toRows)
private def box36653_9_gram532_run16 : Option (Grid 11) := box36653_9_gram532_run16Rows.map Grid.ofRows
private theorem box36653_9_gram532_run16_eq : (box36653_9_gram532_run8.bind (run row36653Orientation.signs 7 0x631063a8a685316553a4a354a643)) = box36653_9_gram532_run16 := by decide +kernel

private theorem box36653_9_gram532_run : box36653_9_gram530_right.bind (run row36653Orientation.signs 23 0x631063a8a685316553a4a354a6436143605253604360316065205410618464834063615260526580438081508120) = box36653_9_gram532_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x631063a8a685316553a4a354a6436143605253604360316065205410618464834063615260526580438081508120 box36653_9_gram532_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x631063a8a685316553a4a354a64361436052536043603160652054106184 box36653_9_gram532_run8_eq (box36653_9_gram532_run16_eq))

def box36653_9_gram532 : Tree 11 := .close 23 0x631063a8a685316553a4a354a6436143605253604360316065205410618464834063615260526580438081508120
private theorem box36653_9_gram532_checked : box36653_9_gram532.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram530_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram532_run (by decide +kernel)

def box36653_9_gram530 : Tree 11 := .split 4 0x4051215053205410 0 8 (173368048372834) box36653_9_gram531 box36653_9_gram532
private theorem box36653_9_gram530_checked : box36653_9_gram530.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram529_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram530_run box36653_9_gram530_left_eq box36653_9_gram530_right_eq box36653_9_gram531_checked box36653_9_gram532_checked

private def box36653_9_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram529_right.bind (run row36653Orientation.signs 8 0x54105486658454634063645360524051534154314380536031606520651053a85486a35440636143605240516431316065206120312065105410614360524380536032603160a34064306520618460524051643081306520612031205410a0546052405165802150652053205410))).map Grid.toRows)
private def box36653_9_gram533_run0 : Option (Grid 11) := box36653_9_gram533_run0Rows.map Grid.ofRows
private theorem box36653_9_gram533_run0_eq : (box36653_9_gram529_right.bind (run row36653Orientation.signs 8 0x54105486658454634063645360524051534154314380536031606520651053a85486a35440636143605240516431316065206120312065105410614360524380536032603160a34064306520618460524051643081306520612031205410a0546052405165802150652053205410)) = box36653_9_gram533_run0 := by decide +kernel

private def box36653_9_gram533_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram533_run0.bind (run row36653Orientation.signs 8 0x54105486658454634063645360524051534154314380536031606520651053a85486a35440636143605240516431316065206120312065105410614360524380536032603160a34064306520618460524051643081306520612031205410))).map Grid.toRows)
private def box36653_9_gram533_run8 : Option (Grid 11) := box36653_9_gram533_run8Rows.map Grid.ofRows
private theorem box36653_9_gram533_run8_eq : (box36653_9_gram533_run0.bind (run row36653Orientation.signs 8 0x54105486658454634063645360524051534154314380536031606520651053a85486a35440636143605240516431316065206120312065105410614360524380536032603160a34064306520618460524051643081306520612031205410)) = box36653_9_gram533_run8 := by decide +kernel

private def box36653_9_gram533_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram533_run8.bind (run row36653Orientation.signs 8 0x54105486658454634063645360524051534154314380536031606520651053a85486a35440636143605240516431316065206120312065105410614360524380536032603160a340643065206184))).map Grid.toRows)
private def box36653_9_gram533_run16 : Option (Grid 11) := box36653_9_gram533_run16Rows.map Grid.ofRows
private theorem box36653_9_gram533_run16_eq : (box36653_9_gram533_run8.bind (run row36653Orientation.signs 8 0x54105486658454634063645360524051534154314380536031606520651053a85486a35440636143605240516431316065206120312065105410614360524380536032603160a340643065206184)) = box36653_9_gram533_run16 := by decide +kernel

private def box36653_9_gram533_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram533_run16.bind (run row36653Orientation.signs 8 0x54105486658454634063645360524051534154314380536031606520651053a85486a3544063614360524051643131606520612031206510541061436052))).map Grid.toRows)
private def box36653_9_gram533_run24 : Option (Grid 11) := box36653_9_gram533_run24Rows.map Grid.ofRows
private theorem box36653_9_gram533_run24_eq : (box36653_9_gram533_run16.bind (run row36653Orientation.signs 8 0x54105486658454634063645360524051534154314380536031606520651053a85486a3544063614360524051643131606520612031206510541061436052)) = box36653_9_gram533_run24 := by decide +kernel

private def box36653_9_gram533_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram533_run24.bind (run row36653Orientation.signs 8 0x54105486658454634063645360524051534154314380536031606520651053a85486a35440636143605240516431))).map Grid.toRows)
private def box36653_9_gram533_run32 : Option (Grid 11) := box36653_9_gram533_run32Rows.map Grid.ofRows
private theorem box36653_9_gram533_run32_eq : (box36653_9_gram533_run24.bind (run row36653Orientation.signs 8 0x54105486658454634063645360524051534154314380536031606520651053a85486a35440636143605240516431)) = box36653_9_gram533_run32 := by decide +kernel

private def box36653_9_gram533_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram533_run32.bind (run row36653Orientation.signs 8 0x541054866584546340636453605240515341543143805360316065206510))).map Grid.toRows)
private def box36653_9_gram533_run40 : Option (Grid 11) := box36653_9_gram533_run40Rows.map Grid.ofRows
private theorem box36653_9_gram533_run40_eq : (box36653_9_gram533_run32.bind (run row36653Orientation.signs 8 0x541054866584546340636453605240515341543143805360316065206510)) = box36653_9_gram533_run40 := by decide +kernel

private def box36653_9_gram533_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram533_run40.bind (run row36653Orientation.signs 7 0x5410548665845463406364536052))).map Grid.toRows)
private def box36653_9_gram533_run48 : Option (Grid 11) := box36653_9_gram533_run48Rows.map Grid.ofRows
private theorem box36653_9_gram533_run48_eq : (box36653_9_gram533_run40.bind (run row36653Orientation.signs 7 0x5410548665845463406364536052)) = box36653_9_gram533_run48 := by decide +kernel

private theorem box36653_9_gram533_run : box36653_9_gram529_right.bind (run row36653Orientation.signs 55 0x54105486658454634063645360524051534154314380536031606520651053a85486a35440636143605240516431316065206120312065105410614360524380536032603160a34064306520618460524051643081306520612031205410a0546052405165802150652053205410) = box36653_9_gram533_run48 :=
  run_from_eq row36653Orientation.signs 8 47 0x54105486658454634063645360524051534154314380536031606520651053a85486a35440636143605240516431316065206120312065105410614360524380536032603160a34064306520618460524051643081306520612031205410a0546052405165802150652053205410 box36653_9_gram533_run0_eq (run_from_eq row36653Orientation.signs 8 39 0x54105486658454634063645360524051534154314380536031606520651053a85486a35440636143605240516431316065206120312065105410614360524380536032603160a34064306520618460524051643081306520612031205410 box36653_9_gram533_run8_eq (run_from_eq row36653Orientation.signs 8 31 0x54105486658454634063645360524051534154314380536031606520651053a85486a35440636143605240516431316065206120312065105410614360524380536032603160a340643065206184 box36653_9_gram533_run16_eq (run_from_eq row36653Orientation.signs 8 23 0x54105486658454634063645360524051534154314380536031606520651053a85486a3544063614360524051643131606520612031206510541061436052 box36653_9_gram533_run24_eq (run_from_eq row36653Orientation.signs 8 15 0x54105486658454634063645360524051534154314380536031606520651053a85486a35440636143605240516431 box36653_9_gram533_run32_eq (run_from_eq row36653Orientation.signs 8 7 0x541054866584546340636453605240515341543143805360316065206510 box36653_9_gram533_run40_eq (box36653_9_gram533_run48_eq))))))

def box36653_9_gram533 : Tree 11 := .close 55 0x54105486658454634063645360524051534154314380536031606520651053a85486a35440636143605240516431316065206120312065105410614360524380536032603160a34064306520618460524051643081306520612031205410a0546052405165802150652053205410
private theorem box36653_9_gram533_checked : box36653_9_gram533.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram529_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram533_run (by decide +kernel)

def box36653_9_gram529 : Tree 11 := .split 0 0x0 0 5 (173368048372834) box36653_9_gram530 box36653_9_gram533
private theorem box36653_9_gram529_checked : box36653_9_gram529.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram528_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram529_run box36653_9_gram529_left_eq box36653_9_gram529_right_eq box36653_9_gram530_checked box36653_9_gram533_checked

private def box36653_9_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram528_right.bind (run row36653Orientation.signs 3 0xa05253a8a285))).map Grid.toRows)
private def box36653_9_gram534_run0 : Option (Grid 11) := box36653_9_gram534_run0Rows.map Grid.ofRows
private theorem box36653_9_gram534_run0_eq : (box36653_9_gram528_right.bind (run row36653Orientation.signs 3 0xa05253a8a285)) = box36653_9_gram534_run0 := by decide +kernel

private theorem box36653_9_gram534_run : box36653_9_gram528_right.bind (run row36653Orientation.signs 3 0xa05253a8a285) = box36653_9_gram534_run0 :=
  box36653_9_gram534_run0_eq

private def box36653_9_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram534_run0 0 0 0 5 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram534_left : Option (Grid 11) := box36653_9_gram534_leftRows.map Grid.ofRows
private theorem box36653_9_gram534_left_eq : splitChild? row36653Orientation.signs box36653_9_gram534_run0 0 0 0 5 (173368048372834) false = box36653_9_gram534_left := by decide +kernel

private def box36653_9_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram534_run0 0 0 0 5 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram534_right : Option (Grid 11) := box36653_9_gram534_rightRows.map Grid.ofRows
private theorem box36653_9_gram534_right_eq : splitChild? row36653Orientation.signs box36653_9_gram534_run0 0 0 0 5 (173368048372834) true = box36653_9_gram534_right := by decide +kernel

private def box36653_9_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram534_left.bind (run row36653Orientation.signs 8 0x65436052541043856184648340836543541043854083405153405410438540836582a3405340813031208210438540512150534053205410))).map Grid.toRows)
private def box36653_9_gram535_run0 : Option (Grid 11) := box36653_9_gram535_run0Rows.map Grid.ofRows
private theorem box36653_9_gram535_run0_eq : (box36653_9_gram534_left.bind (run row36653Orientation.signs 8 0x65436052541043856184648340836543541043854083405153405410438540836582a3405340813031208210438540512150534053205410)) = box36653_9_gram535_run0 := by decide +kernel

private def box36653_9_gram535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram535_run0.bind (run row36653Orientation.signs 8 0x65436052541043856184648340836543541043854083405153405410438540836582a34053408130))).map Grid.toRows)
private def box36653_9_gram535_run8 : Option (Grid 11) := box36653_9_gram535_run8Rows.map Grid.ofRows
private theorem box36653_9_gram535_run8_eq : (box36653_9_gram535_run0.bind (run row36653Orientation.signs 8 0x65436052541043856184648340836543541043854083405153405410438540836582a34053408130)) = box36653_9_gram535_run8 := by decide +kernel

private def box36653_9_gram535_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram535_run8.bind (run row36653Orientation.signs 8 0x654360525410438561846483408365435410438540834051))).map Grid.toRows)
private def box36653_9_gram535_run16 : Option (Grid 11) := box36653_9_gram535_run16Rows.map Grid.ofRows
private theorem box36653_9_gram535_run16_eq : (box36653_9_gram535_run8.bind (run row36653Orientation.signs 8 0x654360525410438561846483408365435410438540834051)) = box36653_9_gram535_run16 := by decide +kernel

private def box36653_9_gram535_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram535_run16.bind (run row36653Orientation.signs 4 0x6543605254104385))).map Grid.toRows)
private def box36653_9_gram535_run24 : Option (Grid 11) := box36653_9_gram535_run24Rows.map Grid.ofRows
private theorem box36653_9_gram535_run24_eq : (box36653_9_gram535_run16.bind (run row36653Orientation.signs 4 0x6543605254104385)) = box36653_9_gram535_run24 := by decide +kernel

private theorem box36653_9_gram535_run : box36653_9_gram534_left.bind (run row36653Orientation.signs 28 0x65436052541043856184648340836543541043854083405153405410438540836582a3405340813031208210438540512150534053205410) = box36653_9_gram535_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x65436052541043856184648340836543541043854083405153405410438540836582a3405340813031208210438540512150534053205410 box36653_9_gram535_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x65436052541043856184648340836543541043854083405153405410438540836582a34053408130 box36653_9_gram535_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x654360525410438561846483408365435410438540834051 box36653_9_gram535_run16_eq (box36653_9_gram535_run24_eq)))

private def box36653_9_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram535_run24 0 0 0 8 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram535_left : Option (Grid 11) := box36653_9_gram535_leftRows.map Grid.ofRows
private theorem box36653_9_gram535_left_eq : splitChild? row36653Orientation.signs box36653_9_gram535_run24 0 0 0 8 (173368048372834) false = box36653_9_gram535_left := by decide +kernel

private def box36653_9_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram535_run24 0 0 0 8 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram535_right : Option (Grid 11) := box36653_9_gram535_rightRows.map Grid.ofRows
private theorem box36653_9_gram535_right_eq : splitChild? row36653Orientation.signs box36653_9_gram535_run24 0 0 0 8 (173368048372834) true = box36653_9_gram535_right := by decide +kernel

private def box36653_9_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram535_left.bind (run row36653Orientation.signs 8 0x543153603160438553a45463614360526431536031406520612031205410438553a46584a35440636052536032606430652054104385658440636052405164316120541043856584618440836543605264315380438031806120))).map Grid.toRows)
private def box36653_9_gram536_run0 : Option (Grid 11) := box36653_9_gram536_run0Rows.map Grid.ofRows
private theorem box36653_9_gram536_run0_eq : (box36653_9_gram535_left.bind (run row36653Orientation.signs 8 0x543153603160438553a45463614360526431536031406520612031205410438553a46584a35440636052536032606430652054104385658440636052405164316120541043856584618440836543605264315380438031806120)) = box36653_9_gram536_run0 := by decide +kernel

private def box36653_9_gram536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram536_run0.bind (run row36653Orientation.signs 8 0x543153603160438553a45463614360526431536031406520612031205410438553a46584a354406360525360326064306520541043856584406360524051643161205410438565846184))).map Grid.toRows)
private def box36653_9_gram536_run8 : Option (Grid 11) := box36653_9_gram536_run8Rows.map Grid.ofRows
private theorem box36653_9_gram536_run8_eq : (box36653_9_gram536_run0.bind (run row36653Orientation.signs 8 0x543153603160438553a45463614360526431536031406520612031205410438553a46584a354406360525360326064306520541043856584406360524051643161205410438565846184)) = box36653_9_gram536_run8 := by decide +kernel

private def box36653_9_gram536_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram536_run8.bind (run row36653Orientation.signs 8 0x543153603160438553a45463614360526431536031406520612031205410438553a46584a3544063605253603260643065205410438565844063))).map Grid.toRows)
private def box36653_9_gram536_run16 : Option (Grid 11) := box36653_9_gram536_run16Rows.map Grid.ofRows
private theorem box36653_9_gram536_run16_eq : (box36653_9_gram536_run8.bind (run row36653Orientation.signs 8 0x543153603160438553a45463614360526431536031406520612031205410438553a46584a3544063605253603260643065205410438565844063)) = box36653_9_gram536_run16 := by decide +kernel

private def box36653_9_gram536_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram536_run16.bind (run row36653Orientation.signs 8 0x543153603160438553a45463614360526431536031406520612031205410438553a46584a35440636052))).map Grid.toRows)
private def box36653_9_gram536_run24 : Option (Grid 11) := box36653_9_gram536_run24Rows.map Grid.ofRows
private theorem box36653_9_gram536_run24_eq : (box36653_9_gram536_run16.bind (run row36653Orientation.signs 8 0x543153603160438553a45463614360526431536031406520612031205410438553a46584a35440636052)) = box36653_9_gram536_run24 := by decide +kernel

private def box36653_9_gram536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram536_run24.bind (run row36653Orientation.signs 8 0x543153603160438553a454636143605264315360314065206120))).map Grid.toRows)
private def box36653_9_gram536_run32 : Option (Grid 11) := box36653_9_gram536_run32Rows.map Grid.ofRows
private theorem box36653_9_gram536_run32_eq : (box36653_9_gram536_run24.bind (run row36653Orientation.signs 8 0x543153603160438553a454636143605264315360314065206120)) = box36653_9_gram536_run32 := by decide +kernel

private def box36653_9_gram536_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram536_run32.bind (run row36653Orientation.signs 5 0x543153603160438553a4))).map Grid.toRows)
private def box36653_9_gram536_run40 : Option (Grid 11) := box36653_9_gram536_run40Rows.map Grid.ofRows
private theorem box36653_9_gram536_run40_eq : (box36653_9_gram536_run32.bind (run row36653Orientation.signs 5 0x543153603160438553a4)) = box36653_9_gram536_run40 := by decide +kernel

private theorem box36653_9_gram536_run : box36653_9_gram535_left.bind (run row36653Orientation.signs 45 0x543153603160438553a45463614360526431536031406520612031205410438553a46584a35440636052536032606430652054104385658440636052405164316120541043856584618440836543605264315380438031806120) = box36653_9_gram536_run40 :=
  run_from_eq row36653Orientation.signs 8 37 0x543153603160438553a45463614360526431536031406520612031205410438553a46584a35440636052536032606430652054104385658440636052405164316120541043856584618440836543605264315380438031806120 box36653_9_gram536_run0_eq (run_from_eq row36653Orientation.signs 8 29 0x543153603160438553a45463614360526431536031406520612031205410438553a46584a354406360525360326064306520541043856584406360524051643161205410438565846184 box36653_9_gram536_run8_eq (run_from_eq row36653Orientation.signs 8 21 0x543153603160438553a45463614360526431536031406520612031205410438553a46584a3544063605253603260643065205410438565844063 box36653_9_gram536_run16_eq (run_from_eq row36653Orientation.signs 8 13 0x543153603160438553a45463614360526431536031406520612031205410438553a46584a35440636052 box36653_9_gram536_run24_eq (run_from_eq row36653Orientation.signs 8 5 0x543153603160438553a454636143605264315360314065206120 box36653_9_gram536_run32_eq (box36653_9_gram536_run40_eq)))))

def box36653_9_gram536 : Tree 11 := .close 45 0x543153603160438553a45463614360526431536031406520612031205410438553a46584a35440636052536032606430652054104385658440636052405164316120541043856584618440836543605264315380438031806120
private theorem box36653_9_gram536_checked : box36653_9_gram536.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram535_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram536_run (by decide +kernel)

private def box36653_9_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram535_right.bind (run row36653Orientation.signs 8 0x1054546340635062605265315431536031606520438553a46143605243805360a3406520541065846184a084608340836431318081206120))).map Grid.toRows)
private def box36653_9_gram537_run0 : Option (Grid 11) := box36653_9_gram537_run0Rows.map Grid.ofRows
private theorem box36653_9_gram537_run0_eq : (box36653_9_gram535_right.bind (run row36653Orientation.signs 8 0x1054546340635062605265315431536031606520438553a46143605243805360a3406520541065846184a084608340836431318081206120)) = box36653_9_gram537_run0 := by decide +kernel

private def box36653_9_gram537_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram537_run0.bind (run row36653Orientation.signs 8 0x1054546340635062605265315431536031606520438553a46143605243805360a340652054106584))).map Grid.toRows)
private def box36653_9_gram537_run8 : Option (Grid 11) := box36653_9_gram537_run8Rows.map Grid.ofRows
private theorem box36653_9_gram537_run8_eq : (box36653_9_gram537_run0.bind (run row36653Orientation.signs 8 0x1054546340635062605265315431536031606520438553a46143605243805360a340652054106584)) = box36653_9_gram537_run8 := by decide +kernel

private def box36653_9_gram537_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram537_run8.bind (run row36653Orientation.signs 8 0x1054546340635062605265315431536031606520438553a4))).map Grid.toRows)
private def box36653_9_gram537_run16 : Option (Grid 11) := box36653_9_gram537_run16Rows.map Grid.ofRows
private theorem box36653_9_gram537_run16_eq : (box36653_9_gram537_run8.bind (run row36653Orientation.signs 8 0x1054546340635062605265315431536031606520438553a4)) = box36653_9_gram537_run16 := by decide +kernel

private def box36653_9_gram537_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram537_run16.bind (run row36653Orientation.signs 4 0x1054546340635062))).map Grid.toRows)
private def box36653_9_gram537_run24 : Option (Grid 11) := box36653_9_gram537_run24Rows.map Grid.ofRows
private theorem box36653_9_gram537_run24_eq : (box36653_9_gram537_run16.bind (run row36653Orientation.signs 4 0x1054546340635062)) = box36653_9_gram537_run24 := by decide +kernel

private theorem box36653_9_gram537_run : box36653_9_gram535_right.bind (run row36653Orientation.signs 28 0x1054546340635062605265315431536031606520438553a46143605243805360a3406520541065846184a084608340836431318081206120) = box36653_9_gram537_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x1054546340635062605265315431536031606520438553a46143605243805360a3406520541065846184a084608340836431318081206120 box36653_9_gram537_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x1054546340635062605265315431536031606520438553a46143605243805360a340652054106584 box36653_9_gram537_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x1054546340635062605265315431536031606520438553a4 box36653_9_gram537_run16_eq (box36653_9_gram537_run24_eq)))

def box36653_9_gram537 : Tree 11 := .close 28 0x1054546340635062605265315431536031606520438553a46143605243805360a3406520541065846184a084608340836431318081206120
private theorem box36653_9_gram537_checked : box36653_9_gram537.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram535_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram537_run (by decide +kernel)

def box36653_9_gram535 : Tree 11 := .split 28 0x65436052541043856184648340836543541043854083405153405410438540836582a3405340813031208210438540512150534053205410 0 8 (173368048372834) box36653_9_gram536 box36653_9_gram537
private theorem box36653_9_gram535_checked : box36653_9_gram535.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram534_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram535_run box36653_9_gram535_left_eq box36653_9_gram535_right_eq box36653_9_gram536_checked box36653_9_gram537_checked

private def box36653_9_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram534_right.bind (run row36653Orientation.signs 8 0x5041548665844063605264306520541043856584408360524051643153405410438565846184408364536543405153405320541032104385408340513180534081306120312054104385405121505340652053205410))).map Grid.toRows)
private def box36653_9_gram538_run0 : Option (Grid 11) := box36653_9_gram538_run0Rows.map Grid.ofRows
private theorem box36653_9_gram538_run0_eq : (box36653_9_gram534_right.bind (run row36653Orientation.signs 8 0x5041548665844063605264306520541043856584408360524051643153405410438565846184408364536543405153405320541032104385408340513180534081306120312054104385405121505340652053205410)) = box36653_9_gram538_run0 := by decide +kernel

private def box36653_9_gram538_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram538_run0.bind (run row36653Orientation.signs 8 0x50415486658440636052643065205410438565844083605240516431534054104385658461844083645365434051534053205410321043854083405131805340813061203120))).map Grid.toRows)
private def box36653_9_gram538_run8 : Option (Grid 11) := box36653_9_gram538_run8Rows.map Grid.ofRows
private theorem box36653_9_gram538_run8_eq : (box36653_9_gram538_run0.bind (run row36653Orientation.signs 8 0x50415486658440636052643065205410438565844083605240516431534054104385658461844083645365434051534053205410321043854083405131805340813061203120)) = box36653_9_gram538_run8 := by decide +kernel

private def box36653_9_gram538_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram538_run8.bind (run row36653Orientation.signs 8 0x504154866584406360526430652054104385658440836052405164315340541043856584618440836453654340515340532054103210))).map Grid.toRows)
private def box36653_9_gram538_run16 : Option (Grid 11) := box36653_9_gram538_run16Rows.map Grid.ofRows
private theorem box36653_9_gram538_run16_eq : (box36653_9_gram538_run8.bind (run row36653Orientation.signs 8 0x504154866584406360526430652054104385658440836052405164315340541043856584618440836453654340515340532054103210)) = box36653_9_gram538_run16 := by decide +kernel

private def box36653_9_gram538_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram538_run16.bind (run row36653Orientation.signs 8 0x5041548665844063605264306520541043856584408360524051643153405410438565846184))).map Grid.toRows)
private def box36653_9_gram538_run24 : Option (Grid 11) := box36653_9_gram538_run24Rows.map Grid.ofRows
private theorem box36653_9_gram538_run24_eq : (box36653_9_gram538_run16.bind (run row36653Orientation.signs 8 0x5041548665844063605264306520541043856584408360524051643153405410438565846184)) = box36653_9_gram538_run24 := by decide +kernel

private def box36653_9_gram538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram538_run24.bind (run row36653Orientation.signs 8 0x50415486658440636052643065205410438565844083))).map Grid.toRows)
private def box36653_9_gram538_run32 : Option (Grid 11) := box36653_9_gram538_run32Rows.map Grid.ofRows
private theorem box36653_9_gram538_run32_eq : (box36653_9_gram538_run24.bind (run row36653Orientation.signs 8 0x50415486658440636052643065205410438565844083)) = box36653_9_gram538_run32 := by decide +kernel

private def box36653_9_gram538_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram538_run32.bind (run row36653Orientation.signs 3 0x504154866584))).map Grid.toRows)
private def box36653_9_gram538_run40 : Option (Grid 11) := box36653_9_gram538_run40Rows.map Grid.ofRows
private theorem box36653_9_gram538_run40_eq : (box36653_9_gram538_run32.bind (run row36653Orientation.signs 3 0x504154866584)) = box36653_9_gram538_run40 := by decide +kernel

private theorem box36653_9_gram538_run : box36653_9_gram534_right.bind (run row36653Orientation.signs 43 0x5041548665844063605264306520541043856584408360524051643153405410438565846184408364536543405153405320541032104385408340513180534081306120312054104385405121505340652053205410) = box36653_9_gram538_run40 :=
  run_from_eq row36653Orientation.signs 8 35 0x5041548665844063605264306520541043856584408360524051643153405410438565846184408364536543405153405320541032104385408340513180534081306120312054104385405121505340652053205410 box36653_9_gram538_run0_eq (run_from_eq row36653Orientation.signs 8 27 0x50415486658440636052643065205410438565844083605240516431534054104385658461844083645365434051534053205410321043854083405131805340813061203120 box36653_9_gram538_run8_eq (run_from_eq row36653Orientation.signs 8 19 0x504154866584406360526430652054104385658440836052405164315340541043856584618440836453654340515340532054103210 box36653_9_gram538_run16_eq (run_from_eq row36653Orientation.signs 8 11 0x5041548665844063605264306520541043856584408360524051643153405410438565846184 box36653_9_gram538_run24_eq (run_from_eq row36653Orientation.signs 8 3 0x50415486658440636052643065205410438565844083 box36653_9_gram538_run32_eq (box36653_9_gram538_run40_eq)))))

def box36653_9_gram538 : Tree 11 := .close 43 0x5041548665844063605264306520541043856584408360524051643153405410438565846184408364536543405153405320541032104385408340513180534081306120312054104385405121505340652053205410
private theorem box36653_9_gram538_checked : box36653_9_gram538.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram534_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram538_run (by decide +kernel)

def box36653_9_gram534 : Tree 11 := .split 3 0xa05253a8a285 0 5 (173368048372834) box36653_9_gram535 box36653_9_gram538
private theorem box36653_9_gram534_checked : box36653_9_gram534.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram528_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram534_run box36653_9_gram534_left_eq box36653_9_gram534_right_eq box36653_9_gram535_checked box36653_9_gram538_checked

def box36653_9_gram528 : Tree 11 := .split 14 0xa0844083405143805410405154104083405143803260541060834083 5 8 (-47626367285480) box36653_9_gram529 box36653_9_gram534
theorem box36653_9_gram528_checked : box36653_9_gram528.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram460_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram528_run box36653_9_gram528_left_eq box36653_9_gram528_right_eq box36653_9_gram529_checked box36653_9_gram534_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
