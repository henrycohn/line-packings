module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_15_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram535_right.bind (run row36653Orientation.signs 2 0x40856580))).map Grid.toRows)
private def box36653_15_gram583_run0 : Option (Grid 11) := box36653_15_gram583_run0Rows.map Grid.ofRows
private theorem box36653_15_gram583_run0_eq : (box36653_15_gram535_right.bind (run row36653Orientation.signs 2 0x40856580)) = box36653_15_gram583_run0 := by decide +kernel

private theorem box36653_15_gram583_run : box36653_15_gram535_right.bind (run row36653Orientation.signs 2 0x40856580) = box36653_15_gram583_run0 :=
  box36653_15_gram583_run0_eq

private def box36653_15_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram583_run0 0 0 5 8 (-151981013213558) false).map Grid.toRows)
private def box36653_15_gram583_left : Option (Grid 11) := box36653_15_gram583_leftRows.map Grid.ofRows
private theorem box36653_15_gram583_left_eq : splitChild? row36653Orientation.signs box36653_15_gram583_run0 0 0 5 8 (-151981013213558) false = box36653_15_gram583_left := by decide +kernel

private def box36653_15_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram583_run0 0 0 5 8 (-151981013213558) true).map Grid.toRows)
private def box36653_15_gram583_right : Option (Grid 11) := box36653_15_gram583_rightRows.map Grid.ofRows
private theorem box36653_15_gram583_right_eq : splitChild? row36653Orientation.signs box36653_15_gram583_run0 0 0 5 8 (-151981013213558) true = box36653_15_gram583_right := by decide +kernel

private def box36653_15_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram583_left.bind (run row36653Orientation.signs 2 0x40854051))).map Grid.toRows)
private def box36653_15_gram584_run0 : Option (Grid 11) := box36653_15_gram584_run0Rows.map Grid.ofRows
private theorem box36653_15_gram584_run0_eq : (box36653_15_gram583_left.bind (run row36653Orientation.signs 2 0x40854051)) = box36653_15_gram584_run0 := by decide +kernel

private theorem box36653_15_gram584_run : box36653_15_gram583_left.bind (run row36653Orientation.signs 2 0x40854051) = box36653_15_gram584_run0 :=
  box36653_15_gram584_run0_eq

def box36653_15_gram584 : Tree 11 := .close 2 0x40854051
private theorem box36653_15_gram584_checked : box36653_15_gram584.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram583_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram584_run (by decide +kernel)

private theorem box36653_15_gram585_run : box36653_15_gram583_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram583_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram583_right

private def box36653_15_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram583_right 0 0 0 8 (149499458797623) false).map Grid.toRows)
private def box36653_15_gram585_left : Option (Grid 11) := box36653_15_gram585_leftRows.map Grid.ofRows
private theorem box36653_15_gram585_left_eq : splitChild? row36653Orientation.signs box36653_15_gram583_right 0 0 0 8 (149499458797623) false = box36653_15_gram585_left := by decide +kernel

private def box36653_15_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram583_right 0 0 0 8 (149499458797623) true).map Grid.toRows)
private def box36653_15_gram585_right : Option (Grid 11) := box36653_15_gram585_rightRows.map Grid.ofRows
private theorem box36653_15_gram585_right_eq : splitChild? row36653Orientation.signs box36653_15_gram583_right 0 0 0 8 (149499458797623) true = box36653_15_gram585_right := by decide +kernel

private theorem box36653_15_gram586_run : box36653_15_gram585_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram585_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram585_left

private def box36653_15_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram585_left 0 0 0 5 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram586_left : Option (Grid 11) := box36653_15_gram586_leftRows.map Grid.ofRows
private theorem box36653_15_gram586_left_eq : splitChild? row36653Orientation.signs box36653_15_gram585_left 0 0 0 5 (176538294099918) false = box36653_15_gram586_left := by decide +kernel

private def box36653_15_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram585_left 0 0 0 5 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram586_right : Option (Grid 11) := box36653_15_gram586_rightRows.map Grid.ofRows
private theorem box36653_15_gram586_right_eq : splitChild? row36653Orientation.signs box36653_15_gram585_left 0 0 0 5 (176538294099918) true = box36653_15_gram586_right := by decide +kernel

private def box36653_15_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram586_left.bind (run row36653Orientation.signs 7 0x6520605243806520605240512150))).map Grid.toRows)
private def box36653_15_gram587_run0 : Option (Grid 11) := box36653_15_gram587_run0Rows.map Grid.ofRows
private theorem box36653_15_gram587_run0_eq : (box36653_15_gram586_left.bind (run row36653Orientation.signs 7 0x6520605243806520605240512150)) = box36653_15_gram587_run0 := by decide +kernel

private theorem box36653_15_gram587_run : box36653_15_gram586_left.bind (run row36653Orientation.signs 7 0x6520605243806520605240512150) = box36653_15_gram587_run0 :=
  box36653_15_gram587_run0_eq

private def box36653_15_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram587_run0 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram587_left : Option (Grid 11) := box36653_15_gram587_leftRows.map Grid.ofRows
private theorem box36653_15_gram587_left_eq : splitChild? row36653Orientation.signs box36653_15_gram587_run0 0 0 5 8 (-127423732327198) false = box36653_15_gram587_left := by decide +kernel

private def box36653_15_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram587_run0 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram587_right : Option (Grid 11) := box36653_15_gram587_rightRows.map Grid.ofRows
private theorem box36653_15_gram587_right_eq : splitChild? row36653Orientation.signs box36653_15_gram587_run0 0 0 5 8 (-127423732327198) true = box36653_15_gram587_right := by decide +kernel

private def box36653_15_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram587_left.bind (run row36653Orientation.signs 8 0x60a4a064a0836052405164a0a4606540a34064306520541043a64086a685a054a083605240514380a360643065205410a086a685a08540856052405165805480))).map Grid.toRows)
private def box36653_15_gram588_run0 : Option (Grid 11) := box36653_15_gram588_run0Rows.map Grid.ofRows
private theorem box36653_15_gram588_run0_eq : (box36653_15_gram587_left.bind (run row36653Orientation.signs 8 0x60a4a064a0836052405164a0a4606540a34064306520541043a64086a685a054a083605240514380a360643065205410a086a685a08540856052405165805480)) = box36653_15_gram588_run0 := by decide +kernel

private def box36653_15_gram588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram588_run0.bind (run row36653Orientation.signs 8 0x60a4a064a0836052405164a0a4606540a34064306520541043a64086a685a054a083605240514380a360643065205410))).map Grid.toRows)
private def box36653_15_gram588_run8 : Option (Grid 11) := box36653_15_gram588_run8Rows.map Grid.ofRows
private theorem box36653_15_gram588_run8_eq : (box36653_15_gram588_run0.bind (run row36653Orientation.signs 8 0x60a4a064a0836052405164a0a4606540a34064306520541043a64086a685a054a083605240514380a360643065205410)) = box36653_15_gram588_run8 := by decide +kernel

private def box36653_15_gram588_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram588_run8.bind (run row36653Orientation.signs 8 0x60a4a064a0836052405164a0a4606540a34064306520541043a64086a685a054))).map Grid.toRows)
private def box36653_15_gram588_run16 : Option (Grid 11) := box36653_15_gram588_run16Rows.map Grid.ofRows
private theorem box36653_15_gram588_run16_eq : (box36653_15_gram588_run8.bind (run row36653Orientation.signs 8 0x60a4a064a0836052405164a0a4606540a34064306520541043a64086a685a054)) = box36653_15_gram588_run16 := by decide +kernel

private def box36653_15_gram588_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram588_run16.bind (run row36653Orientation.signs 8 0x60a4a064a0836052405164a0a4606540))).map Grid.toRows)
private def box36653_15_gram588_run24 : Option (Grid 11) := box36653_15_gram588_run24Rows.map Grid.ofRows
private theorem box36653_15_gram588_run24_eq : (box36653_15_gram588_run16.bind (run row36653Orientation.signs 8 0x60a4a064a0836052405164a0a4606540)) = box36653_15_gram588_run24 := by decide +kernel

private theorem box36653_15_gram588_run : box36653_15_gram587_left.bind (run row36653Orientation.signs 32 0x60a4a064a0836052405164a0a4606540a34064306520541043a64086a685a054a083605240514380a360643065205410a086a685a08540856052405165805480) = box36653_15_gram588_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x60a4a064a0836052405164a0a4606540a34064306520541043a64086a685a054a083605240514380a360643065205410a086a685a08540856052405165805480 box36653_15_gram588_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x60a4a064a0836052405164a0a4606540a34064306520541043a64086a685a054a083605240514380a360643065205410 box36653_15_gram588_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x60a4a064a0836052405164a0a4606540a34064306520541043a64086a685a054 box36653_15_gram588_run16_eq (box36653_15_gram588_run24_eq)))

def box36653_15_gram588 : Tree 11 := .close 32 0x60a4a064a0836052405164a0a4606540a34064306520541043a64086a685a054a083605240514380a360643065205410a086a685a08540856052405165805480
private theorem box36653_15_gram588_checked : box36653_15_gram588.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram587_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram588_run (by decide +kernel)

private theorem box36653_15_gram589_run : box36653_15_gram587_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram587_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram587_right

private def box36653_15_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram587_right 0 0 0 8 (126182955119230) false).map Grid.toRows)
private def box36653_15_gram589_left : Option (Grid 11) := box36653_15_gram589_leftRows.map Grid.ofRows
private theorem box36653_15_gram589_left_eq : splitChild? row36653Orientation.signs box36653_15_gram587_right 0 0 0 8 (126182955119230) false = box36653_15_gram589_left := by decide +kernel

private def box36653_15_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram587_right 0 0 0 8 (126182955119230) true).map Grid.toRows)
private def box36653_15_gram589_right : Option (Grid 11) := box36653_15_gram589_rightRows.map Grid.ofRows
private theorem box36653_15_gram589_right_eq : splitChild? row36653Orientation.signs box36653_15_gram587_right 0 0 0 8 (126182955119230) true = box36653_15_gram589_right := by decide +kernel

private def box36653_15_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram589_left.bind (run row36653Orientation.signs 8 0x6052652065a853a8a685a384a64360524380652065a8a6436052405154804380652065a8a285a384a64360524051548043805320821065a8a384a6434051548043808150))).map Grid.toRows)
private def box36653_15_gram590_run0 : Option (Grid 11) := box36653_15_gram590_run0Rows.map Grid.ofRows
private theorem box36653_15_gram590_run0_eq : (box36653_15_gram589_left.bind (run row36653Orientation.signs 8 0x6052652065a853a8a685a384a64360524380652065a8a6436052405154804380652065a8a285a384a64360524051548043805320821065a8a384a6434051548043808150)) = box36653_15_gram590_run0 := by decide +kernel

private def box36653_15_gram590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram590_run0.bind (run row36653Orientation.signs 8 0x6052652065a853a8a685a384a64360524380652065a8a6436052405154804380652065a8a285a384a64360524051548043805320))).map Grid.toRows)
private def box36653_15_gram590_run8 : Option (Grid 11) := box36653_15_gram590_run8Rows.map Grid.ofRows
private theorem box36653_15_gram590_run8_eq : (box36653_15_gram590_run0.bind (run row36653Orientation.signs 8 0x6052652065a853a8a685a384a64360524380652065a8a6436052405154804380652065a8a285a384a64360524051548043805320)) = box36653_15_gram590_run8 := by decide +kernel

private def box36653_15_gram590_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram590_run8.bind (run row36653Orientation.signs 8 0x6052652065a853a8a685a384a64360524380652065a8a6436052405154804380652065a8))).map Grid.toRows)
private def box36653_15_gram590_run16 : Option (Grid 11) := box36653_15_gram590_run16Rows.map Grid.ofRows
private theorem box36653_15_gram590_run16_eq : (box36653_15_gram590_run8.bind (run row36653Orientation.signs 8 0x6052652065a853a8a685a384a64360524380652065a8a6436052405154804380652065a8)) = box36653_15_gram590_run16 := by decide +kernel

private def box36653_15_gram590_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram590_run16.bind (run row36653Orientation.signs 8 0x6052652065a853a8a685a384a643605243806520))).map Grid.toRows)
private def box36653_15_gram590_run24 : Option (Grid 11) := box36653_15_gram590_run24Rows.map Grid.ofRows
private theorem box36653_15_gram590_run24_eq : (box36653_15_gram590_run16.bind (run row36653Orientation.signs 8 0x6052652065a853a8a685a384a643605243806520)) = box36653_15_gram590_run24 := by decide +kernel

private def box36653_15_gram590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram590_run24.bind (run row36653Orientation.signs 2 0x60526520))).map Grid.toRows)
private def box36653_15_gram590_run32 : Option (Grid 11) := box36653_15_gram590_run32Rows.map Grid.ofRows
private theorem box36653_15_gram590_run32_eq : (box36653_15_gram590_run24.bind (run row36653Orientation.signs 2 0x60526520)) = box36653_15_gram590_run32 := by decide +kernel

private theorem box36653_15_gram590_run : box36653_15_gram589_left.bind (run row36653Orientation.signs 34 0x6052652065a853a8a685a384a64360524380652065a8a6436052405154804380652065a8a285a384a64360524051548043805320821065a8a384a6434051548043808150) = box36653_15_gram590_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x6052652065a853a8a685a384a64360524380652065a8a6436052405154804380652065a8a285a384a64360524051548043805320821065a8a384a6434051548043808150 box36653_15_gram590_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x6052652065a853a8a685a384a64360524380652065a8a6436052405154804380652065a8a285a384a64360524051548043805320 box36653_15_gram590_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x6052652065a853a8a685a384a64360524380652065a8a6436052405154804380652065a8 box36653_15_gram590_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x6052652065a853a8a685a384a643605243806520 box36653_15_gram590_run24_eq (box36653_15_gram590_run32_eq))))

private def box36653_15_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram590_run32 0 0 0 5 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram590_left : Option (Grid 11) := box36653_15_gram590_leftRows.map Grid.ofRows
private theorem box36653_15_gram590_left_eq : splitChild? row36653Orientation.signs box36653_15_gram590_run32 0 0 0 5 (164259653656738) false = box36653_15_gram590_left := by decide +kernel

private def box36653_15_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram590_run32 0 0 0 5 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram590_right : Option (Grid 11) := box36653_15_gram590_rightRows.map Grid.ofRows
private theorem box36653_15_gram590_right_eq : splitChild? row36653Orientation.signs box36653_15_gram590_run32 0 0 0 5 (164259653656738) true = box36653_15_gram590_right := by decide +kernel

private def box36653_15_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram590_left.bind (run row36653Orientation.signs 8 0x6054645365436052405154a0a45043506530541065a853a84086a354a054a083a64360524051543164a04380a3606520312065a853a840a6a685a354a054a083a6436052405154804380a360536032606520a685a065a083a0526052405154803180815021506520))).map Grid.toRows)
private def box36653_15_gram591_run0 : Option (Grid 11) := box36653_15_gram591_run0Rows.map Grid.ofRows
private theorem box36653_15_gram591_run0_eq : (box36653_15_gram590_left.bind (run row36653Orientation.signs 8 0x6054645365436052405154a0a45043506530541065a853a84086a354a054a083a64360524051543164a04380a3606520312065a853a840a6a685a354a054a083a6436052405154804380a360536032606520a685a065a083a0526052405154803180815021506520)) = box36653_15_gram591_run0 := by decide +kernel

private def box36653_15_gram591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram591_run0.bind (run row36653Orientation.signs 8 0x6054645365436052405154a0a45043506530541065a853a84086a354a054a083a64360524051543164a04380a3606520312065a853a840a6a685a354a054a083a6436052405154804380a360536032606520a685a065a083))).map Grid.toRows)
private def box36653_15_gram591_run8 : Option (Grid 11) := box36653_15_gram591_run8Rows.map Grid.ofRows
private theorem box36653_15_gram591_run8_eq : (box36653_15_gram591_run0.bind (run row36653Orientation.signs 8 0x6054645365436052405154a0a45043506530541065a853a84086a354a054a083a64360524051543164a04380a3606520312065a853a840a6a685a354a054a083a6436052405154804380a360536032606520a685a065a083)) = box36653_15_gram591_run8 := by decide +kernel

private def box36653_15_gram591_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram591_run8.bind (run row36653Orientation.signs 8 0x6054645365436052405154a0a45043506530541065a853a84086a354a054a083a64360524051543164a04380a3606520312065a853a840a6a685a354a054a083a643605240515480))).map Grid.toRows)
private def box36653_15_gram591_run16 : Option (Grid 11) := box36653_15_gram591_run16Rows.map Grid.ofRows
private theorem box36653_15_gram591_run16_eq : (box36653_15_gram591_run8.bind (run row36653Orientation.signs 8 0x6054645365436052405154a0a45043506530541065a853a84086a354a054a083a64360524051543164a04380a3606520312065a853a840a6a685a354a054a083a643605240515480)) = box36653_15_gram591_run16 := by decide +kernel

private def box36653_15_gram591_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram591_run16.bind (run row36653Orientation.signs 8 0x6054645365436052405154a0a45043506530541065a853a84086a354a054a083a64360524051543164a04380a3606520312065a853a840a6))).map Grid.toRows)
private def box36653_15_gram591_run24 : Option (Grid 11) := box36653_15_gram591_run24Rows.map Grid.ofRows
private theorem box36653_15_gram591_run24_eq : (box36653_15_gram591_run16.bind (run row36653Orientation.signs 8 0x6054645365436052405154a0a45043506530541065a853a84086a354a054a083a64360524051543164a04380a3606520312065a853a840a6)) = box36653_15_gram591_run24 := by decide +kernel

private def box36653_15_gram591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram591_run24.bind (run row36653Orientation.signs 8 0x6054645365436052405154a0a45043506530541065a853a84086a354a054a083a643605240515431))).map Grid.toRows)
private def box36653_15_gram591_run32 : Option (Grid 11) := box36653_15_gram591_run32Rows.map Grid.ofRows
private theorem box36653_15_gram591_run32_eq : (box36653_15_gram591_run24.bind (run row36653Orientation.signs 8 0x6054645365436052405154a0a45043506530541065a853a84086a354a054a083a643605240515431)) = box36653_15_gram591_run32 := by decide +kernel

private def box36653_15_gram591_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram591_run32.bind (run row36653Orientation.signs 8 0x6054645365436052405154a0a45043506530541065a853a8))).map Grid.toRows)
private def box36653_15_gram591_run40 : Option (Grid 11) := box36653_15_gram591_run40Rows.map Grid.ofRows
private theorem box36653_15_gram591_run40_eq : (box36653_15_gram591_run32.bind (run row36653Orientation.signs 8 0x6054645365436052405154a0a45043506530541065a853a8)) = box36653_15_gram591_run40 := by decide +kernel

private def box36653_15_gram591_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram591_run40.bind (run row36653Orientation.signs 4 0x6054645365436052))).map Grid.toRows)
private def box36653_15_gram591_run48 : Option (Grid 11) := box36653_15_gram591_run48Rows.map Grid.ofRows
private theorem box36653_15_gram591_run48_eq : (box36653_15_gram591_run40.bind (run row36653Orientation.signs 4 0x6054645365436052)) = box36653_15_gram591_run48 := by decide +kernel

private theorem box36653_15_gram591_run : box36653_15_gram590_left.bind (run row36653Orientation.signs 52 0x6054645365436052405154a0a45043506530541065a853a84086a354a054a083a64360524051543164a04380a3606520312065a853a840a6a685a354a054a083a6436052405154804380a360536032606520a685a065a083a0526052405154803180815021506520) = box36653_15_gram591_run48 :=
  run_from_eq row36653Orientation.signs 8 44 0x6054645365436052405154a0a45043506530541065a853a84086a354a054a083a64360524051543164a04380a3606520312065a853a840a6a685a354a054a083a6436052405154804380a360536032606520a685a065a083a0526052405154803180815021506520 box36653_15_gram591_run0_eq (run_from_eq row36653Orientation.signs 8 36 0x6054645365436052405154a0a45043506530541065a853a84086a354a054a083a64360524051543164a04380a3606520312065a853a840a6a685a354a054a083a6436052405154804380a360536032606520a685a065a083 box36653_15_gram591_run8_eq (run_from_eq row36653Orientation.signs 8 28 0x6054645365436052405154a0a45043506530541065a853a84086a354a054a083a64360524051543164a04380a3606520312065a853a840a6a685a354a054a083a643605240515480 box36653_15_gram591_run16_eq (run_from_eq row36653Orientation.signs 8 20 0x6054645365436052405154a0a45043506530541065a853a84086a354a054a083a64360524051543164a04380a3606520312065a853a840a6 box36653_15_gram591_run24_eq (run_from_eq row36653Orientation.signs 8 12 0x6054645365436052405154a0a45043506530541065a853a84086a354a054a083a643605240515431 box36653_15_gram591_run32_eq (run_from_eq row36653Orientation.signs 8 4 0x6054645365436052405154a0a45043506530541065a853a8 box36653_15_gram591_run40_eq (box36653_15_gram591_run48_eq))))))

def box36653_15_gram591 : Tree 11 := .close 52 0x6054645365436052405154a0a45043506530541065a853a84086a354a054a083a64360524051543164a04380a3606520312065a853a840a6a685a354a054a083a6436052405154804380a360536032606520a685a065a083a0526052405154803180815021506520
private theorem box36653_15_gram591_checked : box36653_15_gram591.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram590_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram591_run (by decide +kernel)

private def box36653_15_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram590_right.bind (run row36653Orientation.signs 8 0xa064a054a08364536052405165313160541053a84086a685a35464536543614360524051643154314380536065206120312053a840856184a354605240516580548031805360815021506520))).map Grid.toRows)
private def box36653_15_gram592_run0 : Option (Grid 11) := box36653_15_gram592_run0Rows.map Grid.ofRows
private theorem box36653_15_gram592_run0_eq : (box36653_15_gram590_right.bind (run row36653Orientation.signs 8 0xa064a054a08364536052405165313160541053a84086a685a35464536543614360524051643154314380536065206120312053a840856184a354605240516580548031805360815021506520)) = box36653_15_gram592_run0 := by decide +kernel

private def box36653_15_gram592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram592_run0.bind (run row36653Orientation.signs 8 0xa064a054a08364536052405165313160541053a84086a685a35464536543614360524051643154314380536065206120312053a840856184a3546052))).map Grid.toRows)
private def box36653_15_gram592_run8 : Option (Grid 11) := box36653_15_gram592_run8Rows.map Grid.ofRows
private theorem box36653_15_gram592_run8_eq : (box36653_15_gram592_run0.bind (run row36653Orientation.signs 8 0xa064a054a08364536052405165313160541053a84086a685a35464536543614360524051643154314380536065206120312053a840856184a3546052)) = box36653_15_gram592_run8 := by decide +kernel

private def box36653_15_gram592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram592_run8.bind (run row36653Orientation.signs 8 0xa064a054a08364536052405165313160541053a84086a685a354645365436143605240516431543143805360))).map Grid.toRows)
private def box36653_15_gram592_run16 : Option (Grid 11) := box36653_15_gram592_run16Rows.map Grid.ofRows
private theorem box36653_15_gram592_run16_eq : (box36653_15_gram592_run8.bind (run row36653Orientation.signs 8 0xa064a054a08364536052405165313160541053a84086a685a354645365436143605240516431543143805360)) = box36653_15_gram592_run16 := by decide +kernel

private def box36653_15_gram592_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram592_run16.bind (run row36653Orientation.signs 8 0xa064a054a08364536052405165313160541053a84086a685a3546453))).map Grid.toRows)
private def box36653_15_gram592_run24 : Option (Grid 11) := box36653_15_gram592_run24Rows.map Grid.ofRows
private theorem box36653_15_gram592_run24_eq : (box36653_15_gram592_run16.bind (run row36653Orientation.signs 8 0xa064a054a08364536052405165313160541053a84086a685a3546453)) = box36653_15_gram592_run24 := by decide +kernel

private def box36653_15_gram592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram592_run24.bind (run row36653Orientation.signs 6 0xa064a054a083645360524051))).map Grid.toRows)
private def box36653_15_gram592_run32 : Option (Grid 11) := box36653_15_gram592_run32Rows.map Grid.ofRows
private theorem box36653_15_gram592_run32_eq : (box36653_15_gram592_run24.bind (run row36653Orientation.signs 6 0xa064a054a083645360524051)) = box36653_15_gram592_run32 := by decide +kernel

private theorem box36653_15_gram592_run : box36653_15_gram590_right.bind (run row36653Orientation.signs 38 0xa064a054a08364536052405165313160541053a84086a685a35464536543614360524051643154314380536065206120312053a840856184a354605240516580548031805360815021506520) = box36653_15_gram592_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0xa064a054a08364536052405165313160541053a84086a685a35464536543614360524051643154314380536065206120312053a840856184a354605240516580548031805360815021506520 box36653_15_gram592_run0_eq (run_from_eq row36653Orientation.signs 8 22 0xa064a054a08364536052405165313160541053a84086a685a35464536543614360524051643154314380536065206120312053a840856184a3546052 box36653_15_gram592_run8_eq (run_from_eq row36653Orientation.signs 8 14 0xa064a054a08364536052405165313160541053a84086a685a354645365436143605240516431543143805360 box36653_15_gram592_run16_eq (run_from_eq row36653Orientation.signs 8 6 0xa064a054a08364536052405165313160541053a84086a685a3546453 box36653_15_gram592_run24_eq (box36653_15_gram592_run32_eq))))

def box36653_15_gram592 : Tree 11 := .close 38 0xa064a054a08364536052405165313160541053a84086a685a35464536543614360524051643154314380536065206120312053a840856184a354605240516580548031805360815021506520
private theorem box36653_15_gram592_checked : box36653_15_gram592.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram590_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram592_run (by decide +kernel)

def box36653_15_gram590 : Tree 11 := .split 34 0x6052652065a853a8a685a384a64360524380652065a8a6436052405154804380652065a8a285a384a64360524051548043805320821065a8a384a6434051548043808150 0 5 (164259653656738) box36653_15_gram591 box36653_15_gram592
private theorem box36653_15_gram590_checked : box36653_15_gram590.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram589_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram590_run box36653_15_gram590_left_eq box36653_15_gram590_right_eq box36653_15_gram591_checked box36653_15_gram592_checked

private def box36653_15_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram589_right.bind (run row36653Orientation.signs 8 0x605260415041653164a05360316061406520612053a84086a685a354a054a08361436052405164314380536065205320612054104085a384618460526580438031808150))).map Grid.toRows)
private def box36653_15_gram593_run0 : Option (Grid 11) := box36653_15_gram593_run0Rows.map Grid.ofRows
private theorem box36653_15_gram593_run0_eq : (box36653_15_gram589_right.bind (run row36653Orientation.signs 8 0x605260415041653164a05360316061406520612053a84086a685a354a054a08361436052405164314380536065205320612054104085a384618460526580438031808150)) = box36653_15_gram593_run0 := by decide +kernel

private def box36653_15_gram593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram593_run0.bind (run row36653Orientation.signs 8 0x605260415041653164a05360316061406520612053a84086a685a354a054a0836143605240516431438053606520532061205410))).map Grid.toRows)
private def box36653_15_gram593_run8 : Option (Grid 11) := box36653_15_gram593_run8Rows.map Grid.ofRows
private theorem box36653_15_gram593_run8_eq : (box36653_15_gram593_run0.bind (run row36653Orientation.signs 8 0x605260415041653164a05360316061406520612053a84086a685a354a054a0836143605240516431438053606520532061205410)) = box36653_15_gram593_run8 := by decide +kernel

private def box36653_15_gram593_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram593_run8.bind (run row36653Orientation.signs 8 0x605260415041653164a05360316061406520612053a84086a685a354a054a08361436052))).map Grid.toRows)
private def box36653_15_gram593_run16 : Option (Grid 11) := box36653_15_gram593_run16Rows.map Grid.ofRows
private theorem box36653_15_gram593_run16_eq : (box36653_15_gram593_run8.bind (run row36653Orientation.signs 8 0x605260415041653164a05360316061406520612053a84086a685a354a054a08361436052)) = box36653_15_gram593_run16 := by decide +kernel

private def box36653_15_gram593_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram593_run16.bind (run row36653Orientation.signs 8 0x605260415041653164a053603160614065206120))).map Grid.toRows)
private def box36653_15_gram593_run24 : Option (Grid 11) := box36653_15_gram593_run24Rows.map Grid.ofRows
private theorem box36653_15_gram593_run24_eq : (box36653_15_gram593_run16.bind (run row36653Orientation.signs 8 0x605260415041653164a053603160614065206120)) = box36653_15_gram593_run24 := by decide +kernel

private def box36653_15_gram593_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram593_run24.bind (run row36653Orientation.signs 2 0x60526041))).map Grid.toRows)
private def box36653_15_gram593_run32 : Option (Grid 11) := box36653_15_gram593_run32Rows.map Grid.ofRows
private theorem box36653_15_gram593_run32_eq : (box36653_15_gram593_run24.bind (run row36653Orientation.signs 2 0x60526041)) = box36653_15_gram593_run32 := by decide +kernel

private theorem box36653_15_gram593_run : box36653_15_gram589_right.bind (run row36653Orientation.signs 34 0x605260415041653164a05360316061406520612053a84086a685a354a054a08361436052405164314380536065205320612054104085a384618460526580438031808150) = box36653_15_gram593_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x605260415041653164a05360316061406520612053a84086a685a354a054a08361436052405164314380536065205320612054104085a384618460526580438031808150 box36653_15_gram593_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x605260415041653164a05360316061406520612053a84086a685a354a054a0836143605240516431438053606520532061205410 box36653_15_gram593_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x605260415041653164a05360316061406520612053a84086a685a354a054a08361436052 box36653_15_gram593_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x605260415041653164a053603160614065206120 box36653_15_gram593_run24_eq (box36653_15_gram593_run32_eq))))

def box36653_15_gram593 : Tree 11 := .close 34 0x605260415041653164a05360316061406520612053a84086a685a354a054a08361436052405164314380536065205320612054104085a384618460526580438031808150
private theorem box36653_15_gram593_checked : box36653_15_gram593.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram589_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram593_run (by decide +kernel)

def box36653_15_gram589 : Tree 11 := .split 0 0x0 0 8 (126182955119230) box36653_15_gram590 box36653_15_gram593
private theorem box36653_15_gram589_checked : box36653_15_gram589.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram587_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram589_run box36653_15_gram589_left_eq box36653_15_gram589_right_eq box36653_15_gram590_checked box36653_15_gram593_checked

def box36653_15_gram587 : Tree 11 := .split 7 0x6520605243806520605240512150 5 8 (-127423732327198) box36653_15_gram588 box36653_15_gram589
private theorem box36653_15_gram587_checked : box36653_15_gram587.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram586_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram587_run box36653_15_gram587_left_eq box36653_15_gram587_right_eq box36653_15_gram588_checked box36653_15_gram589_checked

private def box36653_15_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram586_right.bind (run row36653Orientation.signs 8 0x652065a860a4a054a08364a0a460a360a640a685a054a08360524051a36065205410a685a05460524051652054104085a084605240516580))).map Grid.toRows)
private def box36653_15_gram594_run0 : Option (Grid 11) := box36653_15_gram594_run0Rows.map Grid.ofRows
private theorem box36653_15_gram594_run0_eq : (box36653_15_gram586_right.bind (run row36653Orientation.signs 8 0x652065a860a4a054a08364a0a460a360a640a685a054a08360524051a36065205410a685a05460524051652054104085a084605240516580)) = box36653_15_gram594_run0 := by decide +kernel

private def box36653_15_gram594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram594_run0.bind (run row36653Orientation.signs 8 0x652065a860a4a054a08364a0a460a360a640a685a054a08360524051a36065205410a685a0546052))).map Grid.toRows)
private def box36653_15_gram594_run8 : Option (Grid 11) := box36653_15_gram594_run8Rows.map Grid.ofRows
private theorem box36653_15_gram594_run8_eq : (box36653_15_gram594_run0.bind (run row36653Orientation.signs 8 0x652065a860a4a054a08364a0a460a360a640a685a054a08360524051a36065205410a685a0546052)) = box36653_15_gram594_run8 := by decide +kernel

private def box36653_15_gram594_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram594_run8.bind (run row36653Orientation.signs 8 0x652065a860a4a054a08364a0a460a360a640a685a054a083))).map Grid.toRows)
private def box36653_15_gram594_run16 : Option (Grid 11) := box36653_15_gram594_run16Rows.map Grid.ofRows
private theorem box36653_15_gram594_run16_eq : (box36653_15_gram594_run8.bind (run row36653Orientation.signs 8 0x652065a860a4a054a08364a0a460a360a640a685a054a083)) = box36653_15_gram594_run16 := by decide +kernel

private def box36653_15_gram594_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram594_run16.bind (run row36653Orientation.signs 4 0x652065a860a4a054))).map Grid.toRows)
private def box36653_15_gram594_run24 : Option (Grid 11) := box36653_15_gram594_run24Rows.map Grid.ofRows
private theorem box36653_15_gram594_run24_eq : (box36653_15_gram594_run16.bind (run row36653Orientation.signs 4 0x652065a860a4a054)) = box36653_15_gram594_run24 := by decide +kernel

private theorem box36653_15_gram594_run : box36653_15_gram586_right.bind (run row36653Orientation.signs 28 0x652065a860a4a054a08364a0a460a360a640a685a054a08360524051a36065205410a685a05460524051652054104085a084605240516580) = box36653_15_gram594_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x652065a860a4a054a08364a0a460a360a640a685a054a08360524051a36065205410a685a05460524051652054104085a084605240516580 box36653_15_gram594_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x652065a860a4a054a08364a0a460a360a640a685a054a08360524051a36065205410a685a0546052 box36653_15_gram594_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x652065a860a4a054a08364a0a460a360a640a685a054a083 box36653_15_gram594_run16_eq (box36653_15_gram594_run24_eq)))

def box36653_15_gram594 : Tree 11 := .close 28 0x652065a860a4a054a08364a0a460a360a640a685a054a08360524051a36065205410a685a05460524051652054104085a084605240516580
private theorem box36653_15_gram594_checked : box36653_15_gram594.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram586_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram594_run (by decide +kernel)

def box36653_15_gram586 : Tree 11 := .split 0 0x0 0 5 (176538294099918) box36653_15_gram587 box36653_15_gram594
private theorem box36653_15_gram586_checked : box36653_15_gram586.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram585_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram586_run box36653_15_gram586_left_eq box36653_15_gram586_right_eq box36653_15_gram587_checked box36653_15_gram594_checked

private def box36653_15_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram585_right.bind (run row36653Orientation.signs 2 0x50626580))).map Grid.toRows)
private def box36653_15_gram595_run0 : Option (Grid 11) := box36653_15_gram595_run0Rows.map Grid.ofRows
private theorem box36653_15_gram595_run0_eq : (box36653_15_gram585_right.bind (run row36653Orientation.signs 2 0x50626580)) = box36653_15_gram595_run0 := by decide +kernel

private theorem box36653_15_gram595_run : box36653_15_gram585_right.bind (run row36653Orientation.signs 2 0x50626580) = box36653_15_gram595_run0 :=
  box36653_15_gram595_run0_eq

def box36653_15_gram595 : Tree 11 := .close 2 0x50626580
private theorem box36653_15_gram595_checked : box36653_15_gram595.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram585_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram595_run (by decide +kernel)

def box36653_15_gram585 : Tree 11 := .split 0 0x0 0 8 (149499458797623) box36653_15_gram586 box36653_15_gram595
private theorem box36653_15_gram585_checked : box36653_15_gram585.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram583_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram585_run box36653_15_gram585_left_eq box36653_15_gram585_right_eq box36653_15_gram586_checked box36653_15_gram595_checked

def box36653_15_gram583 : Tree 11 := .split 2 0x40856580 5 8 (-151981013213558) box36653_15_gram584 box36653_15_gram585
theorem box36653_15_gram583_checked : box36653_15_gram583.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram535_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram583_run box36653_15_gram583_left_eq box36653_15_gram583_right_eq box36653_15_gram584_checked box36653_15_gram585_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
