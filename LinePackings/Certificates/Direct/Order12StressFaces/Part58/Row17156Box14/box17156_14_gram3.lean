module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box14.Bounds

/-! # Gram checks for row 17156 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17156_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram2_left.bind (run row17156Orientation.signs 18 0x602121606021216061306310602121606130602121606021216063416021916021606310))).map Grid.toRows)
private def box17156_14_gram3_run0 : Option (Grid 12) := box17156_14_gram3_run0Rows.map Grid.ofRows
private theorem box17156_14_gram3_run0_eq : (box17156_14_gram2_left.bind (run row17156Orientation.signs 18 0x602121606021216061306310602121606130602121606021216063416021916021606310)) = box17156_14_gram3_run0 := by decide +kernel

private theorem box17156_14_gram3_run : box17156_14_gram2_left.bind (run row17156Orientation.signs 18 0x602121606021216061306310602121606130602121606021216063416021916021606310) = box17156_14_gram3_run0 :=
  box17156_14_gram3_run0_eq

private def box17156_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram3_run0 0 0 1 6 (-181663508990511) false).map Grid.toRows)
private def box17156_14_gram3_left : Option (Grid 12) := box17156_14_gram3_leftRows.map Grid.ofRows
private theorem box17156_14_gram3_left_eq : splitChild? row17156Orientation.signs box17156_14_gram3_run0 0 0 1 6 (-181663508990511) false = box17156_14_gram3_left := by decide +kernel

private def box17156_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram3_run0 0 0 1 6 (-181663508990511) true).map Grid.toRows)
private def box17156_14_gram3_right : Option (Grid 12) := box17156_14_gram3_rightRows.map Grid.ofRows
private theorem box17156_14_gram3_right_eq : splitChild? row17156Orientation.signs box17156_14_gram3_run0 0 0 1 6 (-181663508990511) true = box17156_14_gram3_right := by decide +kernel

private def box17156_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram3_left.bind (run row17156Orientation.signs 1 0x6210))).map Grid.toRows)
private def box17156_14_gram4_run0 : Option (Grid 12) := box17156_14_gram4_run0Rows.map Grid.ofRows
private theorem box17156_14_gram4_run0_eq : (box17156_14_gram3_left.bind (run row17156Orientation.signs 1 0x6210)) = box17156_14_gram4_run0 := by decide +kernel

private theorem box17156_14_gram4_run : box17156_14_gram3_left.bind (run row17156Orientation.signs 1 0x6210) = box17156_14_gram4_run0 :=
  box17156_14_gram4_run0_eq

def box17156_14_gram4 : Tree 12 := .close 1 0x6210
private theorem box17156_14_gram4_checked : box17156_14_gram4.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box17156_14_gram4_run (by decide +kernel)

private def box17156_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram3_right.bind (run row17156Orientation.signs 32 0x10959164948384a25182843282a19871a271825185214321216082a7519751877164756271626542a14287a1a271426165217421602121608210321051977164a142a2714261742160217490946021607162706294614261406160212160))).map Grid.toRows)
private def box17156_14_gram5_run0 : Option (Grid 12) := box17156_14_gram5_run0Rows.map Grid.ofRows
private theorem box17156_14_gram5_run0_eq : (box17156_14_gram3_right.bind (run row17156Orientation.signs 32 0x10959164948384a25182843282a19871a271825185214321216082a7519751877164756271626542a14287a1a271426165217421602121608210321051977164a142a2714261742160217490946021607162706294614261406160212160)) = box17156_14_gram5_run0 := by decide +kernel

private def box17156_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram5_run0.bind (run row17156Orientation.signs 15 0x10959164948384a25182843282a19871a271825185214321216082a75197))).map Grid.toRows)
private def box17156_14_gram5_run32 : Option (Grid 12) := box17156_14_gram5_run32Rows.map Grid.ofRows
private theorem box17156_14_gram5_run32_eq : (box17156_14_gram5_run0.bind (run row17156Orientation.signs 15 0x10959164948384a25182843282a19871a271825185214321216082a75197)) = box17156_14_gram5_run32 := by decide +kernel

private theorem box17156_14_gram5_run : box17156_14_gram3_right.bind (run row17156Orientation.signs 47 0x10959164948384a25182843282a19871a271825185214321216082a7519751877164756271626542a14287a1a271426165217421602121608210321051977164a142a2714261742160217490946021607162706294614261406160212160) = box17156_14_gram5_run32 :=
  run_from_eq row17156Orientation.signs 32 15 0x10959164948384a25182843282a19871a271825185214321216082a7519751877164756271626542a14287a1a271426165217421602121608210321051977164a142a2714261742160217490946021607162706294614261406160212160 box17156_14_gram5_run0_eq (box17156_14_gram5_run32_eq)

def box17156_14_gram5 : Tree 12 := .close 47 0x10959164948384a25182843282a19871a271825185214321216082a7519751877164756271626542a14287a1a271426165217421602121608210321051977164a142a2714261742160217490946021607162706294614261406160212160
private theorem box17156_14_gram5_checked : box17156_14_gram5.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram5_run (by decide +kernel)

def box17156_14_gram3 : Tree 12 := .split 18 0x602121606021216061306310602121606130602121606021216063416021916021606310 1 6 (-181663508990511) box17156_14_gram4 box17156_14_gram5
theorem box17156_14_gram3_checked : box17156_14_gram3.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram3_run box17156_14_gram3_left_eq box17156_14_gram3_right_eq box17156_14_gram4_checked box17156_14_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
