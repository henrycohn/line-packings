module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1364_right.bind (run row27686Orientation.signs 18 0x321043902130321082734031213032102130321021307093a27391438471a37143713271))).map Grid.toRows)
private def box27686_15_gram1400_run0 : Option (Grid 12) := box27686_15_gram1400_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1400_run0_eq : (box27686_15_gram1364_right.bind (run row27686Orientation.signs 18 0x321043902130321082734031213032102130321021307093a27391438471a37143713271)) = box27686_15_gram1400_run0 := by decide +kernel

private theorem box27686_15_gram1400_run : box27686_15_gram1364_right.bind (run row27686Orientation.signs 18 0x321043902130321082734031213032102130321021307093a27391438471a37143713271) = box27686_15_gram1400_run0 :=
  box27686_15_gram1400_run0_eq

private def box27686_15_gram1400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1400_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram1400_left : Option (Grid 12) := box27686_15_gram1400_leftRows.map Grid.ofRows
private theorem box27686_15_gram1400_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1400_run0 0 0 1 10 (91084123580941) false = box27686_15_gram1400_left := by decide +kernel

private def box27686_15_gram1400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1400_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram1400_right : Option (Grid 12) := box27686_15_gram1400_rightRows.map Grid.ofRows
private theorem box27686_15_gram1400_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1400_run0 0 0 1 10 (91084123580941) true = box27686_15_gram1400_right := by decide +kernel

private def box27686_15_gram1401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1400_left.bind (run row27686Orientation.signs 32 0x97b2b781b2818271973192a0a980b1802180b09882a781a7b197a087b0944093b7837183b083807391439043a07287a1b78173817081a9714371a2718271983197318731803170319840718384738173807387a1a941))).map Grid.toRows)
private def box27686_15_gram1401_run0 : Option (Grid 12) := box27686_15_gram1401_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1401_run0_eq : (box27686_15_gram1400_left.bind (run row27686Orientation.signs 32 0x97b2b781b2818271973192a0a980b1802180b09882a781a7b197a087b0944093b7837183b083807391439043a07287a1b78173817081a9714371a2718271983197318731803170319840718384738173807387a1a941)) = box27686_15_gram1401_run0 := by decide +kernel

private def box27686_15_gram1401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1401_run0.bind (run row27686Orientation.signs 11 0x97b2b781b2818271973192a0a980b1802180b09882a7))).map Grid.toRows)
private def box27686_15_gram1401_run32 : Option (Grid 12) := box27686_15_gram1401_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1401_run32_eq : (box27686_15_gram1401_run0.bind (run row27686Orientation.signs 11 0x97b2b781b2818271973192a0a980b1802180b09882a7)) = box27686_15_gram1401_run32 := by decide +kernel

private theorem box27686_15_gram1401_run : box27686_15_gram1400_left.bind (run row27686Orientation.signs 43 0x97b2b781b2818271973192a0a980b1802180b09882a781a7b197a087b0944093b7837183b083807391439043a07287a1b78173817081a9714371a2718271983197318731803170319840718384738173807387a1a941) = box27686_15_gram1401_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x97b2b781b2818271973192a0a980b1802180b09882a781a7b197a087b0944093b7837183b083807391439043a07287a1b78173817081a9714371a2718271983197318731803170319840718384738173807387a1a941 box27686_15_gram1401_run0_eq (box27686_15_gram1401_run32_eq)

def box27686_15_gram1401 : Tree 12 := .close 43 0x97b2b781b2818271973192a0a980b1802180b09882a781a7b197a087b0944093b7837183b083807391439043a07287a1b78173817081a9714371a2718271983197318731803170319840718384738173807387a1a941
private theorem box27686_15_gram1401_checked : box27686_15_gram1401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1400_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1401_run (by decide +kernel)

private def box27686_15_gram1402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1400_right.bind (run row27686Orientation.signs 4 0x87a187a282a1a271))).map Grid.toRows)
private def box27686_15_gram1402_run0 : Option (Grid 12) := box27686_15_gram1402_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1402_run0_eq : (box27686_15_gram1400_right.bind (run row27686Orientation.signs 4 0x87a187a282a1a271)) = box27686_15_gram1402_run0 := by decide +kernel

private theorem box27686_15_gram1402_run : box27686_15_gram1400_right.bind (run row27686Orientation.signs 4 0x87a187a282a1a271) = box27686_15_gram1402_run0 :=
  box27686_15_gram1402_run0_eq

private def box27686_15_gram1402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1402_run0 0 0 1 7 (-37629730633206) false).map Grid.toRows)
private def box27686_15_gram1402_left : Option (Grid 12) := box27686_15_gram1402_leftRows.map Grid.ofRows
private theorem box27686_15_gram1402_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1402_run0 0 0 1 7 (-37629730633206) false = box27686_15_gram1402_left := by decide +kernel

private def box27686_15_gram1402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1402_run0 0 0 1 7 (-37629730633206) true).map Grid.toRows)
private def box27686_15_gram1402_right : Option (Grid 12) := box27686_15_gram1402_rightRows.map Grid.ofRows
private theorem box27686_15_gram1402_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1402_run0 0 0 1 7 (-37629730633206) true = box27686_15_gram1402_right := by decide +kernel

private def box27686_15_gram1403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1402_left.bind (run row27686Orientation.signs 7 0x71a881a771a5a17575a187317531))).map Grid.toRows)
private def box27686_15_gram1403_run0 : Option (Grid 12) := box27686_15_gram1403_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1403_run0_eq : (box27686_15_gram1402_left.bind (run row27686Orientation.signs 7 0x71a881a771a5a17575a187317531)) = box27686_15_gram1403_run0 := by decide +kernel

private theorem box27686_15_gram1403_run : box27686_15_gram1402_left.bind (run row27686Orientation.signs 7 0x71a881a771a5a17575a187317531) = box27686_15_gram1403_run0 :=
  box27686_15_gram1403_run0_eq

def box27686_15_gram1403 : Tree 12 := .close 7 0x71a881a771a5a17575a187317531
private theorem box27686_15_gram1403_checked : box27686_15_gram1403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1402_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1403_run (by decide +kernel)

private def box27686_15_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1402_right.bind (run row27686Orientation.signs 32 0x827182612130321086b996b832a721a79675617598719571a2719741973186217621a3212130321032a721a761a5a2718271a621a32121306120321032a721a79143a271a3212130321021a7a2712130321021a76072a2717051213082a732a7504376a275a1a3714371a2718731))).map Grid.toRows)
private def box27686_15_gram1404_run0 : Option (Grid 12) := box27686_15_gram1404_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1404_run0_eq : (box27686_15_gram1402_right.bind (run row27686Orientation.signs 32 0x827182612130321086b996b832a721a79675617598719571a2719741973186217621a3212130321032a721a761a5a2718271a621a32121306120321032a721a79143a271a3212130321021a7a2712130321021a76072a2717051213082a732a7504376a275a1a3714371a2718731)) = box27686_15_gram1404_run0 := by decide +kernel

private def box27686_15_gram1404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1404_run0.bind (run row27686Orientation.signs 23 0x827182612130321086b996b832a721a79675617598719571a2719741973186217621a3212130321032a721a761a5))).map Grid.toRows)
private def box27686_15_gram1404_run32 : Option (Grid 12) := box27686_15_gram1404_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1404_run32_eq : (box27686_15_gram1404_run0.bind (run row27686Orientation.signs 23 0x827182612130321086b996b832a721a79675617598719571a2719741973186217621a3212130321032a721a761a5)) = box27686_15_gram1404_run32 := by decide +kernel

private theorem box27686_15_gram1404_run : box27686_15_gram1402_right.bind (run row27686Orientation.signs 55 0x827182612130321086b996b832a721a79675617598719571a2719741973186217621a3212130321032a721a761a5a2718271a621a32121306120321032a721a79143a271a3212130321021a7a2712130321021a76072a2717051213082a732a7504376a275a1a3714371a2718731) = box27686_15_gram1404_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x827182612130321086b996b832a721a79675617598719571a2719741973186217621a3212130321032a721a761a5a2718271a621a32121306120321032a721a79143a271a3212130321021a7a2712130321021a76072a2717051213082a732a7504376a275a1a3714371a2718731 box27686_15_gram1404_run0_eq (box27686_15_gram1404_run32_eq)

def box27686_15_gram1404 : Tree 12 := .close 55 0x827182612130321086b996b832a721a79675617598719571a2719741973186217621a3212130321032a721a761a5a2718271a621a32121306120321032a721a79143a271a3212130321021a7a2712130321021a76072a2717051213082a732a7504376a275a1a3714371a2718731
private theorem box27686_15_gram1404_checked : box27686_15_gram1404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1402_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1404_run (by decide +kernel)

def box27686_15_gram1402 : Tree 12 := .split 4 0x87a187a282a1a271 1 7 (-37629730633206) box27686_15_gram1403 box27686_15_gram1404
private theorem box27686_15_gram1402_checked : box27686_15_gram1402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1400_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1402_run box27686_15_gram1402_left_eq box27686_15_gram1402_right_eq box27686_15_gram1403_checked box27686_15_gram1404_checked

def box27686_15_gram1400 : Tree 12 := .split 18 0x321043902130321082734031213032102130321021307093a27391438471a37143713271 1 10 (91084123580941) box27686_15_gram1401 box27686_15_gram1402
theorem box27686_15_gram1400_checked : box27686_15_gram1400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1364_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1400_run box27686_15_gram1400_left_eq box27686_15_gram1400_right_eq box27686_15_gram1401_checked box27686_15_gram1402_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
