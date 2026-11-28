module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7179 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box7179_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7179Pattern row7179Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box7179_8_start : Option (Grid 12) := box7179_8_startRows.map Grid.ofRows
private theorem box7179_8_start_eq : (some (angleStart row7179Pattern row7179Cuts (206743370393976, 207112806300908))) = box7179_8_start := by decide +kernel

private def box7179_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_8_start.bind (run row7179Orientation.signs 20 0x217065b8b865706353617621217051a4a18351637063b06240317621217053a865b7b286b2858265))).map Grid.toRows)
private def box7179_8_gram0_run0 : Option (Grid 12) := box7179_8_gram0_run0Rows.map Grid.ofRows
private theorem box7179_8_gram0_run0_eq : (box7179_8_start.bind (run row7179Orientation.signs 20 0x217065b8b865706353617621217051a4a18351637063b06240317621217053a865b7b286b2858265)) = box7179_8_gram0_run0 := by decide +kernel

private theorem box7179_8_gram0_run : box7179_8_start.bind (run row7179Orientation.signs 20 0x217065b8b865706353617621217051a4a18351637063b06240317621217053a865b7b286b2858265) = box7179_8_gram0_run0 :=
  box7179_8_gram0_run0_eq

private def box7179_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_8_gram0_run0 0 0 3 5 (-112239561607411) false).map Grid.toRows)
private def box7179_8_gram0_left : Option (Grid 12) := box7179_8_gram0_leftRows.map Grid.ofRows
private theorem box7179_8_gram0_left_eq : splitChild? row7179Orientation.signs box7179_8_gram0_run0 0 0 3 5 (-112239561607411) false = box7179_8_gram0_left := by decide +kernel

private def box7179_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_8_gram0_run0 0 0 3 5 (-112239561607411) true).map Grid.toRows)
private def box7179_8_gram0_right : Option (Grid 12) := box7179_8_gram0_rightRows.map Grid.ofRows
private theorem box7179_8_gram0_right_eq : splitChild? row7179Orientation.signs box7179_8_gram0_run0 0 0 3 5 (-112239561607411) true = box7179_8_gram0_right := by decide +kernel

private def box7179_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_8_gram0_left.bind (run row7179Orientation.signs 7 0x5183516353815361817551835163))).map Grid.toRows)
private def box7179_8_gram1_run0 : Option (Grid 12) := box7179_8_gram1_run0Rows.map Grid.ofRows
private theorem box7179_8_gram1_run0_eq : (box7179_8_gram0_left.bind (run row7179Orientation.signs 7 0x5183516353815361817551835163)) = box7179_8_gram1_run0 := by decide +kernel

private theorem box7179_8_gram1_run : box7179_8_gram0_left.bind (run row7179Orientation.signs 7 0x5183516353815361817551835163) = box7179_8_gram1_run0 :=
  box7179_8_gram1_run0_eq

def box7179_8_gram1 : Tree 12 := .close 7 0x5183516353815361817551835163
private theorem box7179_8_gram1_checked : box7179_8_gram1.checkToFrom row7179Orientation.signs (fun _ => false) box7179_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box7179_8_gram1_run (by decide +kernel)

private def box7179_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_8_gram0_right.bind (run row7179Orientation.signs 4 0x8270518387533210))).map Grid.toRows)
private def box7179_8_gram2_run0 : Option (Grid 12) := box7179_8_gram2_run0Rows.map Grid.ofRows
private theorem box7179_8_gram2_run0_eq : (box7179_8_gram0_right.bind (run row7179Orientation.signs 4 0x8270518387533210)) = box7179_8_gram2_run0 := by decide +kernel

private theorem box7179_8_gram2_run : box7179_8_gram0_right.bind (run row7179Orientation.signs 4 0x8270518387533210) = box7179_8_gram2_run0 :=
  box7179_8_gram2_run0_eq

private def box7179_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_8_gram2_run0 0 0 2 3 (82658618819004) false).map Grid.toRows)
private def box7179_8_gram2_left : Option (Grid 12) := box7179_8_gram2_leftRows.map Grid.ofRows
private theorem box7179_8_gram2_left_eq : splitChild? row7179Orientation.signs box7179_8_gram2_run0 0 0 2 3 (82658618819004) false = box7179_8_gram2_left := by decide +kernel

private def box7179_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_8_gram2_run0 0 0 2 3 (82658618819004) true).map Grid.toRows)
private def box7179_8_gram2_right : Option (Grid 12) := box7179_8_gram2_rightRows.map Grid.ofRows
private theorem box7179_8_gram2_right_eq : splitChild? row7179Orientation.signs box7179_8_gram2_run0 0 0 2 3 (82658618819004) true = box7179_8_gram2_right := by decide +kernel

private def box7179_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_8_gram2_left.bind (run row7179Orientation.signs 16 0xb16021304210b086326176216130213032612130603232616130213060323261))).map Grid.toRows)
private def box7179_8_gram3_run0 : Option (Grid 12) := box7179_8_gram3_run0Rows.map Grid.ofRows
private theorem box7179_8_gram3_run0_eq : (box7179_8_gram2_left.bind (run row7179Orientation.signs 16 0xb16021304210b086326176216130213032612130603232616130213060323261)) = box7179_8_gram3_run0 := by decide +kernel

private theorem box7179_8_gram3_run : box7179_8_gram2_left.bind (run row7179Orientation.signs 16 0xb16021304210b086326176216130213032612130603232616130213060323261) = box7179_8_gram3_run0 :=
  box7179_8_gram3_run0_eq

private def box7179_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_8_gram3_run0 0 0 3 5 (-82217308980715) false).map Grid.toRows)
private def box7179_8_gram3_left : Option (Grid 12) := box7179_8_gram3_leftRows.map Grid.ofRows
private theorem box7179_8_gram3_left_eq : splitChild? row7179Orientation.signs box7179_8_gram3_run0 0 0 3 5 (-82217308980715) false = box7179_8_gram3_left := by decide +kernel

private def box7179_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_8_gram3_run0 0 0 3 5 (-82217308980715) true).map Grid.toRows)
private def box7179_8_gram3_right : Option (Grid 12) := box7179_8_gram3_rightRows.map Grid.ofRows
private theorem box7179_8_gram3_right_eq : splitChild? row7179Orientation.signs box7179_8_gram3_run0 0 0 3 5 (-82217308980715) true = box7179_8_gram3_right := by decide +kernel

private def box7179_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_8_gram3_left.bind (run row7179Orientation.signs 26 0xb15454a3b4514351b45054a354a140314321431042a5a2858265b165a154a1835062405165215086a875a3755183867351638753))).map Grid.toRows)
private def box7179_8_gram4_run0 : Option (Grid 12) := box7179_8_gram4_run0Rows.map Grid.ofRows
private theorem box7179_8_gram4_run0_eq : (box7179_8_gram3_left.bind (run row7179Orientation.signs 26 0xb15454a3b4514351b45054a354a140314321431042a5a2858265b165a154a1835062405165215086a875a3755183867351638753)) = box7179_8_gram4_run0 := by decide +kernel

private theorem box7179_8_gram4_run : box7179_8_gram3_left.bind (run row7179Orientation.signs 26 0xb15454a3b4514351b45054a354a140314321431042a5a2858265b165a154a1835062405165215086a875a3755183867351638753) = box7179_8_gram4_run0 :=
  box7179_8_gram4_run0_eq

def box7179_8_gram4 : Tree 12 := .close 26 0xb15454a3b4514351b45054a354a140314321431042a5a2858265b165a154a1835062405165215086a875a3755183867351638753
private theorem box7179_8_gram4_checked : box7179_8_gram4.checkToFrom row7179Orientation.signs (fun _ => false) box7179_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box7179_8_gram4_run (by decide +kernel)

private def box7179_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_8_gram3_right.bind (run row7179Orientation.signs 2 0x90878753))).map Grid.toRows)
private def box7179_8_gram5_run0 : Option (Grid 12) := box7179_8_gram5_run0Rows.map Grid.ofRows
private theorem box7179_8_gram5_run0_eq : (box7179_8_gram3_right.bind (run row7179Orientation.signs 2 0x90878753)) = box7179_8_gram5_run0 := by decide +kernel

private theorem box7179_8_gram5_run : box7179_8_gram3_right.bind (run row7179Orientation.signs 2 0x90878753) = box7179_8_gram5_run0 :=
  box7179_8_gram5_run0_eq

def box7179_8_gram5 : Tree 12 := .close 2 0x90878753
private theorem box7179_8_gram5_checked : box7179_8_gram5.checkToFrom row7179Orientation.signs (fun _ => false) box7179_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box7179_8_gram5_run (by decide +kernel)

def box7179_8_gram3 : Tree 12 := .split 16 0xb16021304210b086326176216130213032612130603232616130213060323261 3 5 (-82217308980715) box7179_8_gram4 box7179_8_gram5
private theorem box7179_8_gram3_checked : box7179_8_gram3.checkToFrom row7179Orientation.signs (fun _ => false) box7179_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box7179_8_gram3_run box7179_8_gram3_left_eq box7179_8_gram3_right_eq box7179_8_gram4_checked box7179_8_gram5_checked

private def box7179_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_8_gram2_right.bind (run row7179Orientation.signs 32 0xb15454a3b162b241b4214321b480b270423021304210321053a854a7b1865186b08642a5a285a875b8658265867381737063b17271326032873172314031762165214321402187b0213042103210b2865186b08642a5a285a875b8658265b1657183b083867381737063b372713251326032723140317621652187b0827087302130b120321053a887b6b2865186b086a875b865b083867381737063b37271325132603243717231762165217421827021304210321087b6b286518642a5a285826586738173706371325132762165212130))).map Grid.toRows)
private def box7179_8_gram6_run0 : Option (Grid 12) := box7179_8_gram6_run0Rows.map Grid.ofRows
private theorem box7179_8_gram6_run0_eq : (box7179_8_gram2_right.bind (run row7179Orientation.signs 32 0xb15454a3b162b241b4214321b480b270423021304210321053a854a7b1865186b08642a5a285a875b8658265867381737063b17271326032873172314031762165214321402187b0213042103210b2865186b08642a5a285a875b8658265b1657183b083867381737063b372713251326032723140317621652187b0827087302130b120321053a887b6b2865186b086a875b865b083867381737063b37271325132603243717231762165217421827021304210321087b6b286518642a5a285826586738173706371325132762165212130)) = box7179_8_gram6_run0 := by decide +kernel

private def box7179_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_8_gram6_run0.bind (run row7179Orientation.signs 32 0xb15454a3b162b241b4214321b480b270423021304210321053a854a7b1865186b08642a5a285a875b8658265867381737063b17271326032873172314031762165214321402187b0213042103210b2865186b08642a5a285a875b8658265b1657183b083867381737063b372713251326032723140317621652187b0827087302130b120321053a887b6b2865186b086a875))).map Grid.toRows)
private def box7179_8_gram6_run32 : Option (Grid 12) := box7179_8_gram6_run32Rows.map Grid.ofRows
private theorem box7179_8_gram6_run32_eq : (box7179_8_gram6_run0.bind (run row7179Orientation.signs 32 0xb15454a3b162b241b4214321b480b270423021304210321053a854a7b1865186b08642a5a285a875b8658265867381737063b17271326032873172314031762165214321402187b0213042103210b2865186b08642a5a285a875b8658265b1657183b083867381737063b372713251326032723140317621652187b0827087302130b120321053a887b6b2865186b086a875)) = box7179_8_gram6_run32 := by decide +kernel

private def box7179_8_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_8_gram6_run32.bind (run row7179Orientation.signs 32 0xb15454a3b162b241b4214321b480b270423021304210321053a854a7b1865186b08642a5a285a875b8658265867381737063b17271326032873172314031762165214321402187b0213042103210b2865186))).map Grid.toRows)
private def box7179_8_gram6_run64 : Option (Grid 12) := box7179_8_gram6_run64Rows.map Grid.ofRows
private theorem box7179_8_gram6_run64_eq : (box7179_8_gram6_run32.bind (run row7179Orientation.signs 32 0xb15454a3b162b241b4214321b480b270423021304210321053a854a7b1865186b08642a5a285a875b8658265867381737063b17271326032873172314031762165214321402187b0213042103210b2865186)) = box7179_8_gram6_run64 := by decide +kernel

private def box7179_8_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_8_gram6_run64.bind (run row7179Orientation.signs 9 0xb15454a3b162b241b4214321b480b2704230))).map Grid.toRows)
private def box7179_8_gram6_run96 : Option (Grid 12) := box7179_8_gram6_run96Rows.map Grid.ofRows
private theorem box7179_8_gram6_run96_eq : (box7179_8_gram6_run64.bind (run row7179Orientation.signs 9 0xb15454a3b162b241b4214321b480b2704230)) = box7179_8_gram6_run96 := by decide +kernel

private theorem box7179_8_gram6_run : box7179_8_gram2_right.bind (run row7179Orientation.signs 105 0xb15454a3b162b241b4214321b480b270423021304210321053a854a7b1865186b08642a5a285a875b8658265867381737063b17271326032873172314031762165214321402187b0213042103210b2865186b08642a5a285a875b8658265b1657183b083867381737063b372713251326032723140317621652187b0827087302130b120321053a887b6b2865186b086a875b865b083867381737063b37271325132603243717231762165217421827021304210321087b6b286518642a5a285826586738173706371325132762165212130) = box7179_8_gram6_run96 :=
  run_from_eq row7179Orientation.signs 32 73 0xb15454a3b162b241b4214321b480b270423021304210321053a854a7b1865186b08642a5a285a875b8658265867381737063b17271326032873172314031762165214321402187b0213042103210b2865186b08642a5a285a875b8658265b1657183b083867381737063b372713251326032723140317621652187b0827087302130b120321053a887b6b2865186b086a875b865b083867381737063b37271325132603243717231762165217421827021304210321087b6b286518642a5a285826586738173706371325132762165212130 box7179_8_gram6_run0_eq (run_from_eq row7179Orientation.signs 32 41 0xb15454a3b162b241b4214321b480b270423021304210321053a854a7b1865186b08642a5a285a875b8658265867381737063b17271326032873172314031762165214321402187b0213042103210b2865186b08642a5a285a875b8658265b1657183b083867381737063b372713251326032723140317621652187b0827087302130b120321053a887b6b2865186b086a875 box7179_8_gram6_run32_eq (run_from_eq row7179Orientation.signs 32 9 0xb15454a3b162b241b4214321b480b270423021304210321053a854a7b1865186b08642a5a285a875b8658265867381737063b17271326032873172314031762165214321402187b0213042103210b2865186 box7179_8_gram6_run64_eq (box7179_8_gram6_run96_eq)))

def box7179_8_gram6 : Tree 12 := .close 105 0xb15454a3b162b241b4214321b480b270423021304210321053a854a7b1865186b08642a5a285a875b8658265867381737063b17271326032873172314031762165214321402187b0213042103210b2865186b08642a5a285a875b8658265b1657183b083867381737063b372713251326032723140317621652187b0827087302130b120321053a887b6b2865186b086a875b865b083867381737063b37271325132603243717231762165217421827021304210321087b6b286518642a5a285826586738173706371325132762165212130
private theorem box7179_8_gram6_checked : box7179_8_gram6.checkToFrom row7179Orientation.signs (fun _ => false) box7179_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box7179_8_gram6_run (by decide +kernel)

def box7179_8_gram2 : Tree 12 := .split 4 0x8270518387533210 2 3 (82658618819004) box7179_8_gram3 box7179_8_gram6
private theorem box7179_8_gram2_checked : box7179_8_gram2.checkToFrom row7179Orientation.signs (fun _ => false) box7179_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box7179_8_gram2_run box7179_8_gram2_left_eq box7179_8_gram2_right_eq box7179_8_gram3_checked box7179_8_gram6_checked

def box7179_8_gram0 : Tree 12 := .split 20 0x217065b8b865706353617621217051a4a18351637063b06240317621217053a865b7b286b2858265 3 5 (-112239561607411) box7179_8_gram1 box7179_8_gram2
private theorem box7179_8_gram0_checked : box7179_8_gram0.checkToFrom row7179Orientation.signs (fun _ => false) box7179_8_start = true :=
  Tree.checkToFrom_split_eq box7179_8_gram0_run box7179_8_gram0_left_eq box7179_8_gram0_right_eq box7179_8_gram1_checked box7179_8_gram2_checked

def box7179_8 : CoherenceTree 12 := .box box7179_8_gram0

theorem box7179_8_checked : box7179_8.withAngles row7179Pattern row7179Orientation.signs row7179Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7179Pattern) (s := row7179Orientation.signs) (cuts := row7179Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box7179_8_gram0)
    box7179_8_start_eq box7179_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
