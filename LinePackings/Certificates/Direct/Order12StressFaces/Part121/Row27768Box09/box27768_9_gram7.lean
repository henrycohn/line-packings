module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box09.Bounds

/-! # Gram checks for row 27768 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram6_left.bind (run row27768Orientation.signs 7 0x82a773a2a3527642a27132505210))).map Grid.toRows)
private def box27768_9_gram7_run0 : Option (Grid 12) := box27768_9_gram7_run0Rows.map Grid.ofRows
private theorem box27768_9_gram7_run0_eq : (box27768_9_gram6_left.bind (run row27768Orientation.signs 7 0x82a773a2a3527642a27132505210)) = box27768_9_gram7_run0 := by decide +kernel

private theorem box27768_9_gram7_run : box27768_9_gram6_left.bind (run row27768Orientation.signs 7 0x82a773a2a3527642a27132505210) = box27768_9_gram7_run0 :=
  box27768_9_gram7_run0_eq

private def box27768_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram7_run0 0 0 0 5 (96228169478988) false).map Grid.toRows)
private def box27768_9_gram7_left : Option (Grid 12) := box27768_9_gram7_leftRows.map Grid.ofRows
private theorem box27768_9_gram7_left_eq : splitChild? row27768Orientation.signs box27768_9_gram7_run0 0 0 0 5 (96228169478988) false = box27768_9_gram7_left := by decide +kernel

private def box27768_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram7_run0 0 0 0 5 (96228169478988) true).map Grid.toRows)
private def box27768_9_gram7_right : Option (Grid 12) := box27768_9_gram7_rightRows.map Grid.ofRows
private theorem box27768_9_gram7_right_eq : splitChild? row27768Orientation.signs box27768_9_gram7_run0 0 0 0 5 (96228169478988) true = box27768_9_gram7_right := by decide +kernel

private def box27768_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram7_left.bind (run row27768Orientation.signs 32 0xb3a8b365b593ba92b362a952a2719540b3a8b2647154a983925390536372a35263529832753282a1a271425140517521a32173215321502192503250215095405210))).map Grid.toRows)
private def box27768_9_gram8_run0 : Option (Grid 12) := box27768_9_gram8_run0Rows.map Grid.ofRows
private theorem box27768_9_gram8_run0_eq : (box27768_9_gram7_left.bind (run row27768Orientation.signs 32 0xb3a8b365b593ba92b362a952a2719540b3a8b2647154a983925390536372a35263529832753282a1a271425140517521a32173215321502192503250215095405210)) = box27768_9_gram8_run0 := by decide +kernel

private def box27768_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram8_run0.bind (run row27768Orientation.signs 1 0xb3a8))).map Grid.toRows)
private def box27768_9_gram8_run32 : Option (Grid 12) := box27768_9_gram8_run32Rows.map Grid.ofRows
private theorem box27768_9_gram8_run32_eq : (box27768_9_gram8_run0.bind (run row27768Orientation.signs 1 0xb3a8)) = box27768_9_gram8_run32 := by decide +kernel

private theorem box27768_9_gram8_run : box27768_9_gram7_left.bind (run row27768Orientation.signs 33 0xb3a8b365b593ba92b362a952a2719540b3a8b2647154a983925390536372a35263529832753282a1a271425140517521a32173215321502192503250215095405210) = box27768_9_gram8_run32 :=
  run_from_eq row27768Orientation.signs 32 1 0xb3a8b365b593ba92b362a952a2719540b3a8b2647154a983925390536372a35263529832753282a1a271425140517521a32173215321502192503250215095405210 box27768_9_gram8_run0_eq (box27768_9_gram8_run32_eq)

def box27768_9_gram8 : Tree 12 := .close 33 0xb3a8b365b593ba92b362a952a2719540b3a8b2647154a983925390536372a35263529832753282a1a271425140517521a32173215321502192503250215095405210
private theorem box27768_9_gram8_checked : box27768_9_gram8.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box27768_9_gram8_run (by decide +kernel)

private def box27768_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram7_right.bind (run row27768Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27768_9_gram9_run0 : Option (Grid 12) := box27768_9_gram9_run0Rows.map Grid.ofRows
private theorem box27768_9_gram9_run0_eq : (box27768_9_gram7_right.bind (run row27768Orientation.signs 1 0x4051)) = box27768_9_gram9_run0 := by decide +kernel

private theorem box27768_9_gram9_run : box27768_9_gram7_right.bind (run row27768Orientation.signs 1 0x4051) = box27768_9_gram9_run0 :=
  box27768_9_gram9_run0_eq

private def box27768_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram9_run0 0 0 1 2 (39571289043276) false).map Grid.toRows)
private def box27768_9_gram9_left : Option (Grid 12) := box27768_9_gram9_leftRows.map Grid.ofRows
private theorem box27768_9_gram9_left_eq : splitChild? row27768Orientation.signs box27768_9_gram9_run0 0 0 1 2 (39571289043276) false = box27768_9_gram9_left := by decide +kernel

private def box27768_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram9_run0 0 0 1 2 (39571289043276) true).map Grid.toRows)
private def box27768_9_gram9_right : Option (Grid 12) := box27768_9_gram9_rightRows.map Grid.ofRows
private theorem box27768_9_gram9_right_eq : splitChild? row27768Orientation.signs box27768_9_gram9_run0 0 0 1 2 (39571289043276) true = box27768_9_gram9_right := by decide +kernel

private def box27768_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram9_left.bind (run row27768Orientation.signs 3 0x647242515210))).map Grid.toRows)
private def box27768_9_gram10_run0 : Option (Grid 12) := box27768_9_gram10_run0Rows.map Grid.ofRows
private theorem box27768_9_gram10_run0_eq : (box27768_9_gram9_left.bind (run row27768Orientation.signs 3 0x647242515210)) = box27768_9_gram10_run0 := by decide +kernel

private theorem box27768_9_gram10_run : box27768_9_gram9_left.bind (run row27768Orientation.signs 3 0x647242515210) = box27768_9_gram10_run0 :=
  box27768_9_gram10_run0_eq

def box27768_9_gram10 : Tree 12 := .close 3 0x647242515210
private theorem box27768_9_gram10_checked : box27768_9_gram10.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box27768_9_gram10_run (by decide +kernel)

private def box27768_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram9_right.bind (run row27768Orientation.signs 5 0xb2646372425173213210))).map Grid.toRows)
private def box27768_9_gram11_run0 : Option (Grid 12) := box27768_9_gram11_run0Rows.map Grid.ofRows
private theorem box27768_9_gram11_run0_eq : (box27768_9_gram9_right.bind (run row27768Orientation.signs 5 0xb2646372425173213210)) = box27768_9_gram11_run0 := by decide +kernel

private theorem box27768_9_gram11_run : box27768_9_gram9_right.bind (run row27768Orientation.signs 5 0xb2646372425173213210) = box27768_9_gram11_run0 :=
  box27768_9_gram11_run0_eq

private def box27768_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram11_run0 0 0 0 5 (106878369279478) false).map Grid.toRows)
private def box27768_9_gram11_left : Option (Grid 12) := box27768_9_gram11_leftRows.map Grid.ofRows
private theorem box27768_9_gram11_left_eq : splitChild? row27768Orientation.signs box27768_9_gram11_run0 0 0 0 5 (106878369279478) false = box27768_9_gram11_left := by decide +kernel

private def box27768_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram11_run0 0 0 0 5 (106878369279478) true).map Grid.toRows)
private def box27768_9_gram11_right : Option (Grid 12) := box27768_9_gram11_rightRows.map Grid.ofRows
private theorem box27768_9_gram11_right_eq : splitChild? row27768Orientation.signs box27768_9_gram11_run0 0 0 0 5 (106878369279478) true = box27768_9_gram11_right := by decide +kernel

private def box27768_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram11_left.bind (run row27768Orientation.signs 32 0xb5636372b3627632b532b281732163b9b3a882b686a57154b5938593b1938193ba92b362a952a35282a1a271a621752196409540612091547154a9839253905363726072a352a15298327632753282a1a2717521a321732170219540b264715470549253905364726352a15261526052753242514051752153213250915095405210))).map Grid.toRows)
private def box27768_9_gram12_run0 : Option (Grid 12) := box27768_9_gram12_run0Rows.map Grid.ofRows
private theorem box27768_9_gram12_run0_eq : (box27768_9_gram11_left.bind (run row27768Orientation.signs 32 0xb5636372b3627632b532b281732163b9b3a882b686a57154b5938593b1938193ba92b362a952a35282a1a271a621752196409540612091547154a9839253905363726072a352a15298327632753282a1a2717521a321732170219540b264715470549253905364726352a15261526052753242514051752153213250915095405210)) = box27768_9_gram12_run0 := by decide +kernel

private def box27768_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram12_run0.bind (run row27768Orientation.signs 32 0xb5636372b3627632b532b281732163b9b3a882b686a57154b5938593b1938193ba92b362a952a35282a1a271a621752196409540612091547154a983925390536372))).map Grid.toRows)
private def box27768_9_gram12_run32 : Option (Grid 12) := box27768_9_gram12_run32Rows.map Grid.ofRows
private theorem box27768_9_gram12_run32_eq : (box27768_9_gram12_run0.bind (run row27768Orientation.signs 32 0xb5636372b3627632b532b281732163b9b3a882b686a57154b5938593b1938193ba92b362a952a35282a1a271a621752196409540612091547154a983925390536372)) = box27768_9_gram12_run32 := by decide +kernel

private def box27768_9_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram12_run32.bind (run row27768Orientation.signs 1 0xb563))).map Grid.toRows)
private def box27768_9_gram12_run64 : Option (Grid 12) := box27768_9_gram12_run64Rows.map Grid.ofRows
private theorem box27768_9_gram12_run64_eq : (box27768_9_gram12_run32.bind (run row27768Orientation.signs 1 0xb563)) = box27768_9_gram12_run64 := by decide +kernel

private theorem box27768_9_gram12_run : box27768_9_gram11_left.bind (run row27768Orientation.signs 65 0xb5636372b3627632b532b281732163b9b3a882b686a57154b5938593b1938193ba92b362a952a35282a1a271a621752196409540612091547154a9839253905363726072a352a15298327632753282a1a2717521a321732170219540b264715470549253905364726352a15261526052753242514051752153213250915095405210) = box27768_9_gram12_run64 :=
  run_from_eq row27768Orientation.signs 32 33 0xb5636372b3627632b532b281732163b9b3a882b686a57154b5938593b1938193ba92b362a952a35282a1a271a621752196409540612091547154a9839253905363726072a352a15298327632753282a1a2717521a321732170219540b264715470549253905364726352a15261526052753242514051752153213250915095405210 box27768_9_gram12_run0_eq (run_from_eq row27768Orientation.signs 32 1 0xb5636372b3627632b532b281732163b9b3a882b686a57154b5938593b1938193ba92b362a952a35282a1a271a621752196409540612091547154a983925390536372 box27768_9_gram12_run32_eq (box27768_9_gram12_run64_eq))

def box27768_9_gram12 : Tree 12 := .close 65 0xb5636372b3627632b532b281732163b9b3a882b686a57154b5938593b1938193ba92b362a952a35282a1a271a621752196409540612091547154a9839253905363726072a352a15298327632753282a1a2717521a321732170219540b264715470549253905364726352a15261526052753242514051752153213250915095405210
private theorem box27768_9_gram12_checked : box27768_9_gram12.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box27768_9_gram12_run (by decide +kernel)

private def box27768_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram11_right.bind (run row27768Orientation.signs 6 0x915495409053405191505310))).map Grid.toRows)
private def box27768_9_gram13_run0 : Option (Grid 12) := box27768_9_gram13_run0Rows.map Grid.ofRows
private theorem box27768_9_gram13_run0_eq : (box27768_9_gram11_right.bind (run row27768Orientation.signs 6 0x915495409053405191505310)) = box27768_9_gram13_run0 := by decide +kernel

private theorem box27768_9_gram13_run : box27768_9_gram11_right.bind (run row27768Orientation.signs 6 0x915495409053405191505310) = box27768_9_gram13_run0 :=
  box27768_9_gram13_run0_eq

private def box27768_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram13_run0 0 0 1 2 (47698230133957) false).map Grid.toRows)
private def box27768_9_gram13_left : Option (Grid 12) := box27768_9_gram13_leftRows.map Grid.ofRows
private theorem box27768_9_gram13_left_eq : splitChild? row27768Orientation.signs box27768_9_gram13_run0 0 0 1 2 (47698230133957) false = box27768_9_gram13_left := by decide +kernel

private def box27768_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram13_run0 0 0 1 2 (47698230133957) true).map Grid.toRows)
private def box27768_9_gram13_right : Option (Grid 12) := box27768_9_gram13_rightRows.map Grid.ofRows
private theorem box27768_9_gram13_right_eq : splitChild? row27768Orientation.signs box27768_9_gram13_run0 0 0 1 2 (47698230133957) true = box27768_9_gram13_right := by decide +kernel

private def box27768_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram13_left.bind (run row27768Orientation.signs 32 0xb3a8ba65b365b5936372b362a3527632b281a2718271a621732163509540b3a871546154b193905364726072b362b162a3526352a1526152704275327032a27142515321821052103210))).map Grid.toRows)
private def box27768_9_gram14_run0 : Option (Grid 12) := box27768_9_gram14_run0Rows.map Grid.ofRows
private theorem box27768_9_gram14_run0_eq : (box27768_9_gram13_left.bind (run row27768Orientation.signs 32 0xb3a8ba65b365b5936372b362a3527632b281a2718271a621732163509540b3a871546154b193905364726072b362b162a3526352a1526152704275327032a27142515321821052103210)) = box27768_9_gram14_run0 := by decide +kernel

private def box27768_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram14_run0.bind (run row27768Orientation.signs 5 0xb3a8ba65b365b5936372))).map Grid.toRows)
private def box27768_9_gram14_run32 : Option (Grid 12) := box27768_9_gram14_run32Rows.map Grid.ofRows
private theorem box27768_9_gram14_run32_eq : (box27768_9_gram14_run0.bind (run row27768Orientation.signs 5 0xb3a8ba65b365b5936372)) = box27768_9_gram14_run32 := by decide +kernel

private theorem box27768_9_gram14_run : box27768_9_gram13_left.bind (run row27768Orientation.signs 37 0xb3a8ba65b365b5936372b362a3527632b281a2718271a621732163509540b3a871546154b193905364726072b362b162a3526352a1526152704275327032a27142515321821052103210) = box27768_9_gram14_run32 :=
  run_from_eq row27768Orientation.signs 32 5 0xb3a8ba65b365b5936372b362a3527632b281a2718271a621732163509540b3a871546154b193905364726072b362b162a3526352a1526152704275327032a27142515321821052103210 box27768_9_gram14_run0_eq (box27768_9_gram14_run32_eq)

def box27768_9_gram14 : Tree 12 := .close 37 0xb3a8ba65b365b5936372b362a3527632b281a2718271a621732163509540b3a871546154b193905364726072b362b162a3526352a1526152704275327032a27142515321821052103210
private theorem box27768_9_gram14_checked : box27768_9_gram14.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box27768_9_gram14_run (by decide +kernel)

private def box27768_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram13_right.bind (run row27768Orientation.signs 29 0xb3a8ba65b365b593b362b2818271a6216321b3a882b686a5b26471548593a653b162635261529832753282a1a271425192317521a32152103210))).map Grid.toRows)
private def box27768_9_gram15_run0 : Option (Grid 12) := box27768_9_gram15_run0Rows.map Grid.ofRows
private theorem box27768_9_gram15_run0_eq : (box27768_9_gram13_right.bind (run row27768Orientation.signs 29 0xb3a8ba65b365b593b362b2818271a6216321b3a882b686a5b26471548593a653b162635261529832753282a1a271425192317521a32152103210)) = box27768_9_gram15_run0 := by decide +kernel

private theorem box27768_9_gram15_run : box27768_9_gram13_right.bind (run row27768Orientation.signs 29 0xb3a8ba65b365b593b362b2818271a6216321b3a882b686a5b26471548593a653b162635261529832753282a1a271425192317521a32152103210) = box27768_9_gram15_run0 :=
  box27768_9_gram15_run0_eq

def box27768_9_gram15 : Tree 12 := .close 29 0xb3a8ba65b365b593b362b2818271a6216321b3a882b686a5b26471548593a653b162635261529832753282a1a271425192317521a32152103210
private theorem box27768_9_gram15_checked : box27768_9_gram15.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box27768_9_gram15_run (by decide +kernel)

def box27768_9_gram13 : Tree 12 := .split 6 0x915495409053405191505310 1 2 (47698230133957) box27768_9_gram14 box27768_9_gram15
private theorem box27768_9_gram13_checked : box27768_9_gram13.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box27768_9_gram13_run box27768_9_gram13_left_eq box27768_9_gram13_right_eq box27768_9_gram14_checked box27768_9_gram15_checked

def box27768_9_gram11 : Tree 12 := .split 5 0xb2646372425173213210 0 5 (106878369279478) box27768_9_gram12 box27768_9_gram13
private theorem box27768_9_gram11_checked : box27768_9_gram11.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box27768_9_gram11_run box27768_9_gram11_left_eq box27768_9_gram11_right_eq box27768_9_gram12_checked box27768_9_gram13_checked

def box27768_9_gram9 : Tree 12 := .split 1 0x4051 1 2 (39571289043276) box27768_9_gram10 box27768_9_gram11
private theorem box27768_9_gram9_checked : box27768_9_gram9.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box27768_9_gram9_run box27768_9_gram9_left_eq box27768_9_gram9_right_eq box27768_9_gram10_checked box27768_9_gram11_checked

def box27768_9_gram7 : Tree 12 := .split 7 0x82a773a2a3527642a27132505210 0 5 (96228169478988) box27768_9_gram8 box27768_9_gram9
theorem box27768_9_gram7_checked : box27768_9_gram7.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box27768_9_gram7_run box27768_9_gram7_left_eq box27768_9_gram7_right_eq box27768_9_gram8_checked box27768_9_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
