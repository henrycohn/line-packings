module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7179 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box7179_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7179Pattern row7179Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box7179_9_start : Option (Grid 12) := box7179_9_startRows.map Grid.ofRows
private theorem box7179_9_start_eq : (some (angleStart row7179Pattern row7179Cuts (207112806300908, 207482242207841))) = box7179_9_start := by decide +kernel

private def box7179_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_9_start.bind (run row7179Orientation.signs 24 0x518642a5a285826586737621217065b8b86551637063b06240317621217065b853a8b28687b5b285826551a4a183b873))).map Grid.toRows)
private def box7179_9_gram0_run0 : Option (Grid 12) := box7179_9_gram0_run0Rows.map Grid.ofRows
private theorem box7179_9_gram0_run0_eq : (box7179_9_start.bind (run row7179Orientation.signs 24 0x518642a5a285826586737621217065b8b86551637063b06240317621217065b853a8b28687b5b285826551a4a183b873)) = box7179_9_gram0_run0 := by decide +kernel

private theorem box7179_9_gram0_run : box7179_9_start.bind (run row7179Orientation.signs 24 0x518642a5a285826586737621217065b8b86551637063b06240317621217065b853a8b28687b5b285826551a4a183b873) = box7179_9_gram0_run0 :=
  box7179_9_gram0_run0_eq

private def box7179_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_9_gram0_run0 0 0 3 5 (-112104229066304) false).map Grid.toRows)
private def box7179_9_gram0_left : Option (Grid 12) := box7179_9_gram0_leftRows.map Grid.ofRows
private theorem box7179_9_gram0_left_eq : splitChild? row7179Orientation.signs box7179_9_gram0_run0 0 0 3 5 (-112104229066304) false = box7179_9_gram0_left := by decide +kernel

private def box7179_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_9_gram0_run0 0 0 3 5 (-112104229066304) true).map Grid.toRows)
private def box7179_9_gram0_right : Option (Grid 12) := box7179_9_gram0_rightRows.map Grid.ofRows
private theorem box7179_9_gram0_right_eq : splitChild? row7179Orientation.signs box7179_9_gram0_run0 0 0 3 5 (-112104229066304) true = box7179_9_gram0_right := by decide +kernel

private def box7179_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_9_gram0_left.bind (run row7179Orientation.signs 8 0x51635381817571835183516387535361))).map Grid.toRows)
private def box7179_9_gram1_run0 : Option (Grid 12) := box7179_9_gram1_run0Rows.map Grid.ofRows
private theorem box7179_9_gram1_run0_eq : (box7179_9_gram0_left.bind (run row7179Orientation.signs 8 0x51635381817571835183516387535361)) = box7179_9_gram1_run0 := by decide +kernel

private theorem box7179_9_gram1_run : box7179_9_gram0_left.bind (run row7179Orientation.signs 8 0x51635381817571835183516387535361) = box7179_9_gram1_run0 :=
  box7179_9_gram1_run0_eq

def box7179_9_gram1 : Tree 12 := .close 8 0x51635381817571835183516387535361
private theorem box7179_9_gram1_checked : box7179_9_gram1.checkToFrom row7179Orientation.signs (fun _ => false) box7179_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box7179_9_gram1_run (by decide +kernel)

private def box7179_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_9_gram0_right.bind (run row7179Orientation.signs 1 0x3210))).map Grid.toRows)
private def box7179_9_gram2_run0 : Option (Grid 12) := box7179_9_gram2_run0Rows.map Grid.ofRows
private theorem box7179_9_gram2_run0_eq : (box7179_9_gram0_right.bind (run row7179Orientation.signs 1 0x3210)) = box7179_9_gram2_run0 := by decide +kernel

private theorem box7179_9_gram2_run : box7179_9_gram0_right.bind (run row7179Orientation.signs 1 0x3210) = box7179_9_gram2_run0 :=
  box7179_9_gram2_run0_eq

private def box7179_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_9_gram2_run0 0 0 2 3 (83473726267016) false).map Grid.toRows)
private def box7179_9_gram2_left : Option (Grid 12) := box7179_9_gram2_leftRows.map Grid.ofRows
private theorem box7179_9_gram2_left_eq : splitChild? row7179Orientation.signs box7179_9_gram2_run0 0 0 2 3 (83473726267016) false = box7179_9_gram2_left := by decide +kernel

private def box7179_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_9_gram2_run0 0 0 2 3 (83473726267016) true).map Grid.toRows)
private def box7179_9_gram2_right : Option (Grid 12) := box7179_9_gram2_rightRows.map Grid.ofRows
private theorem box7179_9_gram2_right_eq : splitChild? row7179Orientation.signs box7179_9_gram2_run0 0 0 2 3 (83473726267016) true = box7179_9_gram2_right := by decide +kernel

private def box7179_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_9_gram2_left.bind (run row7179Orientation.signs 7 0x61302130b0866032326121303261))).map Grid.toRows)
private def box7179_9_gram3_run0 : Option (Grid 12) := box7179_9_gram3_run0Rows.map Grid.ofRows
private theorem box7179_9_gram3_run0_eq : (box7179_9_gram2_left.bind (run row7179Orientation.signs 7 0x61302130b0866032326121303261)) = box7179_9_gram3_run0 := by decide +kernel

private theorem box7179_9_gram3_run : box7179_9_gram2_left.bind (run row7179Orientation.signs 7 0x61302130b0866032326121303261) = box7179_9_gram3_run0 :=
  box7179_9_gram3_run0_eq

private def box7179_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_9_gram3_run0 0 0 3 5 (-85001066268268) false).map Grid.toRows)
private def box7179_9_gram3_left : Option (Grid 12) := box7179_9_gram3_leftRows.map Grid.ofRows
private theorem box7179_9_gram3_left_eq : splitChild? row7179Orientation.signs box7179_9_gram3_run0 0 0 3 5 (-85001066268268) false = box7179_9_gram3_left := by decide +kernel

private def box7179_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_9_gram3_run0 0 0 3 5 (-85001066268268) true).map Grid.toRows)
private def box7179_9_gram3_right : Option (Grid 12) := box7179_9_gram3_rightRows.map Grid.ofRows
private theorem box7179_9_gram3_right_eq : splitChild? row7179Orientation.signs box7179_9_gram3_run0 0 0 3 5 (-85001066268268) true = box7179_9_gram3_right := by decide +kernel

private def box7179_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_9_gram3_left.bind (run row7179Orientation.signs 32 0xa8438461a3614351a641643064b9b4a996b8a87554a3ba5384919651a941643140314321b3804310421095b887b69586b086b865916591a4a15486a3a183a653815354a1965142514051652196b895b8a6b75086a875b375a375a175b865a1547183518386735163ba5387537621b380))).map Grid.toRows)
private def box7179_9_gram4_run0 : Option (Grid 12) := box7179_9_gram4_run0Rows.map Grid.ofRows
private theorem box7179_9_gram4_run0_eq : (box7179_9_gram3_left.bind (run row7179Orientation.signs 32 0xa8438461a3614351a641643064b9b4a996b8a87554a3ba5384919651a941643140314321b3804310421095b887b69586b086b865916591a4a15486a3a183a653815354a1965142514051652196b895b8a6b75086a875b375a375a175b865a1547183518386735163ba5387537621b380)) = box7179_9_gram4_run0 := by decide +kernel

private def box7179_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_9_gram4_run0.bind (run row7179Orientation.signs 24 0xa8438461a3614351a641643064b9b4a996b8a87554a3ba5384919651a941643140314321b3804310421095b887b69586))).map Grid.toRows)
private def box7179_9_gram4_run32 : Option (Grid 12) := box7179_9_gram4_run32Rows.map Grid.ofRows
private theorem box7179_9_gram4_run32_eq : (box7179_9_gram4_run0.bind (run row7179Orientation.signs 24 0xa8438461a3614351a641643064b9b4a996b8a87554a3ba5384919651a941643140314321b3804310421095b887b69586)) = box7179_9_gram4_run32 := by decide +kernel

private theorem box7179_9_gram4_run : box7179_9_gram3_left.bind (run row7179Orientation.signs 56 0xa8438461a3614351a641643064b9b4a996b8a87554a3ba5384919651a941643140314321b3804310421095b887b69586b086b865916591a4a15486a3a183a653815354a1965142514051652196b895b8a6b75086a875b375a375a175b865a1547183518386735163ba5387537621b380) = box7179_9_gram4_run32 :=
  run_from_eq row7179Orientation.signs 32 24 0xa8438461a3614351a641643064b9b4a996b8a87554a3ba5384919651a941643140314321b3804310421095b887b69586b086b865916591a4a15486a3a183a653815354a1965142514051652196b895b8a6b75086a875b375a375a175b865a1547183518386735163ba5387537621b380 box7179_9_gram4_run0_eq (box7179_9_gram4_run32_eq)

def box7179_9_gram4 : Tree 12 := .close 56 0xa8438461a3614351a641643064b9b4a996b8a87554a3ba5384919651a941643140314321b3804310421095b887b69586b086b865916591a4a15486a3a183a653815354a1965142514051652196b895b8a6b75086a875b375a375a175b865a1547183518386735163ba5387537621b380
private theorem box7179_9_gram4_checked : box7179_9_gram4.checkToFrom row7179Orientation.signs (fun _ => false) box7179_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box7179_9_gram4_run (by decide +kernel)

private def box7179_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_9_gram3_right.bind (run row7179Orientation.signs 2 0x90878753))).map Grid.toRows)
private def box7179_9_gram5_run0 : Option (Grid 12) := box7179_9_gram5_run0Rows.map Grid.ofRows
private theorem box7179_9_gram5_run0_eq : (box7179_9_gram3_right.bind (run row7179Orientation.signs 2 0x90878753)) = box7179_9_gram5_run0 := by decide +kernel

private theorem box7179_9_gram5_run : box7179_9_gram3_right.bind (run row7179Orientation.signs 2 0x90878753) = box7179_9_gram5_run0 :=
  box7179_9_gram5_run0_eq

def box7179_9_gram5 : Tree 12 := .close 2 0x90878753
private theorem box7179_9_gram5_checked : box7179_9_gram5.checkToFrom row7179Orientation.signs (fun _ => false) box7179_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box7179_9_gram5_run (by decide +kernel)

def box7179_9_gram3 : Tree 12 := .split 7 0x61302130b0866032326121303261 3 5 (-85001066268268) box7179_9_gram4 box7179_9_gram5
private theorem box7179_9_gram3_checked : box7179_9_gram3.checkToFrom row7179Orientation.signs (fun _ => false) box7179_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box7179_9_gram3_run box7179_9_gram3_left_eq box7179_9_gram3_right_eq box7179_9_gram4_checked box7179_9_gram5_checked

private def box7179_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_9_gram2_right.bind (run row7179Orientation.signs 32 0xb29442b3b263b372b362b2419241b4214321b480b270423042103210b186b08642a5a285a875b8658265b1659165867381737063b1727132603272314031762165214321402121304210321095b8b18787b6b286518642a5a285a8758265718386738173713251324371762165217421827021304210321087b65186867392737132513276212130))).map Grid.toRows)
private def box7179_9_gram6_run0 : Option (Grid 12) := box7179_9_gram6_run0Rows.map Grid.ofRows
private theorem box7179_9_gram6_run0_eq : (box7179_9_gram2_right.bind (run row7179Orientation.signs 32 0xb29442b3b263b372b362b2419241b4214321b480b270423042103210b186b08642a5a285a875b8658265b1659165867381737063b1727132603272314031762165214321402121304210321095b8b18787b6b286518642a5a285a8758265718386738173713251324371762165217421827021304210321087b65186867392737132513276212130)) = box7179_9_gram6_run0 := by decide +kernel

private def box7179_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_9_gram6_run0.bind (run row7179Orientation.signs 32 0xb29442b3b263b372b362b2419241b4214321b480b270423042103210b186b08642a5a285a875b8658265b1659165867381737063b172713260327231403176216521432140212130))).map Grid.toRows)
private def box7179_9_gram6_run32 : Option (Grid 12) := box7179_9_gram6_run32Rows.map Grid.ofRows
private theorem box7179_9_gram6_run32_eq : (box7179_9_gram6_run0.bind (run row7179Orientation.signs 32 0xb29442b3b263b372b362b2419241b4214321b480b270423042103210b186b08642a5a285a875b8658265b1659165867381737063b172713260327231403176216521432140212130)) = box7179_9_gram6_run32 := by decide +kernel

private def box7179_9_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_9_gram6_run32.bind (run row7179Orientation.signs 4 0xb29442b3b263b372))).map Grid.toRows)
private def box7179_9_gram6_run64 : Option (Grid 12) := box7179_9_gram6_run64Rows.map Grid.ofRows
private theorem box7179_9_gram6_run64_eq : (box7179_9_gram6_run32.bind (run row7179Orientation.signs 4 0xb29442b3b263b372)) = box7179_9_gram6_run64 := by decide +kernel

private theorem box7179_9_gram6_run : box7179_9_gram2_right.bind (run row7179Orientation.signs 68 0xb29442b3b263b372b362b2419241b4214321b480b270423042103210b186b08642a5a285a875b8658265b1659165867381737063b1727132603272314031762165214321402121304210321095b8b18787b6b286518642a5a285a8758265718386738173713251324371762165217421827021304210321087b65186867392737132513276212130) = box7179_9_gram6_run64 :=
  run_from_eq row7179Orientation.signs 32 36 0xb29442b3b263b372b362b2419241b4214321b480b270423042103210b186b08642a5a285a875b8658265b1659165867381737063b1727132603272314031762165214321402121304210321095b8b18787b6b286518642a5a285a8758265718386738173713251324371762165217421827021304210321087b65186867392737132513276212130 box7179_9_gram6_run0_eq (run_from_eq row7179Orientation.signs 32 4 0xb29442b3b263b372b362b2419241b4214321b480b270423042103210b186b08642a5a285a875b8658265b1659165867381737063b172713260327231403176216521432140212130 box7179_9_gram6_run32_eq (box7179_9_gram6_run64_eq))

def box7179_9_gram6 : Tree 12 := .close 68 0xb29442b3b263b372b362b2419241b4214321b480b270423042103210b186b08642a5a285a875b8658265b1659165867381737063b1727132603272314031762165214321402121304210321095b8b18787b6b286518642a5a285a8758265718386738173713251324371762165217421827021304210321087b65186867392737132513276212130
private theorem box7179_9_gram6_checked : box7179_9_gram6.checkToFrom row7179Orientation.signs (fun _ => false) box7179_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box7179_9_gram6_run (by decide +kernel)

def box7179_9_gram2 : Tree 12 := .split 1 0x3210 2 3 (83473726267016) box7179_9_gram3 box7179_9_gram6
private theorem box7179_9_gram2_checked : box7179_9_gram2.checkToFrom row7179Orientation.signs (fun _ => false) box7179_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box7179_9_gram2_run box7179_9_gram2_left_eq box7179_9_gram2_right_eq box7179_9_gram3_checked box7179_9_gram6_checked

def box7179_9_gram0 : Tree 12 := .split 24 0x518642a5a285826586737621217065b8b86551637063b06240317621217065b853a8b28687b5b285826551a4a183b873 3 5 (-112104229066304) box7179_9_gram1 box7179_9_gram2
private theorem box7179_9_gram0_checked : box7179_9_gram0.checkToFrom row7179Orientation.signs (fun _ => false) box7179_9_start = true :=
  Tree.checkToFrom_split_eq box7179_9_gram0_run box7179_9_gram0_left_eq box7179_9_gram0_right_eq box7179_9_gram1_checked box7179_9_gram2_checked

def box7179_9 : CoherenceTree 12 := .box box7179_9_gram0

theorem box7179_9_checked : box7179_9.withAngles row7179Pattern row7179Orientation.signs row7179Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7179Pattern) (s := row7179Orientation.signs) (cuts := row7179Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box7179_9_gram0)
    box7179_9_start_eq box7179_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
