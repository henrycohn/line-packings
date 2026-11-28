module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box07.Bounds

/-! # Gram checks for row 21891 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram0_left.bind (run row21891Orientation.signs 20 0xa240b6a9a142a0515021a960213032102153213032102153a341213032102153a142a04221303210))).map Grid.toRows)
private def box21891_7_gram1_run0 : Option (Grid 12) := box21891_7_gram1_run0Rows.map Grid.ofRows
private theorem box21891_7_gram1_run0_eq : (box21891_7_gram0_left.bind (run row21891Orientation.signs 20 0xa240b6a9a142a0515021a960213032102153213032102153a341213032102153a142a04221303210)) = box21891_7_gram1_run0 := by decide +kernel

private theorem box21891_7_gram1_run : box21891_7_gram0_left.bind (run row21891Orientation.signs 20 0xa240b6a9a142a0515021a960213032102153213032102153a341213032102153a142a04221303210) = box21891_7_gram1_run0 :=
  box21891_7_gram1_run0_eq

private def box21891_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram1_run0 0 0 1 2 (82025656999830) false).map Grid.toRows)
private def box21891_7_gram1_left : Option (Grid 12) := box21891_7_gram1_leftRows.map Grid.ofRows
private theorem box21891_7_gram1_left_eq : splitChild? row21891Orientation.signs box21891_7_gram1_run0 0 0 1 2 (82025656999830) false = box21891_7_gram1_left := by decide +kernel

private def box21891_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram1_run0 0 0 1 2 (82025656999830) true).map Grid.toRows)
private def box21891_7_gram1_right : Option (Grid 12) := box21891_7_gram1_rightRows.map Grid.ofRows
private theorem box21891_7_gram1_right_eq : splitChild? row21891Orientation.signs box21891_7_gram1_run0 0 0 1 2 (82025656999830) true = box21891_7_gram1_right := by decide +kernel

private def box21891_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram1_left.bind (run row21891Orientation.signs 5 0x21537051532150213210))).map Grid.toRows)
private def box21891_7_gram2_run0 : Option (Grid 12) := box21891_7_gram2_run0Rows.map Grid.ofRows
private theorem box21891_7_gram2_run0_eq : (box21891_7_gram1_left.bind (run row21891Orientation.signs 5 0x21537051532150213210)) = box21891_7_gram2_run0 := by decide +kernel

private theorem box21891_7_gram2_run : box21891_7_gram1_left.bind (run row21891Orientation.signs 5 0x21537051532150213210) = box21891_7_gram2_run0 :=
  box21891_7_gram2_run0_eq

private def box21891_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram2_run0 0 0 2 4 (-136080546759317) false).map Grid.toRows)
private def box21891_7_gram2_left : Option (Grid 12) := box21891_7_gram2_leftRows.map Grid.ofRows
private theorem box21891_7_gram2_left_eq : splitChild? row21891Orientation.signs box21891_7_gram2_run0 0 0 2 4 (-136080546759317) false = box21891_7_gram2_left := by decide +kernel

private def box21891_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram2_run0 0 0 2 4 (-136080546759317) true).map Grid.toRows)
private def box21891_7_gram2_right : Option (Grid 12) := box21891_7_gram2_rightRows.map Grid.ofRows
private theorem box21891_7_gram2_right_eq : splitChild? row21891Orientation.signs box21891_7_gram2_run0 0 0 2 4 (-136080546759317) true = box21891_7_gram2_right := by decide +kernel

private def box21891_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram2_left.bind (run row21891Orientation.signs 3 0xa051a142a042))).map Grid.toRows)
private def box21891_7_gram3_run0 : Option (Grid 12) := box21891_7_gram3_run0Rows.map Grid.ofRows
private theorem box21891_7_gram3_run0_eq : (box21891_7_gram2_left.bind (run row21891Orientation.signs 3 0xa051a142a042)) = box21891_7_gram3_run0 := by decide +kernel

private theorem box21891_7_gram3_run : box21891_7_gram2_left.bind (run row21891Orientation.signs 3 0xa051a142a042) = box21891_7_gram3_run0 :=
  box21891_7_gram3_run0_eq

def box21891_7_gram3 : Tree 12 := .close 3 0xa051a142a042
private theorem box21891_7_gram3_checked : box21891_7_gram3.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box21891_7_gram3_run (by decide +kernel)

private def box21891_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram2_right.bind (run row21891Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21891_7_gram4_run0 : Option (Grid 12) := box21891_7_gram4_run0Rows.map Grid.ofRows
private theorem box21891_7_gram4_run0_eq : (box21891_7_gram2_right.bind (run row21891Orientation.signs 1 0x7642)) = box21891_7_gram4_run0 := by decide +kernel

private theorem box21891_7_gram4_run : box21891_7_gram2_right.bind (run row21891Orientation.signs 1 0x7642) = box21891_7_gram4_run0 :=
  box21891_7_gram4_run0_eq

private def box21891_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram4_run0 0 0 1 2 (66603767591565) false).map Grid.toRows)
private def box21891_7_gram4_left : Option (Grid 12) := box21891_7_gram4_leftRows.map Grid.ofRows
private theorem box21891_7_gram4_left_eq : splitChild? row21891Orientation.signs box21891_7_gram4_run0 0 0 1 2 (66603767591565) false = box21891_7_gram4_left := by decide +kernel

private def box21891_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram4_run0 0 0 1 2 (66603767591565) true).map Grid.toRows)
private def box21891_7_gram4_right : Option (Grid 12) := box21891_7_gram4_rightRows.map Grid.ofRows
private theorem box21891_7_gram4_right_eq : splitChild? row21891Orientation.signs box21891_7_gram4_run0 0 0 1 2 (66603767591565) true = box21891_7_gram4_right := by decide +kernel

private def box21891_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram4_left.bind (run row21891Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21891_7_gram5_run0 : Option (Grid 12) := box21891_7_gram5_run0Rows.map Grid.ofRows
private theorem box21891_7_gram5_run0_eq : (box21891_7_gram4_left.bind (run row21891Orientation.signs 2 0x31203251)) = box21891_7_gram5_run0 := by decide +kernel

private theorem box21891_7_gram5_run : box21891_7_gram4_left.bind (run row21891Orientation.signs 2 0x31203251) = box21891_7_gram5_run0 :=
  box21891_7_gram5_run0_eq

def box21891_7_gram5 : Tree 12 := .close 2 0x31203251
private theorem box21891_7_gram5_checked : box21891_7_gram5.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box21891_7_gram5_run (by decide +kernel)

private def box21891_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram4_right.bind (run row21891Orientation.signs 27 0x7021946071a4a674a2536072a762a732a821a3217021a674a253a7328271a321a253a321a253a051a342a142a3217321532143213210))).map Grid.toRows)
private def box21891_7_gram6_run0 : Option (Grid 12) := box21891_7_gram6_run0Rows.map Grid.ofRows
private theorem box21891_7_gram6_run0_eq : (box21891_7_gram4_right.bind (run row21891Orientation.signs 27 0x7021946071a4a674a2536072a762a732a821a3217021a674a253a7328271a321a253a321a253a051a342a142a3217321532143213210)) = box21891_7_gram6_run0 := by decide +kernel

private theorem box21891_7_gram6_run : box21891_7_gram4_right.bind (run row21891Orientation.signs 27 0x7021946071a4a674a2536072a762a732a821a3217021a674a253a7328271a321a253a321a253a051a342a142a3217321532143213210) = box21891_7_gram6_run0 :=
  box21891_7_gram6_run0_eq

private def box21891_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram6_run0 0 0 2 4 (-121239194142482) false).map Grid.toRows)
private def box21891_7_gram6_left : Option (Grid 12) := box21891_7_gram6_leftRows.map Grid.ofRows
private theorem box21891_7_gram6_left_eq : splitChild? row21891Orientation.signs box21891_7_gram6_run0 0 0 2 4 (-121239194142482) false = box21891_7_gram6_left := by decide +kernel

private def box21891_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram6_run0 0 0 2 4 (-121239194142482) true).map Grid.toRows)
private def box21891_7_gram6_right : Option (Grid 12) := box21891_7_gram6_rightRows.map Grid.ofRows
private theorem box21891_7_gram6_right_eq : splitChild? row21891Orientation.signs box21891_7_gram6_run0 0 0 2 4 (-121239194142482) true = box21891_7_gram6_right := by decide +kernel

private def box21891_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram6_left.bind (run row21891Orientation.signs 32 0x978198719760916098baa8b9a9b861726072a83298718271983197217021a96097609160921071a4a674976471647064a253914343a261a261726072a7627642a3427042a732a341a241a3214321a240))).map Grid.toRows)
private def box21891_7_gram7_run0 : Option (Grid 12) := box21891_7_gram7_run0Rows.map Grid.ofRows
private theorem box21891_7_gram7_run0_eq : (box21891_7_gram6_left.bind (run row21891Orientation.signs 32 0x978198719760916098baa8b9a9b861726072a83298718271983197217021a96097609160921071a4a674976471647064a253914343a261a261726072a7627642a3427042a732a341a241a3214321a240)) = box21891_7_gram7_run0 := by decide +kernel

private def box21891_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram7_run0.bind (run row21891Orientation.signs 8 0x978198719760916098baa8b9a9b86172))).map Grid.toRows)
private def box21891_7_gram7_run32 : Option (Grid 12) := box21891_7_gram7_run32Rows.map Grid.ofRows
private theorem box21891_7_gram7_run32_eq : (box21891_7_gram7_run0.bind (run row21891Orientation.signs 8 0x978198719760916098baa8b9a9b86172)) = box21891_7_gram7_run32 := by decide +kernel

private theorem box21891_7_gram7_run : box21891_7_gram6_left.bind (run row21891Orientation.signs 40 0x978198719760916098baa8b9a9b861726072a83298718271983197217021a96097609160921071a4a674976471647064a253914343a261a261726072a7627642a3427042a732a341a241a3214321a240) = box21891_7_gram7_run32 :=
  run_from_eq row21891Orientation.signs 32 8 0x978198719760916098baa8b9a9b861726072a83298718271983197217021a96097609160921071a4a674976471647064a253914343a261a261726072a7627642a3427042a732a341a241a3214321a240 box21891_7_gram7_run0_eq (box21891_7_gram7_run32_eq)

def box21891_7_gram7 : Tree 12 := .close 40 0x978198719760916098baa8b9a9b861726072a83298718271983197217021a96097609160921071a4a674976471647064a253914343a261a261726072a7627642a3427042a732a341a241a3214321a240
private theorem box21891_7_gram7_checked : box21891_7_gram7.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box21891_7_gram7_run (by decide +kernel)

private def box21891_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram6_right.bind (run row21891Orientation.signs 32 0x907697819871916098baa8b9a9b89183908397819871a8219721a9609760916098baa8b970649283908361726072803298718271a8217021a9609760916098baa8b971a4706461726072a76298718271983140317021a960976071a4a67497647064916343a2637261726072a7627642a0427042))).map Grid.toRows)
private def box21891_7_gram8_run0 : Option (Grid 12) := box21891_7_gram8_run0Rows.map Grid.ofRows
private theorem box21891_7_gram8_run0_eq : (box21891_7_gram6_right.bind (run row21891Orientation.signs 32 0x907697819871916098baa8b9a9b89183908397819871a8219721a9609760916098baa8b970649283908361726072803298718271a8217021a9609760916098baa8b971a4706461726072a76298718271983140317021a960976071a4a67497647064916343a2637261726072a7627642a0427042)) = box21891_7_gram8_run0 := by decide +kernel

private def box21891_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram8_run0.bind (run row21891Orientation.signs 26 0x907697819871916098baa8b9a9b89183908397819871a8219721a9609760916098baa8b970649283908361726072803298718271))).map Grid.toRows)
private def box21891_7_gram8_run32 : Option (Grid 12) := box21891_7_gram8_run32Rows.map Grid.ofRows
private theorem box21891_7_gram8_run32_eq : (box21891_7_gram8_run0.bind (run row21891Orientation.signs 26 0x907697819871916098baa8b9a9b89183908397819871a8219721a9609760916098baa8b970649283908361726072803298718271)) = box21891_7_gram8_run32 := by decide +kernel

private theorem box21891_7_gram8_run : box21891_7_gram6_right.bind (run row21891Orientation.signs 58 0x907697819871916098baa8b9a9b89183908397819871a8219721a9609760916098baa8b970649283908361726072803298718271a8217021a9609760916098baa8b971a4706461726072a76298718271983140317021a960976071a4a67497647064916343a2637261726072a7627642a0427042) = box21891_7_gram8_run32 :=
  run_from_eq row21891Orientation.signs 32 26 0x907697819871916098baa8b9a9b89183908397819871a8219721a9609760916098baa8b970649283908361726072803298718271a8217021a9609760916098baa8b971a4706461726072a76298718271983140317021a960976071a4a67497647064916343a2637261726072a7627642a0427042 box21891_7_gram8_run0_eq (box21891_7_gram8_run32_eq)

def box21891_7_gram8 : Tree 12 := .close 58 0x907697819871916098baa8b9a9b89183908397819871a8219721a9609760916098baa8b970649283908361726072803298718271a8217021a9609760916098baa8b971a4706461726072a76298718271983140317021a960976071a4a67497647064916343a2637261726072a7627642a0427042
private theorem box21891_7_gram8_checked : box21891_7_gram8.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box21891_7_gram8_run (by decide +kernel)

def box21891_7_gram6 : Tree 12 := .split 27 0x7021946071a4a674a2536072a762a732a821a3217021a674a253a7328271a321a253a321a253a051a342a142a3217321532143213210 2 4 (-121239194142482) box21891_7_gram7 box21891_7_gram8
private theorem box21891_7_gram6_checked : box21891_7_gram6.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box21891_7_gram6_run box21891_7_gram6_left_eq box21891_7_gram6_right_eq box21891_7_gram7_checked box21891_7_gram8_checked

def box21891_7_gram4 : Tree 12 := .split 1 0x7642 1 2 (66603767591565) box21891_7_gram5 box21891_7_gram6
private theorem box21891_7_gram4_checked : box21891_7_gram4.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box21891_7_gram4_run box21891_7_gram4_left_eq box21891_7_gram4_right_eq box21891_7_gram5_checked box21891_7_gram6_checked

def box21891_7_gram2 : Tree 12 := .split 5 0x21537051532150213210 2 4 (-136080546759317) box21891_7_gram3 box21891_7_gram4
private theorem box21891_7_gram2_checked : box21891_7_gram2.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box21891_7_gram2_run box21891_7_gram2_left_eq box21891_7_gram2_right_eq box21891_7_gram3_checked box21891_7_gram4_checked

private def box21891_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram1_right.bind (run row21891Orientation.signs 32 0xa8b6a6747642a73286714231a821a3217321b6903210b0a671a4a674b083a253b3a261a2437261726072a732813280322130321086bab6a9b2a671a470a4a6747064b283a253b3a260727642a73253718271a051a341823142314031a821a3217321432170215021a96021303210b6a9b2a671a4a6747064a2538672437260727642a042a73281327032a051a341823142314031a321732143215021a96021303210a2534372a342a1428271a0514231a3214321502121303210))).map Grid.toRows)
private def box21891_7_gram9_run0 : Option (Grid 12) := box21891_7_gram9_run0Rows.map Grid.ofRows
private theorem box21891_7_gram9_run0_eq : (box21891_7_gram1_right.bind (run row21891Orientation.signs 32 0xa8b6a6747642a73286714231a821a3217321b6903210b0a671a4a674b083a253b3a261a2437261726072a732813280322130321086bab6a9b2a671a470a4a6747064b283a253b3a260727642a73253718271a051a341823142314031a821a3217321432170215021a96021303210b6a9b2a671a4a6747064a2538672437260727642a042a73281327032a051a341823142314031a321732143215021a96021303210a2534372a342a1428271a0514231a3214321502121303210)) = box21891_7_gram9_run0 := by decide +kernel

private def box21891_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram9_run0.bind (run row21891Orientation.signs 32 0xa8b6a6747642a73286714231a821a3217321b6903210b0a671a4a674b083a253b3a261a2437261726072a732813280322130321086bab6a9b2a671a470a4a6747064b283a253b3a260727642a73253718271a051a341823142314031a821a3217321432170215021a96021303210b6a9b2a671a4a6747064a253))).map Grid.toRows)
private def box21891_7_gram9_run32 : Option (Grid 12) := box21891_7_gram9_run32Rows.map Grid.ofRows
private theorem box21891_7_gram9_run32_eq : (box21891_7_gram9_run0.bind (run row21891Orientation.signs 32 0xa8b6a6747642a73286714231a821a3217321b6903210b0a671a4a674b083a253b3a261a2437261726072a732813280322130321086bab6a9b2a671a470a4a6747064b283a253b3a260727642a73253718271a051a341823142314031a821a3217321432170215021a96021303210b6a9b2a671a4a6747064a253)) = box21891_7_gram9_run32 := by decide +kernel

private def box21891_7_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram9_run32.bind (run row21891Orientation.signs 29 0xa8b6a6747642a73286714231a821a3217321b6903210b0a671a4a674b083a253b3a261a2437261726072a732813280322130321086bab6a9b2a6))).map Grid.toRows)
private def box21891_7_gram9_run64 : Option (Grid 12) := box21891_7_gram9_run64Rows.map Grid.ofRows
private theorem box21891_7_gram9_run64_eq : (box21891_7_gram9_run32.bind (run row21891Orientation.signs 29 0xa8b6a6747642a73286714231a821a3217321b6903210b0a671a4a674b083a253b3a261a2437261726072a732813280322130321086bab6a9b2a6)) = box21891_7_gram9_run64 := by decide +kernel

private theorem box21891_7_gram9_run : box21891_7_gram1_right.bind (run row21891Orientation.signs 93 0xa8b6a6747642a73286714231a821a3217321b6903210b0a671a4a674b083a253b3a261a2437261726072a732813280322130321086bab6a9b2a671a470a4a6747064b283a253b3a260727642a73253718271a051a341823142314031a821a3217321432170215021a96021303210b6a9b2a671a4a6747064a2538672437260727642a042a73281327032a051a341823142314031a321732143215021a96021303210a2534372a342a1428271a0514231a3214321502121303210) = box21891_7_gram9_run64 :=
  run_from_eq row21891Orientation.signs 32 61 0xa8b6a6747642a73286714231a821a3217321b6903210b0a671a4a674b083a253b3a261a2437261726072a732813280322130321086bab6a9b2a671a470a4a6747064b283a253b3a260727642a73253718271a051a341823142314031a821a3217321432170215021a96021303210b6a9b2a671a4a6747064a2538672437260727642a042a73281327032a051a341823142314031a321732143215021a96021303210a2534372a342a1428271a0514231a3214321502121303210 box21891_7_gram9_run0_eq (run_from_eq row21891Orientation.signs 32 29 0xa8b6a6747642a73286714231a821a3217321b6903210b0a671a4a674b083a253b3a261a2437261726072a732813280322130321086bab6a9b2a671a470a4a6747064b283a253b3a260727642a73253718271a051a341823142314031a821a3217321432170215021a96021303210b6a9b2a671a4a6747064a253 box21891_7_gram9_run32_eq (box21891_7_gram9_run64_eq))

def box21891_7_gram9 : Tree 12 := .close 93 0xa8b6a6747642a73286714231a821a3217321b6903210b0a671a4a674b083a253b3a261a2437261726072a732813280322130321086bab6a9b2a671a470a4a6747064b283a253b3a260727642a73253718271a051a341823142314031a821a3217321432170215021a96021303210b6a9b2a671a4a6747064a2538672437260727642a042a73281327032a051a341823142314031a321732143215021a96021303210a2534372a342a1428271a0514231a3214321502121303210
private theorem box21891_7_gram9_checked : box21891_7_gram9.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box21891_7_gram9_run (by decide +kernel)

def box21891_7_gram1 : Tree 12 := .split 20 0xa240b6a9a142a0515021a960213032102153213032102153a341213032102153a142a04221303210 1 2 (82025656999830) box21891_7_gram2 box21891_7_gram9
theorem box21891_7_gram1_checked : box21891_7_gram1.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box21891_7_gram1_run box21891_7_gram1_left_eq box21891_7_gram1_right_eq box21891_7_gram2_checked box21891_7_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
