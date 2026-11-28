module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7179 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box7179_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7179Pattern row7179Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box7179_6_start : Option (Grid 12) := box7179_6_startRows.map Grid.ofRows
private theorem box7179_6_start_eq : (some (angleStart row7179Pattern row7179Cuts (206004498580110, 206373934487043))) = box7179_6_start := by decide +kernel

private def box7179_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_6_start.bind (run row7179Orientation.signs 12 0xb0625361321051a4a183516353a8b286a073403182702170))).map Grid.toRows)
private def box7179_6_gram0_run0 : Option (Grid 12) := box7179_6_gram0_run0Rows.map Grid.ofRows
private theorem box7179_6_gram0_run0_eq : (box7179_6_start.bind (run row7179Orientation.signs 12 0xb0625361321051a4a183516353a8b286a073403182702170)) = box7179_6_gram0_run0 := by decide +kernel

private theorem box7179_6_gram0_run : box7179_6_start.bind (run row7179Orientation.signs 12 0xb0625361321051a4a183516353a8b286a073403182702170) = box7179_6_gram0_run0 :=
  box7179_6_gram0_run0_eq

private def box7179_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_6_gram0_run0 0 0 3 5 (-110375811877090) false).map Grid.toRows)
private def box7179_6_gram0_left : Option (Grid 12) := box7179_6_gram0_leftRows.map Grid.ofRows
private theorem box7179_6_gram0_left_eq : splitChild? row7179Orientation.signs box7179_6_gram0_run0 0 0 3 5 (-110375811877090) false = box7179_6_gram0_left := by decide +kernel

private def box7179_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_6_gram0_run0 0 0 3 5 (-110375811877090) true).map Grid.toRows)
private def box7179_6_gram0_right : Option (Grid 12) := box7179_6_gram0_rightRows.map Grid.ofRows
private theorem box7179_6_gram0_right_eq : splitChild? row7179Orientation.signs box7179_6_gram0_run0 0 0 3 5 (-110375811877090) true = box7179_6_gram0_right := by decide +kernel

private def box7179_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_6_gram0_left.bind (run row7179Orientation.signs 12 0x817571835183516387535381536181757183518351638753))).map Grid.toRows)
private def box7179_6_gram1_run0 : Option (Grid 12) := box7179_6_gram1_run0Rows.map Grid.ofRows
private theorem box7179_6_gram1_run0_eq : (box7179_6_gram0_left.bind (run row7179Orientation.signs 12 0x817571835183516387535381536181757183518351638753)) = box7179_6_gram1_run0 := by decide +kernel

private theorem box7179_6_gram1_run : box7179_6_gram0_left.bind (run row7179Orientation.signs 12 0x817571835183516387535381536181757183518351638753) = box7179_6_gram1_run0 :=
  box7179_6_gram1_run0_eq

def box7179_6_gram1 : Tree 12 := .close 12 0x817571835183516387535381536181757183518351638753
private theorem box7179_6_gram1_checked : box7179_6_gram1.checkToFrom row7179Orientation.signs (fun _ => false) box7179_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box7179_6_gram1_run (by decide +kernel)

private def box7179_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_6_gram0_right.bind (run row7179Orientation.signs 1 0xa083))).map Grid.toRows)
private def box7179_6_gram2_run0 : Option (Grid 12) := box7179_6_gram2_run0Rows.map Grid.ofRows
private theorem box7179_6_gram2_run0_eq : (box7179_6_gram0_right.bind (run row7179Orientation.signs 1 0xa083)) = box7179_6_gram2_run0 := by decide +kernel

private theorem box7179_6_gram2_run : box7179_6_gram0_right.bind (run row7179Orientation.signs 1 0xa083) = box7179_6_gram2_run0 :=
  box7179_6_gram2_run0_eq

private def box7179_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_6_gram2_run0 0 0 2 3 (81036709415184) false).map Grid.toRows)
private def box7179_6_gram2_left : Option (Grid 12) := box7179_6_gram2_leftRows.map Grid.ofRows
private theorem box7179_6_gram2_left_eq : splitChild? row7179Orientation.signs box7179_6_gram2_run0 0 0 2 3 (81036709415184) false = box7179_6_gram2_left := by decide +kernel

private def box7179_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_6_gram2_run0 0 0 2 3 (81036709415184) true).map Grid.toRows)
private def box7179_6_gram2_right : Option (Grid 12) := box7179_6_gram2_rightRows.map Grid.ofRows
private theorem box7179_6_gram2_right_eq : splitChild? row7179Orientation.signs box7179_6_gram2_run0 0 0 2 3 (81036709415184) true = box7179_6_gram2_right := by decide +kernel

private def box7179_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_6_gram2_left.bind (run row7179Orientation.signs 3 0x762121303261))).map Grid.toRows)
private def box7179_6_gram3_run0 : Option (Grid 12) := box7179_6_gram3_run0Rows.map Grid.ofRows
private theorem box7179_6_gram3_run0_eq : (box7179_6_gram2_left.bind (run row7179Orientation.signs 3 0x762121303261)) = box7179_6_gram3_run0 := by decide +kernel

private theorem box7179_6_gram3_run : box7179_6_gram2_left.bind (run row7179Orientation.signs 3 0x762121303261) = box7179_6_gram3_run0 :=
  box7179_6_gram3_run0_eq

private def box7179_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_6_gram3_run0 0 0 3 5 (-80394385968092) false).map Grid.toRows)
private def box7179_6_gram3_left : Option (Grid 12) := box7179_6_gram3_leftRows.map Grid.ofRows
private theorem box7179_6_gram3_left_eq : splitChild? row7179Orientation.signs box7179_6_gram3_run0 0 0 3 5 (-80394385968092) false = box7179_6_gram3_left := by decide +kernel

private def box7179_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_6_gram3_run0 0 0 3 5 (-80394385968092) true).map Grid.toRows)
private def box7179_6_gram3_right : Option (Grid 12) := box7179_6_gram3_rightRows.map Grid.ofRows
private theorem box7179_6_gram3_right_eq : splitChild? row7179Orientation.signs box7179_6_gram3_run0 0 0 3 5 (-80394385968092) true = box7179_6_gram3_right := by decide +kernel

private def box7179_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_6_gram3_left.bind (run row7179Orientation.signs 32 0xa15454a354a15461643143214310421064b9b4a9ba5340a196514051a94196b895b89586508642a5a285b865b3658265916591a4a154a183a06354a19651652196b895b8a6b7a875b375a375b865a154518386735163ba5387536521))).map Grid.toRows)
private def box7179_6_gram4_run0 : Option (Grid 12) := box7179_6_gram4_run0Rows.map Grid.ofRows
private theorem box7179_6_gram4_run0_eq : (box7179_6_gram3_left.bind (run row7179Orientation.signs 32 0xa15454a354a15461643143214310421064b9b4a9ba5340a196514051a94196b895b89586508642a5a285b865b3658265916591a4a154a183a06354a19651652196b895b8a6b7a875b375a375b865a154518386735163ba5387536521)) = box7179_6_gram4_run0 := by decide +kernel

private def box7179_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_6_gram4_run0.bind (run row7179Orientation.signs 14 0xa15454a354a15461643143214310421064b9b4a9ba5340a196514051))).map Grid.toRows)
private def box7179_6_gram4_run32 : Option (Grid 12) := box7179_6_gram4_run32Rows.map Grid.ofRows
private theorem box7179_6_gram4_run32_eq : (box7179_6_gram4_run0.bind (run row7179Orientation.signs 14 0xa15454a354a15461643143214310421064b9b4a9ba5340a196514051)) = box7179_6_gram4_run32 := by decide +kernel

private theorem box7179_6_gram4_run : box7179_6_gram3_left.bind (run row7179Orientation.signs 46 0xa15454a354a15461643143214310421064b9b4a9ba5340a196514051a94196b895b89586508642a5a285b865b3658265916591a4a154a183a06354a19651652196b895b8a6b7a875b375a375b865a154518386735163ba5387536521) = box7179_6_gram4_run32 :=
  run_from_eq row7179Orientation.signs 32 14 0xa15454a354a15461643143214310421064b9b4a9ba5340a196514051a94196b895b89586508642a5a285b865b3658265916591a4a154a183a06354a19651652196b895b8a6b7a875b375a375b865a154518386735163ba5387536521 box7179_6_gram4_run0_eq (box7179_6_gram4_run32_eq)

def box7179_6_gram4 : Tree 12 := .close 46 0xa15454a354a15461643143214310421064b9b4a9ba5340a196514051a94196b895b89586508642a5a285b865b3658265916591a4a154a183a06354a19651652196b895b8a6b7a875b375a375b865a154518386735163ba5387536521
private theorem box7179_6_gram4_checked : box7179_6_gram4.checkToFrom row7179Orientation.signs (fun _ => false) box7179_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box7179_6_gram4_run (by decide +kernel)

private def box7179_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_6_gram3_right.bind (run row7179Orientation.signs 2 0x90878753))).map Grid.toRows)
private def box7179_6_gram5_run0 : Option (Grid 12) := box7179_6_gram5_run0Rows.map Grid.ofRows
private theorem box7179_6_gram5_run0_eq : (box7179_6_gram3_right.bind (run row7179Orientation.signs 2 0x90878753)) = box7179_6_gram5_run0 := by decide +kernel

private theorem box7179_6_gram5_run : box7179_6_gram3_right.bind (run row7179Orientation.signs 2 0x90878753) = box7179_6_gram5_run0 :=
  box7179_6_gram5_run0_eq

def box7179_6_gram5 : Tree 12 := .close 2 0x90878753
private theorem box7179_6_gram5_checked : box7179_6_gram5.checkToFrom row7179Orientation.signs (fun _ => false) box7179_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box7179_6_gram5_run (by decide +kernel)

def box7179_6_gram3 : Tree 12 := .split 3 0x762121303261 3 5 (-80394385968092) box7179_6_gram4 box7179_6_gram5
private theorem box7179_6_gram3_checked : box7179_6_gram3.checkToFrom row7179Orientation.signs (fun _ => false) box7179_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box7179_6_gram3_run box7179_6_gram3_left_eq box7179_6_gram3_right_eq box7179_6_gram4_checked box7179_6_gram5_checked

private def box7179_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_6_gram2_right.bind (run row7179Orientation.signs 32 0xb54154b05186b0865086b16551b4b194b05486a354a38173a6536032403165214321b48042302130421032105062713251326032403165214321a68021304210321053a8a6b754a75186b086a08642a5a285a875b8658265b16591658673ba53b37243714031762165217421b3802130b12032105186b08642a5a285b865826586738173713251326032437176216521742121304210321096b895b8a6b7b286518642a5a285b8658265867371325132762165212130))).map Grid.toRows)
private def box7179_6_gram6_run0 : Option (Grid 12) := box7179_6_gram6_run0Rows.map Grid.ofRows
private theorem box7179_6_gram6_run0_eq : (box7179_6_gram2_right.bind (run row7179Orientation.signs 32 0xb54154b05186b0865086b16551b4b194b05486a354a38173a6536032403165214321b48042302130421032105062713251326032403165214321a68021304210321053a8a6b754a75186b086a08642a5a285a875b8658265b16591658673ba53b37243714031762165217421b3802130b12032105186b08642a5a285b865826586738173713251326032437176216521742121304210321096b895b8a6b7b286518642a5a285b8658265867371325132762165212130)) = box7179_6_gram6_run0 := by decide +kernel

private def box7179_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_6_gram6_run0.bind (run row7179Orientation.signs 32 0xb54154b05186b0865086b16551b4b194b05486a354a38173a6536032403165214321b48042302130421032105062713251326032403165214321a68021304210321053a8a6b754a75186b086a08642a5a285a875b8658265b16591658673ba53b37243714031762165217421b3802130b12032105186))).map Grid.toRows)
private def box7179_6_gram6_run32 : Option (Grid 12) := box7179_6_gram6_run32Rows.map Grid.ofRows
private theorem box7179_6_gram6_run32_eq : (box7179_6_gram6_run0.bind (run row7179Orientation.signs 32 0xb54154b05186b0865086b16551b4b194b05486a354a38173a6536032403165214321b48042302130421032105062713251326032403165214321a68021304210321053a8a6b754a75186b086a08642a5a285a875b8658265b16591658673ba53b37243714031762165217421b3802130b12032105186)) = box7179_6_gram6_run32 := by decide +kernel

private def box7179_6_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_6_gram6_run32.bind (run row7179Orientation.signs 27 0xb54154b05186b0865086b16551b4b194b05486a354a38173a6536032403165214321b480423021304210321050627132513260324031))).map Grid.toRows)
private def box7179_6_gram6_run64 : Option (Grid 12) := box7179_6_gram6_run64Rows.map Grid.ofRows
private theorem box7179_6_gram6_run64_eq : (box7179_6_gram6_run32.bind (run row7179Orientation.signs 27 0xb54154b05186b0865086b16551b4b194b05486a354a38173a6536032403165214321b480423021304210321050627132513260324031)) = box7179_6_gram6_run64 := by decide +kernel

private theorem box7179_6_gram6_run : box7179_6_gram2_right.bind (run row7179Orientation.signs 91 0xb54154b05186b0865086b16551b4b194b05486a354a38173a6536032403165214321b48042302130421032105062713251326032403165214321a68021304210321053a8a6b754a75186b086a08642a5a285a875b8658265b16591658673ba53b37243714031762165217421b3802130b12032105186b08642a5a285b865826586738173713251326032437176216521742121304210321096b895b8a6b7b286518642a5a285b8658265867371325132762165212130) = box7179_6_gram6_run64 :=
  run_from_eq row7179Orientation.signs 32 59 0xb54154b05186b0865086b16551b4b194b05486a354a38173a6536032403165214321b48042302130421032105062713251326032403165214321a68021304210321053a8a6b754a75186b086a08642a5a285a875b8658265b16591658673ba53b37243714031762165217421b3802130b12032105186b08642a5a285b865826586738173713251326032437176216521742121304210321096b895b8a6b7b286518642a5a285b8658265867371325132762165212130 box7179_6_gram6_run0_eq (run_from_eq row7179Orientation.signs 32 27 0xb54154b05186b0865086b16551b4b194b05486a354a38173a6536032403165214321b48042302130421032105062713251326032403165214321a68021304210321053a8a6b754a75186b086a08642a5a285a875b8658265b16591658673ba53b37243714031762165217421b3802130b12032105186 box7179_6_gram6_run32_eq (box7179_6_gram6_run64_eq))

def box7179_6_gram6 : Tree 12 := .close 91 0xb54154b05186b0865086b16551b4b194b05486a354a38173a6536032403165214321b48042302130421032105062713251326032403165214321a68021304210321053a8a6b754a75186b086a08642a5a285a875b8658265b16591658673ba53b37243714031762165217421b3802130b12032105186b08642a5a285b865826586738173713251326032437176216521742121304210321096b895b8a6b7b286518642a5a285b8658265867371325132762165212130
private theorem box7179_6_gram6_checked : box7179_6_gram6.checkToFrom row7179Orientation.signs (fun _ => false) box7179_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box7179_6_gram6_run (by decide +kernel)

def box7179_6_gram2 : Tree 12 := .split 1 0xa083 2 3 (81036709415184) box7179_6_gram3 box7179_6_gram6
private theorem box7179_6_gram2_checked : box7179_6_gram2.checkToFrom row7179Orientation.signs (fun _ => false) box7179_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box7179_6_gram2_run box7179_6_gram2_left_eq box7179_6_gram2_right_eq box7179_6_gram3_checked box7179_6_gram6_checked

def box7179_6_gram0 : Tree 12 := .split 12 0xb0625361321051a4a183516353a8b286a073403182702170 3 5 (-110375811877090) box7179_6_gram1 box7179_6_gram2
private theorem box7179_6_gram0_checked : box7179_6_gram0.checkToFrom row7179Orientation.signs (fun _ => false) box7179_6_start = true :=
  Tree.checkToFrom_split_eq box7179_6_gram0_run box7179_6_gram0_left_eq box7179_6_gram0_right_eq box7179_6_gram1_checked box7179_6_gram2_checked

def box7179_6 : CoherenceTree 12 := .box box7179_6_gram0

theorem box7179_6_checked : box7179_6.withAngles row7179Pattern row7179Orientation.signs row7179Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7179Pattern) (s := row7179Orientation.signs) (cuts := row7179Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box7179_6_gram0)
    box7179_6_start_eq box7179_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
