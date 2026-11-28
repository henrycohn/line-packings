module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11387 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11387_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11387Pattern row11387Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11387_3_start : Option (Grid 12) := box11387_3_startRows.map Grid.ofRows
private theorem box11387_3_start_eq : (some (angleStart row11387Pattern row11387Cuts (204896190859312, 205265626766245))) = box11387_3_start := by decide +kernel

private def box11387_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_3_start.bind (run row11387Orientation.signs 8 0x213064a83276a184a762763243813270))).map Grid.toRows)
private def box11387_3_gram0_run0 : Option (Grid 12) := box11387_3_gram0_run0Rows.map Grid.ofRows
private theorem box11387_3_gram0_run0_eq : (box11387_3_start.bind (run row11387Orientation.signs 8 0x213064a83276a184a762763243813270)) = box11387_3_gram0_run0 := by decide +kernel

private theorem box11387_3_gram0_run : box11387_3_start.bind (run row11387Orientation.signs 8 0x213064a83276a184a762763243813270) = box11387_3_gram0_run0 :=
  box11387_3_gram0_run0_eq

private def box11387_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_3_gram0_run0 0 0 0 5 (111046945961443) false).map Grid.toRows)
private def box11387_3_gram0_left : Option (Grid 12) := box11387_3_gram0_leftRows.map Grid.ofRows
private theorem box11387_3_gram0_left_eq : splitChild? row11387Orientation.signs box11387_3_gram0_run0 0 0 0 5 (111046945961443) false = box11387_3_gram0_left := by decide +kernel

private def box11387_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_3_gram0_run0 0 0 0 5 (111046945961443) true).map Grid.toRows)
private def box11387_3_gram0_right : Option (Grid 12) := box11387_3_gram0_rightRows.map Grid.ofRows
private theorem box11387_3_gram0_right_eq : splitChild? row11387Orientation.signs box11387_3_gram0_run0 0 0 0 5 (111046945961443) true = box11387_3_gram0_right := by decide +kernel

private theorem box11387_3_gram1_run : box11387_3_gram0_left.bind (run row11387Orientation.signs 0 0x0) = box11387_3_gram0_left :=
  run_from_zero row11387Orientation.signs 0 box11387_3_gram0_left

private def box11387_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_3_gram0_left 0 0 3 5 (-110863453119273) false).map Grid.toRows)
private def box11387_3_gram1_left : Option (Grid 12) := box11387_3_gram1_leftRows.map Grid.ofRows
private theorem box11387_3_gram1_left_eq : splitChild? row11387Orientation.signs box11387_3_gram0_left 0 0 3 5 (-110863453119273) false = box11387_3_gram1_left := by decide +kernel

private def box11387_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_3_gram0_left 0 0 3 5 (-110863453119273) true).map Grid.toRows)
private def box11387_3_gram1_right : Option (Grid 12) := box11387_3_gram1_rightRows.map Grid.ofRows
private theorem box11387_3_gram1_right_eq : splitChild? row11387Orientation.signs box11387_3_gram0_left 0 0 3 5 (-110863453119273) true = box11387_3_gram1_right := by decide +kernel

private def box11387_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_3_gram1_left.bind (run row11387Orientation.signs 11 0x32414031213043203241403121304320324140314253))).map Grid.toRows)
private def box11387_3_gram2_run0 : Option (Grid 12) := box11387_3_gram2_run0Rows.map Grid.ofRows
private theorem box11387_3_gram2_run0_eq : (box11387_3_gram1_left.bind (run row11387Orientation.signs 11 0x32414031213043203241403121304320324140314253)) = box11387_3_gram2_run0 := by decide +kernel

private theorem box11387_3_gram2_run : box11387_3_gram1_left.bind (run row11387Orientation.signs 11 0x32414031213043203241403121304320324140314253) = box11387_3_gram2_run0 :=
  box11387_3_gram2_run0_eq

private def box11387_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_3_gram2_run0 0 0 0 5 (63937605559042) false).map Grid.toRows)
private def box11387_3_gram2_left : Option (Grid 12) := box11387_3_gram2_leftRows.map Grid.ofRows
private theorem box11387_3_gram2_left_eq : splitChild? row11387Orientation.signs box11387_3_gram2_run0 0 0 0 5 (63937605559042) false = box11387_3_gram2_left := by decide +kernel

private def box11387_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_3_gram2_run0 0 0 0 5 (63937605559042) true).map Grid.toRows)
private def box11387_3_gram2_right : Option (Grid 12) := box11387_3_gram2_rightRows.map Grid.ofRows
private theorem box11387_3_gram2_right_eq : splitChild? row11387Orientation.signs box11387_3_gram2_run0 0 0 0 5 (63937605559042) true = box11387_3_gram2_right := by decide +kernel

private def box11387_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_3_gram2_left.bind (run row11387Orientation.signs 32 0x81a68163a152613263212130321061a8638481632163814364326132436121304210321061a86384816321638143643261324361403121304210321061a881632163814364326132436140312130321061a881632163814364326132436121304210321061a8816321638143643261324361403121304210321061a8816321638143643261324361403121304210321061a881638143643261324361403121304210321061a881638143a152643261322130432042103210615240312130432051203210645265324031215021304320))).map Grid.toRows)
private def box11387_3_gram3_run0 : Option (Grid 12) := box11387_3_gram3_run0Rows.map Grid.ofRows
private theorem box11387_3_gram3_run0_eq : (box11387_3_gram2_left.bind (run row11387Orientation.signs 32 0x81a68163a152613263212130321061a8638481632163814364326132436121304210321061a86384816321638143643261324361403121304210321061a881632163814364326132436140312130321061a881632163814364326132436121304210321061a8816321638143643261324361403121304210321061a8816321638143643261324361403121304210321061a881638143643261324361403121304210321061a881638143a152643261322130432042103210615240312130432051203210645265324031215021304320)) = box11387_3_gram3_run0 := by decide +kernel

private def box11387_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_3_gram3_run0.bind (run row11387Orientation.signs 32 0x81a68163a152613263212130321061a8638481632163814364326132436121304210321061a86384816321638143643261324361403121304210321061a881632163814364326132436140312130321061a881632163814364326132436121304210321061a8816321638143643261324361403121304210321061a88163216381436432613243614031213042103210))).map Grid.toRows)
private def box11387_3_gram3_run32 : Option (Grid 12) := box11387_3_gram3_run32Rows.map Grid.ofRows
private theorem box11387_3_gram3_run32_eq : (box11387_3_gram3_run0.bind (run row11387Orientation.signs 32 0x81a68163a152613263212130321061a8638481632163814364326132436121304210321061a86384816321638143643261324361403121304210321061a881632163814364326132436140312130321061a881632163814364326132436121304210321061a8816321638143643261324361403121304210321061a88163216381436432613243614031213042103210)) = box11387_3_gram3_run32 := by decide +kernel

private def box11387_3_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_3_gram3_run32.bind (run row11387Orientation.signs 32 0x81a68163a152613263212130321061a8638481632163814364326132436121304210321061a86384816321638143643261324361403121304210321061a8816321638143643261324361403121303210))).map Grid.toRows)
private def box11387_3_gram3_run64 : Option (Grid 12) := box11387_3_gram3_run64Rows.map Grid.ofRows
private theorem box11387_3_gram3_run64_eq : (box11387_3_gram3_run32.bind (run row11387Orientation.signs 32 0x81a68163a152613263212130321061a8638481632163814364326132436121304210321061a86384816321638143643261324361403121304210321061a8816321638143643261324361403121303210)) = box11387_3_gram3_run64 := by decide +kernel

private def box11387_3_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_3_gram3_run64.bind (run row11387Orientation.signs 8 0x81a68163a152613263212130321061a8))).map Grid.toRows)
private def box11387_3_gram3_run96 : Option (Grid 12) := box11387_3_gram3_run96Rows.map Grid.ofRows
private theorem box11387_3_gram3_run96_eq : (box11387_3_gram3_run64.bind (run row11387Orientation.signs 8 0x81a68163a152613263212130321061a8)) = box11387_3_gram3_run96 := by decide +kernel

private theorem box11387_3_gram3_run : box11387_3_gram2_left.bind (run row11387Orientation.signs 104 0x81a68163a152613263212130321061a8638481632163814364326132436121304210321061a86384816321638143643261324361403121304210321061a881632163814364326132436140312130321061a881632163814364326132436121304210321061a8816321638143643261324361403121304210321061a8816321638143643261324361403121304210321061a881638143643261324361403121304210321061a881638143a152643261322130432042103210615240312130432051203210645265324031215021304320) = box11387_3_gram3_run96 :=
  run_from_eq row11387Orientation.signs 32 72 0x81a68163a152613263212130321061a8638481632163814364326132436121304210321061a86384816321638143643261324361403121304210321061a881632163814364326132436140312130321061a881632163814364326132436121304210321061a8816321638143643261324361403121304210321061a8816321638143643261324361403121304210321061a881638143643261324361403121304210321061a881638143a152643261322130432042103210615240312130432051203210645265324031215021304320 box11387_3_gram3_run0_eq (run_from_eq row11387Orientation.signs 32 40 0x81a68163a152613263212130321061a8638481632163814364326132436121304210321061a86384816321638143643261324361403121304210321061a881632163814364326132436140312130321061a881632163814364326132436121304210321061a8816321638143643261324361403121304210321061a88163216381436432613243614031213042103210 box11387_3_gram3_run32_eq (run_from_eq row11387Orientation.signs 32 8 0x81a68163a152613263212130321061a8638481632163814364326132436121304210321061a86384816321638143643261324361403121304210321061a8816321638143643261324361403121303210 box11387_3_gram3_run64_eq (box11387_3_gram3_run96_eq)))

def box11387_3_gram3 : Tree 12 := .close 104 0x81a68163a152613263212130321061a8638481632163814364326132436121304210321061a86384816321638143643261324361403121304210321061a881632163814364326132436140312130321061a881632163814364326132436121304210321061a8816321638143643261324361403121304210321061a8816321638143643261324361403121304210321061a881638143643261324361403121304210321061a881638143a152643261322130432042103210615240312130432051203210645265324031215021304320
private theorem box11387_3_gram3_checked : box11387_3_gram3.checkToFrom row11387Orientation.signs (fun _ => false) box11387_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box11387_3_gram3_run (by decide +kernel)

private def box11387_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_3_gram2_right.bind (run row11387Orientation.signs 31 0xa520a510a28682738753824350a2a051a031425032405140513053104310a3845043a452a152a05240314250214021304310a08540534031435051305310))).map Grid.toRows)
private def box11387_3_gram4_run0 : Option (Grid 12) := box11387_3_gram4_run0Rows.map Grid.ofRows
private theorem box11387_3_gram4_run0_eq : (box11387_3_gram2_right.bind (run row11387Orientation.signs 31 0xa520a510a28682738753824350a2a051a031425032405140513053104310a3845043a452a152a05240314250214021304310a08540534031435051305310)) = box11387_3_gram4_run0 := by decide +kernel

private theorem box11387_3_gram4_run : box11387_3_gram2_right.bind (run row11387Orientation.signs 31 0xa520a510a28682738753824350a2a051a031425032405140513053104310a3845043a452a152a05240314250214021304310a08540534031435051305310) = box11387_3_gram4_run0 :=
  box11387_3_gram4_run0_eq

def box11387_3_gram4 : Tree 12 := .close 31 0xa520a510a28682738753824350a2a051a031425032405140513053104310a3845043a452a152a05240314250214021304310a08540534031435051305310
private theorem box11387_3_gram4_checked : box11387_3_gram4.checkToFrom row11387Orientation.signs (fun _ => false) box11387_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box11387_3_gram4_run (by decide +kernel)

def box11387_3_gram2 : Tree 12 := .split 11 0x32414031213043203241403121304320324140314253 0 5 (63937605559042) box11387_3_gram3 box11387_3_gram4
private theorem box11387_3_gram2_checked : box11387_3_gram2.checkToFrom row11387Orientation.signs (fun _ => false) box11387_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box11387_3_gram2_run box11387_3_gram2_left_eq box11387_3_gram2_right_eq box11387_3_gram3_checked box11387_3_gram4_checked

private def box11387_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_3_gram1_right.bind (run row11387Orientation.signs 1 0x6583))).map Grid.toRows)
private def box11387_3_gram5_run0 : Option (Grid 12) := box11387_3_gram5_run0Rows.map Grid.ofRows
private theorem box11387_3_gram5_run0_eq : (box11387_3_gram1_right.bind (run row11387Orientation.signs 1 0x6583)) = box11387_3_gram5_run0 := by decide +kernel

private theorem box11387_3_gram5_run : box11387_3_gram1_right.bind (run row11387Orientation.signs 1 0x6583) = box11387_3_gram5_run0 :=
  box11387_3_gram5_run0_eq

private def box11387_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_3_gram5_run0 0 0 0 5 (63937605559042) false).map Grid.toRows)
private def box11387_3_gram5_left : Option (Grid 12) := box11387_3_gram5_leftRows.map Grid.ofRows
private theorem box11387_3_gram5_left_eq : splitChild? row11387Orientation.signs box11387_3_gram5_run0 0 0 0 5 (63937605559042) false = box11387_3_gram5_left := by decide +kernel

private def box11387_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_3_gram5_run0 0 0 0 5 (63937605559042) true).map Grid.toRows)
private def box11387_3_gram5_right : Option (Grid 12) := box11387_3_gram5_rightRows.map Grid.ofRows
private theorem box11387_3_gram5_right_eq : splitChild? row11387Orientation.signs box11387_3_gram5_run0 0 0 0 5 (63937605559042) true = box11387_3_gram5_right := by decide +kernel

private def box11387_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_3_gram5_left.bind (run row11387Orientation.signs 19 0x61a881a68163a152613221305120321061a881638143613221303210a1526152215051305120))).map Grid.toRows)
private def box11387_3_gram6_run0 : Option (Grid 12) := box11387_3_gram6_run0Rows.map Grid.ofRows
private theorem box11387_3_gram6_run0_eq : (box11387_3_gram5_left.bind (run row11387Orientation.signs 19 0x61a881a68163a152613221305120321061a881638143613221303210a1526152215051305120)) = box11387_3_gram6_run0 := by decide +kernel

private theorem box11387_3_gram6_run : box11387_3_gram5_left.bind (run row11387Orientation.signs 19 0x61a881a68163a152613221305120321061a881638143613221303210a1526152215051305120) = box11387_3_gram6_run0 :=
  box11387_3_gram6_run0_eq

def box11387_3_gram6 : Tree 12 := .close 19 0x61a881a68163a152613221305120321061a881638143613221303210a1526152215051305120
private theorem box11387_3_gram6_checked : box11387_3_gram6.checkToFrom row11387Orientation.signs (fun _ => false) box11387_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box11387_3_gram6_run (by decide +kernel)

private def box11387_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_3_gram5_right.bind (run row11387Orientation.signs 2 0xa052a085))).map Grid.toRows)
private def box11387_3_gram7_run0 : Option (Grid 12) := box11387_3_gram7_run0Rows.map Grid.ofRows
private theorem box11387_3_gram7_run0_eq : (box11387_3_gram5_right.bind (run row11387Orientation.signs 2 0xa052a085)) = box11387_3_gram7_run0 := by decide +kernel

private theorem box11387_3_gram7_run : box11387_3_gram5_right.bind (run row11387Orientation.signs 2 0xa052a085) = box11387_3_gram7_run0 :=
  box11387_3_gram7_run0_eq

private def box11387_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_3_gram7_run0 0 0 3 5 (-71708301034658) false).map Grid.toRows)
private def box11387_3_gram7_left : Option (Grid 12) := box11387_3_gram7_leftRows.map Grid.ofRows
private theorem box11387_3_gram7_left_eq : splitChild? row11387Orientation.signs box11387_3_gram7_run0 0 0 3 5 (-71708301034658) false = box11387_3_gram7_left := by decide +kernel

private def box11387_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_3_gram7_run0 0 0 3 5 (-71708301034658) true).map Grid.toRows)
private def box11387_3_gram7_right : Option (Grid 12) := box11387_3_gram7_rightRows.map Grid.ofRows
private theorem box11387_3_gram7_right_eq : splitChild? row11387Orientation.signs box11387_3_gram7_run0 0 0 3 5 (-71708301034658) true = box11387_3_gram7_right := by decide +kernel

private def box11387_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_3_gram7_left.bind (run row11387Orientation.signs 8 0xa031a172a783a3802130327676858753))).map Grid.toRows)
private def box11387_3_gram8_run0 : Option (Grid 12) := box11387_3_gram8_run0Rows.map Grid.ofRows
private theorem box11387_3_gram8_run0_eq : (box11387_3_gram7_left.bind (run row11387Orientation.signs 8 0xa031a172a783a3802130327676858753)) = box11387_3_gram8_run0 := by decide +kernel

private theorem box11387_3_gram8_run : box11387_3_gram7_left.bind (run row11387Orientation.signs 8 0xa031a172a783a3802130327676858753) = box11387_3_gram8_run0 :=
  box11387_3_gram8_run0_eq

private def box11387_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_3_gram8_run0 0 0 0 5 (87492275760242) false).map Grid.toRows)
private def box11387_3_gram8_left : Option (Grid 12) := box11387_3_gram8_leftRows.map Grid.ofRows
private theorem box11387_3_gram8_left_eq : splitChild? row11387Orientation.signs box11387_3_gram8_run0 0 0 0 5 (87492275760242) false = box11387_3_gram8_left := by decide +kernel

private def box11387_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_3_gram8_run0 0 0 0 5 (87492275760242) true).map Grid.toRows)
private def box11387_3_gram8_right : Option (Grid 12) := box11387_3_gram8_rightRows.map Grid.ofRows
private theorem box11387_3_gram8_right_eq : splitChild? row11387Orientation.signs box11387_3_gram8_run0 0 0 0 5 (87492275760242) true = box11387_3_gram8_right := by decide +kernel

private def box11387_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_3_gram8_left.bind (run row11387Orientation.signs 22 0x21a0a1302130321021a7a783a031a130a310a031a130a031a380a150a031a17221303210a783a38021505130))).map Grid.toRows)
private def box11387_3_gram9_run0 : Option (Grid 12) := box11387_3_gram9_run0Rows.map Grid.ofRows
private theorem box11387_3_gram9_run0_eq : (box11387_3_gram8_left.bind (run row11387Orientation.signs 22 0x21a0a1302130321021a7a783a031a130a310a031a130a031a380a150a031a17221303210a783a38021505130)) = box11387_3_gram9_run0 := by decide +kernel

private theorem box11387_3_gram9_run : box11387_3_gram8_left.bind (run row11387Orientation.signs 22 0x21a0a1302130321021a7a783a031a130a310a031a130a031a380a150a031a17221303210a783a38021505130) = box11387_3_gram9_run0 :=
  box11387_3_gram9_run0_eq

def box11387_3_gram9 : Tree 12 := .close 22 0x21a0a1302130321021a7a783a031a130a310a031a130a031a380a150a031a17221303210a783a38021505130
private theorem box11387_3_gram9_checked : box11387_3_gram9.checkToFrom row11387Orientation.signs (fun _ => false) box11387_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box11387_3_gram9_run (by decide +kernel)

private def box11387_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_3_gram8_right.bind (run row11387Orientation.signs 9 0xa130a310a172a052a031a380a15021505130))).map Grid.toRows)
private def box11387_3_gram10_run0 : Option (Grid 12) := box11387_3_gram10_run0Rows.map Grid.ofRows
private theorem box11387_3_gram10_run0_eq : (box11387_3_gram8_right.bind (run row11387Orientation.signs 9 0xa130a310a172a052a031a380a15021505130)) = box11387_3_gram10_run0 := by decide +kernel

private theorem box11387_3_gram10_run : box11387_3_gram8_right.bind (run row11387Orientation.signs 9 0xa130a310a172a052a031a380a15021505130) = box11387_3_gram10_run0 :=
  box11387_3_gram10_run0_eq

def box11387_3_gram10 : Tree 12 := .close 9 0xa130a310a172a052a031a380a15021505130
private theorem box11387_3_gram10_checked : box11387_3_gram10.checkToFrom row11387Orientation.signs (fun _ => false) box11387_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box11387_3_gram10_run (by decide +kernel)

def box11387_3_gram8 : Tree 12 := .split 8 0xa031a172a783a3802130327676858753 0 5 (87492275760242) box11387_3_gram9 box11387_3_gram10
private theorem box11387_3_gram8_checked : box11387_3_gram8.checkToFrom row11387Orientation.signs (fun _ => false) box11387_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box11387_3_gram8_run box11387_3_gram8_left_eq box11387_3_gram8_right_eq box11387_3_gram9_checked box11387_3_gram10_checked

private def box11387_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_3_gram7_right.bind (run row11387Orientation.signs 2 0x80768753))).map Grid.toRows)
private def box11387_3_gram11_run0 : Option (Grid 12) := box11387_3_gram11_run0Rows.map Grid.ofRows
private theorem box11387_3_gram11_run0_eq : (box11387_3_gram7_right.bind (run row11387Orientation.signs 2 0x80768753)) = box11387_3_gram11_run0 := by decide +kernel

private theorem box11387_3_gram11_run : box11387_3_gram7_right.bind (run row11387Orientation.signs 2 0x80768753) = box11387_3_gram11_run0 :=
  box11387_3_gram11_run0_eq

def box11387_3_gram11 : Tree 12 := .close 2 0x80768753
private theorem box11387_3_gram11_checked : box11387_3_gram11.checkToFrom row11387Orientation.signs (fun _ => false) box11387_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box11387_3_gram11_run (by decide +kernel)

def box11387_3_gram7 : Tree 12 := .split 2 0xa052a085 3 5 (-71708301034658) box11387_3_gram8 box11387_3_gram11
private theorem box11387_3_gram7_checked : box11387_3_gram7.checkToFrom row11387Orientation.signs (fun _ => false) box11387_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box11387_3_gram7_run box11387_3_gram7_left_eq box11387_3_gram7_right_eq box11387_3_gram8_checked box11387_3_gram11_checked

def box11387_3_gram5 : Tree 12 := .split 1 0x6583 0 5 (63937605559042) box11387_3_gram6 box11387_3_gram7
private theorem box11387_3_gram5_checked : box11387_3_gram5.checkToFrom row11387Orientation.signs (fun _ => false) box11387_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box11387_3_gram5_run box11387_3_gram5_left_eq box11387_3_gram5_right_eq box11387_3_gram6_checked box11387_3_gram7_checked

def box11387_3_gram1 : Tree 12 := .split 0 0x0 3 5 (-110863453119273) box11387_3_gram2 box11387_3_gram5
private theorem box11387_3_gram1_checked : box11387_3_gram1.checkToFrom row11387Orientation.signs (fun _ => false) box11387_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11387_3_gram1_run box11387_3_gram1_left_eq box11387_3_gram1_right_eq box11387_3_gram2_checked box11387_3_gram5_checked

private def box11387_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_3_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a785605265808750))).map Grid.toRows)
private def box11387_3_gram12_run0 : Option (Grid 12) := box11387_3_gram12_run0Rows.map Grid.ofRows
private theorem box11387_3_gram12_run0_eq : (box11387_3_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a785605265808750)) = box11387_3_gram12_run0 := by decide +kernel

private theorem box11387_3_gram12_run : box11387_3_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a785605265808750) = box11387_3_gram12_run0 :=
  box11387_3_gram12_run0_eq

def box11387_3_gram12 : Tree 12 := .close 11 0x81a6a186618381638143a1726130a785605265808750
private theorem box11387_3_gram12_checked : box11387_3_gram12.checkToFrom row11387Orientation.signs (fun _ => false) box11387_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box11387_3_gram12_run (by decide +kernel)

def box11387_3_gram0 : Tree 12 := .split 8 0x213064a83276a184a762763243813270 0 5 (111046945961443) box11387_3_gram1 box11387_3_gram12
private theorem box11387_3_gram0_checked : box11387_3_gram0.checkToFrom row11387Orientation.signs (fun _ => false) box11387_3_start = true :=
  Tree.checkToFrom_split_eq box11387_3_gram0_run box11387_3_gram0_left_eq box11387_3_gram0_right_eq box11387_3_gram1_checked box11387_3_gram12_checked

def box11387_3 : CoherenceTree 12 := .box box11387_3_gram0

theorem box11387_3_checked : box11387_3.withAngles row11387Pattern row11387Orientation.signs row11387Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11387Pattern) (s := row11387Orientation.signs) (cuts := row11387Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11387_3_gram0)
    box11387_3_start_eq box11387_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
