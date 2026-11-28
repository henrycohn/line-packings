module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11980 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11980_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11980Pattern row11980Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11980_2_start : Option (Grid 12) := box11980_2_startRows.map Grid.ofRows
private theorem box11980_2_start_eq : (some (angleStart row11980Pattern row11980Cuts (204526754952379, 204896190859312))) = box11980_2_start := by decide +kernel

private def box11980_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_2_start.bind (run row11980Orientation.signs 21 0x92b6b2763276b263b372763296b73276b263b37276323276b263b3727632327676323276927576323270))).map Grid.toRows)
private def box11980_2_gram0_run0 : Option (Grid 12) := box11980_2_gram0_run0Rows.map Grid.ofRows
private theorem box11980_2_gram0_run0_eq : (box11980_2_start.bind (run row11980Orientation.signs 21 0x92b6b2763276b263b372763296b73276b263b37276323276b263b3727632327676323276927576323270)) = box11980_2_gram0_run0 := by decide +kernel

private theorem box11980_2_gram0_run : box11980_2_start.bind (run row11980Orientation.signs 21 0x92b6b2763276b263b372763296b73276b263b37276323276b263b3727632327676323276927576323270) = box11980_2_gram0_run0 :=
  box11980_2_gram0_run0_eq

private def box11980_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_2_gram0_run0 0 0 5 11 (-110324860391599) false).map Grid.toRows)
private def box11980_2_gram0_left : Option (Grid 12) := box11980_2_gram0_leftRows.map Grid.ofRows
private theorem box11980_2_gram0_left_eq : splitChild? row11980Orientation.signs box11980_2_gram0_run0 0 0 5 11 (-110324860391599) false = box11980_2_gram0_left := by decide +kernel

private def box11980_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_2_gram0_run0 0 0 5 11 (-110324860391599) true).map Grid.toRows)
private def box11980_2_gram0_right : Option (Grid 12) := box11980_2_gram0_rightRows.map Grid.ofRows
private theorem box11980_2_gram0_right_eq : splitChild? row11980Orientation.signs box11980_2_gram0_run0 0 0 5 11 (-110324860391599) true = box11980_2_gram0_right := by decide +kernel

private def box11980_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_2_gram0_left.bind (run row11980Orientation.signs 32 0x906590546054509296529031654092b6b2a5936590a49172a05260325371a2715071a0414031a72121304310321051ba219792b6a976b2954365b1a451a4a1945173b592b1729172506276326032403121304310321054ba64b953b853b7b197219792b6a97696b5b295b87543658753b59291727632403165802130321054ba53b7219792b6b2954365b59254ba65b964b953b792b696b592b5b495b2952130))).map Grid.toRows)
private def box11980_2_gram1_run0 : Option (Grid 12) := box11980_2_gram1_run0Rows.map Grid.ofRows
private theorem box11980_2_gram1_run0_eq : (box11980_2_gram0_left.bind (run row11980Orientation.signs 32 0x906590546054509296529031654092b6b2a5936590a49172a05260325371a2715071a0414031a72121304310321051ba219792b6a976b2954365b1a451a4a1945173b592b1729172506276326032403121304310321054ba64b953b853b7b197219792b6a97696b5b295b87543658753b59291727632403165802130321054ba53b7219792b6b2954365b59254ba65b964b953b792b696b592b5b495b2952130)) = box11980_2_gram1_run0 := by decide +kernel

private def box11980_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_2_gram1_run0.bind (run row11980Orientation.signs 32 0x906590546054509296529031654092b6b2a5936590a49172a05260325371a2715071a0414031a72121304310321051ba219792b6a976b2954365b1a451a4a1945173b592b1729172506276326032403121304310321054ba64b953b853b7b197))).map Grid.toRows)
private def box11980_2_gram1_run32 : Option (Grid 12) := box11980_2_gram1_run32Rows.map Grid.ofRows
private theorem box11980_2_gram1_run32_eq : (box11980_2_gram1_run0.bind (run row11980Orientation.signs 32 0x906590546054509296529031654092b6b2a5936590a49172a05260325371a2715071a0414031a72121304310321051ba219792b6a976b2954365b1a451a4a1945173b592b1729172506276326032403121304310321054ba64b953b853b7b197)) = box11980_2_gram1_run32 := by decide +kernel

private def box11980_2_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_2_gram1_run32.bind (run row11980Orientation.signs 16 0x906590546054509296529031654092b6b2a5936590a49172a05260325371a271))).map Grid.toRows)
private def box11980_2_gram1_run64 : Option (Grid 12) := box11980_2_gram1_run64Rows.map Grid.ofRows
private theorem box11980_2_gram1_run64_eq : (box11980_2_gram1_run32.bind (run row11980Orientation.signs 16 0x906590546054509296529031654092b6b2a5936590a49172a05260325371a271)) = box11980_2_gram1_run64 := by decide +kernel

private theorem box11980_2_gram1_run : box11980_2_gram0_left.bind (run row11980Orientation.signs 80 0x906590546054509296529031654092b6b2a5936590a49172a05260325371a2715071a0414031a72121304310321051ba219792b6a976b2954365b1a451a4a1945173b592b1729172506276326032403121304310321054ba64b953b853b7b197219792b6a97696b5b295b87543658753b59291727632403165802130321054ba53b7219792b6b2954365b59254ba65b964b953b792b696b592b5b495b2952130) = box11980_2_gram1_run64 :=
  run_from_eq row11980Orientation.signs 32 48 0x906590546054509296529031654092b6b2a5936590a49172a05260325371a2715071a0414031a72121304310321051ba219792b6a976b2954365b1a451a4a1945173b592b1729172506276326032403121304310321054ba64b953b853b7b197219792b6a97696b5b295b87543658753b59291727632403165802130321054ba53b7219792b6b2954365b59254ba65b964b953b792b696b592b5b495b2952130 box11980_2_gram1_run0_eq (run_from_eq row11980Orientation.signs 32 16 0x906590546054509296529031654092b6b2a5936590a49172a05260325371a2715071a0414031a72121304310321051ba219792b6a976b2954365b1a451a4a1945173b592b1729172506276326032403121304310321054ba64b953b853b7b197 box11980_2_gram1_run32_eq (box11980_2_gram1_run64_eq))

def box11980_2_gram1 : Tree 12 := .close 80 0x906590546054509296529031654092b6b2a5936590a49172a05260325371a2715071a0414031a72121304310321051ba219792b6a976b2954365b1a451a4a1945173b592b1729172506276326032403121304310321054ba64b953b853b7b197219792b6a97696b5b295b87543658753b59291727632403165802130321054ba53b7219792b6b2954365b59254ba65b964b953b792b696b592b5b495b2952130
private theorem box11980_2_gram1_checked : box11980_2_gram1.checkToFrom row11980Orientation.signs (fun _ => false) box11980_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box11980_2_gram1_run (by decide +kernel)

private def box11980_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_2_gram0_right.bind (run row11980Orientation.signs 8 0xa9756130b376a7b57632603292712130))).map Grid.toRows)
private def box11980_2_gram2_run0 : Option (Grid 12) := box11980_2_gram2_run0Rows.map Grid.ofRows
private theorem box11980_2_gram2_run0_eq : (box11980_2_gram0_right.bind (run row11980Orientation.signs 8 0xa9756130b376a7b57632603292712130)) = box11980_2_gram2_run0 := by decide +kernel

private theorem box11980_2_gram2_run : box11980_2_gram0_right.bind (run row11980Orientation.signs 8 0xa9756130b376a7b57632603292712130) = box11980_2_gram2_run0 :=
  box11980_2_gram2_run0_eq

private def box11980_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_2_gram2_run0 0 0 8 11 (-110324860391599) false).map Grid.toRows)
private def box11980_2_gram2_left : Option (Grid 12) := box11980_2_gram2_leftRows.map Grid.ofRows
private theorem box11980_2_gram2_left_eq : splitChild? row11980Orientation.signs box11980_2_gram2_run0 0 0 8 11 (-110324860391599) false = box11980_2_gram2_left := by decide +kernel

private def box11980_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_2_gram2_run0 0 0 8 11 (-110324860391599) true).map Grid.toRows)
private def box11980_2_gram2_right : Option (Grid 12) := box11980_2_gram2_rightRows.map Grid.ofRows
private theorem box11980_2_gram2_right_eq : splitChild? row11980Orientation.signs box11980_2_gram2_run0 0 0 8 11 (-110324860391599) true = box11980_2_gram2_right := by decide +kernel

private def box11980_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_2_gram2_left.bind (run row11980Orientation.signs 24 0x2197928691a4a18381729652873292712130321082b9a3b8a3b72197b2869286658287ba82b992b682b6b386b28682b5))).map Grid.toRows)
private def box11980_2_gram3_run0 : Option (Grid 12) := box11980_2_gram3_run0Rows.map Grid.ofRows
private theorem box11980_2_gram3_run0_eq : (box11980_2_gram2_left.bind (run row11980Orientation.signs 24 0x2197928691a4a18381729652873292712130321082b9a3b8a3b72197b2869286658287ba82b992b682b6b386b28682b5)) = box11980_2_gram3_run0 := by decide +kernel

private theorem box11980_2_gram3_run : box11980_2_gram2_left.bind (run row11980Orientation.signs 24 0x2197928691a4a18381729652873292712130321082b9a3b8a3b72197b2869286658287ba82b992b682b6b386b28682b5) = box11980_2_gram3_run0 :=
  box11980_2_gram3_run0_eq

def box11980_2_gram3 : Tree 12 := .close 24 0x2197928691a4a18381729652873292712130321082b9a3b8a3b72197b2869286658287ba82b992b682b6b386b28682b5
private theorem box11980_2_gram3_checked : box11980_2_gram3.checkToFrom row11980Orientation.signs (fun _ => false) box11980_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box11980_2_gram3_run (by decide +kernel)

private def box11980_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_2_gram2_right.bind (run row11980Orientation.signs 10 0x92b6b2a68163a27161a7a1949172219792b696b8))).map Grid.toRows)
private def box11980_2_gram4_run0 : Option (Grid 12) := box11980_2_gram4_run0Rows.map Grid.ofRows
private theorem box11980_2_gram4_run0_eq : (box11980_2_gram2_right.bind (run row11980Orientation.signs 10 0x92b6b2a68163a27161a7a1949172219792b696b8)) = box11980_2_gram4_run0 := by decide +kernel

private theorem box11980_2_gram4_run : box11980_2_gram2_right.bind (run row11980Orientation.signs 10 0x92b6b2a68163a27161a7a1949172219792b696b8) = box11980_2_gram4_run0 :=
  box11980_2_gram4_run0_eq

private def box11980_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_2_gram4_run0 0 0 5 11 (-63039195157743) false).map Grid.toRows)
private def box11980_2_gram4_left : Option (Grid 12) := box11980_2_gram4_leftRows.map Grid.ofRows
private theorem box11980_2_gram4_left_eq : splitChild? row11980Orientation.signs box11980_2_gram4_run0 0 0 5 11 (-63039195157743) false = box11980_2_gram4_left := by decide +kernel

private def box11980_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_2_gram4_run0 0 0 5 11 (-63039195157743) true).map Grid.toRows)
private def box11980_2_gram4_right : Option (Grid 12) := box11980_2_gram4_rightRows.map Grid.ofRows
private theorem box11980_2_gram4_right_eq : splitChild? row11980Orientation.signs box11980_2_gram4_run0 0 0 5 11 (-63039195157743) true = box11980_2_gram4_right := by decide +kernel

private def box11980_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_2_gram4_left.bind (run row11980Orientation.signs 31 0xa63161a86198a3b761a781a6b376a1949172763276a1a971a37132106198219792b681a6b2a5a975a19491726172a2712130321061a7219792b6a7b5b2a5))).map Grid.toRows)
private def box11980_2_gram5_run0 : Option (Grid 12) := box11980_2_gram5_run0Rows.map Grid.ofRows
private theorem box11980_2_gram5_run0_eq : (box11980_2_gram4_left.bind (run row11980Orientation.signs 31 0xa63161a86198a3b761a781a6b376a1949172763276a1a971a37132106198219792b681a6b2a5a975a19491726172a2712130321061a7219792b6a7b5b2a5)) = box11980_2_gram5_run0 := by decide +kernel

private theorem box11980_2_gram5_run : box11980_2_gram4_left.bind (run row11980Orientation.signs 31 0xa63161a86198a3b761a781a6b376a1949172763276a1a971a37132106198219792b681a6b2a5a975a19491726172a2712130321061a7219792b6a7b5b2a5) = box11980_2_gram5_run0 :=
  box11980_2_gram5_run0_eq

def box11980_2_gram5 : Tree 12 := .close 31 0xa63161a86198a3b761a781a6b376a1949172763276a1a971a37132106198219792b681a6b2a5a975a19491726172a2712130321061a7219792b6a7b5b2a5
private theorem box11980_2_gram5_checked : box11980_2_gram5.checkToFrom row11980Orientation.signs (fun _ => false) box11980_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box11980_2_gram5_run (by decide +kernel)

private def box11980_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_2_gram4_right.bind (run row11980Orientation.signs 32 0xb1a7a7b5b195b1a491a4a194a18391725172a3612130321051a86198a3b7b5a7b197219792b681a6a9b5a7b5b2a5b495a9756172b5a761a72197a7b5a1949172))).map Grid.toRows)
private def box11980_2_gram6_run0 : Option (Grid 12) := box11980_2_gram6_run0Rows.map Grid.ofRows
private theorem box11980_2_gram6_run0_eq : (box11980_2_gram4_right.bind (run row11980Orientation.signs 32 0xb1a7a7b5b195b1a491a4a194a18391725172a3612130321051a86198a3b7b5a7b197219792b681a6a9b5a7b5b2a5b495a9756172b5a761a72197a7b5a1949172)) = box11980_2_gram6_run0 := by decide +kernel

private theorem box11980_2_gram6_run : box11980_2_gram4_right.bind (run row11980Orientation.signs 32 0xb1a7a7b5b195b1a491a4a194a18391725172a3612130321051a86198a3b7b5a7b197219792b681a6a9b5a7b5b2a5b495a9756172b5a761a72197a7b5a1949172) = box11980_2_gram6_run0 :=
  box11980_2_gram6_run0_eq

def box11980_2_gram6 : Tree 12 := .close 32 0xb1a7a7b5b195b1a491a4a194a18391725172a3612130321051a86198a3b7b5a7b197219792b681a6a9b5a7b5b2a5b495a9756172b5a761a72197a7b5a1949172
private theorem box11980_2_gram6_checked : box11980_2_gram6.checkToFrom row11980Orientation.signs (fun _ => false) box11980_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box11980_2_gram6_run (by decide +kernel)

def box11980_2_gram4 : Tree 12 := .split 10 0x92b6b2a68163a27161a7a1949172219792b696b8 5 11 (-63039195157743) box11980_2_gram5 box11980_2_gram6
private theorem box11980_2_gram4_checked : box11980_2_gram4.checkToFrom row11980Orientation.signs (fun _ => false) box11980_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box11980_2_gram4_run box11980_2_gram4_left_eq box11980_2_gram4_right_eq box11980_2_gram5_checked box11980_2_gram6_checked

def box11980_2_gram2 : Tree 12 := .split 8 0xa9756130b376a7b57632603292712130 8 11 (-110324860391599) box11980_2_gram3 box11980_2_gram4
private theorem box11980_2_gram2_checked : box11980_2_gram2.checkToFrom row11980Orientation.signs (fun _ => false) box11980_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11980_2_gram2_run box11980_2_gram2_left_eq box11980_2_gram2_right_eq box11980_2_gram3_checked box11980_2_gram4_checked

def box11980_2_gram0 : Tree 12 := .split 21 0x92b6b2763276b263b372763296b73276b263b37276323276b263b3727632327676323276927576323270 5 11 (-110324860391599) box11980_2_gram1 box11980_2_gram2
private theorem box11980_2_gram0_checked : box11980_2_gram0.checkToFrom row11980Orientation.signs (fun _ => false) box11980_2_start = true :=
  Tree.checkToFrom_split_eq box11980_2_gram0_run box11980_2_gram0_left_eq box11980_2_gram0_right_eq box11980_2_gram1_checked box11980_2_gram2_checked

def box11980_2 : CoherenceTree 12 := .box box11980_2_gram0

theorem box11980_2_checked : box11980_2.withAngles row11980Pattern row11980Orientation.signs row11980Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11980Pattern) (s := row11980Orientation.signs) (cuts := row11980Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11980_2_gram0)
    box11980_2_start_eq box11980_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
