module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25292 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25292_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25292Pattern row25292Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box25292_15_start : Option (Grid 12) := box25292_15_startRows.map Grid.ofRows
private theorem box25292_15_start_eq : (some (angleStart row25292Pattern row25292Cuts (209329421742506, 209698857649439))) = box25292_15_start := by decide +kernel

private def box25292_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_15_start.bind (run row25292Orientation.signs 16 0x3271213032103271704121807483807398539053904376818271427187617531))).map Grid.toRows)
private def box25292_15_gram0_run0 : Option (Grid 12) := box25292_15_gram0_run0Rows.map Grid.ofRows
private theorem box25292_15_gram0_run0_eq : (box25292_15_start.bind (run row25292Orientation.signs 16 0x3271213032103271704121807483807398539053904376818271427187617531)) = box25292_15_gram0_run0 := by decide +kernel

private theorem box25292_15_gram0_run : box25292_15_start.bind (run row25292Orientation.signs 16 0x3271213032103271704121807483807398539053904376818271427187617531) = box25292_15_gram0_run0 :=
  box25292_15_gram0_run0_eq

private def box25292_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_15_gram0_run0 0 0 0 9 (-46518500615673) false).map Grid.toRows)
private def box25292_15_gram0_left : Option (Grid 12) := box25292_15_gram0_leftRows.map Grid.ofRows
private theorem box25292_15_gram0_left_eq : splitChild? row25292Orientation.signs box25292_15_gram0_run0 0 0 0 9 (-46518500615673) false = box25292_15_gram0_left := by decide +kernel

private def box25292_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_15_gram0_run0 0 0 0 9 (-46518500615673) true).map Grid.toRows)
private def box25292_15_gram0_right : Option (Grid 12) := box25292_15_gram0_rightRows.map Grid.ofRows
private theorem box25292_15_gram0_right_eq : splitChild? row25292Orientation.signs box25292_15_gram0_run0 0 0 0 9 (-46518500615673) true = box25292_15_gram0_right := by decide +kernel

private def box25292_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_15_gram0_left.bind (run row25292Orientation.signs 24 0x827142312130321032712130321032712130321032712130321097833271213032109864327154909840964021303210))).map Grid.toRows)
private def box25292_15_gram1_run0 : Option (Grid 12) := box25292_15_gram1_run0Rows.map Grid.ofRows
private theorem box25292_15_gram1_run0_eq : (box25292_15_gram0_left.bind (run row25292Orientation.signs 24 0x827142312130321032712130321032712130321032712130321097833271213032109864327154909840964021303210)) = box25292_15_gram1_run0 := by decide +kernel

private theorem box25292_15_gram1_run : box25292_15_gram0_left.bind (run row25292Orientation.signs 24 0x827142312130321032712130321032712130321032712130321097833271213032109864327154909840964021303210) = box25292_15_gram1_run0 :=
  box25292_15_gram1_run0_eq

private def box25292_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_15_gram1_run0 0 0 2 4 (-82293295099791) false).map Grid.toRows)
private def box25292_15_gram1_left : Option (Grid 12) := box25292_15_gram1_leftRows.map Grid.ofRows
private theorem box25292_15_gram1_left_eq : splitChild? row25292Orientation.signs box25292_15_gram1_run0 0 0 2 4 (-82293295099791) false = box25292_15_gram1_left := by decide +kernel

private def box25292_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_15_gram1_run0 0 0 2 4 (-82293295099791) true).map Grid.toRows)
private def box25292_15_gram1_right : Option (Grid 12) := box25292_15_gram1_rightRows.map Grid.ofRows
private theorem box25292_15_gram1_right_eq : splitChild? row25292Orientation.signs box25292_15_gram1_run0 0 0 2 4 (-82293295099791) true = box25292_15_gram1_right := by decide +kernel

private def box25292_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_15_gram1_left.bind (run row25292Orientation.signs 5 0x82712130b17492403240))).map Grid.toRows)
private def box25292_15_gram2_run0 : Option (Grid 12) := box25292_15_gram2_run0Rows.map Grid.ofRows
private theorem box25292_15_gram2_run0_eq : (box25292_15_gram1_left.bind (run row25292Orientation.signs 5 0x82712130b17492403240)) = box25292_15_gram2_run0 := by decide +kernel

private theorem box25292_15_gram2_run : box25292_15_gram1_left.bind (run row25292Orientation.signs 5 0x82712130b17492403240) = box25292_15_gram2_run0 :=
  box25292_15_gram2_run0_eq

private def box25292_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_15_gram2_run0 0 0 0 9 (-88568093131585) false).map Grid.toRows)
private def box25292_15_gram2_left : Option (Grid 12) := box25292_15_gram2_leftRows.map Grid.ofRows
private theorem box25292_15_gram2_left_eq : splitChild? row25292Orientation.signs box25292_15_gram2_run0 0 0 0 9 (-88568093131585) false = box25292_15_gram2_left := by decide +kernel

private def box25292_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_15_gram2_run0 0 0 0 9 (-88568093131585) true).map Grid.toRows)
private def box25292_15_gram2_right : Option (Grid 12) := box25292_15_gram2_rightRows.map Grid.ofRows
private theorem box25292_15_gram2_right_eq : splitChild? row25292Orientation.signs box25292_15_gram2_run0 0 0 0 9 (-88568093131585) true = box25292_15_gram2_right := by decide +kernel

private def box25292_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_15_gram2_left.bind (run row25292Orientation.signs 11 0x90729271972071949783709297619280964091409830))).map Grid.toRows)
private def box25292_15_gram3_run0 : Option (Grid 12) := box25292_15_gram3_run0Rows.map Grid.ofRows
private theorem box25292_15_gram3_run0_eq : (box25292_15_gram2_left.bind (run row25292Orientation.signs 11 0x90729271972071949783709297619280964091409830)) = box25292_15_gram3_run0 := by decide +kernel

private theorem box25292_15_gram3_run : box25292_15_gram2_left.bind (run row25292Orientation.signs 11 0x90729271972071949783709297619280964091409830) = box25292_15_gram3_run0 :=
  box25292_15_gram3_run0_eq

def box25292_15_gram3 : Tree 12 := .close 11 0x90729271972071949783709297619280964091409830
private theorem box25292_15_gram3_checked : box25292_15_gram3.checkToFrom row25292Orientation.signs (fun _ => false) box25292_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box25292_15_gram3_run (by decide +kernel)

private def box25292_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_15_gram2_right.bind (run row25292Orientation.signs 2 0x91409180))).map Grid.toRows)
private def box25292_15_gram4_run0 : Option (Grid 12) := box25292_15_gram4_run0Rows.map Grid.ofRows
private theorem box25292_15_gram4_run0_eq : (box25292_15_gram2_right.bind (run row25292Orientation.signs 2 0x91409180)) = box25292_15_gram4_run0 := by decide +kernel

private theorem box25292_15_gram4_run : box25292_15_gram2_right.bind (run row25292Orientation.signs 2 0x91409180) = box25292_15_gram4_run0 :=
  box25292_15_gram4_run0_eq

private def box25292_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_15_gram4_run0 0 0 2 4 (-105198549551191) false).map Grid.toRows)
private def box25292_15_gram4_left : Option (Grid 12) := box25292_15_gram4_leftRows.map Grid.ofRows
private theorem box25292_15_gram4_left_eq : splitChild? row25292Orientation.signs box25292_15_gram4_run0 0 0 2 4 (-105198549551191) false = box25292_15_gram4_left := by decide +kernel

private def box25292_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_15_gram4_run0 0 0 2 4 (-105198549551191) true).map Grid.toRows)
private def box25292_15_gram4_right : Option (Grid 12) := box25292_15_gram4_rightRows.map Grid.ofRows
private theorem box25292_15_gram4_right_eq : splitChild? row25292Orientation.signs box25292_15_gram4_run0 0 0 2 4 (-105198549551191) true = box25292_15_gram4_right := by decide +kernel

private def box25292_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_15_gram4_left.bind (run row25292Orientation.signs 32 0x62b1b691b681b671b271b821762121b7b195b6946174b54176219640b19561746074b4729642b57182617621b172754192314276b274617421747462764271427042))).map Grid.toRows)
private def box25292_15_gram5_run0 : Option (Grid 12) := box25292_15_gram5_run0Rows.map Grid.ofRows
private theorem box25292_15_gram5_run0_eq : (box25292_15_gram4_left.bind (run row25292Orientation.signs 32 0x62b1b691b681b671b271b821762121b7b195b6946174b54176219640b19561746074b4729642b57182617621b172754192314276b274617421747462764271427042)) = box25292_15_gram5_run0 := by decide +kernel

private def box25292_15_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_15_gram5_run0.bind (run row25292Orientation.signs 1 0x62b1))).map Grid.toRows)
private def box25292_15_gram5_run32 : Option (Grid 12) := box25292_15_gram5_run32Rows.map Grid.ofRows
private theorem box25292_15_gram5_run32_eq : (box25292_15_gram5_run0.bind (run row25292Orientation.signs 1 0x62b1)) = box25292_15_gram5_run32 := by decide +kernel

private theorem box25292_15_gram5_run : box25292_15_gram4_left.bind (run row25292Orientation.signs 33 0x62b1b691b681b671b271b821762121b7b195b6946174b54176219640b19561746074b4729642b57182617621b172754192314276b274617421747462764271427042) = box25292_15_gram5_run32 :=
  run_from_eq row25292Orientation.signs 32 1 0x62b1b691b681b671b271b821762121b7b195b6946174b54176219640b19561746074b4729642b57182617621b172754192314276b274617421747462764271427042 box25292_15_gram5_run0_eq (box25292_15_gram5_run32_eq)

def box25292_15_gram5 : Tree 12 := .close 33 0x62b1b691b681b671b271b821762121b7b195b6946174b54176219640b19561746074b4729642b57182617621b172754192314276b274617421747462764271427042
private theorem box25292_15_gram5_checked : box25292_15_gram5.checkToFrom row25292Orientation.signs (fun _ => false) box25292_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box25292_15_gram5_run (by decide +kernel)

private def box25292_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_15_gram4_right.bind (run row25292Orientation.signs 19 0x3290928093409820932032109082984082409820842098649642804284329241823132402140))).map Grid.toRows)
private def box25292_15_gram6_run0 : Option (Grid 12) := box25292_15_gram6_run0Rows.map Grid.ofRows
private theorem box25292_15_gram6_run0_eq : (box25292_15_gram4_right.bind (run row25292Orientation.signs 19 0x3290928093409820932032109082984082409820842098649642804284329241823132402140)) = box25292_15_gram6_run0 := by decide +kernel

private theorem box25292_15_gram6_run : box25292_15_gram4_right.bind (run row25292Orientation.signs 19 0x3290928093409820932032109082984082409820842098649642804284329241823132402140) = box25292_15_gram6_run0 :=
  box25292_15_gram6_run0_eq

def box25292_15_gram6 : Tree 12 := .close 19 0x3290928093409820932032109082984082409820842098649642804284329241823132402140
private theorem box25292_15_gram6_checked : box25292_15_gram6.checkToFrom row25292Orientation.signs (fun _ => false) box25292_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box25292_15_gram6_run (by decide +kernel)

def box25292_15_gram4 : Tree 12 := .split 2 0x91409180 2 4 (-105198549551191) box25292_15_gram5 box25292_15_gram6
private theorem box25292_15_gram4_checked : box25292_15_gram4.checkToFrom row25292Orientation.signs (fun _ => false) box25292_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box25292_15_gram4_run box25292_15_gram4_left_eq box25292_15_gram4_right_eq box25292_15_gram5_checked box25292_15_gram6_checked

def box25292_15_gram2 : Tree 12 := .split 5 0x82712130b17492403240 0 9 (-88568093131585) box25292_15_gram3 box25292_15_gram4
private theorem box25292_15_gram2_checked : box25292_15_gram2.checkToFrom row25292Orientation.signs (fun _ => false) box25292_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box25292_15_gram2_run box25292_15_gram2_left_eq box25292_15_gram2_right_eq box25292_15_gram3_checked box25292_15_gram4_checked

private def box25292_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_15_gram1_right.bind (run row25292Orientation.signs 7 0x4032328132414280824021408420))).map Grid.toRows)
private def box25292_15_gram7_run0 : Option (Grid 12) := box25292_15_gram7_run0Rows.map Grid.ofRows
private theorem box25292_15_gram7_run0_eq : (box25292_15_gram1_right.bind (run row25292Orientation.signs 7 0x4032328132414280824021408420)) = box25292_15_gram7_run0 := by decide +kernel

private theorem box25292_15_gram7_run : box25292_15_gram1_right.bind (run row25292Orientation.signs 7 0x4032328132414280824021408420) = box25292_15_gram7_run0 :=
  box25292_15_gram7_run0_eq

def box25292_15_gram7 : Tree 12 := .close 7 0x4032328132414280824021408420
private theorem box25292_15_gram7_checked : box25292_15_gram7.checkToFrom row25292Orientation.signs (fun _ => false) box25292_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box25292_15_gram7_run (by decide +kernel)

def box25292_15_gram1 : Tree 12 := .split 24 0x827142312130321032712130321032712130321032712130321097833271213032109864327154909840964021303210 2 4 (-82293295099791) box25292_15_gram2 box25292_15_gram7
private theorem box25292_15_gram1_checked : box25292_15_gram1.checkToFrom row25292Orientation.signs (fun _ => false) box25292_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box25292_15_gram1_run box25292_15_gram1_left_eq box25292_15_gram1_right_eq box25292_15_gram2_checked box25292_15_gram7_checked

private def box25292_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_15_gram0_right.bind (run row25292Orientation.signs 23 0x42313210213032103271213032108271327121303210327121303210327121303210327190419180984021303210))).map Grid.toRows)
private def box25292_15_gram8_run0 : Option (Grid 12) := box25292_15_gram8_run0Rows.map Grid.ofRows
private theorem box25292_15_gram8_run0_eq : (box25292_15_gram0_right.bind (run row25292Orientation.signs 23 0x42313210213032103271213032108271327121303210327121303210327121303210327190419180984021303210)) = box25292_15_gram8_run0 := by decide +kernel

private theorem box25292_15_gram8_run : box25292_15_gram0_right.bind (run row25292Orientation.signs 23 0x42313210213032103271213032108271327121303210327121303210327121303210327190419180984021303210) = box25292_15_gram8_run0 :=
  box25292_15_gram8_run0_eq

private def box25292_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_15_gram8_run0 0 0 2 4 (-82293295099791) false).map Grid.toRows)
private def box25292_15_gram8_left : Option (Grid 12) := box25292_15_gram8_leftRows.map Grid.ofRows
private theorem box25292_15_gram8_left_eq : splitChild? row25292Orientation.signs box25292_15_gram8_run0 0 0 2 4 (-82293295099791) false = box25292_15_gram8_left := by decide +kernel

private def box25292_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_15_gram8_run0 0 0 2 4 (-82293295099791) true).map Grid.toRows)
private def box25292_15_gram8_right : Option (Grid 12) := box25292_15_gram8_rightRows.map Grid.ofRows
private theorem box25292_15_gram8_right_eq : splitChild? row25292Orientation.signs box25292_15_gram8_run0 0 0 2 4 (-82293295099791) true = box25292_15_gram8_right := by decide +kernel

private def box25292_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_15_gram8_left.bind (run row25292Orientation.signs 1 0xb274))).map Grid.toRows)
private def box25292_15_gram9_run0 : Option (Grid 12) := box25292_15_gram9_run0Rows.map Grid.ofRows
private theorem box25292_15_gram9_run0_eq : (box25292_15_gram8_left.bind (run row25292Orientation.signs 1 0xb274)) = box25292_15_gram9_run0 := by decide +kernel

private theorem box25292_15_gram9_run : box25292_15_gram8_left.bind (run row25292Orientation.signs 1 0xb274) = box25292_15_gram9_run0 :=
  box25292_15_gram9_run0_eq

private def box25292_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_15_gram9_run0 0 0 0 9 (-4893437189090) false).map Grid.toRows)
private def box25292_15_gram9_left : Option (Grid 12) := box25292_15_gram9_leftRows.map Grid.ofRows
private theorem box25292_15_gram9_left_eq : splitChild? row25292Orientation.signs box25292_15_gram9_run0 0 0 0 9 (-4893437189090) false = box25292_15_gram9_left := by decide +kernel

private def box25292_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_15_gram9_run0 0 0 0 9 (-4893437189090) true).map Grid.toRows)
private def box25292_15_gram9_right : Option (Grid 12) := box25292_15_gram9_rightRows.map Grid.ofRows
private theorem box25292_15_gram9_right_eq : splitChild? row25292Orientation.signs box25292_15_gram9_run0 0 0 0 9 (-4893437189090) true = box25292_15_gram9_right := by decide +kernel

private def box25292_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_15_gram9_left.bind (run row25292Orientation.signs 7 0x50415490504150935491b1909140))).map Grid.toRows)
private def box25292_15_gram10_run0 : Option (Grid 12) := box25292_15_gram10_run0Rows.map Grid.ofRows
private theorem box25292_15_gram10_run0_eq : (box25292_15_gram9_left.bind (run row25292Orientation.signs 7 0x50415490504150935491b1909140)) = box25292_15_gram10_run0 := by decide +kernel

private theorem box25292_15_gram10_run : box25292_15_gram9_left.bind (run row25292Orientation.signs 7 0x50415490504150935491b1909140) = box25292_15_gram10_run0 :=
  box25292_15_gram10_run0_eq

private def box25292_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_15_gram10_run0 0 0 2 4 (-105198549551191) false).map Grid.toRows)
private def box25292_15_gram10_left : Option (Grid 12) := box25292_15_gram10_leftRows.map Grid.ofRows
private theorem box25292_15_gram10_left_eq : splitChild? row25292Orientation.signs box25292_15_gram10_run0 0 0 2 4 (-105198549551191) false = box25292_15_gram10_left := by decide +kernel

private def box25292_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_15_gram10_run0 0 0 2 4 (-105198549551191) true).map Grid.toRows)
private def box25292_15_gram10_right : Option (Grid 12) := box25292_15_gram10_rightRows.map Grid.ofRows
private theorem box25292_15_gram10_right_eq : splitChild? row25292Orientation.signs box25292_15_gram10_run0 0 0 2 4 (-105198549551191) true = box25292_15_gram10_right := by decide +kernel

private def box25292_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_15_gram10_left.bind (run row25292Orientation.signs 32 0xb4717451b490549075b950b9b19597b4b074b541b041b490b540b176b194b6746174b0747621b490b4976174b07297417621b274617421747462764271427042))).map Grid.toRows)
private def box25292_15_gram11_run0 : Option (Grid 12) := box25292_15_gram11_run0Rows.map Grid.ofRows
private theorem box25292_15_gram11_run0_eq : (box25292_15_gram10_left.bind (run row25292Orientation.signs 32 0xb4717451b490549075b950b9b19597b4b074b541b041b490b540b176b194b6746174b0747621b490b4976174b07297417621b274617421747462764271427042)) = box25292_15_gram11_run0 := by decide +kernel

private theorem box25292_15_gram11_run : box25292_15_gram10_left.bind (run row25292Orientation.signs 32 0xb4717451b490549075b950b9b19597b4b074b541b041b490b540b176b194b6746174b0747621b490b4976174b07297417621b274617421747462764271427042) = box25292_15_gram11_run0 :=
  box25292_15_gram11_run0_eq

def box25292_15_gram11 : Tree 12 := .close 32 0xb4717451b490549075b950b9b19597b4b074b541b041b490b540b176b194b6746174b0747621b490b4976174b07297417621b274617421747462764271427042
private theorem box25292_15_gram11_checked : box25292_15_gram11.checkToFrom row25292Orientation.signs (fun _ => false) box25292_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box25292_15_gram11_run (by decide +kernel)

private def box25292_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_15_gram10_right.bind (run row25292Orientation.signs 32 0xb195b591b541b490b176b195b6746174b0747483b04187217621b490b540b1946174b07474837183b04187217621b490b497b1a5a185b6946174978374837183b172b07281327032872198409740964021308420321060428132703282402130321060747483854380428432703282318721762132402140))).map Grid.toRows)
private def box25292_15_gram12_run0 : Option (Grid 12) := box25292_15_gram12_run0Rows.map Grid.ofRows
private theorem box25292_15_gram12_run0_eq : (box25292_15_gram10_right.bind (run row25292Orientation.signs 32 0xb195b591b541b490b176b195b6746174b0747483b04187217621b490b540b1946174b07474837183b04187217621b490b497b1a5a185b6946174978374837183b172b07281327032872198409740964021308420321060428132703282402130321060747483854380428432703282318721762132402140)) = box25292_15_gram12_run0 := by decide +kernel

private def box25292_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_15_gram12_run0.bind (run row25292Orientation.signs 28 0xb195b591b541b490b176b195b6746174b0747483b04187217621b490b540b1946174b07474837183b04187217621b490b497b1a5a185b694))).map Grid.toRows)
private def box25292_15_gram12_run32 : Option (Grid 12) := box25292_15_gram12_run32Rows.map Grid.ofRows
private theorem box25292_15_gram12_run32_eq : (box25292_15_gram12_run0.bind (run row25292Orientation.signs 28 0xb195b591b541b490b176b195b6746174b0747483b04187217621b490b540b1946174b07474837183b04187217621b490b497b1a5a185b694)) = box25292_15_gram12_run32 := by decide +kernel

private theorem box25292_15_gram12_run : box25292_15_gram10_right.bind (run row25292Orientation.signs 60 0xb195b591b541b490b176b195b6746174b0747483b04187217621b490b540b1946174b07474837183b04187217621b490b497b1a5a185b6946174978374837183b172b07281327032872198409740964021308420321060428132703282402130321060747483854380428432703282318721762132402140) = box25292_15_gram12_run32 :=
  run_from_eq row25292Orientation.signs 32 28 0xb195b591b541b490b176b195b6746174b0747483b04187217621b490b540b1946174b07474837183b04187217621b490b497b1a5a185b6946174978374837183b172b07281327032872198409740964021308420321060428132703282402130321060747483854380428432703282318721762132402140 box25292_15_gram12_run0_eq (box25292_15_gram12_run32_eq)

def box25292_15_gram12 : Tree 12 := .close 60 0xb195b591b541b490b176b195b6746174b0747483b04187217621b490b540b1946174b07474837183b04187217621b490b497b1a5a185b6946174978374837183b172b07281327032872198409740964021308420321060428132703282402130321060747483854380428432703282318721762132402140
private theorem box25292_15_gram12_checked : box25292_15_gram12.checkToFrom row25292Orientation.signs (fun _ => false) box25292_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box25292_15_gram12_run (by decide +kernel)

def box25292_15_gram10 : Tree 12 := .split 7 0x50415490504150935491b1909140 2 4 (-105198549551191) box25292_15_gram11 box25292_15_gram12
private theorem box25292_15_gram10_checked : box25292_15_gram10.checkToFrom row25292Orientation.signs (fun _ => false) box25292_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box25292_15_gram10_run box25292_15_gram10_left_eq box25292_15_gram10_right_eq box25292_15_gram11_checked box25292_15_gram12_checked

private def box25292_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_15_gram9_right.bind (run row25292Orientation.signs 11 0x5274a051754150415210549350935491b19093409140))).map Grid.toRows)
private def box25292_15_gram13_run0 : Option (Grid 12) := box25292_15_gram13_run0Rows.map Grid.ofRows
private theorem box25292_15_gram13_run0_eq : (box25292_15_gram9_right.bind (run row25292Orientation.signs 11 0x5274a051754150415210549350935491b19093409140)) = box25292_15_gram13_run0 := by decide +kernel

private theorem box25292_15_gram13_run : box25292_15_gram9_right.bind (run row25292Orientation.signs 11 0x5274a051754150415210549350935491b19093409140) = box25292_15_gram13_run0 :=
  box25292_15_gram13_run0_eq

private def box25292_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_15_gram13_run0 0 0 2 4 (-105198549551191) false).map Grid.toRows)
private def box25292_15_gram13_left : Option (Grid 12) := box25292_15_gram13_leftRows.map Grid.ofRows
private theorem box25292_15_gram13_left_eq : splitChild? row25292Orientation.signs box25292_15_gram13_run0 0 0 2 4 (-105198549551191) false = box25292_15_gram13_left := by decide +kernel

private def box25292_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_15_gram13_run0 0 0 2 4 (-105198549551191) true).map Grid.toRows)
private def box25292_15_gram13_right : Option (Grid 12) := box25292_15_gram13_rightRows.map Grid.ofRows
private theorem box25292_15_gram13_right_eq : splitChild? row25292Orientation.signs box25292_15_gram13_run0 0 0 2 4 (-105198549551191) true = box25292_15_gram13_right := by decide +kernel

private def box25292_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_15_gram13_left.bind (run row25292Orientation.signs 29 0x217552745264658165715471762185ba75b9427697b46521b890b4909840b5408430b0748073b490b497b07297418721b2742174746271427042))).map Grid.toRows)
private def box25292_15_gram14_run0 : Option (Grid 12) := box25292_15_gram14_run0Rows.map Grid.ofRows
private theorem box25292_15_gram14_run0_eq : (box25292_15_gram13_left.bind (run row25292Orientation.signs 29 0x217552745264658165715471762185ba75b9427697b46521b890b4909840b5408430b0748073b490b497b07297418721b2742174746271427042)) = box25292_15_gram14_run0 := by decide +kernel

private theorem box25292_15_gram14_run : box25292_15_gram13_left.bind (run row25292Orientation.signs 29 0x217552745264658165715471762185ba75b9427697b46521b890b4909840b5408430b0748073b490b497b07297418721b2742174746271427042) = box25292_15_gram14_run0 :=
  box25292_15_gram14_run0_eq

def box25292_15_gram14 : Tree 12 := .close 29 0x217552745264658165715471762185ba75b9427697b46521b890b4909840b5408430b0748073b490b497b07297418721b2742174746271427042
private theorem box25292_15_gram14_checked : box25292_15_gram14.checkToFrom row25292Orientation.signs (fun _ => false) box25292_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box25292_15_gram14_run (by decide +kernel)

private def box25292_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_15_gram13_right.bind (run row25292Orientation.signs 32 0xa6b1b6a1a681b671b1a8b176a195b6746174b890b490a980b074748380737032a081b04187217621b49021303210b497b1a5a1856174978374837183b172b07281327032872176218521984021308420321071838132524187218240523021303210804284328132823132402140))).map Grid.toRows)
private def box25292_15_gram15_run0 : Option (Grid 12) := box25292_15_gram15_run0Rows.map Grid.ofRows
private theorem box25292_15_gram15_run0_eq : (box25292_15_gram13_right.bind (run row25292Orientation.signs 32 0xa6b1b6a1a681b671b1a8b176a195b6746174b890b490a980b074748380737032a081b04187217621b49021303210b497b1a5a1856174978374837183b172b07281327032872176218521984021308420321071838132524187218240523021303210804284328132823132402140)) = box25292_15_gram15_run0 := by decide +kernel

private def box25292_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_15_gram15_run0.bind (run row25292Orientation.signs 23 0xa6b1b6a1a681b671b1a8b176a195b6746174b890b490a980b074748380737032a081b04187217621b49021303210))).map Grid.toRows)
private def box25292_15_gram15_run32 : Option (Grid 12) := box25292_15_gram15_run32Rows.map Grid.ofRows
private theorem box25292_15_gram15_run32_eq : (box25292_15_gram15_run0.bind (run row25292Orientation.signs 23 0xa6b1b6a1a681b671b1a8b176a195b6746174b890b490a980b074748380737032a081b04187217621b49021303210)) = box25292_15_gram15_run32 := by decide +kernel

private theorem box25292_15_gram15_run : box25292_15_gram13_right.bind (run row25292Orientation.signs 55 0xa6b1b6a1a681b671b1a8b176a195b6746174b890b490a980b074748380737032a081b04187217621b49021303210b497b1a5a1856174978374837183b172b07281327032872176218521984021308420321071838132524187218240523021303210804284328132823132402140) = box25292_15_gram15_run32 :=
  run_from_eq row25292Orientation.signs 32 23 0xa6b1b6a1a681b671b1a8b176a195b6746174b890b490a980b074748380737032a081b04187217621b49021303210b497b1a5a1856174978374837183b172b07281327032872176218521984021308420321071838132524187218240523021303210804284328132823132402140 box25292_15_gram15_run0_eq (box25292_15_gram15_run32_eq)

def box25292_15_gram15 : Tree 12 := .close 55 0xa6b1b6a1a681b671b1a8b176a195b6746174b890b490a980b074748380737032a081b04187217621b49021303210b497b1a5a1856174978374837183b172b07281327032872176218521984021308420321071838132524187218240523021303210804284328132823132402140
private theorem box25292_15_gram15_checked : box25292_15_gram15.checkToFrom row25292Orientation.signs (fun _ => false) box25292_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box25292_15_gram15_run (by decide +kernel)

def box25292_15_gram13 : Tree 12 := .split 11 0x5274a051754150415210549350935491b19093409140 2 4 (-105198549551191) box25292_15_gram14 box25292_15_gram15
private theorem box25292_15_gram13_checked : box25292_15_gram13.checkToFrom row25292Orientation.signs (fun _ => false) box25292_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box25292_15_gram13_run box25292_15_gram13_left_eq box25292_15_gram13_right_eq box25292_15_gram14_checked box25292_15_gram15_checked

def box25292_15_gram9 : Tree 12 := .split 1 0xb274 0 9 (-4893437189090) box25292_15_gram10 box25292_15_gram13
private theorem box25292_15_gram9_checked : box25292_15_gram9.checkToFrom row25292Orientation.signs (fun _ => false) box25292_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box25292_15_gram9_run box25292_15_gram9_left_eq box25292_15_gram9_right_eq box25292_15_gram10_checked box25292_15_gram13_checked

private def box25292_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_15_gram8_right.bind (run row25292Orientation.signs 7 0x4032328132414280824021408420))).map Grid.toRows)
private def box25292_15_gram16_run0 : Option (Grid 12) := box25292_15_gram16_run0Rows.map Grid.ofRows
private theorem box25292_15_gram16_run0_eq : (box25292_15_gram8_right.bind (run row25292Orientation.signs 7 0x4032328132414280824021408420)) = box25292_15_gram16_run0 := by decide +kernel

private theorem box25292_15_gram16_run : box25292_15_gram8_right.bind (run row25292Orientation.signs 7 0x4032328132414280824021408420) = box25292_15_gram16_run0 :=
  box25292_15_gram16_run0_eq

def box25292_15_gram16 : Tree 12 := .close 7 0x4032328132414280824021408420
private theorem box25292_15_gram16_checked : box25292_15_gram16.checkToFrom row25292Orientation.signs (fun _ => false) box25292_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box25292_15_gram16_run (by decide +kernel)

def box25292_15_gram8 : Tree 12 := .split 23 0x42313210213032103271213032108271327121303210327121303210327121303210327190419180984021303210 2 4 (-82293295099791) box25292_15_gram9 box25292_15_gram16
private theorem box25292_15_gram8_checked : box25292_15_gram8.checkToFrom row25292Orientation.signs (fun _ => false) box25292_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box25292_15_gram8_run box25292_15_gram8_left_eq box25292_15_gram8_right_eq box25292_15_gram9_checked box25292_15_gram16_checked

def box25292_15_gram0 : Tree 12 := .split 16 0x3271213032103271704121807483807398539053904376818271427187617531 0 9 (-46518500615673) box25292_15_gram1 box25292_15_gram8
private theorem box25292_15_gram0_checked : box25292_15_gram0.checkToFrom row25292Orientation.signs (fun _ => false) box25292_15_start = true :=
  Tree.checkToFrom_split_eq box25292_15_gram0_run box25292_15_gram0_left_eq box25292_15_gram0_right_eq box25292_15_gram1_checked box25292_15_gram8_checked

def box25292_15 : CoherenceTree 12 := .box box25292_15_gram0

theorem box25292_15_checked : box25292_15.withAngles row25292Pattern row25292Orientation.signs row25292Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25292Pattern) (s := row25292Orientation.signs) (cuts := row25292Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box25292_15_gram0)
    box25292_15_start_eq box25292_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
