module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25292 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25292_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25292Pattern row25292Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box25292_14_start : Option (Grid 12) := box25292_14_startRows.map Grid.ofRows
private theorem box25292_14_start_eq : (some (angleStart row25292Pattern row25292Cuts (208959985835573, 209329421742506))) = box25292_14_start := by decide +kernel

private def box25292_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_14_start.bind (run row25292Orientation.signs 10 0x4276807398539153905390437681327187617531))).map Grid.toRows)
private def box25292_14_gram0_run0 : Option (Grid 12) := box25292_14_gram0_run0Rows.map Grid.ofRows
private theorem box25292_14_gram0_run0_eq : (box25292_14_start.bind (run row25292Orientation.signs 10 0x4276807398539153905390437681327187617531)) = box25292_14_gram0_run0 := by decide +kernel

private theorem box25292_14_gram0_run : box25292_14_start.bind (run row25292Orientation.signs 10 0x4276807398539153905390437681327187617531) = box25292_14_gram0_run0 :=
  box25292_14_gram0_run0_eq

private def box25292_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_14_gram0_run0 0 0 0 9 (-47729826215122) false).map Grid.toRows)
private def box25292_14_gram0_left : Option (Grid 12) := box25292_14_gram0_leftRows.map Grid.ofRows
private theorem box25292_14_gram0_left_eq : splitChild? row25292Orientation.signs box25292_14_gram0_run0 0 0 0 9 (-47729826215122) false = box25292_14_gram0_left := by decide +kernel

private def box25292_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_14_gram0_run0 0 0 0 9 (-47729826215122) true).map Grid.toRows)
private def box25292_14_gram0_right : Option (Grid 12) := box25292_14_gram0_rightRows.map Grid.ofRows
private theorem box25292_14_gram0_right_eq : splitChild? row25292Orientation.signs box25292_14_gram0_run0 0 0 0 9 (-47729826215122) true = box25292_14_gram0_right := by decide +kernel

private def box25292_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_14_gram0_left.bind (run row25292Orientation.signs 23 0x42313210827121303210327121303210327121303210327121303210327121303210986432715490964021303210))).map Grid.toRows)
private def box25292_14_gram1_run0 : Option (Grid 12) := box25292_14_gram1_run0Rows.map Grid.ofRows
private theorem box25292_14_gram1_run0_eq : (box25292_14_gram0_left.bind (run row25292Orientation.signs 23 0x42313210827121303210327121303210327121303210327121303210327121303210986432715490964021303210)) = box25292_14_gram1_run0 := by decide +kernel

private theorem box25292_14_gram1_run : box25292_14_gram0_left.bind (run row25292Orientation.signs 23 0x42313210827121303210327121303210327121303210327121303210327121303210986432715490964021303210) = box25292_14_gram1_run0 :=
  box25292_14_gram1_run0_eq

private def box25292_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_14_gram1_run0 0 0 2 4 (-83411589052249) false).map Grid.toRows)
private def box25292_14_gram1_left : Option (Grid 12) := box25292_14_gram1_leftRows.map Grid.ofRows
private theorem box25292_14_gram1_left_eq : splitChild? row25292Orientation.signs box25292_14_gram1_run0 0 0 2 4 (-83411589052249) false = box25292_14_gram1_left := by decide +kernel

private def box25292_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_14_gram1_run0 0 0 2 4 (-83411589052249) true).map Grid.toRows)
private def box25292_14_gram1_right : Option (Grid 12) := box25292_14_gram1_rightRows.map Grid.ofRows
private theorem box25292_14_gram1_right_eq : splitChild? row25292Orientation.signs box25292_14_gram1_run0 0 0 2 4 (-83411589052249) true = box25292_14_gram1_right := by decide +kernel

private def box25292_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_14_gram1_left.bind (run row25292Orientation.signs 6 0xb07282712130b27492403240))).map Grid.toRows)
private def box25292_14_gram2_run0 : Option (Grid 12) := box25292_14_gram2_run0Rows.map Grid.ofRows
private theorem box25292_14_gram2_run0_eq : (box25292_14_gram1_left.bind (run row25292Orientation.signs 6 0xb07282712130b27492403240)) = box25292_14_gram2_run0 := by decide +kernel

private theorem box25292_14_gram2_run : box25292_14_gram1_left.bind (run row25292Orientation.signs 6 0xb07282712130b27492403240) = box25292_14_gram2_run0 :=
  box25292_14_gram2_run0_eq

private def box25292_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_14_gram2_run0 0 0 0 9 (-89863710010518) false).map Grid.toRows)
private def box25292_14_gram2_left : Option (Grid 12) := box25292_14_gram2_leftRows.map Grid.ofRows
private theorem box25292_14_gram2_left_eq : splitChild? row25292Orientation.signs box25292_14_gram2_run0 0 0 0 9 (-89863710010518) false = box25292_14_gram2_left := by decide +kernel

private def box25292_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_14_gram2_run0 0 0 0 9 (-89863710010518) true).map Grid.toRows)
private def box25292_14_gram2_right : Option (Grid 12) := box25292_14_gram2_rightRows.map Grid.ofRows
private theorem box25292_14_gram2_right_eq : splitChild? row25292Orientation.signs box25292_14_gram2_run0 0 0 0 9 (-89863710010518) true = box25292_14_gram2_right := by decide +kernel

private def box25292_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_14_gram2_left.bind (run row25292Orientation.signs 12 0x907292719720719497837092976197419280964091409830))).map Grid.toRows)
private def box25292_14_gram3_run0 : Option (Grid 12) := box25292_14_gram3_run0Rows.map Grid.ofRows
private theorem box25292_14_gram3_run0_eq : (box25292_14_gram2_left.bind (run row25292Orientation.signs 12 0x907292719720719497837092976197419280964091409830)) = box25292_14_gram3_run0 := by decide +kernel

private theorem box25292_14_gram3_run : box25292_14_gram2_left.bind (run row25292Orientation.signs 12 0x907292719720719497837092976197419280964091409830) = box25292_14_gram3_run0 :=
  box25292_14_gram3_run0_eq

def box25292_14_gram3 : Tree 12 := .close 12 0x907292719720719497837092976197419280964091409830
private theorem box25292_14_gram3_checked : box25292_14_gram3.checkToFrom row25292Orientation.signs (fun _ => false) box25292_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box25292_14_gram3_run (by decide +kernel)

private def box25292_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_14_gram2_right.bind (run row25292Orientation.signs 4 0xb190914091309340))).map Grid.toRows)
private def box25292_14_gram4_run0 : Option (Grid 12) := box25292_14_gram4_run0Rows.map Grid.ofRows
private theorem box25292_14_gram4_run0_eq : (box25292_14_gram2_right.bind (run row25292Orientation.signs 4 0xb190914091309340)) = box25292_14_gram4_run0 := by decide +kernel

private theorem box25292_14_gram4_run : box25292_14_gram2_right.bind (run row25292Orientation.signs 4 0xb190914091309340) = box25292_14_gram4_run0 :=
  box25292_14_gram4_run0_eq

private def box25292_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_14_gram4_run0 0 0 2 4 (-106034610685390) false).map Grid.toRows)
private def box25292_14_gram4_left : Option (Grid 12) := box25292_14_gram4_leftRows.map Grid.ofRows
private theorem box25292_14_gram4_left_eq : splitChild? row25292Orientation.signs box25292_14_gram4_run0 0 0 2 4 (-106034610685390) false = box25292_14_gram4_left := by decide +kernel

private def box25292_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_14_gram4_run0 0 0 2 4 (-106034610685390) true).map Grid.toRows)
private def box25292_14_gram4_right : Option (Grid 12) := box25292_14_gram4_rightRows.map Grid.ofRows
private theorem box25292_14_gram4_right_eq : splitChild? row25292Orientation.signs box25292_14_gram4_run0 0 0 2 4 (-106034610685390) true = box25292_14_gram4_right := by decide +kernel

private def box25292_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_14_gram4_left.bind (run row25292Orientation.signs 32 0x21b7b195b5619140b195b6946174b69290729642976492649642b5717621652196404276657461742174607492645293b1727541923176219740964042765294b27461742174607474629642764271427042742192403240))).map Grid.toRows)
private def box25292_14_gram5_run0 : Option (Grid 12) := box25292_14_gram5_run0Rows.map Grid.ofRows
private theorem box25292_14_gram5_run0_eq : (box25292_14_gram4_left.bind (run row25292Orientation.signs 32 0x21b7b195b5619140b195b6946174b69290729642976492649642b5717621652196404276657461742174607492645293b1727541923176219740964042765294b27461742174607474629642764271427042742192403240)) = box25292_14_gram5_run0 := by decide +kernel

private def box25292_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_14_gram5_run0.bind (run row25292Orientation.signs 12 0x21b7b195b5619140b195b6946174b6929072964297649264))).map Grid.toRows)
private def box25292_14_gram5_run32 : Option (Grid 12) := box25292_14_gram5_run32Rows.map Grid.ofRows
private theorem box25292_14_gram5_run32_eq : (box25292_14_gram5_run0.bind (run row25292Orientation.signs 12 0x21b7b195b5619140b195b6946174b6929072964297649264)) = box25292_14_gram5_run32 := by decide +kernel

private theorem box25292_14_gram5_run : box25292_14_gram4_left.bind (run row25292Orientation.signs 44 0x21b7b195b5619140b195b6946174b69290729642976492649642b5717621652196404276657461742174607492645293b1727541923176219740964042765294b27461742174607474629642764271427042742192403240) = box25292_14_gram5_run32 :=
  run_from_eq row25292Orientation.signs 32 12 0x21b7b195b5619140b195b6946174b69290729642976492649642b5717621652196404276657461742174607492645293b1727541923176219740964042765294b27461742174607474629642764271427042742192403240 box25292_14_gram5_run0_eq (box25292_14_gram5_run32_eq)

def box25292_14_gram5 : Tree 12 := .close 44 0x21b7b195b5619140b195b6946174b69290729642976492649642b5717621652196404276657461742174607492645293b1727541923176219740964042765294b27461742174607474629642764271427042742192403240
private theorem box25292_14_gram5_checked : box25292_14_gram5.checkToFrom row25292Orientation.signs (fun _ => false) box25292_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box25292_14_gram5_run (by decide +kernel)

private def box25292_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_14_gram4_right.bind (run row25292Orientation.signs 17 0x93409320321090829840824021309820842032109864804284329241823132402140))).map Grid.toRows)
private def box25292_14_gram6_run0 : Option (Grid 12) := box25292_14_gram6_run0Rows.map Grid.ofRows
private theorem box25292_14_gram6_run0_eq : (box25292_14_gram4_right.bind (run row25292Orientation.signs 17 0x93409320321090829840824021309820842032109864804284329241823132402140)) = box25292_14_gram6_run0 := by decide +kernel

private theorem box25292_14_gram6_run : box25292_14_gram4_right.bind (run row25292Orientation.signs 17 0x93409320321090829840824021309820842032109864804284329241823132402140) = box25292_14_gram6_run0 :=
  box25292_14_gram6_run0_eq

def box25292_14_gram6 : Tree 12 := .close 17 0x93409320321090829840824021309820842032109864804284329241823132402140
private theorem box25292_14_gram6_checked : box25292_14_gram6.checkToFrom row25292Orientation.signs (fun _ => false) box25292_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box25292_14_gram6_run (by decide +kernel)

def box25292_14_gram4 : Tree 12 := .split 4 0xb190914091309340 2 4 (-106034610685390) box25292_14_gram5 box25292_14_gram6
private theorem box25292_14_gram4_checked : box25292_14_gram4.checkToFrom row25292Orientation.signs (fun _ => false) box25292_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box25292_14_gram4_run box25292_14_gram4_left_eq box25292_14_gram4_right_eq box25292_14_gram5_checked box25292_14_gram6_checked

def box25292_14_gram2 : Tree 12 := .split 6 0xb07282712130b27492403240 0 9 (-89863710010518) box25292_14_gram3 box25292_14_gram4
private theorem box25292_14_gram2_checked : box25292_14_gram2.checkToFrom row25292Orientation.signs (fun _ => false) box25292_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box25292_14_gram2_run box25292_14_gram2_left_eq box25292_14_gram2_right_eq box25292_14_gram3_checked box25292_14_gram4_checked

private def box25292_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_14_gram1_right.bind (run row25292Orientation.signs 7 0x4032328132414280824021408420))).map Grid.toRows)
private def box25292_14_gram7_run0 : Option (Grid 12) := box25292_14_gram7_run0Rows.map Grid.ofRows
private theorem box25292_14_gram7_run0_eq : (box25292_14_gram1_right.bind (run row25292Orientation.signs 7 0x4032328132414280824021408420)) = box25292_14_gram7_run0 := by decide +kernel

private theorem box25292_14_gram7_run : box25292_14_gram1_right.bind (run row25292Orientation.signs 7 0x4032328132414280824021408420) = box25292_14_gram7_run0 :=
  box25292_14_gram7_run0_eq

def box25292_14_gram7 : Tree 12 := .close 7 0x4032328132414280824021408420
private theorem box25292_14_gram7_checked : box25292_14_gram7.checkToFrom row25292Orientation.signs (fun _ => false) box25292_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box25292_14_gram7_run (by decide +kernel)

def box25292_14_gram1 : Tree 12 := .split 23 0x42313210827121303210327121303210327121303210327121303210327121303210986432715490964021303210 2 4 (-83411589052249) box25292_14_gram2 box25292_14_gram7
private theorem box25292_14_gram1_checked : box25292_14_gram1.checkToFrom row25292Orientation.signs (fun _ => false) box25292_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box25292_14_gram1_run box25292_14_gram1_left_eq box25292_14_gram1_right_eq box25292_14_gram2_checked box25292_14_gram7_checked

private def box25292_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_14_gram0_right.bind (run row25292Orientation.signs 23 0x42313210827121303210327121303210327121303210327121303210327121303210327190419180984021303210))).map Grid.toRows)
private def box25292_14_gram8_run0 : Option (Grid 12) := box25292_14_gram8_run0Rows.map Grid.ofRows
private theorem box25292_14_gram8_run0_eq : (box25292_14_gram0_right.bind (run row25292Orientation.signs 23 0x42313210827121303210327121303210327121303210327121303210327121303210327190419180984021303210)) = box25292_14_gram8_run0 := by decide +kernel

private theorem box25292_14_gram8_run : box25292_14_gram0_right.bind (run row25292Orientation.signs 23 0x42313210827121303210327121303210327121303210327121303210327121303210327190419180984021303210) = box25292_14_gram8_run0 :=
  box25292_14_gram8_run0_eq

private def box25292_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_14_gram8_run0 0 0 2 4 (-83411589052249) false).map Grid.toRows)
private def box25292_14_gram8_left : Option (Grid 12) := box25292_14_gram8_leftRows.map Grid.ofRows
private theorem box25292_14_gram8_left_eq : splitChild? row25292Orientation.signs box25292_14_gram8_run0 0 0 2 4 (-83411589052249) false = box25292_14_gram8_left := by decide +kernel

private def box25292_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_14_gram8_run0 0 0 2 4 (-83411589052249) true).map Grid.toRows)
private def box25292_14_gram8_right : Option (Grid 12) := box25292_14_gram8_rightRows.map Grid.ofRows
private theorem box25292_14_gram8_right_eq : splitChild? row25292Orientation.signs box25292_14_gram8_run0 0 0 2 4 (-83411589052249) true = box25292_14_gram8_right := by decide +kernel

private def box25292_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_14_gram8_left.bind (run row25292Orientation.signs 1 0xb274))).map Grid.toRows)
private def box25292_14_gram9_run0 : Option (Grid 12) := box25292_14_gram9_run0Rows.map Grid.ofRows
private theorem box25292_14_gram9_run0_eq : (box25292_14_gram8_left.bind (run row25292Orientation.signs 1 0xb274)) = box25292_14_gram9_run0 := by decide +kernel

private theorem box25292_14_gram9_run : box25292_14_gram8_left.bind (run row25292Orientation.signs 1 0xb274) = box25292_14_gram9_run0 :=
  box25292_14_gram9_run0_eq

private def box25292_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_14_gram9_run0 0 0 0 9 (-6019170359963) false).map Grid.toRows)
private def box25292_14_gram9_left : Option (Grid 12) := box25292_14_gram9_leftRows.map Grid.ofRows
private theorem box25292_14_gram9_left_eq : splitChild? row25292Orientation.signs box25292_14_gram9_run0 0 0 0 9 (-6019170359963) false = box25292_14_gram9_left := by decide +kernel

private def box25292_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_14_gram9_run0 0 0 0 9 (-6019170359963) true).map Grid.toRows)
private def box25292_14_gram9_right : Option (Grid 12) := box25292_14_gram9_rightRows.map Grid.ofRows
private theorem box25292_14_gram9_right_eq : splitChild? row25292Orientation.signs box25292_14_gram9_run0 0 0 0 9 (-6019170359963) true = box25292_14_gram9_right := by decide +kernel

private def box25292_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_14_gram9_left.bind (run row25292Orientation.signs 7 0x50415490504150935491b1909140))).map Grid.toRows)
private def box25292_14_gram10_run0 : Option (Grid 12) := box25292_14_gram10_run0Rows.map Grid.ofRows
private theorem box25292_14_gram10_run0_eq : (box25292_14_gram9_left.bind (run row25292Orientation.signs 7 0x50415490504150935491b1909140)) = box25292_14_gram10_run0 := by decide +kernel

private theorem box25292_14_gram10_run : box25292_14_gram9_left.bind (run row25292Orientation.signs 7 0x50415490504150935491b1909140) = box25292_14_gram10_run0 :=
  box25292_14_gram10_run0_eq

private def box25292_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_14_gram10_run0 0 0 2 4 (-106034610685390) false).map Grid.toRows)
private def box25292_14_gram10_left : Option (Grid 12) := box25292_14_gram10_leftRows.map Grid.ofRows
private theorem box25292_14_gram10_left_eq : splitChild? row25292Orientation.signs box25292_14_gram10_run0 0 0 2 4 (-106034610685390) false = box25292_14_gram10_left := by decide +kernel

private def box25292_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_14_gram10_run0 0 0 2 4 (-106034610685390) true).map Grid.toRows)
private def box25292_14_gram10_right : Option (Grid 12) := box25292_14_gram10_rightRows.map Grid.ofRows
private theorem box25292_14_gram10_right_eq : splitChild? row25292Orientation.signs box25292_14_gram10_run0 0 0 2 4 (-106034610685390) true = box25292_14_gram10_right := by decide +kernel

private def box25292_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_14_gram10_left.bind (run row25292Orientation.signs 27 0xb741b490b176b195b074b541b0417621b490b540b176b194b6746174b0747621b490b4976174b07297417621b2742174746271427042))).map Grid.toRows)
private def box25292_14_gram11_run0 : Option (Grid 12) := box25292_14_gram11_run0Rows.map Grid.ofRows
private theorem box25292_14_gram11_run0_eq : (box25292_14_gram10_left.bind (run row25292Orientation.signs 27 0xb741b490b176b195b074b541b0417621b490b540b176b194b6746174b0747621b490b4976174b07297417621b2742174746271427042)) = box25292_14_gram11_run0 := by decide +kernel

private theorem box25292_14_gram11_run : box25292_14_gram10_left.bind (run row25292Orientation.signs 27 0xb741b490b176b195b074b541b0417621b490b540b176b194b6746174b0747621b490b4976174b07297417621b2742174746271427042) = box25292_14_gram11_run0 :=
  box25292_14_gram11_run0_eq

def box25292_14_gram11 : Tree 12 := .close 27 0xb741b490b176b195b074b541b0417621b490b540b176b194b6746174b0747621b490b4976174b07297417621b2742174746271427042
private theorem box25292_14_gram11_checked : box25292_14_gram11.checkToFrom row25292Orientation.signs (fun _ => false) box25292_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box25292_14_gram11_run (by decide +kernel)

private def box25292_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_14_gram10_right.bind (run row25292Orientation.signs 32 0xb176b195b674b5417621b490b540b176b194b6746174b07474837183b04187217621b49021303210b497b1a5a185b6946174978374837183b172b072813270328721762198409740964021308420321061746042813270328240213032106074748385438042843282318721762132402140))).map Grid.toRows)
private def box25292_14_gram12_run0 : Option (Grid 12) := box25292_14_gram12_run0Rows.map Grid.ofRows
private theorem box25292_14_gram12_run0_eq : (box25292_14_gram10_right.bind (run row25292Orientation.signs 32 0xb176b195b674b5417621b490b540b176b194b6746174b07474837183b04187217621b49021303210b497b1a5a185b6946174978374837183b172b072813270328721762198409740964021308420321061746042813270328240213032106074748385438042843282318721762132402140)) = box25292_14_gram12_run0 := by decide +kernel

private def box25292_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_14_gram12_run0.bind (run row25292Orientation.signs 25 0xb176b195b674b5417621b490b540b176b194b6746174b07474837183b04187217621b49021303210b497b1a5a185b6946174))).map Grid.toRows)
private def box25292_14_gram12_run32 : Option (Grid 12) := box25292_14_gram12_run32Rows.map Grid.ofRows
private theorem box25292_14_gram12_run32_eq : (box25292_14_gram12_run0.bind (run row25292Orientation.signs 25 0xb176b195b674b5417621b490b540b176b194b6746174b07474837183b04187217621b49021303210b497b1a5a185b6946174)) = box25292_14_gram12_run32 := by decide +kernel

private theorem box25292_14_gram12_run : box25292_14_gram10_right.bind (run row25292Orientation.signs 57 0xb176b195b674b5417621b490b540b176b194b6746174b07474837183b04187217621b49021303210b497b1a5a185b6946174978374837183b172b072813270328721762198409740964021308420321061746042813270328240213032106074748385438042843282318721762132402140) = box25292_14_gram12_run32 :=
  run_from_eq row25292Orientation.signs 32 25 0xb176b195b674b5417621b490b540b176b194b6746174b07474837183b04187217621b49021303210b497b1a5a185b6946174978374837183b172b072813270328721762198409740964021308420321061746042813270328240213032106074748385438042843282318721762132402140 box25292_14_gram12_run0_eq (box25292_14_gram12_run32_eq)

def box25292_14_gram12 : Tree 12 := .close 57 0xb176b195b674b5417621b490b540b176b194b6746174b07474837183b04187217621b49021303210b497b1a5a185b6946174978374837183b172b072813270328721762198409740964021308420321061746042813270328240213032106074748385438042843282318721762132402140
private theorem box25292_14_gram12_checked : box25292_14_gram12.checkToFrom row25292Orientation.signs (fun _ => false) box25292_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box25292_14_gram12_run (by decide +kernel)

def box25292_14_gram10 : Tree 12 := .split 7 0x50415490504150935491b1909140 2 4 (-106034610685390) box25292_14_gram11 box25292_14_gram12
private theorem box25292_14_gram10_checked : box25292_14_gram10.checkToFrom row25292Orientation.signs (fun _ => false) box25292_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box25292_14_gram10_run box25292_14_gram10_left_eq box25292_14_gram10_right_eq box25292_14_gram11_checked box25292_14_gram12_checked

private def box25292_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_14_gram9_right.bind (run row25292Orientation.signs 11 0x5274a051754150415210549350935491b19093409140))).map Grid.toRows)
private def box25292_14_gram13_run0 : Option (Grid 12) := box25292_14_gram13_run0Rows.map Grid.ofRows
private theorem box25292_14_gram13_run0_eq : (box25292_14_gram9_right.bind (run row25292Orientation.signs 11 0x5274a051754150415210549350935491b19093409140)) = box25292_14_gram13_run0 := by decide +kernel

private theorem box25292_14_gram13_run : box25292_14_gram9_right.bind (run row25292Orientation.signs 11 0x5274a051754150415210549350935491b19093409140) = box25292_14_gram13_run0 :=
  box25292_14_gram13_run0_eq

private def box25292_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_14_gram13_run0 0 0 2 4 (-106034610685390) false).map Grid.toRows)
private def box25292_14_gram13_left : Option (Grid 12) := box25292_14_gram13_leftRows.map Grid.ofRows
private theorem box25292_14_gram13_left_eq : splitChild? row25292Orientation.signs box25292_14_gram13_run0 0 0 2 4 (-106034610685390) false = box25292_14_gram13_left := by decide +kernel

private def box25292_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_14_gram13_run0 0 0 2 4 (-106034610685390) true).map Grid.toRows)
private def box25292_14_gram13_right : Option (Grid 12) := box25292_14_gram13_rightRows.map Grid.ofRows
private theorem box25292_14_gram13_right_eq : splitChild? row25292Orientation.signs box25292_14_gram13_run0 0 0 2 4 (-106034610685390) true = box25292_14_gram13_right := by decide +kernel

private def box25292_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_14_gram13_left.bind (run row25292Orientation.signs 24 0x52815271826185ba75b997b461747621b890b4909840b5402174b074b490b497b07297417541b2745274746271427042))).map Grid.toRows)
private def box25292_14_gram14_run0 : Option (Grid 12) := box25292_14_gram14_run0Rows.map Grid.ofRows
private theorem box25292_14_gram14_run0_eq : (box25292_14_gram13_left.bind (run row25292Orientation.signs 24 0x52815271826185ba75b997b461747621b890b4909840b5402174b074b490b497b07297417541b2745274746271427042)) = box25292_14_gram14_run0 := by decide +kernel

private theorem box25292_14_gram14_run : box25292_14_gram13_left.bind (run row25292Orientation.signs 24 0x52815271826185ba75b997b461747621b890b4909840b5402174b074b490b497b07297417541b2745274746271427042) = box25292_14_gram14_run0 :=
  box25292_14_gram14_run0_eq

def box25292_14_gram14 : Tree 12 := .close 24 0x52815271826185ba75b997b461747621b890b4909840b5402174b074b490b497b07297417541b2745274746271427042
private theorem box25292_14_gram14_checked : box25292_14_gram14.checkToFrom row25292Orientation.signs (fun _ => false) box25292_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box25292_14_gram14_run (by decide +kernel)

private def box25292_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_14_gram13_right.bind (run row25292Orientation.signs 32 0xb0a8b074748380737032a0818721b890b4903210a195b0747483718380738132b0418721b490a980984021303210b497b1a5a1859783748371838073b172b07281327032a081872185219840213084203210a1858132524185218240523021303210804284328132823132402140))).map Grid.toRows)
private def box25292_14_gram15_run0 : Option (Grid 12) := box25292_14_gram15_run0Rows.map Grid.ofRows
private theorem box25292_14_gram15_run0_eq : (box25292_14_gram13_right.bind (run row25292Orientation.signs 32 0xb0a8b074748380737032a0818721b890b4903210a195b0747483718380738132b0418721b490a980984021303210b497b1a5a1859783748371838073b172b07281327032a081872185219840213084203210a1858132524185218240523021303210804284328132823132402140)) = box25292_14_gram15_run0 := by decide +kernel

private def box25292_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_14_gram15_run0.bind (run row25292Orientation.signs 23 0xb0a8b074748380737032a0818721b890b4903210a195b0747483718380738132b0418721b490a980984021303210))).map Grid.toRows)
private def box25292_14_gram15_run32 : Option (Grid 12) := box25292_14_gram15_run32Rows.map Grid.ofRows
private theorem box25292_14_gram15_run32_eq : (box25292_14_gram15_run0.bind (run row25292Orientation.signs 23 0xb0a8b074748380737032a0818721b890b4903210a195b0747483718380738132b0418721b490a980984021303210)) = box25292_14_gram15_run32 := by decide +kernel

private theorem box25292_14_gram15_run : box25292_14_gram13_right.bind (run row25292Orientation.signs 55 0xb0a8b074748380737032a0818721b890b4903210a195b0747483718380738132b0418721b490a980984021303210b497b1a5a1859783748371838073b172b07281327032a081872185219840213084203210a1858132524185218240523021303210804284328132823132402140) = box25292_14_gram15_run32 :=
  run_from_eq row25292Orientation.signs 32 23 0xb0a8b074748380737032a0818721b890b4903210a195b0747483718380738132b0418721b490a980984021303210b497b1a5a1859783748371838073b172b07281327032a081872185219840213084203210a1858132524185218240523021303210804284328132823132402140 box25292_14_gram15_run0_eq (box25292_14_gram15_run32_eq)

def box25292_14_gram15 : Tree 12 := .close 55 0xb0a8b074748380737032a0818721b890b4903210a195b0747483718380738132b0418721b490a980984021303210b497b1a5a1859783748371838073b172b07281327032a081872185219840213084203210a1858132524185218240523021303210804284328132823132402140
private theorem box25292_14_gram15_checked : box25292_14_gram15.checkToFrom row25292Orientation.signs (fun _ => false) box25292_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box25292_14_gram15_run (by decide +kernel)

def box25292_14_gram13 : Tree 12 := .split 11 0x5274a051754150415210549350935491b19093409140 2 4 (-106034610685390) box25292_14_gram14 box25292_14_gram15
private theorem box25292_14_gram13_checked : box25292_14_gram13.checkToFrom row25292Orientation.signs (fun _ => false) box25292_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box25292_14_gram13_run box25292_14_gram13_left_eq box25292_14_gram13_right_eq box25292_14_gram14_checked box25292_14_gram15_checked

def box25292_14_gram9 : Tree 12 := .split 1 0xb274 0 9 (-6019170359963) box25292_14_gram10 box25292_14_gram13
private theorem box25292_14_gram9_checked : box25292_14_gram9.checkToFrom row25292Orientation.signs (fun _ => false) box25292_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box25292_14_gram9_run box25292_14_gram9_left_eq box25292_14_gram9_right_eq box25292_14_gram10_checked box25292_14_gram13_checked

private def box25292_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_14_gram8_right.bind (run row25292Orientation.signs 7 0x4032328132414280824021408420))).map Grid.toRows)
private def box25292_14_gram16_run0 : Option (Grid 12) := box25292_14_gram16_run0Rows.map Grid.ofRows
private theorem box25292_14_gram16_run0_eq : (box25292_14_gram8_right.bind (run row25292Orientation.signs 7 0x4032328132414280824021408420)) = box25292_14_gram16_run0 := by decide +kernel

private theorem box25292_14_gram16_run : box25292_14_gram8_right.bind (run row25292Orientation.signs 7 0x4032328132414280824021408420) = box25292_14_gram16_run0 :=
  box25292_14_gram16_run0_eq

def box25292_14_gram16 : Tree 12 := .close 7 0x4032328132414280824021408420
private theorem box25292_14_gram16_checked : box25292_14_gram16.checkToFrom row25292Orientation.signs (fun _ => false) box25292_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box25292_14_gram16_run (by decide +kernel)

def box25292_14_gram8 : Tree 12 := .split 23 0x42313210827121303210327121303210327121303210327121303210327121303210327190419180984021303210 2 4 (-83411589052249) box25292_14_gram9 box25292_14_gram16
private theorem box25292_14_gram8_checked : box25292_14_gram8.checkToFrom row25292Orientation.signs (fun _ => false) box25292_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box25292_14_gram8_run box25292_14_gram8_left_eq box25292_14_gram8_right_eq box25292_14_gram9_checked box25292_14_gram16_checked

def box25292_14_gram0 : Tree 12 := .split 10 0x4276807398539153905390437681327187617531 0 9 (-47729826215122) box25292_14_gram1 box25292_14_gram8
private theorem box25292_14_gram0_checked : box25292_14_gram0.checkToFrom row25292Orientation.signs (fun _ => false) box25292_14_start = true :=
  Tree.checkToFrom_split_eq box25292_14_gram0_run box25292_14_gram0_left_eq box25292_14_gram0_right_eq box25292_14_gram1_checked box25292_14_gram8_checked

def box25292_14 : CoherenceTree 12 := .box box25292_14_gram0

theorem box25292_14_checked : box25292_14.withAngles row25292Pattern row25292Orientation.signs row25292Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25292Pattern) (s := row25292Orientation.signs) (cuts := row25292Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box25292_14_gram0)
    box25292_14_start_eq box25292_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
