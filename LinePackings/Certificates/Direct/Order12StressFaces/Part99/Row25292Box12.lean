module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25292 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25292_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25292Pattern row25292Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box25292_12_start : Option (Grid 12) := box25292_12_startRows.map Grid.ofRows
private theorem box25292_12_start_eq : (some (angleStart row25292Pattern row25292Cuts (208221114021707, 208590549928640))) = box25292_12_start := by decide +kernel

private def box25292_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_12_start.bind (run row25292Orientation.signs 6 0x807390539043876176317531))).map Grid.toRows)
private def box25292_12_gram0_run0 : Option (Grid 12) := box25292_12_gram0_run0Rows.map Grid.ofRows
private theorem box25292_12_gram0_run0_eq : (box25292_12_start.bind (run row25292Orientation.signs 6 0x807390539043876176317531)) = box25292_12_gram0_run0 := by decide +kernel

private theorem box25292_12_gram0_run : box25292_12_start.bind (run row25292Orientation.signs 6 0x807390539043876176317531) = box25292_12_gram0_run0 :=
  box25292_12_gram0_run0_eq

private def box25292_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_12_gram0_run0 0 0 0 9 (-50137856461058) false).map Grid.toRows)
private def box25292_12_gram0_left : Option (Grid 12) := box25292_12_gram0_leftRows.map Grid.ofRows
private theorem box25292_12_gram0_left_eq : splitChild? row25292Orientation.signs box25292_12_gram0_run0 0 0 0 9 (-50137856461058) false = box25292_12_gram0_left := by decide +kernel

private def box25292_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_12_gram0_run0 0 0 0 9 (-50137856461058) true).map Grid.toRows)
private def box25292_12_gram0_right : Option (Grid 12) := box25292_12_gram0_rightRows.map Grid.ofRows
private theorem box25292_12_gram0_right_eq : splitChild? row25292Orientation.signs box25292_12_gram0_run0 0 0 0 9 (-50137856461058) true = box25292_12_gram0_right := by decide +kernel

private def box25292_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_12_gram0_left.bind (run row25292Orientation.signs 19 0x8261423121303210327121303210327121303210327121303210986432715490964021303210))).map Grid.toRows)
private def box25292_12_gram1_run0 : Option (Grid 12) := box25292_12_gram1_run0Rows.map Grid.ofRows
private theorem box25292_12_gram1_run0_eq : (box25292_12_gram0_left.bind (run row25292Orientation.signs 19 0x8261423121303210327121303210327121303210327121303210986432715490964021303210)) = box25292_12_gram1_run0 := by decide +kernel

private theorem box25292_12_gram1_run : box25292_12_gram0_left.bind (run row25292Orientation.signs 19 0x8261423121303210327121303210327121303210327121303210986432715490964021303210) = box25292_12_gram1_run0 :=
  box25292_12_gram1_run0_eq

private def box25292_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_12_gram1_run0 0 0 2 4 (-85469332103921) false).map Grid.toRows)
private def box25292_12_gram1_left : Option (Grid 12) := box25292_12_gram1_leftRows.map Grid.ofRows
private theorem box25292_12_gram1_left_eq : splitChild? row25292Orientation.signs box25292_12_gram1_run0 0 0 2 4 (-85469332103921) false = box25292_12_gram1_left := by decide +kernel

private def box25292_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_12_gram1_run0 0 0 2 4 (-85469332103921) true).map Grid.toRows)
private def box25292_12_gram1_right : Option (Grid 12) := box25292_12_gram1_rightRows.map Grid.ofRows
private theorem box25292_12_gram1_right_eq : splitChild? row25292Orientation.signs box25292_12_gram1_run0 0 0 2 4 (-85469332103921) true = box25292_12_gram1_right := by decide +kernel

private def box25292_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_12_gram1_left.bind (run row25292Orientation.signs 6 0xb07276212130b27492643240))).map Grid.toRows)
private def box25292_12_gram2_run0 : Option (Grid 12) := box25292_12_gram2_run0Rows.map Grid.ofRows
private theorem box25292_12_gram2_run0_eq : (box25292_12_gram1_left.bind (run row25292Orientation.signs 6 0xb07276212130b27492643240)) = box25292_12_gram2_run0 := by decide +kernel

private theorem box25292_12_gram2_run : box25292_12_gram1_left.bind (run row25292Orientation.signs 6 0xb07276212130b27492643240) = box25292_12_gram2_run0 :=
  box25292_12_gram2_run0_eq

private def box25292_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_12_gram2_run0 0 0 0 9 (-92436915152713) false).map Grid.toRows)
private def box25292_12_gram2_left : Option (Grid 12) := box25292_12_gram2_leftRows.map Grid.ofRows
private theorem box25292_12_gram2_left_eq : splitChild? row25292Orientation.signs box25292_12_gram2_run0 0 0 0 9 (-92436915152713) false = box25292_12_gram2_left := by decide +kernel

private def box25292_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_12_gram2_run0 0 0 0 9 (-92436915152713) true).map Grid.toRows)
private def box25292_12_gram2_right : Option (Grid 12) := box25292_12_gram2_rightRows.map Grid.ofRows
private theorem box25292_12_gram2_right_eq : splitChild? row25292Orientation.signs box25292_12_gram2_run0 0 0 0 9 (-92436915152713) true = box25292_12_gram2_right := by decide +kernel

private def box25292_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_12_gram2_left.bind (run row25292Orientation.signs 11 0x90729271972071949783709297619280924091409830))).map Grid.toRows)
private def box25292_12_gram3_run0 : Option (Grid 12) := box25292_12_gram3_run0Rows.map Grid.ofRows
private theorem box25292_12_gram3_run0_eq : (box25292_12_gram2_left.bind (run row25292Orientation.signs 11 0x90729271972071949783709297619280924091409830)) = box25292_12_gram3_run0 := by decide +kernel

private theorem box25292_12_gram3_run : box25292_12_gram2_left.bind (run row25292Orientation.signs 11 0x90729271972071949783709297619280924091409830) = box25292_12_gram3_run0 :=
  box25292_12_gram3_run0_eq

def box25292_12_gram3 : Tree 12 := .close 11 0x90729271972071949783709297619280924091409830
private theorem box25292_12_gram3_checked : box25292_12_gram3.checkToFrom row25292Orientation.signs (fun _ => false) box25292_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box25292_12_gram3_run (by decide +kernel)

private def box25292_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_12_gram2_right.bind (run row25292Orientation.signs 5 0x4276b190914091309340))).map Grid.toRows)
private def box25292_12_gram4_run0 : Option (Grid 12) := box25292_12_gram4_run0Rows.map Grid.ofRows
private theorem box25292_12_gram4_run0_eq : (box25292_12_gram2_right.bind (run row25292Orientation.signs 5 0x4276b190914091309340)) = box25292_12_gram4_run0 := by decide +kernel

private theorem box25292_12_gram4_run : box25292_12_gram2_right.bind (run row25292Orientation.signs 5 0x4276b190914091309340) = box25292_12_gram4_run0 :=
  box25292_12_gram4_run0_eq

private def box25292_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_12_gram4_run0 0 0 2 4 (-107294875326050) false).map Grid.toRows)
private def box25292_12_gram4_left : Option (Grid 12) := box25292_12_gram4_leftRows.map Grid.ofRows
private theorem box25292_12_gram4_left_eq : splitChild? row25292Orientation.signs box25292_12_gram4_run0 0 0 2 4 (-107294875326050) false = box25292_12_gram4_left := by decide +kernel

private def box25292_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_12_gram4_run0 0 0 2 4 (-107294875326050) true).map Grid.toRows)
private def box25292_12_gram4_right : Option (Grid 12) := box25292_12_gram4_rightRows.map Grid.ofRows
private theorem box25292_12_gram4_right_eq : splitChild? row25292Orientation.signs box25292_12_gram4_run0 0 0 2 4 (-107294875326050) true = box25292_12_gram4_right := by decide +kernel

private def box25292_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_12_gram4_left.bind (run row25292Orientation.signs 32 0x60416031632161b721b7b195b6946194b69296429142b561762165219640914021404276b195b6946174607492645293b69290629642b5717621964042766574617460749264b172964275419231762196405294b274617421746074746276427142704274213240))).map Grid.toRows)
private def box25292_12_gram5_run0 : Option (Grid 12) := box25292_12_gram5_run0Rows.map Grid.ofRows
private theorem box25292_12_gram5_run0_eq : (box25292_12_gram4_left.bind (run row25292Orientation.signs 32 0x60416031632161b721b7b195b6946194b69296429142b561762165219640914021404276b195b6946174607492645293b69290629642b5717621964042766574617460749264b172964275419231762196405294b274617421746074746276427142704274213240)) = box25292_12_gram5_run0 := by decide +kernel

private def box25292_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_12_gram5_run0.bind (run row25292Orientation.signs 20 0x60416031632161b721b7b195b6946194b69296429142b561762165219640914021404276b195b694))).map Grid.toRows)
private def box25292_12_gram5_run32 : Option (Grid 12) := box25292_12_gram5_run32Rows.map Grid.ofRows
private theorem box25292_12_gram5_run32_eq : (box25292_12_gram5_run0.bind (run row25292Orientation.signs 20 0x60416031632161b721b7b195b6946194b69296429142b561762165219640914021404276b195b694)) = box25292_12_gram5_run32 := by decide +kernel

private theorem box25292_12_gram5_run : box25292_12_gram4_left.bind (run row25292Orientation.signs 52 0x60416031632161b721b7b195b6946194b69296429142b561762165219640914021404276b195b6946174607492645293b69290629642b5717621964042766574617460749264b172964275419231762196405294b274617421746074746276427142704274213240) = box25292_12_gram5_run32 :=
  run_from_eq row25292Orientation.signs 32 20 0x60416031632161b721b7b195b6946194b69296429142b561762165219640914021404276b195b6946174607492645293b69290629642b5717621964042766574617460749264b172964275419231762196405294b274617421746074746276427142704274213240 box25292_12_gram5_run0_eq (box25292_12_gram5_run32_eq)

def box25292_12_gram5 : Tree 12 := .close 52 0x60416031632161b721b7b195b6946194b69296429142b561762165219640914021404276b195b6946174607492645293b69290629642b5717621964042766574617460749264b172964275419231762196405294b274617421746074746276427142704274213240
private theorem box25292_12_gram5_checked : box25292_12_gram5.checkToFrom row25292Orientation.signs (fun _ => false) box25292_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box25292_12_gram5_run (by decide +kernel)

private def box25292_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_12_gram4_right.bind (run row25292Orientation.signs 15 0x932090329341928098408240842032109142804292318231324021408420))).map Grid.toRows)
private def box25292_12_gram6_run0 : Option (Grid 12) := box25292_12_gram6_run0Rows.map Grid.ofRows
private theorem box25292_12_gram6_run0_eq : (box25292_12_gram4_right.bind (run row25292Orientation.signs 15 0x932090329341928098408240842032109142804292318231324021408420)) = box25292_12_gram6_run0 := by decide +kernel

private theorem box25292_12_gram6_run : box25292_12_gram4_right.bind (run row25292Orientation.signs 15 0x932090329341928098408240842032109142804292318231324021408420) = box25292_12_gram6_run0 :=
  box25292_12_gram6_run0_eq

def box25292_12_gram6 : Tree 12 := .close 15 0x932090329341928098408240842032109142804292318231324021408420
private theorem box25292_12_gram6_checked : box25292_12_gram6.checkToFrom row25292Orientation.signs (fun _ => false) box25292_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box25292_12_gram6_run (by decide +kernel)

def box25292_12_gram4 : Tree 12 := .split 5 0x4276b190914091309340 2 4 (-107294875326050) box25292_12_gram5 box25292_12_gram6
private theorem box25292_12_gram4_checked : box25292_12_gram4.checkToFrom row25292Orientation.signs (fun _ => false) box25292_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box25292_12_gram4_run box25292_12_gram4_left_eq box25292_12_gram4_right_eq box25292_12_gram5_checked box25292_12_gram6_checked

def box25292_12_gram2 : Tree 12 := .split 6 0xb07276212130b27492643240 0 9 (-92436915152713) box25292_12_gram3 box25292_12_gram4
private theorem box25292_12_gram2_checked : box25292_12_gram2.checkToFrom row25292Orientation.signs (fun _ => false) box25292_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box25292_12_gram2_run box25292_12_gram2_left_eq box25292_12_gram2_right_eq box25292_12_gram3_checked box25292_12_gram4_checked

private def box25292_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_12_gram1_right.bind (run row25292Orientation.signs 4 0x8261824021408420))).map Grid.toRows)
private def box25292_12_gram7_run0 : Option (Grid 12) := box25292_12_gram7_run0Rows.map Grid.ofRows
private theorem box25292_12_gram7_run0_eq : (box25292_12_gram1_right.bind (run row25292Orientation.signs 4 0x8261824021408420)) = box25292_12_gram7_run0 := by decide +kernel

private theorem box25292_12_gram7_run : box25292_12_gram1_right.bind (run row25292Orientation.signs 4 0x8261824021408420) = box25292_12_gram7_run0 :=
  box25292_12_gram7_run0_eq

def box25292_12_gram7 : Tree 12 := .close 4 0x8261824021408420
private theorem box25292_12_gram7_checked : box25292_12_gram7.checkToFrom row25292Orientation.signs (fun _ => false) box25292_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box25292_12_gram7_run (by decide +kernel)

def box25292_12_gram1 : Tree 12 := .split 19 0x8261423121303210327121303210327121303210327121303210986432715490964021303210 2 4 (-85469332103921) box25292_12_gram2 box25292_12_gram7
private theorem box25292_12_gram1_checked : box25292_12_gram1.checkToFrom row25292Orientation.signs (fun _ => false) box25292_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box25292_12_gram1_run box25292_12_gram1_left_eq box25292_12_gram1_right_eq box25292_12_gram2_checked box25292_12_gram7_checked

private def box25292_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_12_gram0_right.bind (run row25292Orientation.signs 17 0x82614231213032103271213032103271213032103271213032103271913021303210))).map Grid.toRows)
private def box25292_12_gram8_run0 : Option (Grid 12) := box25292_12_gram8_run0Rows.map Grid.ofRows
private theorem box25292_12_gram8_run0_eq : (box25292_12_gram0_right.bind (run row25292Orientation.signs 17 0x82614231213032103271213032103271213032103271213032103271913021303210)) = box25292_12_gram8_run0 := by decide +kernel

private theorem box25292_12_gram8_run : box25292_12_gram0_right.bind (run row25292Orientation.signs 17 0x82614231213032103271213032103271213032103271213032103271913021303210) = box25292_12_gram8_run0 :=
  box25292_12_gram8_run0_eq

private def box25292_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_12_gram8_run0 0 0 2 4 (-85469332103921) false).map Grid.toRows)
private def box25292_12_gram8_left : Option (Grid 12) := box25292_12_gram8_leftRows.map Grid.ofRows
private theorem box25292_12_gram8_left_eq : splitChild? row25292Orientation.signs box25292_12_gram8_run0 0 0 2 4 (-85469332103921) false = box25292_12_gram8_left := by decide +kernel

private def box25292_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_12_gram8_run0 0 0 2 4 (-85469332103921) true).map Grid.toRows)
private def box25292_12_gram8_right : Option (Grid 12) := box25292_12_gram8_rightRows.map Grid.ofRows
private theorem box25292_12_gram8_right_eq : splitChild? row25292Orientation.signs box25292_12_gram8_run0 0 0 2 4 (-85469332103921) true = box25292_12_gram8_right := by decide +kernel

private def box25292_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_12_gram8_left.bind (run row25292Orientation.signs 3 0x42767621b274))).map Grid.toRows)
private def box25292_12_gram9_run0 : Option (Grid 12) := box25292_12_gram9_run0Rows.map Grid.ofRows
private theorem box25292_12_gram9_run0_eq : (box25292_12_gram8_left.bind (run row25292Orientation.signs 3 0x42767621b274)) = box25292_12_gram9_run0 := by decide +kernel

private theorem box25292_12_gram9_run : box25292_12_gram8_left.bind (run row25292Orientation.signs 3 0x42767621b274) = box25292_12_gram9_run0 :=
  box25292_12_gram9_run0_eq

private def box25292_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_12_gram9_run0 0 0 0 9 (-8259415062604) false).map Grid.toRows)
private def box25292_12_gram9_left : Option (Grid 12) := box25292_12_gram9_leftRows.map Grid.ofRows
private theorem box25292_12_gram9_left_eq : splitChild? row25292Orientation.signs box25292_12_gram9_run0 0 0 0 9 (-8259415062604) false = box25292_12_gram9_left := by decide +kernel

private def box25292_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_12_gram9_run0 0 0 0 9 (-8259415062604) true).map Grid.toRows)
private def box25292_12_gram9_right : Option (Grid 12) := box25292_12_gram9_rightRows.map Grid.ofRows
private theorem box25292_12_gram9_right_eq : splitChild? row25292Orientation.signs box25292_12_gram9_run0 0 0 0 9 (-8259415062604) true = box25292_12_gram9_right := by decide +kernel

private def box25292_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_12_gram9_left.bind (run row25292Orientation.signs 5 0x54905041509354919140))).map Grid.toRows)
private def box25292_12_gram10_run0 : Option (Grid 12) := box25292_12_gram10_run0Rows.map Grid.ofRows
private theorem box25292_12_gram10_run0_eq : (box25292_12_gram9_left.bind (run row25292Orientation.signs 5 0x54905041509354919140)) = box25292_12_gram10_run0 := by decide +kernel

private theorem box25292_12_gram10_run : box25292_12_gram9_left.bind (run row25292Orientation.signs 5 0x54905041509354919140) = box25292_12_gram10_run0 :=
  box25292_12_gram10_run0_eq

private def box25292_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_12_gram10_run0 0 0 2 4 (-107302799322092) false).map Grid.toRows)
private def box25292_12_gram10_left : Option (Grid 12) := box25292_12_gram10_leftRows.map Grid.ofRows
private theorem box25292_12_gram10_left_eq : splitChild? row25292Orientation.signs box25292_12_gram10_run0 0 0 2 4 (-107302799322092) false = box25292_12_gram10_left := by decide +kernel

private def box25292_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_12_gram10_run0 0 0 2 4 (-107302799322092) true).map Grid.toRows)
private def box25292_12_gram10_right : Option (Grid 12) := box25292_12_gram10_rightRows.map Grid.ofRows
private theorem box25292_12_gram10_right_eq : splitChild? row25292Orientation.signs box25292_12_gram10_run0 0 0 2 4 (-107302799322092) true = box25292_12_gram10_right := by decide +kernel

private def box25292_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_12_gram10_left.bind (run row25292Orientation.signs 28 0x7541549075b950b997b4b074b541b041b490b540b176b194b6746174b0747621b4906174b472b07297417621b27461742174746271427042))).map Grid.toRows)
private def box25292_12_gram11_run0 : Option (Grid 12) := box25292_12_gram11_run0Rows.map Grid.ofRows
private theorem box25292_12_gram11_run0_eq : (box25292_12_gram10_left.bind (run row25292Orientation.signs 28 0x7541549075b950b997b4b074b541b041b490b540b176b194b6746174b0747621b4906174b472b07297417621b27461742174746271427042)) = box25292_12_gram11_run0 := by decide +kernel

private theorem box25292_12_gram11_run : box25292_12_gram10_left.bind (run row25292Orientation.signs 28 0x7541549075b950b997b4b074b541b041b490b540b176b194b6746174b0747621b4906174b472b07297417621b27461742174746271427042) = box25292_12_gram11_run0 :=
  box25292_12_gram11_run0_eq

def box25292_12_gram11 : Tree 12 := .close 28 0x7541549075b950b997b4b074b541b041b490b540b176b194b6746174b0747621b4906174b472b07297417621b27461742174746271427042
private theorem box25292_12_gram11_checked : box25292_12_gram11.checkToFrom row25292Orientation.signs (fun _ => false) box25292_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box25292_12_gram11_run (by decide +kernel)

private def box25292_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_12_gram10_right.bind (run row25292Orientation.signs 32 0xb195b541b540b176b694b194b6746174b0747483504187217621b4909640213032106174b4837483b37260428421b8909840b07281327032872176218421213032106074614280428432813270328231762132402140))).map Grid.toRows)
private def box25292_12_gram12_run0 : Option (Grid 12) := box25292_12_gram12_run0Rows.map Grid.ofRows
private theorem box25292_12_gram12_run0_eq : (box25292_12_gram10_right.bind (run row25292Orientation.signs 32 0xb195b541b540b176b694b194b6746174b0747483504187217621b4909640213032106174b4837483b37260428421b8909840b07281327032872176218421213032106074614280428432813270328231762132402140)) = box25292_12_gram12_run0 := by decide +kernel

private def box25292_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_12_gram12_run0.bind (run row25292Orientation.signs 11 0xb195b541b540b176b694b194b6746174b07474835041))).map Grid.toRows)
private def box25292_12_gram12_run32 : Option (Grid 12) := box25292_12_gram12_run32Rows.map Grid.ofRows
private theorem box25292_12_gram12_run32_eq : (box25292_12_gram12_run0.bind (run row25292Orientation.signs 11 0xb195b541b540b176b694b194b6746174b07474835041)) = box25292_12_gram12_run32 := by decide +kernel

private theorem box25292_12_gram12_run : box25292_12_gram10_right.bind (run row25292Orientation.signs 43 0xb195b541b540b176b694b194b6746174b0747483504187217621b4909640213032106174b4837483b37260428421b8909840b07281327032872176218421213032106074614280428432813270328231762132402140) = box25292_12_gram12_run32 :=
  run_from_eq row25292Orientation.signs 32 11 0xb195b541b540b176b694b194b6746174b0747483504187217621b4909640213032106174b4837483b37260428421b8909840b07281327032872176218421213032106074614280428432813270328231762132402140 box25292_12_gram12_run0_eq (box25292_12_gram12_run32_eq)

def box25292_12_gram12 : Tree 12 := .close 43 0xb195b541b540b176b694b194b6746174b0747483504187217621b4909640213032106174b4837483b37260428421b8909840b07281327032872176218421213032106074614280428432813270328231762132402140
private theorem box25292_12_gram12_checked : box25292_12_gram12.checkToFrom row25292Orientation.signs (fun _ => false) box25292_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box25292_12_gram12_run (by decide +kernel)

def box25292_12_gram10 : Tree 12 := .split 5 0x54905041509354919140 2 4 (-107302799322092) box25292_12_gram11 box25292_12_gram12
private theorem box25292_12_gram10_checked : box25292_12_gram10.checkToFrom row25292Orientation.signs (fun _ => false) box25292_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box25292_12_gram10_run box25292_12_gram10_left_eq box25292_12_gram10_right_eq box25292_12_gram11_checked box25292_12_gram12_checked

private def box25292_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_12_gram9_right.bind (run row25292Orientation.signs 8 0x5274a051754150415493509354919140))).map Grid.toRows)
private def box25292_12_gram13_run0 : Option (Grid 12) := box25292_12_gram13_run0Rows.map Grid.ofRows
private theorem box25292_12_gram13_run0_eq : (box25292_12_gram9_right.bind (run row25292Orientation.signs 8 0x5274a051754150415493509354919140)) = box25292_12_gram13_run0 := by decide +kernel

private theorem box25292_12_gram13_run : box25292_12_gram9_right.bind (run row25292Orientation.signs 8 0x5274a051754150415493509354919140) = box25292_12_gram13_run0 :=
  box25292_12_gram13_run0_eq

private def box25292_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_12_gram13_run0 0 0 2 4 (-107302799322092) false).map Grid.toRows)
private def box25292_12_gram13_left : Option (Grid 12) := box25292_12_gram13_leftRows.map Grid.ofRows
private theorem box25292_12_gram13_left_eq : splitChild? row25292Orientation.signs box25292_12_gram13_run0 0 0 2 4 (-107302799322092) false = box25292_12_gram13_left := by decide +kernel

private def box25292_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_12_gram13_run0 0 0 2 4 (-107302799322092) true).map Grid.toRows)
private def box25292_12_gram13_right : Option (Grid 12) := box25292_12_gram13_rightRows.map Grid.ofRows
private theorem box25292_12_gram13_right_eq : splitChild? row25292Orientation.signs box25292_12_gram13_run0 0 0 2 4 (-107302799322092) true = box25292_12_gram13_right := by decide +kernel

private def box25292_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_12_gram13_left.bind (run row25292Orientation.signs 26 0x805185ba50b9b074b890b4909840b5408430b07480738761b490b4976174b07297417621b2746174217474627642714270427421))).map Grid.toRows)
private def box25292_12_gram14_run0 : Option (Grid 12) := box25292_12_gram14_run0Rows.map Grid.ofRows
private theorem box25292_12_gram14_run0_eq : (box25292_12_gram13_left.bind (run row25292Orientation.signs 26 0x805185ba50b9b074b890b4909840b5408430b07480738761b490b4976174b07297417621b2746174217474627642714270427421)) = box25292_12_gram14_run0 := by decide +kernel

private theorem box25292_12_gram14_run : box25292_12_gram13_left.bind (run row25292Orientation.signs 26 0x805185ba50b9b074b890b4909840b5408430b07480738761b490b4976174b07297417621b2746174217474627642714270427421) = box25292_12_gram14_run0 :=
  box25292_12_gram14_run0_eq

def box25292_12_gram14 : Tree 12 := .close 26 0x805185ba50b9b074b890b4909840b5408430b07480738761b490b4976174b07297417621b2746174217474627642714270427421
private theorem box25292_12_gram14_checked : box25292_12_gram14.checkToFrom row25292Orientation.signs (fun _ => false) box25292_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box25292_12_gram14_run (by decide +kernel)

private def box25292_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_12_gram13_right.bind (run row25292Orientation.signs 32 0xb1a8b176a195b674b1746174b890b490a980b0a8b48374838073b372b0727032a081872176218421b8909840213084203210a185617474838073b07281327032872176218521824052302130851032106142804281328231324021408420))).map Grid.toRows)
private def box25292_12_gram15_run0 : Option (Grid 12) := box25292_12_gram15_run0Rows.map Grid.ofRows
private theorem box25292_12_gram15_run0_eq : (box25292_12_gram13_right.bind (run row25292Orientation.signs 32 0xb1a8b176a195b674b1746174b890b490a980b0a8b48374838073b372b0727032a081872176218421b8909840213084203210a185617474838073b07281327032872176218521824052302130851032106142804281328231324021408420)) = box25292_12_gram15_run0 := by decide +kernel

private def box25292_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_12_gram15_run0.bind (run row25292Orientation.signs 15 0xb1a8b176a195b674b1746174b890b490a980b0a8b48374838073b372b072))).map Grid.toRows)
private def box25292_12_gram15_run32 : Option (Grid 12) := box25292_12_gram15_run32Rows.map Grid.ofRows
private theorem box25292_12_gram15_run32_eq : (box25292_12_gram15_run0.bind (run row25292Orientation.signs 15 0xb1a8b176a195b674b1746174b890b490a980b0a8b48374838073b372b072)) = box25292_12_gram15_run32 := by decide +kernel

private theorem box25292_12_gram15_run : box25292_12_gram13_right.bind (run row25292Orientation.signs 47 0xb1a8b176a195b674b1746174b890b490a980b0a8b48374838073b372b0727032a081872176218421b8909840213084203210a185617474838073b07281327032872176218521824052302130851032106142804281328231324021408420) = box25292_12_gram15_run32 :=
  run_from_eq row25292Orientation.signs 32 15 0xb1a8b176a195b674b1746174b890b490a980b0a8b48374838073b372b0727032a081872176218421b8909840213084203210a185617474838073b07281327032872176218521824052302130851032106142804281328231324021408420 box25292_12_gram15_run0_eq (box25292_12_gram15_run32_eq)

def box25292_12_gram15 : Tree 12 := .close 47 0xb1a8b176a195b674b1746174b890b490a980b0a8b48374838073b372b0727032a081872176218421b8909840213084203210a185617474838073b07281327032872176218521824052302130851032106142804281328231324021408420
private theorem box25292_12_gram15_checked : box25292_12_gram15.checkToFrom row25292Orientation.signs (fun _ => false) box25292_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box25292_12_gram15_run (by decide +kernel)

def box25292_12_gram13 : Tree 12 := .split 8 0x5274a051754150415493509354919140 2 4 (-107302799322092) box25292_12_gram14 box25292_12_gram15
private theorem box25292_12_gram13_checked : box25292_12_gram13.checkToFrom row25292Orientation.signs (fun _ => false) box25292_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box25292_12_gram13_run box25292_12_gram13_left_eq box25292_12_gram13_right_eq box25292_12_gram14_checked box25292_12_gram15_checked

def box25292_12_gram9 : Tree 12 := .split 3 0x42767621b274 0 9 (-8259415062604) box25292_12_gram10 box25292_12_gram13
private theorem box25292_12_gram9_checked : box25292_12_gram9.checkToFrom row25292Orientation.signs (fun _ => false) box25292_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box25292_12_gram9_run box25292_12_gram9_left_eq box25292_12_gram9_right_eq box25292_12_gram10_checked box25292_12_gram13_checked

private def box25292_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_12_gram8_right.bind (run row25292Orientation.signs 4 0x8261824021408420))).map Grid.toRows)
private def box25292_12_gram16_run0 : Option (Grid 12) := box25292_12_gram16_run0Rows.map Grid.ofRows
private theorem box25292_12_gram16_run0_eq : (box25292_12_gram8_right.bind (run row25292Orientation.signs 4 0x8261824021408420)) = box25292_12_gram16_run0 := by decide +kernel

private theorem box25292_12_gram16_run : box25292_12_gram8_right.bind (run row25292Orientation.signs 4 0x8261824021408420) = box25292_12_gram16_run0 :=
  box25292_12_gram16_run0_eq

def box25292_12_gram16 : Tree 12 := .close 4 0x8261824021408420
private theorem box25292_12_gram16_checked : box25292_12_gram16.checkToFrom row25292Orientation.signs (fun _ => false) box25292_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box25292_12_gram16_run (by decide +kernel)

def box25292_12_gram8 : Tree 12 := .split 17 0x82614231213032103271213032103271213032103271213032103271913021303210 2 4 (-85469332103921) box25292_12_gram9 box25292_12_gram16
private theorem box25292_12_gram8_checked : box25292_12_gram8.checkToFrom row25292Orientation.signs (fun _ => false) box25292_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box25292_12_gram8_run box25292_12_gram8_left_eq box25292_12_gram8_right_eq box25292_12_gram9_checked box25292_12_gram16_checked

def box25292_12_gram0 : Tree 12 := .split 6 0x807390539043876176317531 0 9 (-50137856461058) box25292_12_gram1 box25292_12_gram8
private theorem box25292_12_gram0_checked : box25292_12_gram0.checkToFrom row25292Orientation.signs (fun _ => false) box25292_12_start = true :=
  Tree.checkToFrom_split_eq box25292_12_gram0_run box25292_12_gram0_left_eq box25292_12_gram0_right_eq box25292_12_gram1_checked box25292_12_gram8_checked

def box25292_12 : CoherenceTree 12 := .box box25292_12_gram0

theorem box25292_12_checked : box25292_12.withAngles row25292Pattern row25292Orientation.signs row25292Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25292Pattern) (s := row25292Orientation.signs) (cuts := row25292Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box25292_12_gram0)
    box25292_12_start_eq box25292_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
