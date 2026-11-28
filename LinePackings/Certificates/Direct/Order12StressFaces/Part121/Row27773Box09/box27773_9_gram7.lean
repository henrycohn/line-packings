module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box09.Bounds

/-! # Gram checks for row 27773 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram6_left.bind (run row27773Orientation.signs 4 0xa265764250215210))).map Grid.toRows)
private def box27773_9_gram7_run0 : Option (Grid 12) := box27773_9_gram7_run0Rows.map Grid.ofRows
private theorem box27773_9_gram7_run0_eq : (box27773_9_gram6_left.bind (run row27773Orientation.signs 4 0xa265764250215210)) = box27773_9_gram7_run0 := by decide +kernel

private theorem box27773_9_gram7_run : box27773_9_gram6_left.bind (run row27773Orientation.signs 4 0xa265764250215210) = box27773_9_gram7_run0 :=
  box27773_9_gram7_run0_eq

private def box27773_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram7_run0 0 0 0 5 (96228169478988) false).map Grid.toRows)
private def box27773_9_gram7_left : Option (Grid 12) := box27773_9_gram7_leftRows.map Grid.ofRows
private theorem box27773_9_gram7_left_eq : splitChild? row27773Orientation.signs box27773_9_gram7_run0 0 0 0 5 (96228169478988) false = box27773_9_gram7_left := by decide +kernel

private def box27773_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram7_run0 0 0 0 5 (96228169478988) true).map Grid.toRows)
private def box27773_9_gram7_right : Option (Grid 12) := box27773_9_gram7_rightRows.map Grid.ofRows
private theorem box27773_9_gram7_right_eq : splitChild? row27773Orientation.signs box27773_9_gram7_run0 0 0 0 5 (96228169478988) true = box27773_9_gram7_right := by decide +kernel

private def box27773_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram7_left.bind (run row27773Orientation.signs 32 0xb2a5b564b264b593a283b462a35282715321b4909540a2b64276b2a5b3657154b593b493a28390536472b362b062a35276328132827142516051a6213250215095407520a2657564b264735471546154705490536472637270626352615260527532a28182714351425140517321532150214350325021505210))).map Grid.toRows)
private def box27773_9_gram8_run0 : Option (Grid 12) := box27773_9_gram8_run0Rows.map Grid.ofRows
private theorem box27773_9_gram8_run0_eq : (box27773_9_gram7_left.bind (run row27773Orientation.signs 32 0xb2a5b564b264b593a283b462a35282715321b4909540a2b64276b2a5b3657154b593b493a28390536472b362b062a35276328132827142516051a6213250215095407520a2657564b264735471546154705490536472637270626352615260527532a28182714351425140517321532150214350325021505210)) = box27773_9_gram8_run0 := by decide +kernel

private def box27773_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram8_run0.bind (run row27773Orientation.signs 29 0xb2a5b564b264b593a283b462a35282715321b4909540a2b64276b2a5b3657154b593b493a28390536472b362b062a35276328132827142516051))).map Grid.toRows)
private def box27773_9_gram8_run32 : Option (Grid 12) := box27773_9_gram8_run32Rows.map Grid.ofRows
private theorem box27773_9_gram8_run32_eq : (box27773_9_gram8_run0.bind (run row27773Orientation.signs 29 0xb2a5b564b264b593a283b462a35282715321b4909540a2b64276b2a5b3657154b593b493a28390536472b362b062a35276328132827142516051)) = box27773_9_gram8_run32 := by decide +kernel

private theorem box27773_9_gram8_run : box27773_9_gram7_left.bind (run row27773Orientation.signs 61 0xb2a5b564b264b593a283b462a35282715321b4909540a2b64276b2a5b3657154b593b493a28390536472b362b062a35276328132827142516051a6213250215095407520a2657564b264735471546154705490536472637270626352615260527532a28182714351425140517321532150214350325021505210) = box27773_9_gram8_run32 :=
  run_from_eq row27773Orientation.signs 32 29 0xb2a5b564b264b593a283b462a35282715321b4909540a2b64276b2a5b3657154b593b493a28390536472b362b062a35276328132827142516051a6213250215095407520a2657564b264735471546154705490536472637270626352615260527532a28182714351425140517321532150214350325021505210 box27773_9_gram8_run0_eq (box27773_9_gram8_run32_eq)

def box27773_9_gram8 : Tree 12 := .close 61 0xb2a5b564b264b593a283b462a35282715321b4909540a2b64276b2a5b3657154b593b493a28390536472b362b062a35276328132827142516051a6213250215095407520a2657564b264735471546154705490536472637270626352615260527532a28182714351425140517321532150214350325021505210
private theorem box27773_9_gram8_checked : box27773_9_gram8.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box27773_9_gram8_run (by decide +kernel)

private def box27773_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram7_right.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27773_9_gram9_run0 : Option (Grid 12) := box27773_9_gram9_run0Rows.map Grid.ofRows
private theorem box27773_9_gram9_run0_eq : (box27773_9_gram7_right.bind (run row27773Orientation.signs 1 0x4051)) = box27773_9_gram9_run0 := by decide +kernel

private theorem box27773_9_gram9_run : box27773_9_gram7_right.bind (run row27773Orientation.signs 1 0x4051) = box27773_9_gram9_run0 :=
  box27773_9_gram9_run0_eq

private def box27773_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram9_run0 0 0 1 2 (39571289043276) false).map Grid.toRows)
private def box27773_9_gram9_left : Option (Grid 12) := box27773_9_gram9_leftRows.map Grid.ofRows
private theorem box27773_9_gram9_left_eq : splitChild? row27773Orientation.signs box27773_9_gram9_run0 0 0 1 2 (39571289043276) false = box27773_9_gram9_left := by decide +kernel

private def box27773_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram9_run0 0 0 1 2 (39571289043276) true).map Grid.toRows)
private def box27773_9_gram9_right : Option (Grid 12) := box27773_9_gram9_rightRows.map Grid.ofRows
private theorem box27773_9_gram9_right_eq : splitChild? row27773Orientation.signs box27773_9_gram9_run0 0 0 1 2 (39571289043276) true = box27773_9_gram9_right := by decide +kernel

private def box27773_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram9_left.bind (run row27773Orientation.signs 3 0x647242515210))).map Grid.toRows)
private def box27773_9_gram10_run0 : Option (Grid 12) := box27773_9_gram10_run0Rows.map Grid.ofRows
private theorem box27773_9_gram10_run0_eq : (box27773_9_gram9_left.bind (run row27773Orientation.signs 3 0x647242515210)) = box27773_9_gram10_run0 := by decide +kernel

private theorem box27773_9_gram10_run : box27773_9_gram9_left.bind (run row27773Orientation.signs 3 0x647242515210) = box27773_9_gram10_run0 :=
  box27773_9_gram10_run0_eq

def box27773_9_gram10 : Tree 12 := .close 3 0x647242515210
private theorem box27773_9_gram10_checked : box27773_9_gram10.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box27773_9_gram10_run (by decide +kernel)

private def box27773_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram9_right.bind (run row27773Orientation.signs 8 0x9053a421a021a2818271425153213210))).map Grid.toRows)
private def box27773_9_gram11_run0 : Option (Grid 12) := box27773_9_gram11_run0Rows.map Grid.ofRows
private theorem box27773_9_gram11_run0_eq : (box27773_9_gram9_right.bind (run row27773Orientation.signs 8 0x9053a421a021a2818271425153213210)) = box27773_9_gram11_run0 := by decide +kernel

private theorem box27773_9_gram11_run : box27773_9_gram9_right.bind (run row27773Orientation.signs 8 0x9053a421a021a2818271425153213210) = box27773_9_gram11_run0 :=
  box27773_9_gram11_run0_eq

private def box27773_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram11_run0 0 0 0 5 (106878369279478) false).map Grid.toRows)
private def box27773_9_gram11_left : Option (Grid 12) := box27773_9_gram11_leftRows.map Grid.ofRows
private theorem box27773_9_gram11_left_eq : splitChild? row27773Orientation.signs box27773_9_gram11_run0 0 0 0 5 (106878369279478) false = box27773_9_gram11_left := by decide +kernel

private def box27773_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram11_run0 0 0 0 5 (106878369279478) true).map Grid.toRows)
private def box27773_9_gram11_right : Option (Grid 12) := box27773_9_gram11_rightRows.map Grid.ofRows
private theorem box27773_9_gram11_right_eq : splitChild? row27773Orientation.signs box27773_9_gram11_run0 0 0 0 5 (106878369279478) true = box27773_9_gram11_right := by decide +kernel

private def box27773_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram11_left.bind (run row27773Orientation.signs 32 0x428742b6b27684a5b2a582a5a295b764b59376328532a28182718521a9b0a4b0b4a0b490a950a4509540b34073a8b064715492539053b04363726072b362a35281328271a72175217321a0217021b4909540a2b6a065b06471549053b4926372b062763275328132a281827175217321a64095404276715492539053637260727632753281328271752173217021a45043509540a065b2647154705490536472637263526052753242514051752173215321325095405210))).map Grid.toRows)
private def box27773_9_gram12_run0 : Option (Grid 12) := box27773_9_gram12_run0Rows.map Grid.ofRows
private theorem box27773_9_gram12_run0_eq : (box27773_9_gram11_left.bind (run row27773Orientation.signs 32 0x428742b6b27684a5b2a582a5a295b764b59376328532a28182718521a9b0a4b0b4a0b490a950a4509540b34073a8b064715492539053b04363726072b362a35281328271a72175217321a0217021b4909540a2b6a065b06471549053b4926372b062763275328132a281827175217321a64095404276715492539053637260727632753281328271752173217021a45043509540a065b2647154705490536472637263526052753242514051752173215321325095405210)) = box27773_9_gram12_run0 := by decide +kernel

private def box27773_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram12_run0.bind (run row27773Orientation.signs 32 0x428742b6b27684a5b2a582a5a295b764b59376328532a28182718521a9b0a4b0b4a0b490a950a4509540b34073a8b064715492539053b04363726072b362a35281328271a72175217321a0217021b4909540a2b6a065b06471549053b4926372b062763275328132a281827175217321a640954042767154))).map Grid.toRows)
private def box27773_9_gram12_run32 : Option (Grid 12) := box27773_9_gram12_run32Rows.map Grid.ofRows
private theorem box27773_9_gram12_run32_eq : (box27773_9_gram12_run0.bind (run row27773Orientation.signs 32 0x428742b6b27684a5b2a582a5a295b764b59376328532a28182718521a9b0a4b0b4a0b490a950a4509540b34073a8b064715492539053b04363726072b362a35281328271a72175217321a0217021b4909540a2b6a065b06471549053b4926372b062763275328132a281827175217321a640954042767154)) = box27773_9_gram12_run32 := by decide +kernel

private def box27773_9_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram12_run32.bind (run row27773Orientation.signs 28 0x428742b6b27684a5b2a582a5a295b764b59376328532a28182718521a9b0a4b0b4a0b490a950a4509540b34073a8b064715492539053b043))).map Grid.toRows)
private def box27773_9_gram12_run64 : Option (Grid 12) := box27773_9_gram12_run64Rows.map Grid.ofRows
private theorem box27773_9_gram12_run64_eq : (box27773_9_gram12_run32.bind (run row27773Orientation.signs 28 0x428742b6b27684a5b2a582a5a295b764b59376328532a28182718521a9b0a4b0b4a0b490a950a4509540b34073a8b064715492539053b043)) = box27773_9_gram12_run64 := by decide +kernel

private theorem box27773_9_gram12_run : box27773_9_gram11_left.bind (run row27773Orientation.signs 92 0x428742b6b27684a5b2a582a5a295b764b59376328532a28182718521a9b0a4b0b4a0b490a950a4509540b34073a8b064715492539053b04363726072b362a35281328271a72175217321a0217021b4909540a2b6a065b06471549053b4926372b062763275328132a281827175217321a64095404276715492539053637260727632753281328271752173217021a45043509540a065b2647154705490536472637263526052753242514051752173215321325095405210) = box27773_9_gram12_run64 :=
  run_from_eq row27773Orientation.signs 32 60 0x428742b6b27684a5b2a582a5a295b764b59376328532a28182718521a9b0a4b0b4a0b490a950a4509540b34073a8b064715492539053b04363726072b362a35281328271a72175217321a0217021b4909540a2b6a065b06471549053b4926372b062763275328132a281827175217321a64095404276715492539053637260727632753281328271752173217021a45043509540a065b2647154705490536472637263526052753242514051752173215321325095405210 box27773_9_gram12_run0_eq (run_from_eq row27773Orientation.signs 32 28 0x428742b6b27684a5b2a582a5a295b764b59376328532a28182718521a9b0a4b0b4a0b490a950a4509540b34073a8b064715492539053b04363726072b362a35281328271a72175217321a0217021b4909540a2b6a065b06471549053b4926372b062763275328132a281827175217321a640954042767154 box27773_9_gram12_run32_eq (box27773_9_gram12_run64_eq))

def box27773_9_gram12 : Tree 12 := .close 92 0x428742b6b27684a5b2a582a5a295b764b59376328532a28182718521a9b0a4b0b4a0b490a950a4509540b34073a8b064715492539053b04363726072b362a35281328271a72175217321a0217021b4909540a2b6a065b06471549053b4926372b062763275328132a281827175217321a64095404276715492539053637260727632753281328271752173217021a45043509540a065b2647154705490536472637263526052753242514051752173215321325095405210
private theorem box27773_9_gram12_checked : box27773_9_gram12.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box27773_9_gram12_run (by decide +kernel)

private def box27773_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram11_right.bind (run row27773Orientation.signs 4 0xa640a06561506052))).map Grid.toRows)
private def box27773_9_gram13_run0 : Option (Grid 12) := box27773_9_gram13_run0Rows.map Grid.ofRows
private theorem box27773_9_gram13_run0_eq : (box27773_9_gram11_right.bind (run row27773Orientation.signs 4 0xa640a06561506052)) = box27773_9_gram13_run0 := by decide +kernel

private theorem box27773_9_gram13_run : box27773_9_gram11_right.bind (run row27773Orientation.signs 4 0xa640a06561506052) = box27773_9_gram13_run0 :=
  box27773_9_gram13_run0_eq

private def box27773_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram13_run0 0 0 1 2 (47698230133957) false).map Grid.toRows)
private def box27773_9_gram13_left : Option (Grid 12) := box27773_9_gram13_leftRows.map Grid.ofRows
private theorem box27773_9_gram13_left_eq : splitChild? row27773Orientation.signs box27773_9_gram13_run0 0 0 1 2 (47698230133957) false = box27773_9_gram13_left := by decide +kernel

private def box27773_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram13_run0 0 0 1 2 (47698230133957) true).map Grid.toRows)
private def box27773_9_gram13_right : Option (Grid 12) := box27773_9_gram13_rightRows.map Grid.ofRows
private theorem box27773_9_gram13_right_eq : splitChild? row27773Orientation.signs box27773_9_gram13_run0 0 0 1 2 (47698230133957) true = box27773_9_gram13_right := by decide +kernel

private def box27773_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram13_left.bind (run row27773Orientation.signs 32 0xa2818271a2b6b2a5a1657154b5936182b3628132a2818271a62175216350a2b686a57564b264715461546472637261426042853275328132a28182714251a6217621852173215321612052103210))).map Grid.toRows)
private def box27773_9_gram14_run0 : Option (Grid 12) := box27773_9_gram14_run0Rows.map Grid.ofRows
private theorem box27773_9_gram14_run0_eq : (box27773_9_gram13_left.bind (run row27773Orientation.signs 32 0xa2818271a2b6b2a5a1657154b5936182b3628132a2818271a62175216350a2b686a57564b264715461546472637261426042853275328132a28182714251a6217621852173215321612052103210)) = box27773_9_gram14_run0 := by decide +kernel

private def box27773_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram14_run0.bind (run row27773Orientation.signs 7 0xa2818271a2b6b2a5a1657154b593))).map Grid.toRows)
private def box27773_9_gram14_run32 : Option (Grid 12) := box27773_9_gram14_run32Rows.map Grid.ofRows
private theorem box27773_9_gram14_run32_eq : (box27773_9_gram14_run0.bind (run row27773Orientation.signs 7 0xa2818271a2b6b2a5a1657154b593)) = box27773_9_gram14_run32 := by decide +kernel

private theorem box27773_9_gram14_run : box27773_9_gram13_left.bind (run row27773Orientation.signs 39 0xa2818271a2b6b2a5a1657154b5936182b3628132a2818271a62175216350a2b686a57564b264715461546472637261426042853275328132a28182714251a6217621852173215321612052103210) = box27773_9_gram14_run32 :=
  run_from_eq row27773Orientation.signs 32 7 0xa2818271a2b6b2a5a1657154b5936182b3628132a2818271a62175216350a2b686a57564b264715461546472637261426042853275328132a28182714251a6217621852173215321612052103210 box27773_9_gram14_run0_eq (box27773_9_gram14_run32_eq)

def box27773_9_gram14 : Tree 12 := .close 39 0xa2818271a2b6b2a5a1657154b5936182b3628132a2818271a62175216350a2b686a57564b264715461546472637261426042853275328132a28182714251a6217621852173215321612052103210
private theorem box27773_9_gram14_checked : box27773_9_gram14.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box27773_9_gram14_run (by decide +kernel)

private def box27773_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram13_right.bind (run row27773Orientation.signs 14 0xa182a152813282a1a2818271a26571547532a6217321532152103210))).map Grid.toRows)
private def box27773_9_gram15_run0 : Option (Grid 12) := box27773_9_gram15_run0Rows.map Grid.ofRows
private theorem box27773_9_gram15_run0_eq : (box27773_9_gram13_right.bind (run row27773Orientation.signs 14 0xa182a152813282a1a2818271a26571547532a6217321532152103210)) = box27773_9_gram15_run0 := by decide +kernel

private theorem box27773_9_gram15_run : box27773_9_gram13_right.bind (run row27773Orientation.signs 14 0xa182a152813282a1a2818271a26571547532a6217321532152103210) = box27773_9_gram15_run0 :=
  box27773_9_gram15_run0_eq

def box27773_9_gram15 : Tree 12 := .close 14 0xa182a152813282a1a2818271a26571547532a6217321532152103210
private theorem box27773_9_gram15_checked : box27773_9_gram15.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box27773_9_gram15_run (by decide +kernel)

def box27773_9_gram13 : Tree 12 := .split 4 0xa640a06561506052 1 2 (47698230133957) box27773_9_gram14 box27773_9_gram15
private theorem box27773_9_gram13_checked : box27773_9_gram13.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box27773_9_gram13_run box27773_9_gram13_left_eq box27773_9_gram13_right_eq box27773_9_gram14_checked box27773_9_gram15_checked

def box27773_9_gram11 : Tree 12 := .split 8 0x9053a421a021a2818271425153213210 0 5 (106878369279478) box27773_9_gram12 box27773_9_gram13
private theorem box27773_9_gram11_checked : box27773_9_gram11.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box27773_9_gram11_run box27773_9_gram11_left_eq box27773_9_gram11_right_eq box27773_9_gram12_checked box27773_9_gram13_checked

def box27773_9_gram9 : Tree 12 := .split 1 0x4051 1 2 (39571289043276) box27773_9_gram10 box27773_9_gram11
private theorem box27773_9_gram9_checked : box27773_9_gram9.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box27773_9_gram9_run box27773_9_gram9_left_eq box27773_9_gram9_right_eq box27773_9_gram10_checked box27773_9_gram11_checked

def box27773_9_gram7 : Tree 12 := .split 4 0xa265764250215210 0 5 (96228169478988) box27773_9_gram8 box27773_9_gram9
theorem box27773_9_gram7_checked : box27773_9_gram7.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box27773_9_gram7_run box27773_9_gram7_left_eq box27773_9_gram7_right_eq box27773_9_gram8_checked box27773_9_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
