module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box11.Bounds

/-! # Gram checks for row 27773 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram6_right.bind (run row27773Orientation.signs 2 0x63723210))).map Grid.toRows)
private def box27773_11_gram16_run0 : Option (Grid 12) := box27773_11_gram16_run0Rows.map Grid.ofRows
private theorem box27773_11_gram16_run0_eq : (box27773_11_gram6_right.bind (run row27773Orientation.signs 2 0x63723210)) = box27773_11_gram16_run0 := by decide +kernel

private theorem box27773_11_gram16_run : box27773_11_gram6_right.bind (run row27773Orientation.signs 2 0x63723210) = box27773_11_gram16_run0 :=
  box27773_11_gram16_run0_eq

private def box27773_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram16_run0 0 0 0 5 (96597973334866) false).map Grid.toRows)
private def box27773_11_gram16_left : Option (Grid 12) := box27773_11_gram16_leftRows.map Grid.ofRows
private theorem box27773_11_gram16_left_eq : splitChild? row27773Orientation.signs box27773_11_gram16_run0 0 0 0 5 (96597973334866) false = box27773_11_gram16_left := by decide +kernel

private def box27773_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram16_run0 0 0 0 5 (96597973334866) true).map Grid.toRows)
private def box27773_11_gram16_right : Option (Grid 12) := box27773_11_gram16_rightRows.map Grid.ofRows
private theorem box27773_11_gram16_right_eq : splitChild? row27773Orientation.signs box27773_11_gram16_run0 0 0 0 5 (96597973334866) true = box27773_11_gram16_right := by decide +kernel

private def box27773_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram16_left.bind (run row27773Orientation.signs 2 0x76424051))).map Grid.toRows)
private def box27773_11_gram17_run0 : Option (Grid 12) := box27773_11_gram17_run0Rows.map Grid.ofRows
private theorem box27773_11_gram17_run0_eq : (box27773_11_gram16_left.bind (run row27773Orientation.signs 2 0x76424051)) = box27773_11_gram17_run0 := by decide +kernel

private theorem box27773_11_gram17_run : box27773_11_gram16_left.bind (run row27773Orientation.signs 2 0x76424051) = box27773_11_gram17_run0 :=
  box27773_11_gram17_run0_eq

private def box27773_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram17_run0 0 0 1 2 (73850986329107) false).map Grid.toRows)
private def box27773_11_gram17_left : Option (Grid 12) := box27773_11_gram17_leftRows.map Grid.ofRows
private theorem box27773_11_gram17_left_eq : splitChild? row27773Orientation.signs box27773_11_gram17_run0 0 0 1 2 (73850986329107) false = box27773_11_gram17_left := by decide +kernel

private def box27773_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram17_run0 0 0 1 2 (73850986329107) true).map Grid.toRows)
private def box27773_11_gram17_right : Option (Grid 12) := box27773_11_gram17_rightRows.map Grid.ofRows
private theorem box27773_11_gram17_right_eq : splitChild? row27773Orientation.signs box27773_11_gram17_run0 0 0 1 2 (73850986329107) true = box27773_11_gram17_right := by decide +kernel

private def box27773_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram17_left.bind (run row27773Orientation.signs 12 0xa475a265b264705490536372753242517321532152103210))).map Grid.toRows)
private def box27773_11_gram18_run0 : Option (Grid 12) := box27773_11_gram18_run0Rows.map Grid.ofRows
private theorem box27773_11_gram18_run0_eq : (box27773_11_gram17_left.bind (run row27773Orientation.signs 12 0xa475a265b264705490536372753242517321532152103210)) = box27773_11_gram18_run0 := by decide +kernel

private theorem box27773_11_gram18_run : box27773_11_gram17_left.bind (run row27773Orientation.signs 12 0xa475a265b264705490536372753242517321532152103210) = box27773_11_gram18_run0 :=
  box27773_11_gram18_run0_eq

private def box27773_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram18_run0 0 0 0 5 (85435659266182) false).map Grid.toRows)
private def box27773_11_gram18_left : Option (Grid 12) := box27773_11_gram18_leftRows.map Grid.ofRows
private theorem box27773_11_gram18_left_eq : splitChild? row27773Orientation.signs box27773_11_gram18_run0 0 0 0 5 (85435659266182) false = box27773_11_gram18_left := by decide +kernel

private def box27773_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram18_run0 0 0 0 5 (85435659266182) true).map Grid.toRows)
private def box27773_11_gram18_right : Option (Grid 12) := box27773_11_gram18_rightRows.map Grid.ofRows
private theorem box27773_11_gram18_right_eq : splitChild? row27773Orientation.signs box27773_11_gram18_run0 0 0 0 5 (85435659266182) true = box27773_11_gram18_right := by decide +kernel

private def box27773_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram18_left.bind (run row27773Orientation.signs 32 0x52baa2b652b6b276b2a5b764b5937632a271b490a640b365b064b593a083905363726072b362a3527632a781a2717321b4909540b495a26571547054b593905364726372b362b06263526052753280324051423173214350325095405210))).map Grid.toRows)
private def box27773_11_gram19_run0 : Option (Grid 12) := box27773_11_gram19_run0Rows.map Grid.ofRows
private theorem box27773_11_gram19_run0_eq : (box27773_11_gram18_left.bind (run row27773Orientation.signs 32 0x52baa2b652b6b276b2a5b764b5937632a271b490a640b365b064b593a083905363726072b362a3527632a781a2717321b4909540b495a26571547054b593905364726372b362b06263526052753280324051423173214350325095405210)) = box27773_11_gram19_run0 := by decide +kernel

private def box27773_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram19_run0.bind (run row27773Orientation.signs 15 0x52baa2b652b6b276b2a5b764b5937632a271b490a640b365b064b593a083))).map Grid.toRows)
private def box27773_11_gram19_run32 : Option (Grid 12) := box27773_11_gram19_run32Rows.map Grid.ofRows
private theorem box27773_11_gram19_run32_eq : (box27773_11_gram19_run0.bind (run row27773Orientation.signs 15 0x52baa2b652b6b276b2a5b764b5937632a271b490a640b365b064b593a083)) = box27773_11_gram19_run32 := by decide +kernel

private theorem box27773_11_gram19_run : box27773_11_gram18_left.bind (run row27773Orientation.signs 47 0x52baa2b652b6b276b2a5b764b5937632a271b490a640b365b064b593a083905363726072b362a3527632a781a2717321b4909540b495a26571547054b593905364726372b362b06263526052753280324051423173214350325095405210) = box27773_11_gram19_run32 :=
  run_from_eq row27773Orientation.signs 32 15 0x52baa2b652b6b276b2a5b764b5937632a271b490a640b365b064b593a083905363726072b362a3527632a781a2717321b4909540b495a26571547054b593905364726372b362b06263526052753280324051423173214350325095405210 box27773_11_gram19_run0_eq (box27773_11_gram19_run32_eq)

def box27773_11_gram19 : Tree 12 := .close 47 0x52baa2b652b6b276b2a5b764b5937632a271b490a640b365b064b593a083905363726072b362a3527632a781a2717321b4909540b495a26571547054b593905364726372b362b06263526052753280324051423173214350325095405210
private theorem box27773_11_gram19_checked : box27773_11_gram19.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box27773_11_gram19_run (by decide +kernel)

private def box27773_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram18_right.bind (run row27773Orientation.signs 24 0xb4909053b062a671a27161509540b49260727632a7817021b264b0647154925390536472635260524051423143509540))).map Grid.toRows)
private def box27773_11_gram20_run0 : Option (Grid 12) := box27773_11_gram20_run0Rows.map Grid.ofRows
private theorem box27773_11_gram20_run0_eq : (box27773_11_gram18_right.bind (run row27773Orientation.signs 24 0xb4909053b062a671a27161509540b49260727632a7817021b264b0647154925390536472635260524051423143509540)) = box27773_11_gram20_run0 := by decide +kernel

private theorem box27773_11_gram20_run : box27773_11_gram18_right.bind (run row27773Orientation.signs 24 0xb4909053b062a671a27161509540b49260727632a7817021b264b0647154925390536472635260524051423143509540) = box27773_11_gram20_run0 :=
  box27773_11_gram20_run0_eq

private def box27773_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram20_run0 0 0 1 2 (65791817008439) false).map Grid.toRows)
private def box27773_11_gram20_left : Option (Grid 12) := box27773_11_gram20_leftRows.map Grid.ofRows
private theorem box27773_11_gram20_left_eq : splitChild? row27773Orientation.signs box27773_11_gram20_run0 0 0 1 2 (65791817008439) false = box27773_11_gram20_left := by decide +kernel

private def box27773_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram20_run0 0 0 1 2 (65791817008439) true).map Grid.toRows)
private def box27773_11_gram20_right : Option (Grid 12) := box27773_11_gram20_rightRows.map Grid.ofRows
private theorem box27773_11_gram20_right_eq : splitChild? row27773Orientation.signs box27773_11_gram20_run0 0 0 1 2 (65791817008439) true = box27773_11_gram20_right := by decide +kernel

private def box27773_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram20_left.bind (run row27773Orientation.signs 32 0x853282718251532185ba52baa2b652b6b276b2a5b864b7647154b5938672b362763275328132a28182717321b49095408430a2b686a5b264b064715490536472637260726352604285327532803282714251a621732153217021612052103210))).map Grid.toRows)
private def box27773_11_gram21_run0 : Option (Grid 12) := box27773_11_gram21_run0Rows.map Grid.ofRows
private theorem box27773_11_gram21_run0_eq : (box27773_11_gram20_left.bind (run row27773Orientation.signs 32 0x853282718251532185ba52baa2b652b6b276b2a5b864b7647154b5938672b362763275328132a28182717321b49095408430a2b686a5b264b064715490536472637260726352604285327532803282714251a621732153217021612052103210)) = box27773_11_gram21_run0 := by decide +kernel

private def box27773_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram21_run0.bind (run row27773Orientation.signs 16 0x853282718251532185ba52baa2b652b6b276b2a5b864b7647154b5938672b362))).map Grid.toRows)
private def box27773_11_gram21_run32 : Option (Grid 12) := box27773_11_gram21_run32Rows.map Grid.ofRows
private theorem box27773_11_gram21_run32_eq : (box27773_11_gram21_run0.bind (run row27773Orientation.signs 16 0x853282718251532185ba52baa2b652b6b276b2a5b864b7647154b5938672b362)) = box27773_11_gram21_run32 := by decide +kernel

private theorem box27773_11_gram21_run : box27773_11_gram20_left.bind (run row27773Orientation.signs 48 0x853282718251532185ba52baa2b652b6b276b2a5b864b7647154b5938672b362763275328132a28182717321b49095408430a2b686a5b264b064715490536472637260726352604285327532803282714251a621732153217021612052103210) = box27773_11_gram21_run32 :=
  run_from_eq row27773Orientation.signs 32 16 0x853282718251532185ba52baa2b652b6b276b2a5b864b7647154b5938672b362763275328132a28182717321b49095408430a2b686a5b264b064715490536472637260726352604285327532803282714251a621732153217021612052103210 box27773_11_gram21_run0_eq (box27773_11_gram21_run32_eq)

def box27773_11_gram21 : Tree 12 := .close 48 0x853282718251532185ba52baa2b652b6b276b2a5b864b7647154b5938672b362763275328132a28182717321b49095408430a2b686a5b264b064715490536472637260726352604285327532803282714251a621732153217021612052103210
private theorem box27773_11_gram21_checked : box27773_11_gram21.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box27773_11_gram21_run (by decide +kernel)

private def box27773_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram20_right.bind (run row27773Orientation.signs 22 0xb2a5b265b593a283a352827152b6b2a5b365b265a2657154b593b3626352b342753242517321532152103210))).map Grid.toRows)
private def box27773_11_gram22_run0 : Option (Grid 12) := box27773_11_gram22_run0Rows.map Grid.ofRows
private theorem box27773_11_gram22_run0_eq : (box27773_11_gram20_right.bind (run row27773Orientation.signs 22 0xb2a5b265b593a283a352827152b6b2a5b365b265a2657154b593b3626352b342753242517321532152103210)) = box27773_11_gram22_run0 := by decide +kernel

private theorem box27773_11_gram22_run : box27773_11_gram20_right.bind (run row27773Orientation.signs 22 0xb2a5b265b593a283a352827152b6b2a5b365b265a2657154b593b3626352b342753242517321532152103210) = box27773_11_gram22_run0 :=
  box27773_11_gram22_run0_eq

def box27773_11_gram22 : Tree 12 := .close 22 0xb2a5b265b593a283a352827152b6b2a5b365b265a2657154b593b3626352b342753242517321532152103210
private theorem box27773_11_gram22_checked : box27773_11_gram22.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box27773_11_gram22_run (by decide +kernel)

def box27773_11_gram20 : Tree 12 := .split 24 0xb4909053b062a671a27161509540b49260727632a7817021b264b0647154925390536472635260524051423143509540 1 2 (65791817008439) box27773_11_gram21 box27773_11_gram22
private theorem box27773_11_gram20_checked : box27773_11_gram20.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box27773_11_gram20_run box27773_11_gram20_left_eq box27773_11_gram20_right_eq box27773_11_gram21_checked box27773_11_gram22_checked

def box27773_11_gram18 : Tree 12 := .split 12 0xa475a265b264705490536372753242517321532152103210 0 5 (85435659266182) box27773_11_gram19 box27773_11_gram20
private theorem box27773_11_gram18_checked : box27773_11_gram18.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box27773_11_gram18_run box27773_11_gram18_left_eq box27773_11_gram18_right_eq box27773_11_gram19_checked box27773_11_gram20_checked

private def box27773_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram17_right.bind (run row27773Orientation.signs 9 0xa26563728032a28182718231732152103210))).map Grid.toRows)
private def box27773_11_gram23_run0 : Option (Grid 12) := box27773_11_gram23_run0Rows.map Grid.ofRows
private theorem box27773_11_gram23_run0_eq : (box27773_11_gram17_right.bind (run row27773Orientation.signs 9 0xa26563728032a28182718231732152103210)) = box27773_11_gram23_run0 := by decide +kernel

private theorem box27773_11_gram23_run : box27773_11_gram17_right.bind (run row27773Orientation.signs 9 0xa26563728032a28182718231732152103210) = box27773_11_gram23_run0 :=
  box27773_11_gram23_run0_eq

private def box27773_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram23_run0 0 0 0 5 (85435659266182) false).map Grid.toRows)
private def box27773_11_gram23_left : Option (Grid 12) := box27773_11_gram23_leftRows.map Grid.ofRows
private theorem box27773_11_gram23_left_eq : splitChild? row27773Orientation.signs box27773_11_gram23_run0 0 0 0 5 (85435659266182) false = box27773_11_gram23_left := by decide +kernel

private def box27773_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram23_run0 0 0 0 5 (85435659266182) true).map Grid.toRows)
private def box27773_11_gram23_right : Option (Grid 12) := box27773_11_gram23_rightRows.map Grid.ofRows
private theorem box27773_11_gram23_right_eq : splitChild? row27773Orientation.signs box27773_11_gram23_run0 0 0 0 5 (85435659266182) true = box27773_11_gram23_right := by decide +kernel

private def box27773_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram23_left.bind (run row27773Orientation.signs 32 0xb490635060a5a640a0839053b062a352a321a450a265a065a083b4926072a621a32143509250a6409540a475a265b264b06471547054a08392539053615260527532613240514231a32143503250954053105210))).map Grid.toRows)
private def box27773_11_gram24_run0 : Option (Grid 12) := box27773_11_gram24_run0Rows.map Grid.ofRows
private theorem box27773_11_gram24_run0_eq : (box27773_11_gram23_left.bind (run row27773Orientation.signs 32 0xb490635060a5a640a0839053b062a352a321a450a265a065a083b4926072a621a32143509250a6409540a475a265b264b06471547054a08392539053615260527532613240514231a32143503250954053105210)) = box27773_11_gram24_run0 := by decide +kernel

private def box27773_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram24_run0.bind (run row27773Orientation.signs 10 0xb490635060a5a640a0839053b062a352a321a450))).map Grid.toRows)
private def box27773_11_gram24_run32 : Option (Grid 12) := box27773_11_gram24_run32Rows.map Grid.ofRows
private theorem box27773_11_gram24_run32_eq : (box27773_11_gram24_run0.bind (run row27773Orientation.signs 10 0xb490635060a5a640a0839053b062a352a321a450)) = box27773_11_gram24_run32 := by decide +kernel

private theorem box27773_11_gram24_run : box27773_11_gram23_left.bind (run row27773Orientation.signs 42 0xb490635060a5a640a0839053b062a352a321a450a265a065a083b4926072a621a32143509250a6409540a475a265b264b06471547054a08392539053615260527532613240514231a32143503250954053105210) = box27773_11_gram24_run32 :=
  run_from_eq row27773Orientation.signs 32 10 0xb490635060a5a640a0839053b062a352a321a450a265a065a083b4926072a621a32143509250a6409540a475a265b264b06471547054a08392539053615260527532613240514231a32143503250954053105210 box27773_11_gram24_run0_eq (box27773_11_gram24_run32_eq)

private def box27773_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram24_run32 0 0 1 2 (81910155649775) false).map Grid.toRows)
private def box27773_11_gram24_left : Option (Grid 12) := box27773_11_gram24_leftRows.map Grid.ofRows
private theorem box27773_11_gram24_left_eq : splitChild? row27773Orientation.signs box27773_11_gram24_run32 0 0 1 2 (81910155649775) false = box27773_11_gram24_left := by decide +kernel

private def box27773_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram24_run32 0 0 1 2 (81910155649775) true).map Grid.toRows)
private def box27773_11_gram24_right : Option (Grid 12) := box27773_11_gram24_rightRows.map Grid.ofRows
private theorem box27773_11_gram24_right_eq : splitChild? row27773Orientation.signs box27773_11_gram24_run32 0 0 1 2 (81910155649775) true = box27773_11_gram24_right := by decide +kernel

private def box27773_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram24_left.bind (run row27773Orientation.signs 32 0x50b6b0a5a065b593a083b0436072b362b062a352a3217021b490635043509540b2a560a5a2657154b593a283a0839053b362a3526352b342753282714251a3217321532152103210))).map Grid.toRows)
private def box27773_11_gram25_run0 : Option (Grid 12) := box27773_11_gram25_run0Rows.map Grid.ofRows
private theorem box27773_11_gram25_run0_eq : (box27773_11_gram24_left.bind (run row27773Orientation.signs 32 0x50b6b0a5a065b593a083b0436072b362b062a352a3217021b490635043509540b2a560a5a2657154b593a283a0839053b362a3526352b342753282714251a3217321532152103210)) = box27773_11_gram25_run0 := by decide +kernel

private def box27773_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram25_run0.bind (run row27773Orientation.signs 4 0x50b6b0a5a065b593))).map Grid.toRows)
private def box27773_11_gram25_run32 : Option (Grid 12) := box27773_11_gram25_run32Rows.map Grid.ofRows
private theorem box27773_11_gram25_run32_eq : (box27773_11_gram25_run0.bind (run row27773Orientation.signs 4 0x50b6b0a5a065b593)) = box27773_11_gram25_run32 := by decide +kernel

private theorem box27773_11_gram25_run : box27773_11_gram24_left.bind (run row27773Orientation.signs 36 0x50b6b0a5a065b593a083b0436072b362b062a352a3217021b490635043509540b2a560a5a2657154b593a283a0839053b362a3526352b342753282714251a3217321532152103210) = box27773_11_gram25_run32 :=
  run_from_eq row27773Orientation.signs 32 4 0x50b6b0a5a065b593a083b0436072b362b062a352a3217021b490635043509540b2a560a5a2657154b593a283a0839053b362a3526352b342753282714251a3217321532152103210 box27773_11_gram25_run0_eq (box27773_11_gram25_run32_eq)

def box27773_11_gram25 : Tree 12 := .close 36 0x50b6b0a5a065b593a083b0436072b362b062a352a3217021b490635043509540b2a560a5a2657154b593a283a0839053b362a3526352b342753282714251a3217321532152103210
private theorem box27773_11_gram25_checked : box27773_11_gram25.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box27773_11_gram25_run (by decide +kernel)

private def box27773_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram24_right.bind (run row27773Orientation.signs 15 0x52b6b2a5b265a265b593a283b362a3526352b34242518231532152103210))).map Grid.toRows)
private def box27773_11_gram26_run0 : Option (Grid 12) := box27773_11_gram26_run0Rows.map Grid.ofRows
private theorem box27773_11_gram26_run0_eq : (box27773_11_gram24_right.bind (run row27773Orientation.signs 15 0x52b6b2a5b265a265b593a283b362a3526352b34242518231532152103210)) = box27773_11_gram26_run0 := by decide +kernel

private theorem box27773_11_gram26_run : box27773_11_gram24_right.bind (run row27773Orientation.signs 15 0x52b6b2a5b265a265b593a283b362a3526352b34242518231532152103210) = box27773_11_gram26_run0 :=
  box27773_11_gram26_run0_eq

def box27773_11_gram26 : Tree 12 := .close 15 0x52b6b2a5b265a265b593a283b362a3526352b34242518231532152103210
private theorem box27773_11_gram26_checked : box27773_11_gram26.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box27773_11_gram26_run (by decide +kernel)

def box27773_11_gram24 : Tree 12 := .split 42 0xb490635060a5a640a0839053b062a352a321a450a265a065a083b4926072a621a32143509250a6409540a475a265b264b06471547054a08392539053615260527532613240514231a32143503250954053105210 1 2 (81910155649775) box27773_11_gram25 box27773_11_gram26
private theorem box27773_11_gram24_checked : box27773_11_gram24.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box27773_11_gram24_run box27773_11_gram24_left_eq box27773_11_gram24_right_eq box27773_11_gram25_checked box27773_11_gram26_checked

private def box27773_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram23_right.bind (run row27773Orientation.signs 32 0x84a6a486a476847686a584a586327632a490a640a6b963b9a9b696b4b364b3428532b490a9509650a45064506350a6409540b29660a596b4b064a0839053a35282a1a271a721a321b4909650a4506450954060a5a265a065b064a0839053b492b062a352a781a2818271a621a321645092509540a265b2647154a653865392539053a3526352615260526042753242514051423143509540853053105210))).map Grid.toRows)
private def box27773_11_gram27_run0 : Option (Grid 12) := box27773_11_gram27_run0Rows.map Grid.ofRows
private theorem box27773_11_gram27_run0_eq : (box27773_11_gram23_right.bind (run row27773Orientation.signs 32 0x84a6a486a476847686a584a586327632a490a640a6b963b9a9b696b4b364b3428532b490a9509650a45064506350a6409540b29660a596b4b064a0839053a35282a1a271a721a321b4909650a4506450954060a5a265a065b064a0839053b492b062a352a781a2818271a621a321645092509540a265b2647154a653865392539053a3526352615260526042753242514051423143509540853053105210)) = box27773_11_gram27_run0 := by decide +kernel

private def box27773_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram27_run0.bind (run row27773Orientation.signs 32 0x84a6a486a476847686a584a586327632a490a640a6b963b9a9b696b4b364b3428532b490a9509650a45064506350a6409540b29660a596b4b064a0839053a35282a1a271a721a321b4909650a4506450954060a5a265a065b064a0839053))).map Grid.toRows)
private def box27773_11_gram27_run32 : Option (Grid 12) := box27773_11_gram27_run32Rows.map Grid.ofRows
private theorem box27773_11_gram27_run32_eq : (box27773_11_gram27_run0.bind (run row27773Orientation.signs 32 0x84a6a486a476847686a584a586327632a490a640a6b963b9a9b696b4b364b3428532b490a9509650a45064506350a6409540b29660a596b4b064a0839053a35282a1a271a721a321b4909650a4506450954060a5a265a065b064a0839053)) = box27773_11_gram27_run32 := by decide +kernel

private def box27773_11_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram27_run32.bind (run row27773Orientation.signs 15 0x84a6a486a476847686a584a586327632a490a640a6b963b9a9b696b4b364))).map Grid.toRows)
private def box27773_11_gram27_run64 : Option (Grid 12) := box27773_11_gram27_run64Rows.map Grid.ofRows
private theorem box27773_11_gram27_run64_eq : (box27773_11_gram27_run32.bind (run row27773Orientation.signs 15 0x84a6a486a476847686a584a586327632a490a640a6b963b9a9b696b4b364)) = box27773_11_gram27_run64 := by decide +kernel

private theorem box27773_11_gram27_run : box27773_11_gram23_right.bind (run row27773Orientation.signs 79 0x84a6a486a476847686a584a586327632a490a640a6b963b9a9b696b4b364b3428532b490a9509650a45064506350a6409540b29660a596b4b064a0839053a35282a1a271a721a321b4909650a4506450954060a5a265a065b064a0839053b492b062a352a781a2818271a621a321645092509540a265b2647154a653865392539053a3526352615260526042753242514051423143509540853053105210) = box27773_11_gram27_run64 :=
  run_from_eq row27773Orientation.signs 32 47 0x84a6a486a476847686a584a586327632a490a640a6b963b9a9b696b4b364b3428532b490a9509650a45064506350a6409540b29660a596b4b064a0839053a35282a1a271a721a321b4909650a4506450954060a5a265a065b064a0839053b492b062a352a781a2818271a621a321645092509540a265b2647154a653865392539053a3526352615260526042753242514051423143509540853053105210 box27773_11_gram27_run0_eq (run_from_eq row27773Orientation.signs 32 15 0x84a6a486a476847686a584a586327632a490a640a6b963b9a9b696b4b364b3428532b490a9509650a45064506350a6409540b29660a596b4b064a0839053a35282a1a271a721a321b4909650a4506450954060a5a265a065b064a0839053 box27773_11_gram27_run32_eq (box27773_11_gram27_run64_eq))

def box27773_11_gram27 : Tree 12 := .close 79 0x84a6a486a476847686a584a586327632a490a640a6b963b9a9b696b4b364b3428532b490a9509650a45064506350a6409540b29660a596b4b064a0839053a35282a1a271a721a321b4909650a4506450954060a5a265a065b064a0839053b492b062a352a781a2818271a621a321645092509540a265b2647154a653865392539053a3526352615260526042753242514051423143509540853053105210
private theorem box27773_11_gram27_checked : box27773_11_gram27.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box27773_11_gram27_run (by decide +kernel)

def box27773_11_gram23 : Tree 12 := .split 9 0xa26563728032a28182718231732152103210 0 5 (85435659266182) box27773_11_gram24 box27773_11_gram27
private theorem box27773_11_gram23_checked : box27773_11_gram23.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box27773_11_gram23_run box27773_11_gram23_left_eq box27773_11_gram23_right_eq box27773_11_gram24_checked box27773_11_gram27_checked

def box27773_11_gram17 : Tree 12 := .split 2 0x76424051 1 2 (73850986329107) box27773_11_gram18 box27773_11_gram23
private theorem box27773_11_gram17_checked : box27773_11_gram17.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box27773_11_gram17_run box27773_11_gram17_left_eq box27773_11_gram17_right_eq box27773_11_gram18_checked box27773_11_gram23_checked

private def box27773_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram16_right.bind (run row27773Orientation.signs 3 0x905340515310))).map Grid.toRows)
private def box27773_11_gram28_run0 : Option (Grid 12) := box27773_11_gram28_run0Rows.map Grid.ofRows
private theorem box27773_11_gram28_run0_eq : (box27773_11_gram16_right.bind (run row27773Orientation.signs 3 0x905340515310)) = box27773_11_gram28_run0 := by decide +kernel

private theorem box27773_11_gram28_run : box27773_11_gram16_right.bind (run row27773Orientation.signs 3 0x905340515310) = box27773_11_gram28_run0 :=
  box27773_11_gram28_run0_eq

private def box27773_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram28_run0 0 0 1 2 (73850986329107) false).map Grid.toRows)
private def box27773_11_gram28_left : Option (Grid 12) := box27773_11_gram28_leftRows.map Grid.ofRows
private theorem box27773_11_gram28_left_eq : splitChild? row27773Orientation.signs box27773_11_gram28_run0 0 0 1 2 (73850986329107) false = box27773_11_gram28_left := by decide +kernel

private def box27773_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram28_run0 0 0 1 2 (73850986329107) true).map Grid.toRows)
private def box27773_11_gram28_right : Option (Grid 12) := box27773_11_gram28_rightRows.map Grid.ofRows
private theorem box27773_11_gram28_right_eq : splitChild? row27773Orientation.signs box27773_11_gram28_run0 0 0 1 2 (73850986329107) true = box27773_11_gram28_right := by decide +kernel

private def box27773_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram28_left.bind (run row27773Orientation.signs 5 0x6372a281827173213210))).map Grid.toRows)
private def box27773_11_gram29_run0 : Option (Grid 12) := box27773_11_gram29_run0Rows.map Grid.ofRows
private theorem box27773_11_gram29_run0_eq : (box27773_11_gram28_left.bind (run row27773Orientation.signs 5 0x6372a281827173213210)) = box27773_11_gram29_run0 := by decide +kernel

private theorem box27773_11_gram29_run : box27773_11_gram28_left.bind (run row27773Orientation.signs 5 0x6372a281827173213210) = box27773_11_gram29_run0 :=
  box27773_11_gram29_run0_eq

private def box27773_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram29_run0 0 0 0 5 (107760287403550) false).map Grid.toRows)
private def box27773_11_gram29_left : Option (Grid 12) := box27773_11_gram29_leftRows.map Grid.ofRows
private theorem box27773_11_gram29_left_eq : splitChild? row27773Orientation.signs box27773_11_gram29_run0 0 0 0 5 (107760287403550) false = box27773_11_gram29_left := by decide +kernel

private def box27773_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram29_run0 0 0 0 5 (107760287403550) true).map Grid.toRows)
private def box27773_11_gram29_right : Option (Grid 12) := box27773_11_gram29_rightRows.map Grid.ofRows
private theorem box27773_11_gram29_right_eq : splitChild? row27773Orientation.signs box27773_11_gram29_run0 0 0 0 5 (107760287403550) true = box27773_11_gram29_right := by decide +kernel

private def box27773_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram29_left.bind (run row27773Orientation.signs 29 0x71547532954073a8a721715490537532954073a89053a352a721a321a265a621a2818271a265b264715461527532405142314350954053105210))).map Grid.toRows)
private def box27773_11_gram30_run0 : Option (Grid 12) := box27773_11_gram30_run0Rows.map Grid.ofRows
private theorem box27773_11_gram30_run0_eq : (box27773_11_gram29_left.bind (run row27773Orientation.signs 29 0x71547532954073a8a721715490537532954073a89053a352a721a321a265a621a2818271a265b264715461527532405142314350954053105210)) = box27773_11_gram30_run0 := by decide +kernel

private theorem box27773_11_gram30_run : box27773_11_gram29_left.bind (run row27773Orientation.signs 29 0x71547532954073a8a721715490537532954073a89053a352a721a321a265a621a2818271a265b264715461527532405142314350954053105210) = box27773_11_gram30_run0 :=
  box27773_11_gram30_run0_eq

private def box27773_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram30_run0 0 0 1 2 (65791817008439) false).map Grid.toRows)
private def box27773_11_gram30_left : Option (Grid 12) := box27773_11_gram30_leftRows.map Grid.ofRows
private theorem box27773_11_gram30_left_eq : splitChild? row27773Orientation.signs box27773_11_gram30_run0 0 0 1 2 (65791817008439) false = box27773_11_gram30_left := by decide +kernel

private def box27773_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram30_run0 0 0 1 2 (65791817008439) true).map Grid.toRows)
private def box27773_11_gram30_right : Option (Grid 12) := box27773_11_gram30_rightRows.map Grid.ofRows
private theorem box27773_11_gram30_right_eq : splitChild? row27773Orientation.signs box27773_11_gram30_run0 0 0 1 2 (65791817008439) true = box27773_11_gram30_right := by decide +kernel

private def box27773_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram30_left.bind (run row27773Orientation.signs 32 0xa562a652a2818271a62152b6b5a6b2a5b2657154b593a283b362a152b3427532813282a1a2818271a6217321b490954073a8a265b264b0647154a2839053b492b062a3526352a152615260527532a28182714251a721a621a321732163215321925052103210))).map Grid.toRows)
private def box27773_11_gram31_run0 : Option (Grid 12) := box27773_11_gram31_run0Rows.map Grid.ofRows
private theorem box27773_11_gram31_run0_eq : (box27773_11_gram30_left.bind (run row27773Orientation.signs 32 0xa562a652a2818271a62152b6b5a6b2a5b2657154b593a283b362a152b3427532813282a1a2818271a6217321b490954073a8a265b264b0647154a2839053b492b062a3526352a152615260527532a28182714251a721a621a321732163215321925052103210)) = box27773_11_gram31_run0 := by decide +kernel

private def box27773_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram31_run0.bind (run row27773Orientation.signs 19 0xa562a652a2818271a62152b6b5a6b2a5b2657154b593a283b362a152b3427532813282a1a281))).map Grid.toRows)
private def box27773_11_gram31_run32 : Option (Grid 12) := box27773_11_gram31_run32Rows.map Grid.ofRows
private theorem box27773_11_gram31_run32_eq : (box27773_11_gram31_run0.bind (run row27773Orientation.signs 19 0xa562a652a2818271a62152b6b5a6b2a5b2657154b593a283b362a152b3427532813282a1a281)) = box27773_11_gram31_run32 := by decide +kernel

private theorem box27773_11_gram31_run : box27773_11_gram30_left.bind (run row27773Orientation.signs 51 0xa562a652a2818271a62152b6b5a6b2a5b2657154b593a283b362a152b3427532813282a1a2818271a6217321b490954073a8a265b264b0647154a2839053b492b062a3526352a152615260527532a28182714251a721a621a321732163215321925052103210) = box27773_11_gram31_run32 :=
  run_from_eq row27773Orientation.signs 32 19 0xa562a652a2818271a62152b6b5a6b2a5b2657154b593a283b362a152b3427532813282a1a2818271a6217321b490954073a8a265b264b0647154a2839053b492b062a3526352a152615260527532a28182714251a721a621a321732163215321925052103210 box27773_11_gram31_run0_eq (box27773_11_gram31_run32_eq)

def box27773_11_gram31 : Tree 12 := .close 51 0xa562a652a2818271a62152b6b5a6b2a5b2657154b593a283b362a152b3427532813282a1a2818271a6217321b490954073a8a265b264b0647154a2839053b492b062a3526352a152615260527532a28182714251a721a621a321732163215321925052103210
private theorem box27773_11_gram31_checked : box27773_11_gram31.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box27773_11_gram31_run (by decide +kernel)

private def box27773_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram30_right.bind (run row27773Orientation.signs 22 0xa053a382a35282a1a2818271a265a0657154a083a352a152605275328032a2818271a3217321532152103210))).map Grid.toRows)
private def box27773_11_gram32_run0 : Option (Grid 12) := box27773_11_gram32_run0Rows.map Grid.ofRows
private theorem box27773_11_gram32_run0_eq : (box27773_11_gram30_right.bind (run row27773Orientation.signs 22 0xa053a382a35282a1a2818271a265a0657154a083a352a152605275328032a2818271a3217321532152103210)) = box27773_11_gram32_run0 := by decide +kernel

private theorem box27773_11_gram32_run : box27773_11_gram30_right.bind (run row27773Orientation.signs 22 0xa053a382a35282a1a2818271a265a0657154a083a352a152605275328032a2818271a3217321532152103210) = box27773_11_gram32_run0 :=
  box27773_11_gram32_run0_eq

def box27773_11_gram32 : Tree 12 := .close 22 0xa053a382a35282a1a2818271a265a0657154a083a352a152605275328032a2818271a3217321532152103210
private theorem box27773_11_gram32_checked : box27773_11_gram32.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box27773_11_gram32_run (by decide +kernel)

def box27773_11_gram30 : Tree 12 := .split 29 0x71547532954073a8a721715490537532954073a89053a352a721a321a265a621a2818271a265b264715461527532405142314350954053105210 1 2 (65791817008439) box27773_11_gram31 box27773_11_gram32
private theorem box27773_11_gram30_checked : box27773_11_gram30.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box27773_11_gram30_run box27773_11_gram30_left_eq box27773_11_gram30_right_eq box27773_11_gram31_checked box27773_11_gram32_checked

private def box27773_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram29_right.bind (run row27773Orientation.signs 17 0x73a8a7217154753273a8a7217154753273a8a721a321a265a621a265615253105210))).map Grid.toRows)
private def box27773_11_gram33_run0 : Option (Grid 12) := box27773_11_gram33_run0Rows.map Grid.ofRows
private theorem box27773_11_gram33_run0_eq : (box27773_11_gram29_right.bind (run row27773Orientation.signs 17 0x73a8a7217154753273a8a7217154753273a8a721a321a265a621a265615253105210)) = box27773_11_gram33_run0 := by decide +kernel

private theorem box27773_11_gram33_run : box27773_11_gram29_right.bind (run row27773Orientation.signs 17 0x73a8a7217154753273a8a7217154753273a8a721a321a265a621a265615253105210) = box27773_11_gram33_run0 :=
  box27773_11_gram33_run0_eq

private def box27773_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram33_run0 0 0 1 2 (65791817008439) false).map Grid.toRows)
private def box27773_11_gram33_left : Option (Grid 12) := box27773_11_gram33_leftRows.map Grid.ofRows
private theorem box27773_11_gram33_left_eq : splitChild? row27773Orientation.signs box27773_11_gram33_run0 0 0 1 2 (65791817008439) false = box27773_11_gram33_left := by decide +kernel

private def box27773_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram33_run0 0 0 1 2 (65791817008439) true).map Grid.toRows)
private def box27773_11_gram33_right : Option (Grid 12) := box27773_11_gram33_rightRows.map Grid.ofRows
private theorem box27773_11_gram33_right_eq : splitChild? row27773Orientation.signs box27773_11_gram33_run0 0 0 1 2 (65791817008439) true = box27773_11_gram33_right := by decide +kernel

private def box27773_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram33_left.bind (run row27773Orientation.signs 13 0xa182a152813282a1a2818271a2657154a1527532532152103210))).map Grid.toRows)
private def box27773_11_gram34_run0 : Option (Grid 12) := box27773_11_gram34_run0Rows.map Grid.ofRows
private theorem box27773_11_gram34_run0_eq : (box27773_11_gram33_left.bind (run row27773Orientation.signs 13 0xa182a152813282a1a2818271a2657154a1527532532152103210)) = box27773_11_gram34_run0 := by decide +kernel

private theorem box27773_11_gram34_run : box27773_11_gram33_left.bind (run row27773Orientation.signs 13 0xa182a152813282a1a2818271a2657154a1527532532152103210) = box27773_11_gram34_run0 :=
  box27773_11_gram34_run0_eq

def box27773_11_gram34 : Tree 12 := .close 13 0xa182a152813282a1a2818271a2657154a1527532532152103210
private theorem box27773_11_gram34_checked : box27773_11_gram34.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box27773_11_gram34_run (by decide +kernel)

private def box27773_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram33_right.bind (run row27773Orientation.signs 16 0x105353a2a38282a1a2818271a2657154a1527532813282a1a281827152103210))).map Grid.toRows)
private def box27773_11_gram35_run0 : Option (Grid 12) := box27773_11_gram35_run0Rows.map Grid.ofRows
private theorem box27773_11_gram35_run0_eq : (box27773_11_gram33_right.bind (run row27773Orientation.signs 16 0x105353a2a38282a1a2818271a2657154a1527532813282a1a281827152103210)) = box27773_11_gram35_run0 := by decide +kernel

private theorem box27773_11_gram35_run : box27773_11_gram33_right.bind (run row27773Orientation.signs 16 0x105353a2a38282a1a2818271a2657154a1527532813282a1a281827152103210) = box27773_11_gram35_run0 :=
  box27773_11_gram35_run0_eq

def box27773_11_gram35 : Tree 12 := .close 16 0x105353a2a38282a1a2818271a2657154a1527532813282a1a281827152103210
private theorem box27773_11_gram35_checked : box27773_11_gram35.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box27773_11_gram35_run (by decide +kernel)

def box27773_11_gram33 : Tree 12 := .split 17 0x73a8a7217154753273a8a7217154753273a8a721a321a265a621a265615253105210 1 2 (65791817008439) box27773_11_gram34 box27773_11_gram35
private theorem box27773_11_gram33_checked : box27773_11_gram33.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box27773_11_gram33_run box27773_11_gram33_left_eq box27773_11_gram33_right_eq box27773_11_gram34_checked box27773_11_gram35_checked

def box27773_11_gram29 : Tree 12 := .split 5 0x6372a281827173213210 0 5 (107760287403550) box27773_11_gram30 box27773_11_gram33
private theorem box27773_11_gram29_checked : box27773_11_gram29.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box27773_11_gram29_run box27773_11_gram29_left_eq box27773_11_gram29_right_eq box27773_11_gram30_checked box27773_11_gram33_checked

private def box27773_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram28_right.bind (run row27773Orientation.signs 20 0xa083a321a2818132803282a1a265a065b032a621a265b26461526052a28182714251823152103210))).map Grid.toRows)
private def box27773_11_gram36_run0 : Option (Grid 12) := box27773_11_gram36_run0Rows.map Grid.ofRows
private theorem box27773_11_gram36_run0_eq : (box27773_11_gram28_right.bind (run row27773Orientation.signs 20 0xa083a321a2818132803282a1a265a065b032a621a265b26461526052a28182714251823152103210)) = box27773_11_gram36_run0 := by decide +kernel

private theorem box27773_11_gram36_run : box27773_11_gram28_right.bind (run row27773Orientation.signs 20 0xa083a321a2818132803282a1a265a065b032a621a265b26461526052a28182714251823152103210) = box27773_11_gram36_run0 :=
  box27773_11_gram36_run0_eq

private def box27773_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram36_run0 0 0 0 5 (107760287403550) false).map Grid.toRows)
private def box27773_11_gram36_left : Option (Grid 12) := box27773_11_gram36_leftRows.map Grid.ofRows
private theorem box27773_11_gram36_left_eq : splitChild? row27773Orientation.signs box27773_11_gram36_run0 0 0 0 5 (107760287403550) false = box27773_11_gram36_left := by decide +kernel

private def box27773_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram36_run0 0 0 0 5 (107760287403550) true).map Grid.toRows)
private def box27773_11_gram36_right : Option (Grid 12) := box27773_11_gram36_rightRows.map Grid.ofRows
private theorem box27773_11_gram36_right_eq : splitChild? row27773Orientation.signs box27773_11_gram36_run0 0 0 0 5 (107760287403550) true = box27773_11_gram36_right := by decide +kernel

private def box27773_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram36_left.bind (run row27773Orientation.signs 32 0x52b6b2a5b5935263b362a281954063b9b365b26596b4b5939053b243b342813282a1b4909650954063b9b296b065b064b59392539053b243b342813282a1b490965096409540b296b06492539053b062813282a1b4a09650a450645063504350964095406340a265a065b264b06490536052604240514231b4a0a4504350954053105210))).map Grid.toRows)
private def box27773_11_gram37_run0 : Option (Grid 12) := box27773_11_gram37_run0Rows.map Grid.ofRows
private theorem box27773_11_gram37_run0_eq : (box27773_11_gram36_left.bind (run row27773Orientation.signs 32 0x52b6b2a5b5935263b362a281954063b9b365b26596b4b5939053b243b342813282a1b4909650954063b9b296b065b064b59392539053b243b342813282a1b490965096409540b296b06492539053b062813282a1b4a09650a450645063504350964095406340a265a065b264b06490536052604240514231b4a0a4504350954053105210)) = box27773_11_gram37_run0 := by decide +kernel

private def box27773_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram37_run0.bind (run row27773Orientation.signs 32 0x52b6b2a5b5935263b362a281954063b9b365b26596b4b5939053b243b342813282a1b4909650954063b9b296b065b064b59392539053b243b342813282a1b49096509640))).map Grid.toRows)
private def box27773_11_gram37_run32 : Option (Grid 12) := box27773_11_gram37_run32Rows.map Grid.ofRows
private theorem box27773_11_gram37_run32_eq : (box27773_11_gram37_run0.bind (run row27773Orientation.signs 32 0x52b6b2a5b5935263b362a281954063b9b365b26596b4b5939053b243b342813282a1b4909650954063b9b296b065b064b59392539053b243b342813282a1b49096509640)) = box27773_11_gram37_run32 := by decide +kernel

private def box27773_11_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram37_run32.bind (run row27773Orientation.signs 2 0x52b6b2a5))).map Grid.toRows)
private def box27773_11_gram37_run64 : Option (Grid 12) := box27773_11_gram37_run64Rows.map Grid.ofRows
private theorem box27773_11_gram37_run64_eq : (box27773_11_gram37_run32.bind (run row27773Orientation.signs 2 0x52b6b2a5)) = box27773_11_gram37_run64 := by decide +kernel

private theorem box27773_11_gram37_run : box27773_11_gram36_left.bind (run row27773Orientation.signs 66 0x52b6b2a5b5935263b362a281954063b9b365b26596b4b5939053b243b342813282a1b4909650954063b9b296b065b064b59392539053b243b342813282a1b490965096409540b296b06492539053b062813282a1b4a09650a450645063504350964095406340a265a065b264b06490536052604240514231b4a0a4504350954053105210) = box27773_11_gram37_run64 :=
  run_from_eq row27773Orientation.signs 32 34 0x52b6b2a5b5935263b362a281954063b9b365b26596b4b5939053b243b342813282a1b4909650954063b9b296b065b064b59392539053b243b342813282a1b490965096409540b296b06492539053b062813282a1b4a09650a450645063504350964095406340a265a065b264b06490536052604240514231b4a0a4504350954053105210 box27773_11_gram37_run0_eq (run_from_eq row27773Orientation.signs 32 2 0x52b6b2a5b5935263b362a281954063b9b365b26596b4b5939053b243b342813282a1b4909650954063b9b296b065b064b59392539053b243b342813282a1b49096509640 box27773_11_gram37_run32_eq (box27773_11_gram37_run64_eq))

def box27773_11_gram37 : Tree 12 := .close 66 0x52b6b2a5b5935263b362a281954063b9b365b26596b4b5939053b243b342813282a1b4909650954063b9b296b065b064b59392539053b243b342813282a1b490965096409540b296b06492539053b062813282a1b4a09650a450645063504350964095406340a265a065b264b06490536052604240514231b4a0a4504350954053105210
private theorem box27773_11_gram37_checked : box27773_11_gram37.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box27773_11_gram37_run (by decide +kernel)

private def box27773_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram36_right.bind (run row27773Orientation.signs 5 0x4350a265405153105210))).map Grid.toRows)
private def box27773_11_gram38_run0 : Option (Grid 12) := box27773_11_gram38_run0Rows.map Grid.ofRows
private theorem box27773_11_gram38_run0_eq : (box27773_11_gram36_right.bind (run row27773Orientation.signs 5 0x4350a265405153105210)) = box27773_11_gram38_run0 := by decide +kernel

private theorem box27773_11_gram38_run : box27773_11_gram36_right.bind (run row27773Orientation.signs 5 0x4350a265405153105210) = box27773_11_gram38_run0 :=
  box27773_11_gram38_run0_eq

private def box27773_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram38_run0 0 0 1 2 (81910155649775) false).map Grid.toRows)
private def box27773_11_gram38_left : Option (Grid 12) := box27773_11_gram38_leftRows.map Grid.ofRows
private theorem box27773_11_gram38_left_eq : splitChild? row27773Orientation.signs box27773_11_gram38_run0 0 0 1 2 (81910155649775) false = box27773_11_gram38_left := by decide +kernel

private def box27773_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram38_run0 0 0 1 2 (81910155649775) true).map Grid.toRows)
private def box27773_11_gram38_right : Option (Grid 12) := box27773_11_gram38_rightRows.map Grid.ofRows
private theorem box27773_11_gram38_right_eq : splitChild? row27773Orientation.signs box27773_11_gram38_run0 0 0 1 2 (81910155649775) true = box27773_11_gram38_right := by decide +kernel

private def box27773_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram38_left.bind (run row27773Orientation.signs 24 0x734073a870a880a3a083a382a35282a1a781a2818271a7217021a265a0657154605275328132703282a1732152103210))).map Grid.toRows)
private def box27773_11_gram39_run0 : Option (Grid 12) := box27773_11_gram39_run0Rows.map Grid.ofRows
private theorem box27773_11_gram39_run0_eq : (box27773_11_gram38_left.bind (run row27773Orientation.signs 24 0x734073a870a880a3a083a382a35282a1a781a2818271a7217021a265a0657154605275328132703282a1732152103210)) = box27773_11_gram39_run0 := by decide +kernel

private theorem box27773_11_gram39_run : box27773_11_gram38_left.bind (run row27773Orientation.signs 24 0x734073a870a880a3a083a382a35282a1a781a2818271a7217021a265a0657154605275328132703282a1732152103210) = box27773_11_gram39_run0 :=
  box27773_11_gram39_run0_eq

def box27773_11_gram39 : Tree 12 := .close 24 0x734073a870a880a3a083a382a35282a1a781a2818271a7217021a265a0657154605275328132703282a1732152103210
private theorem box27773_11_gram39_checked : box27773_11_gram39.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box27773_11_gram39_run (by decide +kernel)

private def box27773_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram38_right.bind (run row27773Orientation.signs 18 0xa083a38282a1a321a150a265a065a283a083a382a652a352605282a1a281823152103210))).map Grid.toRows)
private def box27773_11_gram40_run0 : Option (Grid 12) := box27773_11_gram40_run0Rows.map Grid.ofRows
private theorem box27773_11_gram40_run0_eq : (box27773_11_gram38_right.bind (run row27773Orientation.signs 18 0xa083a38282a1a321a150a265a065a283a083a382a652a352605282a1a281823152103210)) = box27773_11_gram40_run0 := by decide +kernel

private theorem box27773_11_gram40_run : box27773_11_gram38_right.bind (run row27773Orientation.signs 18 0xa083a38282a1a321a150a265a065a283a083a382a652a352605282a1a281823152103210) = box27773_11_gram40_run0 :=
  box27773_11_gram40_run0_eq

def box27773_11_gram40 : Tree 12 := .close 18 0xa083a38282a1a321a150a265a065a283a083a382a652a352605282a1a281823152103210
private theorem box27773_11_gram40_checked : box27773_11_gram40.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box27773_11_gram40_run (by decide +kernel)

def box27773_11_gram38 : Tree 12 := .split 5 0x4350a265405153105210 1 2 (81910155649775) box27773_11_gram39 box27773_11_gram40
private theorem box27773_11_gram38_checked : box27773_11_gram38.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box27773_11_gram38_run box27773_11_gram38_left_eq box27773_11_gram38_right_eq box27773_11_gram39_checked box27773_11_gram40_checked

def box27773_11_gram36 : Tree 12 := .split 20 0xa083a321a2818132803282a1a265a065b032a621a265b26461526052a28182714251823152103210 0 5 (107760287403550) box27773_11_gram37 box27773_11_gram38
private theorem box27773_11_gram36_checked : box27773_11_gram36.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box27773_11_gram36_run box27773_11_gram36_left_eq box27773_11_gram36_right_eq box27773_11_gram37_checked box27773_11_gram38_checked

def box27773_11_gram28 : Tree 12 := .split 3 0x905340515310 1 2 (73850986329107) box27773_11_gram29 box27773_11_gram36
private theorem box27773_11_gram28_checked : box27773_11_gram28.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box27773_11_gram28_run box27773_11_gram28_left_eq box27773_11_gram28_right_eq box27773_11_gram29_checked box27773_11_gram36_checked

def box27773_11_gram16 : Tree 12 := .split 2 0x63723210 0 5 (96597973334866) box27773_11_gram17 box27773_11_gram28
theorem box27773_11_gram16_checked : box27773_11_gram16.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box27773_11_gram16_run box27773_11_gram16_left_eq box27773_11_gram16_right_eq box27773_11_gram17_checked box27773_11_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
