module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.Bounds

/-! # Gram checks for row 27773 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram8_right.bind (run row27773Orientation.signs 5 0xa2876372764282713210))).map Grid.toRows)
private def box27773_12_gram20_run0 : Option (Grid 12) := box27773_12_gram20_run0Rows.map Grid.ofRows
private theorem box27773_12_gram20_run0_eq : (box27773_12_gram8_right.bind (run row27773Orientation.signs 5 0xa2876372764282713210)) = box27773_12_gram20_run0 := by decide +kernel

private theorem box27773_12_gram20_run : box27773_12_gram8_right.bind (run row27773Orientation.signs 5 0xa2876372764282713210) = box27773_12_gram20_run0 :=
  box27773_12_gram20_run0_eq

private def box27773_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram20_run0 0 0 0 5 (97379342164345) false).map Grid.toRows)
private def box27773_12_gram20_left : Option (Grid 12) := box27773_12_gram20_leftRows.map Grid.ofRows
private theorem box27773_12_gram20_left_eq : splitChild? row27773Orientation.signs box27773_12_gram20_run0 0 0 0 5 (97379342164345) false = box27773_12_gram20_left := by decide +kernel

private def box27773_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram20_run0 0 0 0 5 (97379342164345) true).map Grid.toRows)
private def box27773_12_gram20_right : Option (Grid 12) := box27773_12_gram20_rightRows.map Grid.ofRows
private theorem box27773_12_gram20_right_eq : splitChild? row27773Orientation.signs box27773_12_gram20_run0 0 0 0 5 (97379342164345) true = box27773_12_gram20_right := by decide +kernel

private def box27773_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram20_left.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27773_12_gram21_run0 : Option (Grid 12) := box27773_12_gram21_run0Rows.map Grid.ofRows
private theorem box27773_12_gram21_run0_eq : (box27773_12_gram20_left.bind (run row27773Orientation.signs 1 0x4051)) = box27773_12_gram21_run0 := by decide +kernel

private theorem box27773_12_gram21_run : box27773_12_gram20_left.bind (run row27773Orientation.signs 1 0x4051) = box27773_12_gram21_run0 :=
  box27773_12_gram21_run0_eq

private def box27773_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram21_run0 0 0 1 2 (74739318826375) false).map Grid.toRows)
private def box27773_12_gram21_left : Option (Grid 12) := box27773_12_gram21_leftRows.map Grid.ofRows
private theorem box27773_12_gram21_left_eq : splitChild? row27773Orientation.signs box27773_12_gram21_run0 0 0 1 2 (74739318826375) false = box27773_12_gram21_left := by decide +kernel

private def box27773_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram21_run0 0 0 1 2 (74739318826375) true).map Grid.toRows)
private def box27773_12_gram21_right : Option (Grid 12) := box27773_12_gram21_rightRows.map Grid.ofRows
private theorem box27773_12_gram21_right_eq : splitChild? row27773Orientation.signs box27773_12_gram21_run0 0 0 1 2 (74739318826375) true = box27773_12_gram21_right := by decide +kernel

private def box27773_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram21_left.bind (run row27773Orientation.signs 21 0x905395409253905395409053a27195406072a7817021a265b26471547054753242517321532152103210))).map Grid.toRows)
private def box27773_12_gram22_run0 : Option (Grid 12) := box27773_12_gram22_run0Rows.map Grid.ofRows
private theorem box27773_12_gram22_run0_eq : (box27773_12_gram21_left.bind (run row27773Orientation.signs 21 0x905395409253905395409053a27195406072a7817021a265b26471547054753242517321532152103210)) = box27773_12_gram22_run0 := by decide +kernel

private theorem box27773_12_gram22_run : box27773_12_gram21_left.bind (run row27773Orientation.signs 21 0x905395409253905395409053a27195406072a7817021a265b26471547054753242517321532152103210) = box27773_12_gram22_run0 :=
  box27773_12_gram22_run0_eq

private def box27773_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram22_run0 0 0 0 5 (86258221387915) false).map Grid.toRows)
private def box27773_12_gram22_left : Option (Grid 12) := box27773_12_gram22_leftRows.map Grid.ofRows
private theorem box27773_12_gram22_left_eq : splitChild? row27773Orientation.signs box27773_12_gram22_run0 0 0 0 5 (86258221387915) false = box27773_12_gram22_left := by decide +kernel

private def box27773_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram22_run0 0 0 0 5 (86258221387915) true).map Grid.toRows)
private def box27773_12_gram22_right : Option (Grid 12) := box27773_12_gram22_rightRows.map Grid.ofRows
private theorem box27773_12_gram22_right_eq : splitChild? row27773Orientation.signs box27773_12_gram22_run0 0 0 0 5 (86258221387915) true = box27773_12_gram22_right := by decide +kernel

private def box27773_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram22_left.bind (run row27773Orientation.signs 32 0x5382528182718251532185ba52baa2b652b6b276b2a5b864b7647154b593867276327532a2718271b49095408430a2b6847686a5b2a5b365b06473547154b5939053b043867263726072b362a6327632853275328032a781a28182717321b4904350a64095408530a475a265b264b06471547054a0839053b49264726372b062a3526352605275328032a051405142317321532143509250325095405210))).map Grid.toRows)
private def box27773_12_gram23_run0 : Option (Grid 12) := box27773_12_gram23_run0Rows.map Grid.ofRows
private theorem box27773_12_gram23_run0_eq : (box27773_12_gram22_left.bind (run row27773Orientation.signs 32 0x5382528182718251532185ba52baa2b652b6b276b2a5b864b7647154b593867276327532a2718271b49095408430a2b6847686a5b2a5b365b06473547154b5939053b043867263726072b362a6327632853275328032a781a28182717321b4904350a64095408530a475a265b264b06471547054a0839053b49264726372b062a3526352605275328032a051405142317321532143509250325095405210)) = box27773_12_gram23_run0 := by decide +kernel

private def box27773_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram23_run0.bind (run row27773Orientation.signs 32 0x5382528182718251532185ba52baa2b652b6b276b2a5b864b7647154b593867276327532a2718271b49095408430a2b6847686a5b2a5b365b06473547154b5939053b043867263726072b362a6327632853275328032a781a28182717321))).map Grid.toRows)
private def box27773_12_gram23_run32 : Option (Grid 12) := box27773_12_gram23_run32Rows.map Grid.ofRows
private theorem box27773_12_gram23_run32_eq : (box27773_12_gram23_run0.bind (run row27773Orientation.signs 32 0x5382528182718251532185ba52baa2b652b6b276b2a5b864b7647154b593867276327532a2718271b49095408430a2b6847686a5b2a5b365b06473547154b5939053b043867263726072b362a6327632853275328032a781a28182717321)) = box27773_12_gram23_run32 := by decide +kernel

private def box27773_12_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram23_run32.bind (run row27773Orientation.signs 15 0x5382528182718251532185ba52baa2b652b6b276b2a5b864b7647154b593))).map Grid.toRows)
private def box27773_12_gram23_run64 : Option (Grid 12) := box27773_12_gram23_run64Rows.map Grid.ofRows
private theorem box27773_12_gram23_run64_eq : (box27773_12_gram23_run32.bind (run row27773Orientation.signs 15 0x5382528182718251532185ba52baa2b652b6b276b2a5b864b7647154b593)) = box27773_12_gram23_run64 := by decide +kernel

private theorem box27773_12_gram23_run : box27773_12_gram22_left.bind (run row27773Orientation.signs 79 0x5382528182718251532185ba52baa2b652b6b276b2a5b864b7647154b593867276327532a2718271b49095408430a2b6847686a5b2a5b365b06473547154b5939053b043867263726072b362a6327632853275328032a781a28182717321b4904350a64095408530a475a265b264b06471547054a0839053b49264726372b062a3526352605275328032a051405142317321532143509250325095405210) = box27773_12_gram23_run64 :=
  run_from_eq row27773Orientation.signs 32 47 0x5382528182718251532185ba52baa2b652b6b276b2a5b864b7647154b593867276327532a2718271b49095408430a2b6847686a5b2a5b365b06473547154b5939053b043867263726072b362a6327632853275328032a781a28182717321b4904350a64095408530a475a265b264b06471547054a0839053b49264726372b062a3526352605275328032a051405142317321532143509250325095405210 box27773_12_gram23_run0_eq (run_from_eq row27773Orientation.signs 32 15 0x5382528182718251532185ba52baa2b652b6b276b2a5b864b7647154b593867276327532a2718271b49095408430a2b6847686a5b2a5b365b06473547154b5939053b043867263726072b362a6327632853275328032a781a28182717321 box27773_12_gram23_run32_eq (box27773_12_gram23_run64_eq))

def box27773_12_gram23 : Tree 12 := .close 79 0x5382528182718251532185ba52baa2b652b6b276b2a5b864b7647154b593867276327532a2718271b49095408430a2b6847686a5b2a5b365b06473547154b5939053b043867263726072b362a6327632853275328032a781a28182717321b4904350a64095408530a475a265b264b06471547054a0839053b49264726372b062a3526352605275328032a051405142317321532143509250325095405210
private theorem box27773_12_gram23_checked : box27773_12_gram23.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram23_run (by decide +kernel)

private def box27773_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram22_right.bind (run row27773Orientation.signs 20 0xb490b0649053b49095409053b4929250954092539053b0629540b264b06464726052405142314350))).map Grid.toRows)
private def box27773_12_gram24_run0 : Option (Grid 12) := box27773_12_gram24_run0Rows.map Grid.ofRows
private theorem box27773_12_gram24_run0_eq : (box27773_12_gram22_right.bind (run row27773Orientation.signs 20 0xb490b0649053b49095409053b4929250954092539053b0629540b264b06464726052405142314350)) = box27773_12_gram24_run0 := by decide +kernel

private theorem box27773_12_gram24_run : box27773_12_gram22_right.bind (run row27773Orientation.signs 20 0xb490b0649053b49095409053b4929250954092539053b0629540b264b06464726052405142314350) = box27773_12_gram24_run0 :=
  box27773_12_gram24_run0_eq

private def box27773_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram24_run0 0 0 1 2 (66714125936055) false).map Grid.toRows)
private def box27773_12_gram24_left : Option (Grid 12) := box27773_12_gram24_leftRows.map Grid.ofRows
private theorem box27773_12_gram24_left_eq : splitChild? row27773Orientation.signs box27773_12_gram24_run0 0 0 1 2 (66714125936055) false = box27773_12_gram24_left := by decide +kernel

private def box27773_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram24_run0 0 0 1 2 (66714125936055) true).map Grid.toRows)
private def box27773_12_gram24_right : Option (Grid 12) := box27773_12_gram24_rightRows.map Grid.ofRows
private theorem box27773_12_gram24_right_eq : splitChild? row27773Orientation.signs box27773_12_gram24_run0 0 0 1 2 (66714125936055) true = box27773_12_gram24_right := by decide +kernel

private def box27773_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram24_left.bind (run row27773Orientation.signs 32 0xb2a5a295b264b593a2839253a352a2718271a321a9b0b4909540a2b6b276b2a5b365a065b764b0647154b5939053b04363726072b362763275328132a781a2818271a6217321a0217021b490435095406120a265b264b064715490536472637260726352615260427532a2818271425173215321702152103210))).map Grid.toRows)
private def box27773_12_gram25_run0 : Option (Grid 12) := box27773_12_gram25_run0Rows.map Grid.ofRows
private theorem box27773_12_gram25_run0_eq : (box27773_12_gram24_left.bind (run row27773Orientation.signs 32 0xb2a5a295b264b593a2839253a352a2718271a321a9b0b4909540a2b6b276b2a5b365a065b764b0647154b5939053b04363726072b362763275328132a781a2818271a6217321a0217021b490435095406120a265b264b064715490536472637260726352615260427532a2818271425173215321702152103210)) = box27773_12_gram25_run0 := by decide +kernel

private def box27773_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram25_run0.bind (run row27773Orientation.signs 29 0xb2a5a295b264b593a2839253a352a2718271a321a9b0b4909540a2b6b276b2a5b365a065b764b0647154b5939053b04363726072b36276327532))).map Grid.toRows)
private def box27773_12_gram25_run32 : Option (Grid 12) := box27773_12_gram25_run32Rows.map Grid.ofRows
private theorem box27773_12_gram25_run32_eq : (box27773_12_gram25_run0.bind (run row27773Orientation.signs 29 0xb2a5a295b264b593a2839253a352a2718271a321a9b0b4909540a2b6b276b2a5b365a065b764b0647154b5939053b04363726072b36276327532)) = box27773_12_gram25_run32 := by decide +kernel

private theorem box27773_12_gram25_run : box27773_12_gram24_left.bind (run row27773Orientation.signs 61 0xb2a5a295b264b593a2839253a352a2718271a321a9b0b4909540a2b6b276b2a5b365a065b764b0647154b5939053b04363726072b362763275328132a781a2818271a6217321a0217021b490435095406120a265b264b064715490536472637260726352615260427532a2818271425173215321702152103210) = box27773_12_gram25_run32 :=
  run_from_eq row27773Orientation.signs 32 29 0xb2a5a295b264b593a2839253a352a2718271a321a9b0b4909540a2b6b276b2a5b365a065b764b0647154b5939053b04363726072b362763275328132a781a2818271a6217321a0217021b490435095406120a265b264b064715490536472637260726352615260427532a2818271425173215321702152103210 box27773_12_gram25_run0_eq (box27773_12_gram25_run32_eq)

def box27773_12_gram25 : Tree 12 := .close 61 0xb2a5a295b264b593a2839253a352a2718271a321a9b0b4909540a2b6b276b2a5b365a065b764b0647154b5939053b04363726072b362763275328132a781a2818271a6217321a0217021b490435095406120a265b264b064715490536472637260726352615260427532a2818271425173215321702152103210
private theorem box27773_12_gram25_checked : box27773_12_gram25.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram25_run (by decide +kernel)

private def box27773_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram24_right.bind (run row27773Orientation.signs 18 0x52ba52b6b2a5b265b593a283a3528271b365a2657154b593b36263527532532152103210))).map Grid.toRows)
private def box27773_12_gram26_run0 : Option (Grid 12) := box27773_12_gram26_run0Rows.map Grid.ofRows
private theorem box27773_12_gram26_run0_eq : (box27773_12_gram24_right.bind (run row27773Orientation.signs 18 0x52ba52b6b2a5b265b593a283a3528271b365a2657154b593b36263527532532152103210)) = box27773_12_gram26_run0 := by decide +kernel

private theorem box27773_12_gram26_run : box27773_12_gram24_right.bind (run row27773Orientation.signs 18 0x52ba52b6b2a5b265b593a283a3528271b365a2657154b593b36263527532532152103210) = box27773_12_gram26_run0 :=
  box27773_12_gram26_run0_eq

def box27773_12_gram26 : Tree 12 := .close 18 0x52ba52b6b2a5b265b593a283a3528271b365a2657154b593b36263527532532152103210
private theorem box27773_12_gram26_checked : box27773_12_gram26.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram26_run (by decide +kernel)

def box27773_12_gram24 : Tree 12 := .split 20 0xb490b0649053b49095409053b4929250954092539053b0629540b264b06464726052405142314350 1 2 (66714125936055) box27773_12_gram25 box27773_12_gram26
private theorem box27773_12_gram24_checked : box27773_12_gram24.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram24_run box27773_12_gram24_left_eq box27773_12_gram24_right_eq box27773_12_gram25_checked box27773_12_gram26_checked

def box27773_12_gram22 : Tree 12 := .split 21 0x905395409253905395409053a27195406072a7817021a265b26471547054753242517321532152103210 0 5 (86258221387915) box27773_12_gram23 box27773_12_gram24
private theorem box27773_12_gram22_checked : box27773_12_gram22.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram22_run box27773_12_gram22_left_eq box27773_12_gram22_right_eq box27773_12_gram23_checked box27773_12_gram24_checked

private def box27773_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram21_right.bind (run row27773Orientation.signs 6 0x6372a2818271823173213210))).map Grid.toRows)
private def box27773_12_gram27_run0 : Option (Grid 12) := box27773_12_gram27_run0Rows.map Grid.ofRows
private theorem box27773_12_gram27_run0_eq : (box27773_12_gram21_right.bind (run row27773Orientation.signs 6 0x6372a2818271823173213210)) = box27773_12_gram27_run0 := by decide +kernel

private theorem box27773_12_gram27_run : box27773_12_gram21_right.bind (run row27773Orientation.signs 6 0x6372a2818271823173213210) = box27773_12_gram27_run0 :=
  box27773_12_gram27_run0_eq

private def box27773_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram27_run0 0 0 0 5 (86258221387915) false).map Grid.toRows)
private def box27773_12_gram27_left : Option (Grid 12) := box27773_12_gram27_leftRows.map Grid.ofRows
private theorem box27773_12_gram27_left_eq : splitChild? row27773Orientation.signs box27773_12_gram27_run0 0 0 0 5 (86258221387915) false = box27773_12_gram27_left := by decide +kernel

private def box27773_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram27_run0 0 0 0 5 (86258221387915) true).map Grid.toRows)
private def box27773_12_gram27_right : Option (Grid 12) := box27773_12_gram27_rightRows.map Grid.ofRows
private theorem box27773_12_gram27_right_eq : splitChild? row27773Orientation.signs box27773_12_gram27_run0 0 0 0 5 (86258221387915) true = box27773_12_gram27_right := by decide +kernel

private def box27773_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram27_left.bind (run row27773Orientation.signs 32 0xb490b064b062a781954060a5a265a0839053a352a321a6409540a265a450a640a0839053b492a352a321a45092509540a265a065a083925390536072a621a3214350a475a265b264715470546372615260527532613280324051423143503250954053105210))).map Grid.toRows)
private def box27773_12_gram28_run0 : Option (Grid 12) := box27773_12_gram28_run0Rows.map Grid.ofRows
private theorem box27773_12_gram28_run0_eq : (box27773_12_gram27_left.bind (run row27773Orientation.signs 32 0xb490b064b062a781954060a5a265a0839053a352a321a6409540a265a450a640a0839053b492a352a321a45092509540a265a065a083925390536072a621a3214350a475a265b264715470546372615260527532613280324051423143503250954053105210)) = box27773_12_gram28_run0 := by decide +kernel

private def box27773_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram28_run0.bind (run row27773Orientation.signs 19 0xb490b064b062a781954060a5a265a0839053a352a321a6409540a265a450a640a0839053b492))).map Grid.toRows)
private def box27773_12_gram28_run32 : Option (Grid 12) := box27773_12_gram28_run32Rows.map Grid.ofRows
private theorem box27773_12_gram28_run32_eq : (box27773_12_gram28_run0.bind (run row27773Orientation.signs 19 0xb490b064b062a781954060a5a265a0839053a352a321a6409540a265a450a640a0839053b492)) = box27773_12_gram28_run32 := by decide +kernel

private theorem box27773_12_gram28_run : box27773_12_gram27_left.bind (run row27773Orientation.signs 51 0xb490b064b062a781954060a5a265a0839053a352a321a6409540a265a450a640a0839053b492a352a321a45092509540a265a065a083925390536072a621a3214350a475a265b264715470546372615260527532613280324051423143503250954053105210) = box27773_12_gram28_run32 :=
  run_from_eq row27773Orientation.signs 32 19 0xb490b064b062a781954060a5a265a0839053a352a321a6409540a265a450a640a0839053b492a352a321a45092509540a265a065a083925390536072a621a3214350a475a265b264715470546372615260527532613280324051423143503250954053105210 box27773_12_gram28_run0_eq (box27773_12_gram28_run32_eq)

private def box27773_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram28_run32 0 0 1 2 (82764511716694) false).map Grid.toRows)
private def box27773_12_gram28_left : Option (Grid 12) := box27773_12_gram28_leftRows.map Grid.ofRows
private theorem box27773_12_gram28_left_eq : splitChild? row27773Orientation.signs box27773_12_gram28_run32 0 0 1 2 (82764511716694) false = box27773_12_gram28_left := by decide +kernel

private def box27773_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram28_run32 0 0 1 2 (82764511716694) true).map Grid.toRows)
private def box27773_12_gram28_right : Option (Grid 12) := box27773_12_gram28_rightRows.map Grid.ofRows
private theorem box27773_12_gram28_right_eq : splitChild? row27773Orientation.signs box27773_12_gram28_run32 0 0 1 2 (82764511716694) true = box27773_12_gram28_right := by decide +kernel

private def box27773_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram28_left.bind (run row27773Orientation.signs 32 0xba74b754a754b562b7427532b7a1a7814251a4b0b4a0b490a450a15052baa0b952b6b2a5b265b065a065b593b193a283a083b043b7926072b362b062a352a2818271a3217021b490a9506350435091509540b2a560a5a265b0657154b593a283a0839753905363726072b362a35263527532a2718271a32173215321702152103210))).map Grid.toRows)
private def box27773_12_gram29_run0 : Option (Grid 12) := box27773_12_gram29_run0Rows.map Grid.ofRows
private theorem box27773_12_gram29_run0_eq : (box27773_12_gram28_left.bind (run row27773Orientation.signs 32 0xba74b754a754b562b7427532b7a1a7814251a4b0b4a0b490a450a15052baa0b952b6b2a5b265b065a065b593b193a283a083b043b7926072b362b062a352a2818271a3217021b490a9506350435091509540b2a560a5a265b0657154b593a283a0839753905363726072b362a35263527532a2718271a32173215321702152103210)) = box27773_12_gram29_run0 := by decide +kernel

private def box27773_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram29_run0.bind (run row27773Orientation.signs 32 0xba74b754a754b562b7427532b7a1a7814251a4b0b4a0b490a450a15052baa0b952b6b2a5b265b065a065b593b193a283a083b043b7926072b362b062a352a2818271))).map Grid.toRows)
private def box27773_12_gram29_run32 : Option (Grid 12) := box27773_12_gram29_run32Rows.map Grid.ofRows
private theorem box27773_12_gram29_run32_eq : (box27773_12_gram29_run0.bind (run row27773Orientation.signs 32 0xba74b754a754b562b7427532b7a1a7814251a4b0b4a0b490a450a15052baa0b952b6b2a5b265b065a065b593b193a283a083b043b7926072b362b062a352a2818271)) = box27773_12_gram29_run32 := by decide +kernel

private def box27773_12_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram29_run32.bind (run row27773Orientation.signs 1 0xba74))).map Grid.toRows)
private def box27773_12_gram29_run64 : Option (Grid 12) := box27773_12_gram29_run64Rows.map Grid.ofRows
private theorem box27773_12_gram29_run64_eq : (box27773_12_gram29_run32.bind (run row27773Orientation.signs 1 0xba74)) = box27773_12_gram29_run64 := by decide +kernel

private theorem box27773_12_gram29_run : box27773_12_gram28_left.bind (run row27773Orientation.signs 65 0xba74b754a754b562b7427532b7a1a7814251a4b0b4a0b490a450a15052baa0b952b6b2a5b265b065a065b593b193a283a083b043b7926072b362b062a352a2818271a3217021b490a9506350435091509540b2a560a5a265b0657154b593a283a0839753905363726072b362a35263527532a2718271a32173215321702152103210) = box27773_12_gram29_run64 :=
  run_from_eq row27773Orientation.signs 32 33 0xba74b754a754b562b7427532b7a1a7814251a4b0b4a0b490a450a15052baa0b952b6b2a5b265b065a065b593b193a283a083b043b7926072b362b062a352a2818271a3217021b490a9506350435091509540b2a560a5a265b0657154b593a283a0839753905363726072b362a35263527532a2718271a32173215321702152103210 box27773_12_gram29_run0_eq (run_from_eq row27773Orientation.signs 32 1 0xba74b754a754b562b7427532b7a1a7814251a4b0b4a0b490a450a15052baa0b952b6b2a5b265b065a065b593b193a283a083b043b7926072b362b062a352a2818271 box27773_12_gram29_run32_eq (box27773_12_gram29_run64_eq))

def box27773_12_gram29 : Tree 12 := .close 65 0xba74b754a754b562b7427532b7a1a7814251a4b0b4a0b490a450a15052baa0b952b6b2a5b265b065a065b593b193a283a083b043b7926072b362b062a352a2818271a3217021b490a9506350435091509540b2a560a5a265b0657154b593a283a0839753905363726072b362a35263527532a2718271a32173215321702152103210
private theorem box27773_12_gram29_checked : box27773_12_gram29.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram29_run (by decide +kernel)

private def box27773_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram28_right.bind (run row27773Orientation.signs 22 0xb592b5629250954052b6b2a5b265a265b593a28392539053b362a3526352b342a28142518231532152103210))).map Grid.toRows)
private def box27773_12_gram30_run0 : Option (Grid 12) := box27773_12_gram30_run0Rows.map Grid.ofRows
private theorem box27773_12_gram30_run0_eq : (box27773_12_gram28_right.bind (run row27773Orientation.signs 22 0xb592b5629250954052b6b2a5b265a265b593a28392539053b362a3526352b342a28142518231532152103210)) = box27773_12_gram30_run0 := by decide +kernel

private theorem box27773_12_gram30_run : box27773_12_gram28_right.bind (run row27773Orientation.signs 22 0xb592b5629250954052b6b2a5b265a265b593a28392539053b362a3526352b342a28142518231532152103210) = box27773_12_gram30_run0 :=
  box27773_12_gram30_run0_eq

def box27773_12_gram30 : Tree 12 := .close 22 0xb592b5629250954052b6b2a5b265a265b593a28392539053b362a3526352b342a28142518231532152103210
private theorem box27773_12_gram30_checked : box27773_12_gram30.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram30_run (by decide +kernel)

def box27773_12_gram28 : Tree 12 := .split 51 0xb490b064b062a781954060a5a265a0839053a352a321a6409540a265a450a640a0839053b492a352a321a45092509540a265a065a083925390536072a621a3214350a475a265b264715470546372615260527532613280324051423143503250954053105210 1 2 (82764511716694) box27773_12_gram29 box27773_12_gram30
private theorem box27773_12_gram28_checked : box27773_12_gram28.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram28_run box27773_12_gram28_left_eq box27773_12_gram28_right_eq box27773_12_gram29_checked box27773_12_gram30_checked

private def box27773_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram27_right.bind (run row27773Orientation.signs 32 0xb0a4b064a083a3526052a321b490a45064503250a2b652b6b2a5b265b065a065b59352636053b04363b996b4b364b4909650a6409540b34063b996b4b0649053b342b4909650a45064509540b29660a596b4b064a08392539053a3528032a271a721a321b49096509540a265a065b0649053b492b062a781a621645043509540a265b264715492539053635261526052604275324251405142314350954053105210))).map Grid.toRows)
private def box27773_12_gram31_run0 : Option (Grid 12) := box27773_12_gram31_run0Rows.map Grid.ofRows
private theorem box27773_12_gram31_run0_eq : (box27773_12_gram27_right.bind (run row27773Orientation.signs 32 0xb0a4b064a083a3526052a321b490a45064503250a2b652b6b2a5b265b065a065b59352636053b04363b996b4b364b4909650a6409540b34063b996b4b0649053b342b4909650a45064509540b29660a596b4b064a08392539053a3528032a271a721a321b49096509540a265a065b0649053b492b062a781a621645043509540a265b264715492539053635261526052604275324251405142314350954053105210)) = box27773_12_gram31_run0 := by decide +kernel

private def box27773_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram31_run0.bind (run row27773Orientation.signs 32 0xb0a4b064a083a3526052a321b490a45064503250a2b652b6b2a5b265b065a065b59352636053b04363b996b4b364b4909650a6409540b34063b996b4b0649053b342b4909650a45064509540b29660a596b4b064a08392539053a3528032a271a721))).map Grid.toRows)
private def box27773_12_gram31_run32 : Option (Grid 12) := box27773_12_gram31_run32Rows.map Grid.ofRows
private theorem box27773_12_gram31_run32_eq : (box27773_12_gram31_run0.bind (run row27773Orientation.signs 32 0xb0a4b064a083a3526052a321b490a45064503250a2b652b6b2a5b265b065a065b59352636053b04363b996b4b364b4909650a6409540b34063b996b4b0649053b342b4909650a45064509540b29660a596b4b064a08392539053a3528032a271a721)) = box27773_12_gram31_run32 := by decide +kernel

private def box27773_12_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram31_run32.bind (run row27773Orientation.signs 17 0xb0a4b064a083a3526052a321b490a45064503250a2b652b6b2a5b265b065a065b593))).map Grid.toRows)
private def box27773_12_gram31_run64 : Option (Grid 12) := box27773_12_gram31_run64Rows.map Grid.ofRows
private theorem box27773_12_gram31_run64_eq : (box27773_12_gram31_run32.bind (run row27773Orientation.signs 17 0xb0a4b064a083a3526052a321b490a45064503250a2b652b6b2a5b265b065a065b593)) = box27773_12_gram31_run64 := by decide +kernel

private theorem box27773_12_gram31_run : box27773_12_gram27_right.bind (run row27773Orientation.signs 81 0xb0a4b064a083a3526052a321b490a45064503250a2b652b6b2a5b265b065a065b59352636053b04363b996b4b364b4909650a6409540b34063b996b4b0649053b342b4909650a45064509540b29660a596b4b064a08392539053a3528032a271a721a321b49096509540a265a065b0649053b492b062a781a621645043509540a265b264715492539053635261526052604275324251405142314350954053105210) = box27773_12_gram31_run64 :=
  run_from_eq row27773Orientation.signs 32 49 0xb0a4b064a083a3526052a321b490a45064503250a2b652b6b2a5b265b065a065b59352636053b04363b996b4b364b4909650a6409540b34063b996b4b0649053b342b4909650a45064509540b29660a596b4b064a08392539053a3528032a271a721a321b49096509540a265a065b0649053b492b062a781a621645043509540a265b264715492539053635261526052604275324251405142314350954053105210 box27773_12_gram31_run0_eq (run_from_eq row27773Orientation.signs 32 17 0xb0a4b064a083a3526052a321b490a45064503250a2b652b6b2a5b265b065a065b59352636053b04363b996b4b364b4909650a6409540b34063b996b4b0649053b342b4909650a45064509540b29660a596b4b064a08392539053a3528032a271a721 box27773_12_gram31_run32_eq (box27773_12_gram31_run64_eq))

def box27773_12_gram31 : Tree 12 := .close 81 0xb0a4b064a083a3526052a321b490a45064503250a2b652b6b2a5b265b065a065b59352636053b04363b996b4b364b4909650a6409540b34063b996b4b0649053b342b4909650a45064509540b29660a596b4b064a08392539053a3528032a271a721a321b49096509540a265a065b0649053b492b062a781a621645043509540a265b264715492539053635261526052604275324251405142314350954053105210
private theorem box27773_12_gram31_checked : box27773_12_gram31.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram31_run (by decide +kernel)

def box27773_12_gram27 : Tree 12 := .split 6 0x6372a2818271823173213210 0 5 (86258221387915) box27773_12_gram28 box27773_12_gram31
private theorem box27773_12_gram27_checked : box27773_12_gram27.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram27_run box27773_12_gram27_left_eq box27773_12_gram27_right_eq box27773_12_gram28_checked box27773_12_gram31_checked

def box27773_12_gram21 : Tree 12 := .split 1 0x4051 1 2 (74739318826375) box27773_12_gram22 box27773_12_gram27
private theorem box27773_12_gram21_checked : box27773_12_gram21.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram21_run box27773_12_gram21_left_eq box27773_12_gram21_right_eq box27773_12_gram22_checked box27773_12_gram27_checked

private def box27773_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram20_right.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27773_12_gram32_run0 : Option (Grid 12) := box27773_12_gram32_run0Rows.map Grid.ofRows
private theorem box27773_12_gram32_run0_eq : (box27773_12_gram20_right.bind (run row27773Orientation.signs 1 0x4051)) = box27773_12_gram32_run0 := by decide +kernel

private theorem box27773_12_gram32_run : box27773_12_gram20_right.bind (run row27773Orientation.signs 1 0x4051) = box27773_12_gram32_run0 :=
  box27773_12_gram32_run0_eq

private def box27773_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram32_run0 0 0 1 2 (74739318826375) false).map Grid.toRows)
private def box27773_12_gram32_left : Option (Grid 12) := box27773_12_gram32_leftRows.map Grid.ofRows
private theorem box27773_12_gram32_left_eq : splitChild? row27773Orientation.signs box27773_12_gram32_run0 0 0 1 2 (74739318826375) false = box27773_12_gram32_left := by decide +kernel

private def box27773_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram32_run0 0 0 1 2 (74739318826375) true).map Grid.toRows)
private def box27773_12_gram32_right : Option (Grid 12) := box27773_12_gram32_rightRows.map Grid.ofRows
private theorem box27773_12_gram32_right_eq : splitChild? row27773Orientation.signs box27773_12_gram32_run0 0 0 1 2 (74739318826375) true = box27773_12_gram32_right := by decide +kernel

private def box27773_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram32_left.bind (run row27773Orientation.signs 3 0xa28182713210))).map Grid.toRows)
private def box27773_12_gram33_run0 : Option (Grid 12) := box27773_12_gram33_run0Rows.map Grid.ofRows
private theorem box27773_12_gram33_run0_eq : (box27773_12_gram32_left.bind (run row27773Orientation.signs 3 0xa28182713210)) = box27773_12_gram33_run0 := by decide +kernel

private theorem box27773_12_gram33_run : box27773_12_gram32_left.bind (run row27773Orientation.signs 3 0xa28182713210) = box27773_12_gram33_run0 :=
  box27773_12_gram33_run0_eq

private def box27773_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram33_run0 0 0 0 5 (108500462940774) false).map Grid.toRows)
private def box27773_12_gram33_left : Option (Grid 12) := box27773_12_gram33_leftRows.map Grid.ofRows
private theorem box27773_12_gram33_left_eq : splitChild? row27773Orientation.signs box27773_12_gram33_run0 0 0 0 5 (108500462940774) false = box27773_12_gram33_left := by decide +kernel

private def box27773_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram33_run0 0 0 0 5 (108500462940774) true).map Grid.toRows)
private def box27773_12_gram33_right : Option (Grid 12) := box27773_12_gram33_rightRows.map Grid.ofRows
private theorem box27773_12_gram33_right_eq : splitChild? row27773Orientation.signs box27773_12_gram33_run0 0 0 0 5 (108500462940774) true = box27773_12_gram33_right := by decide +kernel

private def box27773_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram33_left.bind (run row27773Orientation.signs 12 0xa265a2818271a621a2657154753273216152405153105210))).map Grid.toRows)
private def box27773_12_gram34_run0 : Option (Grid 12) := box27773_12_gram34_run0Rows.map Grid.ofRows
private theorem box27773_12_gram34_run0_eq : (box27773_12_gram33_left.bind (run row27773Orientation.signs 12 0xa265a2818271a621a2657154753273216152405153105210)) = box27773_12_gram34_run0 := by decide +kernel

private theorem box27773_12_gram34_run : box27773_12_gram33_left.bind (run row27773Orientation.signs 12 0xa265a2818271a621a2657154753273216152405153105210) = box27773_12_gram34_run0 :=
  box27773_12_gram34_run0_eq

private def box27773_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram34_run0 0 0 1 2 (66714125936055) false).map Grid.toRows)
private def box27773_12_gram34_left : Option (Grid 12) := box27773_12_gram34_leftRows.map Grid.ofRows
private theorem box27773_12_gram34_left_eq : splitChild? row27773Orientation.signs box27773_12_gram34_run0 0 0 1 2 (66714125936055) false = box27773_12_gram34_left := by decide +kernel

private def box27773_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram34_run0 0 0 1 2 (66714125936055) true).map Grid.toRows)
private def box27773_12_gram34_right : Option (Grid 12) := box27773_12_gram34_rightRows.map Grid.ofRows
private theorem box27773_12_gram34_right_eq : splitChild? row27773Orientation.signs box27773_12_gram34_run0 0 0 1 2 (66714125936055) true = box27773_12_gram34_right := by decide +kernel

private def box27773_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram34_left.bind (run row27773Orientation.signs 27 0x2174715442737543437275327132425173a8a352a2818271a721a32173214350a2657154a1527532a2818271a6217321532152103210))).map Grid.toRows)
private def box27773_12_gram35_run0 : Option (Grid 12) := box27773_12_gram35_run0Rows.map Grid.ofRows
private theorem box27773_12_gram35_run0_eq : (box27773_12_gram34_left.bind (run row27773Orientation.signs 27 0x2174715442737543437275327132425173a8a352a2818271a721a32173214350a2657154a1527532a2818271a6217321532152103210)) = box27773_12_gram35_run0 := by decide +kernel

private theorem box27773_12_gram35_run : box27773_12_gram34_left.bind (run row27773Orientation.signs 27 0x2174715442737543437275327132425173a8a352a2818271a721a32173214350a2657154a1527532a2818271a6217321532152103210) = box27773_12_gram35_run0 :=
  box27773_12_gram35_run0_eq

def box27773_12_gram35 : Tree 12 := .close 27 0x2174715442737543437275327132425173a8a352a2818271a721a32173214350a2657154a1527532a2818271a6217321532152103210
private theorem box27773_12_gram35_checked : box27773_12_gram35.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram35_run (by decide +kernel)

private def box27773_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram34_right.bind (run row27773Orientation.signs 21 0x517475437532713273a8a382a35282a1a2818271a7214350a26571547532a621a3217321532152103210))).map Grid.toRows)
private def box27773_12_gram36_run0 : Option (Grid 12) := box27773_12_gram36_run0Rows.map Grid.ofRows
private theorem box27773_12_gram36_run0_eq : (box27773_12_gram34_right.bind (run row27773Orientation.signs 21 0x517475437532713273a8a382a35282a1a2818271a7214350a26571547532a621a3217321532152103210)) = box27773_12_gram36_run0 := by decide +kernel

private theorem box27773_12_gram36_run : box27773_12_gram34_right.bind (run row27773Orientation.signs 21 0x517475437532713273a8a382a35282a1a2818271a7214350a26571547532a621a3217321532152103210) = box27773_12_gram36_run0 :=
  box27773_12_gram36_run0_eq

def box27773_12_gram36 : Tree 12 := .close 21 0x517475437532713273a8a382a35282a1a2818271a7214350a26571547532a621a3217321532152103210
private theorem box27773_12_gram36_checked : box27773_12_gram36.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram36_run (by decide +kernel)

def box27773_12_gram34 : Tree 12 := .split 12 0xa265a2818271a621a2657154753273216152405153105210 1 2 (66714125936055) box27773_12_gram35 box27773_12_gram36
private theorem box27773_12_gram34_checked : box27773_12_gram34.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram34_run box27773_12_gram34_left_eq box27773_12_gram34_right_eq box27773_12_gram35_checked box27773_12_gram36_checked

private def box27773_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram33_right.bind (run row27773Orientation.signs 6 0xa265a621a265615253105210))).map Grid.toRows)
private def box27773_12_gram37_run0 : Option (Grid 12) := box27773_12_gram37_run0Rows.map Grid.ofRows
private theorem box27773_12_gram37_run0_eq : (box27773_12_gram33_right.bind (run row27773Orientation.signs 6 0xa265a621a265615253105210)) = box27773_12_gram37_run0 := by decide +kernel

private theorem box27773_12_gram37_run : box27773_12_gram33_right.bind (run row27773Orientation.signs 6 0xa265a621a265615253105210) = box27773_12_gram37_run0 :=
  box27773_12_gram37_run0_eq

private def box27773_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram37_run0 0 0 1 2 (66714125936055) false).map Grid.toRows)
private def box27773_12_gram37_left : Option (Grid 12) := box27773_12_gram37_leftRows.map Grid.ofRows
private theorem box27773_12_gram37_left_eq : splitChild? row27773Orientation.signs box27773_12_gram37_run0 0 0 1 2 (66714125936055) false = box27773_12_gram37_left := by decide +kernel

private def box27773_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram37_run0 0 0 1 2 (66714125936055) true).map Grid.toRows)
private def box27773_12_gram37_right : Option (Grid 12) := box27773_12_gram37_rightRows.map Grid.ofRows
private theorem box27773_12_gram37_right_eq : splitChild? row27773Orientation.signs box27773_12_gram37_run0 0 0 1 2 (66714125936055) true = box27773_12_gram37_right := by decide +kernel

private def box27773_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram37_left.bind (run row27773Orientation.signs 31 0xa382a35282a1a2818271327173a8715481a2a352a152753282a1a2818271a721a321732173a8a2657154a352a1527532a2818271a7217321532152103210))).map Grid.toRows)
private def box27773_12_gram38_run0 : Option (Grid 12) := box27773_12_gram38_run0Rows.map Grid.ofRows
private theorem box27773_12_gram38_run0_eq : (box27773_12_gram37_left.bind (run row27773Orientation.signs 31 0xa382a35282a1a2818271327173a8715481a2a352a152753282a1a2818271a721a321732173a8a2657154a352a1527532a2818271a7217321532152103210)) = box27773_12_gram38_run0 := by decide +kernel

private theorem box27773_12_gram38_run : box27773_12_gram37_left.bind (run row27773Orientation.signs 31 0xa382a35282a1a2818271327173a8715481a2a352a152753282a1a2818271a721a321732173a8a2657154a352a1527532a2818271a7217321532152103210) = box27773_12_gram38_run0 :=
  box27773_12_gram38_run0_eq

def box27773_12_gram38 : Tree 12 := .close 31 0xa382a35282a1a2818271327173a8715481a2a352a152753282a1a2818271a721a321732173a8a2657154a352a1527532a2818271a7217321532152103210
private theorem box27773_12_gram38_checked : box27773_12_gram38.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram38_run (by decide +kernel)

private def box27773_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram37_right.bind (run row27773Orientation.signs 24 0x75325271754173a8715475327132a721a321732173a8a283a352a152a2818271a721a321a26571547532732152103210))).map Grid.toRows)
private def box27773_12_gram39_run0 : Option (Grid 12) := box27773_12_gram39_run0Rows.map Grid.ofRows
private theorem box27773_12_gram39_run0_eq : (box27773_12_gram37_right.bind (run row27773Orientation.signs 24 0x75325271754173a8715475327132a721a321732173a8a283a352a152a2818271a721a321a26571547532732152103210)) = box27773_12_gram39_run0 := by decide +kernel

private theorem box27773_12_gram39_run : box27773_12_gram37_right.bind (run row27773Orientation.signs 24 0x75325271754173a8715475327132a721a321732173a8a283a352a152a2818271a721a321a26571547532732152103210) = box27773_12_gram39_run0 :=
  box27773_12_gram39_run0_eq

def box27773_12_gram39 : Tree 12 := .close 24 0x75325271754173a8715475327132a721a321732173a8a283a352a152a2818271a721a321a26571547532732152103210
private theorem box27773_12_gram39_checked : box27773_12_gram39.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram39_run (by decide +kernel)

def box27773_12_gram37 : Tree 12 := .split 6 0xa265a621a265615253105210 1 2 (66714125936055) box27773_12_gram38 box27773_12_gram39
private theorem box27773_12_gram37_checked : box27773_12_gram37.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram33_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram37_run box27773_12_gram37_left_eq box27773_12_gram37_right_eq box27773_12_gram38_checked box27773_12_gram39_checked

def box27773_12_gram33 : Tree 12 := .split 3 0xa28182713210 0 5 (108500462940774) box27773_12_gram34 box27773_12_gram37
private theorem box27773_12_gram33_checked : box27773_12_gram33.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram33_run box27773_12_gram33_left_eq box27773_12_gram33_right_eq box27773_12_gram34_checked box27773_12_gram37_checked

private def box27773_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram32_right.bind (run row27773Orientation.signs 9 0xa621a2656152a28182714251823152103210))).map Grid.toRows)
private def box27773_12_gram40_run0 : Option (Grid 12) := box27773_12_gram40_run0Rows.map Grid.ofRows
private theorem box27773_12_gram40_run0_eq : (box27773_12_gram32_right.bind (run row27773Orientation.signs 9 0xa621a2656152a28182714251823152103210)) = box27773_12_gram40_run0 := by decide +kernel

private theorem box27773_12_gram40_run : box27773_12_gram32_right.bind (run row27773Orientation.signs 9 0xa621a2656152a28182714251823152103210) = box27773_12_gram40_run0 :=
  box27773_12_gram40_run0_eq

private def box27773_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram40_run0 0 0 0 5 (108500462940774) false).map Grid.toRows)
private def box27773_12_gram40_left : Option (Grid 12) := box27773_12_gram40_leftRows.map Grid.ofRows
private theorem box27773_12_gram40_left_eq : splitChild? row27773Orientation.signs box27773_12_gram40_run0 0 0 0 5 (108500462940774) false = box27773_12_gram40_left := by decide +kernel

private def box27773_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram40_run0 0 0 0 5 (108500462940774) true).map Grid.toRows)
private def box27773_12_gram40_right : Option (Grid 12) := box27773_12_gram40_rightRows.map Grid.ofRows
private theorem box27773_12_gram40_right_eq : splitChild? row27773Orientation.signs box27773_12_gram40_run0 0 0 0 5 (108500462940774) true = box27773_12_gram40_right := by decide +kernel

private def box27773_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram40_left.bind (run row27773Orientation.signs 32 0xb0a5b064b593a0836053b362a35263526052a321b4906450954063b952b6b2a5b265a265b06596b4b593526390536053b043b362b052a281b49063b9b365b265b06596b4b064b593b243b3428132803282a1b4909650954063b9b296b065b064b59392539053b243b342b490965096409540b296b06492539053b0628132965096409540b496b29692539053965064506350435096409540a265a065b264905360526042405142314350954053105210))).map Grid.toRows)
private def box27773_12_gram41_run0 : Option (Grid 12) := box27773_12_gram41_run0Rows.map Grid.ofRows
private theorem box27773_12_gram41_run0_eq : (box27773_12_gram40_left.bind (run row27773Orientation.signs 32 0xb0a5b064b593a0836053b362a35263526052a321b4906450954063b952b6b2a5b265a265b06596b4b593526390536053b043b362b052a281b49063b9b365b265b06596b4b064b593b243b3428132803282a1b4909650954063b9b296b065b064b59392539053b243b342b490965096409540b296b06492539053b0628132965096409540b496b29692539053965064506350435096409540a265a065b264905360526042405142314350954053105210)) = box27773_12_gram41_run0 := by decide +kernel

private def box27773_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram41_run0.bind (run row27773Orientation.signs 32 0xb0a5b064b593a0836053b362a35263526052a321b4906450954063b952b6b2a5b265a265b06596b4b593526390536053b043b362b052a281b49063b9b365b265b06596b4b064b593b243b3428132803282a1b4909650954063b9b296b065b064b59392539053b243b342b49096509640))).map Grid.toRows)
private def box27773_12_gram41_run32 : Option (Grid 12) := box27773_12_gram41_run32Rows.map Grid.ofRows
private theorem box27773_12_gram41_run32_eq : (box27773_12_gram41_run0.bind (run row27773Orientation.signs 32 0xb0a5b064b593a0836053b362a35263526052a321b4906450954063b952b6b2a5b265a265b06596b4b593526390536053b043b362b052a281b49063b9b365b265b06596b4b064b593b243b3428132803282a1b4909650954063b9b296b065b064b59392539053b243b342b49096509640)) = box27773_12_gram41_run32 := by decide +kernel

private def box27773_12_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram41_run32.bind (run row27773Orientation.signs 24 0xb0a5b064b593a0836053b362a35263526052a321b4906450954063b952b6b2a5b265a265b06596b4b593526390536053))).map Grid.toRows)
private def box27773_12_gram41_run64 : Option (Grid 12) := box27773_12_gram41_run64Rows.map Grid.ofRows
private theorem box27773_12_gram41_run64_eq : (box27773_12_gram41_run32.bind (run row27773Orientation.signs 24 0xb0a5b064b593a0836053b362a35263526052a321b4906450954063b952b6b2a5b265a265b06596b4b593526390536053)) = box27773_12_gram41_run64 := by decide +kernel

private theorem box27773_12_gram41_run : box27773_12_gram40_left.bind (run row27773Orientation.signs 88 0xb0a5b064b593a0836053b362a35263526052a321b4906450954063b952b6b2a5b265a265b06596b4b593526390536053b043b362b052a281b49063b9b365b265b06596b4b064b593b243b3428132803282a1b4909650954063b9b296b065b064b59392539053b243b342b490965096409540b296b06492539053b0628132965096409540b496b29692539053965064506350435096409540a265a065b264905360526042405142314350954053105210) = box27773_12_gram41_run64 :=
  run_from_eq row27773Orientation.signs 32 56 0xb0a5b064b593a0836053b362a35263526052a321b4906450954063b952b6b2a5b265a265b06596b4b593526390536053b043b362b052a281b49063b9b365b265b06596b4b064b593b243b3428132803282a1b4909650954063b9b296b065b064b59392539053b243b342b490965096409540b296b06492539053b0628132965096409540b496b29692539053965064506350435096409540a265a065b264905360526042405142314350954053105210 box27773_12_gram41_run0_eq (run_from_eq row27773Orientation.signs 32 24 0xb0a5b064b593a0836053b362a35263526052a321b4906450954063b952b6b2a5b265a265b06596b4b593526390536053b043b362b052a281b49063b9b365b265b06596b4b064b593b243b3428132803282a1b4909650954063b9b296b065b064b59392539053b243b342b49096509640 box27773_12_gram41_run32_eq (box27773_12_gram41_run64_eq))

def box27773_12_gram41 : Tree 12 := .close 88 0xb0a5b064b593a0836053b362a35263526052a321b4906450954063b952b6b2a5b265a265b06596b4b593526390536053b043b362b052a281b49063b9b365b265b06596b4b064b593b243b3428132803282a1b4909650954063b9b296b065b064b59392539053b243b342b490965096409540b296b06492539053b0628132965096409540b496b29692539053965064506350435096409540a265a065b264905360526042405142314350954053105210
private theorem box27773_12_gram41_checked : box27773_12_gram41.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram41_run (by decide +kernel)

private def box27773_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram40_right.bind (run row27773Orientation.signs 21 0xb4a0a0839053b0328032a321a450645043509540a265a065b26490536052604242514051954053105210))).map Grid.toRows)
private def box27773_12_gram42_run0 : Option (Grid 12) := box27773_12_gram42_run0Rows.map Grid.ofRows
private theorem box27773_12_gram42_run0_eq : (box27773_12_gram40_right.bind (run row27773Orientation.signs 21 0xb4a0a0839053b0328032a321a450645043509540a265a065b26490536052604242514051954053105210)) = box27773_12_gram42_run0 := by decide +kernel

private theorem box27773_12_gram42_run : box27773_12_gram40_right.bind (run row27773Orientation.signs 21 0xb4a0a0839053b0328032a321a450645043509540a265a065b26490536052604242514051954053105210) = box27773_12_gram42_run0 :=
  box27773_12_gram42_run0_eq

private def box27773_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram42_run0 0 0 1 2 (82764511716694) false).map Grid.toRows)
private def box27773_12_gram42_left : Option (Grid 12) := box27773_12_gram42_leftRows.map Grid.ofRows
private theorem box27773_12_gram42_left_eq : splitChild? row27773Orientation.signs box27773_12_gram42_run0 0 0 1 2 (82764511716694) false = box27773_12_gram42_left := by decide +kernel

private def box27773_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram42_run0 0 0 1 2 (82764511716694) true).map Grid.toRows)
private def box27773_12_gram42_right : Option (Grid 12) := box27773_12_gram42_rightRows.map Grid.ofRows
private theorem box27773_12_gram42_right_eq : splitChild? row27773Orientation.signs box27773_12_gram42_run0 0 0 1 2 (82764511716694) true = box27773_12_gram42_right := by decide +kernel

private def box27773_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram42_left.bind (run row27773Orientation.signs 32 0xb46363525321b4906450b34060ba63b952b6b06596b4b593a083b243b043b362b032a621a321b49063b9b296b065b064b593b243b3426321b490965064509640a265a065b264b0649253b062615260526042425152103210))).map Grid.toRows)
private def box27773_12_gram43_run0 : Option (Grid 12) := box27773_12_gram43_run0Rows.map Grid.ofRows
private theorem box27773_12_gram43_run0_eq : (box27773_12_gram42_left.bind (run row27773Orientation.signs 32 0xb46363525321b4906450b34060ba63b952b6b06596b4b593a083b243b043b362b032a621a321b49063b9b296b065b064b593b243b3426321b490965064509640a265a065b264b0649253b062615260526042425152103210)) = box27773_12_gram43_run0 := by decide +kernel

private def box27773_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram43_run0.bind (run row27773Orientation.signs 12 0xb46363525321b4906450b34060ba63b952b6b06596b4b593))).map Grid.toRows)
private def box27773_12_gram43_run32 : Option (Grid 12) := box27773_12_gram43_run32Rows.map Grid.ofRows
private theorem box27773_12_gram43_run32_eq : (box27773_12_gram43_run0.bind (run row27773Orientation.signs 12 0xb46363525321b4906450b34060ba63b952b6b06596b4b593)) = box27773_12_gram43_run32 := by decide +kernel

private theorem box27773_12_gram43_run : box27773_12_gram42_left.bind (run row27773Orientation.signs 44 0xb46363525321b4906450b34060ba63b952b6b06596b4b593a083b243b043b362b032a621a321b49063b9b296b065b064b593b243b3426321b490965064509640a265a065b264b0649253b062615260526042425152103210) = box27773_12_gram43_run32 :=
  run_from_eq row27773Orientation.signs 32 12 0xb46363525321b4906450b34060ba63b952b6b06596b4b593a083b243b043b362b032a621a321b49063b9b296b065b064b593b243b3426321b490965064509640a265a065b264b0649253b062615260526042425152103210 box27773_12_gram43_run0_eq (box27773_12_gram43_run32_eq)

def box27773_12_gram43 : Tree 12 := .close 44 0xb46363525321b4906450b34060ba63b952b6b06596b4b593a083b243b043b362b032a621a321b49063b9b296b065b064b593b243b3426321b490965064509640a265a065b264b0649253b062615260526042425152103210
private theorem box27773_12_gram43_checked : box27773_12_gram43.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram43_run (by decide +kernel)

private def box27773_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram42_right.bind (run row27773Orientation.signs 20 0x7340732070a880a3a382a73282a1a321a265a0657094975360526042753242518231732152103210))).map Grid.toRows)
private def box27773_12_gram44_run0 : Option (Grid 12) := box27773_12_gram44_run0Rows.map Grid.ofRows
private theorem box27773_12_gram44_run0_eq : (box27773_12_gram42_right.bind (run row27773Orientation.signs 20 0x7340732070a880a3a382a73282a1a321a265a0657094975360526042753242518231732152103210)) = box27773_12_gram44_run0 := by decide +kernel

private theorem box27773_12_gram44_run : box27773_12_gram42_right.bind (run row27773Orientation.signs 20 0x7340732070a880a3a382a73282a1a321a265a0657094975360526042753242518231732152103210) = box27773_12_gram44_run0 :=
  box27773_12_gram44_run0_eq

def box27773_12_gram44 : Tree 12 := .close 20 0x7340732070a880a3a382a73282a1a321a265a0657094975360526042753242518231732152103210
private theorem box27773_12_gram44_checked : box27773_12_gram44.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram44_run (by decide +kernel)

def box27773_12_gram42 : Tree 12 := .split 21 0xb4a0a0839053b0328032a321a450645043509540a265a065b26490536052604242514051954053105210 1 2 (82764511716694) box27773_12_gram43 box27773_12_gram44
private theorem box27773_12_gram42_checked : box27773_12_gram42.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram42_run box27773_12_gram42_left_eq box27773_12_gram42_right_eq box27773_12_gram43_checked box27773_12_gram44_checked

def box27773_12_gram40 : Tree 12 := .split 9 0xa621a2656152a28182714251823152103210 0 5 (108500462940774) box27773_12_gram41 box27773_12_gram42
private theorem box27773_12_gram40_checked : box27773_12_gram40.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram40_run box27773_12_gram40_left_eq box27773_12_gram40_right_eq box27773_12_gram41_checked box27773_12_gram42_checked

def box27773_12_gram32 : Tree 12 := .split 1 0x4051 1 2 (74739318826375) box27773_12_gram33 box27773_12_gram40
private theorem box27773_12_gram32_checked : box27773_12_gram32.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram32_run box27773_12_gram32_left_eq box27773_12_gram32_right_eq box27773_12_gram33_checked box27773_12_gram40_checked

def box27773_12_gram20 : Tree 12 := .split 5 0xa2876372764282713210 0 5 (97379342164345) box27773_12_gram21 box27773_12_gram32
theorem box27773_12_gram20_checked : box27773_12_gram20.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram20_run box27773_12_gram20_left_eq box27773_12_gram20_right_eq box27773_12_gram21_checked box27773_12_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
