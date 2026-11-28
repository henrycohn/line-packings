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
private def box27773_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram6_right.bind (run row27773Orientation.signs 3 0x637273213210))).map Grid.toRows)
private def box27773_9_gram16_run0 : Option (Grid 12) := box27773_9_gram16_run0Rows.map Grid.ofRows
private theorem box27773_9_gram16_run0_eq : (box27773_9_gram6_right.bind (run row27773Orientation.signs 3 0x637273213210)) = box27773_9_gram16_run0 := by decide +kernel

private theorem box27773_9_gram16_run : box27773_9_gram6_right.bind (run row27773Orientation.signs 3 0x637273213210) = box27773_9_gram16_run0 :=
  box27773_9_gram16_run0_eq

private def box27773_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram16_run0 0 0 0 5 (95040150798000) false).map Grid.toRows)
private def box27773_9_gram16_left : Option (Grid 12) := box27773_9_gram16_leftRows.map Grid.ofRows
private theorem box27773_9_gram16_left_eq : splitChild? row27773Orientation.signs box27773_9_gram16_run0 0 0 0 5 (95040150798000) false = box27773_9_gram16_left := by decide +kernel

private def box27773_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram16_run0 0 0 0 5 (95040150798000) true).map Grid.toRows)
private def box27773_9_gram16_right : Option (Grid 12) := box27773_9_gram16_rightRows.map Grid.ofRows
private theorem box27773_9_gram16_right_eq : splitChild? row27773Orientation.signs box27773_9_gram16_run0 0 0 0 5 (95040150798000) true = box27773_9_gram16_right := by decide +kernel

private def box27773_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram16_left.bind (run row27773Orientation.signs 5 0x76427032a05140514350))).map Grid.toRows)
private def box27773_9_gram17_run0 : Option (Grid 12) := box27773_9_gram17_run0Rows.map Grid.ofRows
private theorem box27773_9_gram17_run0_eq : (box27773_9_gram16_left.bind (run row27773Orientation.signs 5 0x76427032a05140514350)) = box27773_9_gram17_run0 := by decide +kernel

private theorem box27773_9_gram17_run : box27773_9_gram16_left.bind (run row27773Orientation.signs 5 0x76427032a05140514350) = box27773_9_gram17_run0 :=
  box27773_9_gram17_run0_eq

private def box27773_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram17_run0 0 0 1 2 (72079053406000) false).map Grid.toRows)
private def box27773_9_gram17_left : Option (Grid 12) := box27773_9_gram17_leftRows.map Grid.ofRows
private theorem box27773_9_gram17_left_eq : splitChild? row27773Orientation.signs box27773_9_gram17_run0 0 0 1 2 (72079053406000) false = box27773_9_gram17_left := by decide +kernel

private def box27773_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram17_run0 0 0 1 2 (72079053406000) true).map Grid.toRows)
private def box27773_9_gram17_right : Option (Grid 12) := box27773_9_gram17_rightRows.map Grid.ofRows
private theorem box27773_9_gram17_right_eq : splitChild? row27773Orientation.signs box27773_9_gram17_run0 0 0 1 2 (72079053406000) true = box27773_9_gram17_right := by decide +kernel

private def box27773_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram17_left.bind (run row27773Orientation.signs 28 0xa6216132a671612092539053637260727632a781a2818271732170219540a265b26471549053637263526152753242517321532152103210))).map Grid.toRows)
private def box27773_9_gram18_run0 : Option (Grid 12) := box27773_9_gram18_run0Rows.map Grid.ofRows
private theorem box27773_9_gram18_run0_eq : (box27773_9_gram17_left.bind (run row27773Orientation.signs 28 0xa6216132a671612092539053637260727632a781a2818271732170219540a265b26471549053637263526152753242517321532152103210)) = box27773_9_gram18_run0 := by decide +kernel

private theorem box27773_9_gram18_run : box27773_9_gram17_left.bind (run row27773Orientation.signs 28 0xa6216132a671612092539053637260727632a781a2818271732170219540a265b26471549053637263526152753242517321532152103210) = box27773_9_gram18_run0 :=
  box27773_9_gram18_run0_eq

private def box27773_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram18_run0 0 0 0 5 (83795941657016) false).map Grid.toRows)
private def box27773_9_gram18_left : Option (Grid 12) := box27773_9_gram18_leftRows.map Grid.ofRows
private theorem box27773_9_gram18_left_eq : splitChild? row27773Orientation.signs box27773_9_gram18_run0 0 0 0 5 (83795941657016) false = box27773_9_gram18_left := by decide +kernel

private def box27773_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram18_run0 0 0 0 5 (83795941657016) true).map Grid.toRows)
private def box27773_9_gram18_right : Option (Grid 12) := box27773_9_gram18_rightRows.map Grid.ofRows
private theorem box27773_9_gram18_right_eq : splitChild? row27773Orientation.signs box27773_9_gram18_run0 0 0 0 5 (83795941657016) true = box27773_9_gram18_right := by decide +kernel

private def box27773_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram18_left.bind (run row27773Orientation.signs 32 0xa2818271825121a0a120a21085baa0b9b065a065b8647154b593a283a0839053b04386726072b362a952a35276327532a28182717321b4904350954084307520a2b686a5b2a5a265b06471547054b59392539053b49264726372b362b06263526052853275328032405142317321532143509250325095405210))).map Grid.toRows)
private def box27773_9_gram19_run0 : Option (Grid 12) := box27773_9_gram19_run0Rows.map Grid.ofRows
private theorem box27773_9_gram19_run0_eq : (box27773_9_gram18_left.bind (run row27773Orientation.signs 32 0xa2818271825121a0a120a21085baa0b9b065a065b8647154b593a283a0839053b04386726072b362a952a35276327532a28182717321b4904350954084307520a2b686a5b2a5a265b06471547054b59392539053b49264726372b362b06263526052853275328032405142317321532143509250325095405210)) = box27773_9_gram19_run0 := by decide +kernel

private def box27773_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram19_run0.bind (run row27773Orientation.signs 29 0xa2818271825121a0a120a21085baa0b9b065a065b8647154b593a283a0839053b04386726072b362a952a35276327532a28182717321b4904350))).map Grid.toRows)
private def box27773_9_gram19_run32 : Option (Grid 12) := box27773_9_gram19_run32Rows.map Grid.ofRows
private theorem box27773_9_gram19_run32_eq : (box27773_9_gram19_run0.bind (run row27773Orientation.signs 29 0xa2818271825121a0a120a21085baa0b9b065a065b8647154b593a283a0839053b04386726072b362a952a35276327532a28182717321b4904350)) = box27773_9_gram19_run32 := by decide +kernel

private theorem box27773_9_gram19_run : box27773_9_gram18_left.bind (run row27773Orientation.signs 61 0xa2818271825121a0a120a21085baa0b9b065a065b8647154b593a283a0839053b04386726072b362a952a35276327532a28182717321b4904350954084307520a2b686a5b2a5a265b06471547054b59392539053b49264726372b362b06263526052853275328032405142317321532143509250325095405210) = box27773_9_gram19_run32 :=
  run_from_eq row27773Orientation.signs 32 29 0xa2818271825121a0a120a21085baa0b9b065a065b8647154b593a283a0839053b04386726072b362a952a35276327532a28182717321b4904350954084307520a2b686a5b2a5a265b06471547054b59392539053b49264726372b362b06263526052853275328032405142317321532143509250325095405210 box27773_9_gram19_run0_eq (box27773_9_gram19_run32_eq)

def box27773_9_gram19 : Tree 12 := .close 61 0xa2818271825121a0a120a21085baa0b9b065a065b8647154b593a283a0839053b04386726072b362a952a35276327532a28182717321b4904350954084307520a2b686a5b2a5a265b06471547054b59392539053b49264726372b362b06263526052853275328032405142317321532143509250325095405210
private theorem box27773_9_gram19_checked : box27773_9_gram19.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box27773_9_gram19_run (by decide +kernel)

private def box27773_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram18_right.bind (run row27773Orientation.signs 13 0xb49095409053b062a2719540b264b064b4926052405142314350))).map Grid.toRows)
private def box27773_9_gram20_run0 : Option (Grid 12) := box27773_9_gram20_run0Rows.map Grid.ofRows
private theorem box27773_9_gram20_run0_eq : (box27773_9_gram18_right.bind (run row27773Orientation.signs 13 0xb49095409053b062a2719540b264b064b4926052405142314350)) = box27773_9_gram20_run0 := by decide +kernel

private theorem box27773_9_gram20_run : box27773_9_gram18_right.bind (run row27773Orientation.signs 13 0xb49095409053b062a2719540b264b064b4926052405142314350) = box27773_9_gram20_run0 :=
  box27773_9_gram20_run0_eq

private def box27773_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram20_run0 0 0 1 2 (63952112315319) false).map Grid.toRows)
private def box27773_9_gram20_left : Option (Grid 12) := box27773_9_gram20_leftRows.map Grid.ofRows
private theorem box27773_9_gram20_left_eq : splitChild? row27773Orientation.signs box27773_9_gram20_run0 0 0 1 2 (63952112315319) false = box27773_9_gram20_left := by decide +kernel

private def box27773_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram20_run0 0 0 1 2 (63952112315319) true).map Grid.toRows)
private def box27773_9_gram20_right : Option (Grid 12) := box27773_9_gram20_rightRows.map Grid.ofRows
private theorem box27773_9_gram20_right_eq : splitChild? row27773Orientation.signs box27773_9_gram20_run0 0 0 1 2 (63952112315319) true = box27773_9_gram20_right := by decide +kernel

private def box27773_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram20_left.bind (run row27773Orientation.signs 32 0x20a5a065a6b4a674a2836072a3527632a781a2818271a721a3217021a4b0b490a450a2b6b2a5a265a065b0647154b5939053647263726072b3626352604276327532a2714251a62173215321a0217021612052103210))).map Grid.toRows)
private def box27773_9_gram21_run0 : Option (Grid 12) := box27773_9_gram21_run0Rows.map Grid.ofRows
private theorem box27773_9_gram21_run0_eq : (box27773_9_gram20_left.bind (run row27773Orientation.signs 32 0x20a5a065a6b4a674a2836072a3527632a781a2818271a721a3217021a4b0b490a450a2b6b2a5a265a065b0647154b5939053647263726072b3626352604276327532a2714251a62173215321a0217021612052103210)) = box27773_9_gram21_run0 := by decide +kernel

private def box27773_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram21_run0.bind (run row27773Orientation.signs 11 0x20a5a065a6b4a674a2836072a3527632a781a2818271))).map Grid.toRows)
private def box27773_9_gram21_run32 : Option (Grid 12) := box27773_9_gram21_run32Rows.map Grid.ofRows
private theorem box27773_9_gram21_run32_eq : (box27773_9_gram21_run0.bind (run row27773Orientation.signs 11 0x20a5a065a6b4a674a2836072a3527632a781a2818271)) = box27773_9_gram21_run32 := by decide +kernel

private theorem box27773_9_gram21_run : box27773_9_gram20_left.bind (run row27773Orientation.signs 43 0x20a5a065a6b4a674a2836072a3527632a781a2818271a721a3217021a4b0b490a450a2b6b2a5a265a065b0647154b5939053647263726072b3626352604276327532a2714251a62173215321a0217021612052103210) = box27773_9_gram21_run32 :=
  run_from_eq row27773Orientation.signs 32 11 0x20a5a065a6b4a674a2836072a3527632a781a2818271a721a3217021a4b0b490a450a2b6b2a5a265a065b0647154b5939053647263726072b3626352604276327532a2714251a62173215321a0217021612052103210 box27773_9_gram21_run0_eq (box27773_9_gram21_run32_eq)

def box27773_9_gram21 : Tree 12 := .close 43 0x20a5a065a6b4a674a2836072a3527632a781a2818271a721a3217021a4b0b490a450a2b6b2a5a265a065b0647154b5939053647263726072b3626352604276327532a2714251a62173215321a0217021612052103210
private theorem box27773_9_gram21_checked : box27773_9_gram21.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box27773_9_gram21_run (by decide +kernel)

private def box27773_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram20_right.bind (run row27773Orientation.signs 23 0xa182a152813282a1a2818271a2b652b6b2a5b265a2657154b593b3626352b34275324251a6217321532152103210))).map Grid.toRows)
private def box27773_9_gram22_run0 : Option (Grid 12) := box27773_9_gram22_run0Rows.map Grid.ofRows
private theorem box27773_9_gram22_run0_eq : (box27773_9_gram20_right.bind (run row27773Orientation.signs 23 0xa182a152813282a1a2818271a2b652b6b2a5b265a2657154b593b3626352b34275324251a6217321532152103210)) = box27773_9_gram22_run0 := by decide +kernel

private theorem box27773_9_gram22_run : box27773_9_gram20_right.bind (run row27773Orientation.signs 23 0xa182a152813282a1a2818271a2b652b6b2a5b265a2657154b593b3626352b34275324251a6217321532152103210) = box27773_9_gram22_run0 :=
  box27773_9_gram22_run0_eq

def box27773_9_gram22 : Tree 12 := .close 23 0xa182a152813282a1a2818271a2b652b6b2a5b265a2657154b593b3626352b34275324251a6217321532152103210
private theorem box27773_9_gram22_checked : box27773_9_gram22.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box27773_9_gram22_run (by decide +kernel)

def box27773_9_gram20 : Tree 12 := .split 13 0xb49095409053b062a2719540b264b064b4926052405142314350 1 2 (63952112315319) box27773_9_gram21 box27773_9_gram22
private theorem box27773_9_gram20_checked : box27773_9_gram20.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box27773_9_gram20_run box27773_9_gram20_left_eq box27773_9_gram20_right_eq box27773_9_gram21_checked box27773_9_gram22_checked

def box27773_9_gram18 : Tree 12 := .split 28 0xa6216132a671612092539053637260727632a781a2818271732170219540a265b26471549053637263526152753242517321532152103210 0 5 (83795941657016) box27773_9_gram19 box27773_9_gram20
private theorem box27773_9_gram18_checked : box27773_9_gram18.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box27773_9_gram18_run box27773_9_gram18_left_eq box27773_9_gram18_right_eq box27773_9_gram19_checked box27773_9_gram20_checked

private def box27773_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram17_right.bind (run row27773Orientation.signs 23 0x9053a671a48576326132a781a021954085308430a265715463726352853275328032a28182717321532152103210))).map Grid.toRows)
private def box27773_9_gram23_run0 : Option (Grid 12) := box27773_9_gram23_run0Rows.map Grid.ofRows
private theorem box27773_9_gram23_run0_eq : (box27773_9_gram17_right.bind (run row27773Orientation.signs 23 0x9053a671a48576326132a781a021954085308430a265715463726352853275328032a28182717321532152103210)) = box27773_9_gram23_run0 := by decide +kernel

private theorem box27773_9_gram23_run : box27773_9_gram17_right.bind (run row27773Orientation.signs 23 0x9053a671a48576326132a781a021954085308430a265715463726352853275328032a28182717321532152103210) = box27773_9_gram23_run0 :=
  box27773_9_gram23_run0_eq

private def box27773_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram23_run0 0 0 0 5 (83795941657016) false).map Grid.toRows)
private def box27773_9_gram23_left : Option (Grid 12) := box27773_9_gram23_leftRows.map Grid.ofRows
private theorem box27773_9_gram23_left_eq : splitChild? row27773Orientation.signs box27773_9_gram23_run0 0 0 0 5 (83795941657016) false = box27773_9_gram23_left := by decide +kernel

private def box27773_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram23_run0 0 0 0 5 (83795941657016) true).map Grid.toRows)
private def box27773_9_gram23_right : Option (Grid 12) := box27773_9_gram23_rightRows.map Grid.ofRows
private theorem box27773_9_gram23_right_eq : splitChild? row27773Orientation.signs box27773_9_gram23_run0 0 0 0 5 (83795941657016) true = box27773_9_gram23_right := by decide +kernel

private def box27773_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram23_left.bind (run row27773Orientation.signs 32 0x8672763286a176a182a1a78163506150a6406120a6b9a9b6738686a560a56395a265a165a08361a28672a3527632a721a321a950a6509650a450635096baa6b9a9b660a5a265a06596b4b490a95096506150a6409540a6b9a9b660a596b4b064a0839053b062a352a321b490a950a6509650a450a640954060a5a265a065b064a0839053b492b062a352a271a321a450a640954060a5a265a083925390536072a352a781a2818271a621a4509540a265b26471547054a0839053a352615260527532a2814051823142317321435032509540853053105210))).map Grid.toRows)
private def box27773_9_gram24_run0 : Option (Grid 12) := box27773_9_gram24_run0Rows.map Grid.ofRows
private theorem box27773_9_gram24_run0_eq : (box27773_9_gram23_left.bind (run row27773Orientation.signs 32 0x8672763286a176a182a1a78163506150a6406120a6b9a9b6738686a560a56395a265a165a08361a28672a3527632a721a321a950a6509650a450635096baa6b9a9b660a5a265a06596b4b490a95096506150a6409540a6b9a9b660a596b4b064a0839053b062a352a321b490a950a6509650a450a640954060a5a265a065b064a0839053b492b062a352a271a321a450a640954060a5a265a083925390536072a352a781a2818271a621a4509540a265b26471547054a0839053a352615260527532a2814051823142317321435032509540853053105210)) = box27773_9_gram24_run0 := by decide +kernel

private def box27773_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram24_run0.bind (run row27773Orientation.signs 32 0x8672763286a176a182a1a78163506150a6406120a6b9a9b6738686a560a56395a265a165a08361a28672a3527632a721a321a950a6509650a450635096baa6b9a9b660a5a265a06596b4b490a95096506150a6409540a6b9a9b660a596b4b064a0839053b062a352a321b490a950a6509650a450a640954060a5a265a065b064a0839053b492b062a352a271a321a450a640954060a5a265))).map Grid.toRows)
private def box27773_9_gram24_run32 : Option (Grid 12) := box27773_9_gram24_run32Rows.map Grid.ofRows
private theorem box27773_9_gram24_run32_eq : (box27773_9_gram24_run0.bind (run row27773Orientation.signs 32 0x8672763286a176a182a1a78163506150a6406120a6b9a9b6738686a560a56395a265a165a08361a28672a3527632a721a321a950a6509650a450635096baa6b9a9b660a5a265a06596b4b490a95096506150a6409540a6b9a9b660a596b4b064a0839053b062a352a321b490a950a6509650a450a640954060a5a265a065b064a0839053b492b062a352a271a321a450a640954060a5a265)) = box27773_9_gram24_run32 := by decide +kernel

private def box27773_9_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram24_run32.bind (run row27773Orientation.signs 32 0x8672763286a176a182a1a78163506150a6406120a6b9a9b6738686a560a56395a265a165a08361a28672a3527632a721a321a950a6509650a450635096baa6b9a9b660a5a265a06596b4b490a95096506150a6409540a6b9))).map Grid.toRows)
private def box27773_9_gram24_run64 : Option (Grid 12) := box27773_9_gram24_run64Rows.map Grid.ofRows
private theorem box27773_9_gram24_run64_eq : (box27773_9_gram24_run32.bind (run row27773Orientation.signs 32 0x8672763286a176a182a1a78163506150a6406120a6b9a9b6738686a560a56395a265a165a08361a28672a3527632a721a321a950a6509650a450635096baa6b9a9b660a5a265a06596b4b490a95096506150a6409540a6b9)) = box27773_9_gram24_run64 := by decide +kernel

private def box27773_9_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram24_run64.bind (run row27773Orientation.signs 12 0x8672763286a176a182a1a78163506150a6406120a6b9a9b6))).map Grid.toRows)
private def box27773_9_gram24_run96 : Option (Grid 12) := box27773_9_gram24_run96Rows.map Grid.ofRows
private theorem box27773_9_gram24_run96_eq : (box27773_9_gram24_run64.bind (run row27773Orientation.signs 12 0x8672763286a176a182a1a78163506150a6406120a6b9a9b6)) = box27773_9_gram24_run96 := by decide +kernel

private theorem box27773_9_gram24_run : box27773_9_gram23_left.bind (run row27773Orientation.signs 108 0x8672763286a176a182a1a78163506150a6406120a6b9a9b6738686a560a56395a265a165a08361a28672a3527632a721a321a950a6509650a450635096baa6b9a9b660a5a265a06596b4b490a95096506150a6409540a6b9a9b660a596b4b064a0839053b062a352a321b490a950a6509650a450a640954060a5a265a065b064a0839053b492b062a352a271a321a450a640954060a5a265a083925390536072a352a781a2818271a621a4509540a265b26471547054a0839053a352615260527532a2814051823142317321435032509540853053105210) = box27773_9_gram24_run96 :=
  run_from_eq row27773Orientation.signs 32 76 0x8672763286a176a182a1a78163506150a6406120a6b9a9b6738686a560a56395a265a165a08361a28672a3527632a721a321a950a6509650a450635096baa6b9a9b660a5a265a06596b4b490a95096506150a6409540a6b9a9b660a596b4b064a0839053b062a352a321b490a950a6509650a450a640954060a5a265a065b064a0839053b492b062a352a271a321a450a640954060a5a265a083925390536072a352a781a2818271a621a4509540a265b26471547054a0839053a352615260527532a2814051823142317321435032509540853053105210 box27773_9_gram24_run0_eq (run_from_eq row27773Orientation.signs 32 44 0x8672763286a176a182a1a78163506150a6406120a6b9a9b6738686a560a56395a265a165a08361a28672a3527632a721a321a950a6509650a450635096baa6b9a9b660a5a265a06596b4b490a95096506150a6409540a6b9a9b660a596b4b064a0839053b062a352a321b490a950a6509650a450a640954060a5a265a065b064a0839053b492b062a352a271a321a450a640954060a5a265 box27773_9_gram24_run32_eq (run_from_eq row27773Orientation.signs 32 12 0x8672763286a176a182a1a78163506150a6406120a6b9a9b6738686a560a56395a265a165a08361a28672a3527632a721a321a950a6509650a450635096baa6b9a9b660a5a265a06596b4b490a95096506150a6409540a6b9 box27773_9_gram24_run64_eq (box27773_9_gram24_run96_eq)))

def box27773_9_gram24 : Tree 12 := .close 108 0x8672763286a176a182a1a78163506150a6406120a6b9a9b6738686a560a56395a265a165a08361a28672a3527632a721a321a950a6509650a450635096baa6b9a9b660a5a265a06596b4b490a95096506150a6409540a6b9a9b660a596b4b064a0839053b062a352a321b490a950a6509650a450a640954060a5a265a065b064a0839053b492b062a352a271a321a450a640954060a5a265a083925390536072a352a781a2818271a621a4509540a265b26471547054a0839053a352615260527532a2814051823142317321435032509540853053105210
private theorem box27773_9_gram24_checked : box27773_9_gram24.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box27773_9_gram24_run (by decide +kernel)

private def box27773_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram23_right.bind (run row27773Orientation.signs 32 0x96baa6b9a9b696b4b490a950a65096506450954060a5a065b064a0839053b492b062a352a2818271a621a32164509540a265b2647154a65392539053a352635261526052604275324251405142314350954053105210))).map Grid.toRows)
private def box27773_9_gram25_run0 : Option (Grid 12) := box27773_9_gram25_run0Rows.map Grid.ofRows
private theorem box27773_9_gram25_run0_eq : (box27773_9_gram23_right.bind (run row27773Orientation.signs 32 0x96baa6b9a9b696b4b490a950a65096506450954060a5a065b064a0839053b492b062a352a2818271a621a32164509540a265b2647154a65392539053a352635261526052604275324251405142314350954053105210)) = box27773_9_gram25_run0 := by decide +kernel

private def box27773_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram25_run0.bind (run row27773Orientation.signs 11 0x96baa6b9a9b696b4b490a950a65096506450954060a5))).map Grid.toRows)
private def box27773_9_gram25_run32 : Option (Grid 12) := box27773_9_gram25_run32Rows.map Grid.ofRows
private theorem box27773_9_gram25_run32_eq : (box27773_9_gram25_run0.bind (run row27773Orientation.signs 11 0x96baa6b9a9b696b4b490a950a65096506450954060a5)) = box27773_9_gram25_run32 := by decide +kernel

private theorem box27773_9_gram25_run : box27773_9_gram23_right.bind (run row27773Orientation.signs 43 0x96baa6b9a9b696b4b490a950a65096506450954060a5a065b064a0839053b492b062a352a2818271a621a32164509540a265b2647154a65392539053a352635261526052604275324251405142314350954053105210) = box27773_9_gram25_run32 :=
  run_from_eq row27773Orientation.signs 32 11 0x96baa6b9a9b696b4b490a950a65096506450954060a5a065b064a0839053b492b062a352a2818271a621a32164509540a265b2647154a65392539053a352635261526052604275324251405142314350954053105210 box27773_9_gram25_run0_eq (box27773_9_gram25_run32_eq)

def box27773_9_gram25 : Tree 12 := .close 43 0x96baa6b9a9b696b4b490a950a65096506450954060a5a065b064a0839053b492b062a352a2818271a621a32164509540a265b2647154a65392539053a352635261526052604275324251405142314350954053105210
private theorem box27773_9_gram25_checked : box27773_9_gram25.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box27773_9_gram25_run (by decide +kernel)

def box27773_9_gram23 : Tree 12 := .split 23 0x9053a671a48576326132a781a021954085308430a265715463726352853275328032a28182717321532152103210 0 5 (83795941657016) box27773_9_gram24 box27773_9_gram25
private theorem box27773_9_gram23_checked : box27773_9_gram23.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box27773_9_gram23_run box27773_9_gram23_left_eq box27773_9_gram23_right_eq box27773_9_gram24_checked box27773_9_gram25_checked

def box27773_9_gram17 : Tree 12 := .split 5 0x76427032a05140514350 1 2 (72079053406000) box27773_9_gram18 box27773_9_gram23
private theorem box27773_9_gram17_checked : box27773_9_gram17.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box27773_9_gram17_run box27773_9_gram17_left_eq box27773_9_gram17_right_eq box27773_9_gram18_checked box27773_9_gram23_checked

private def box27773_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram16_right.bind (run row27773Orientation.signs 3 0x905340515310))).map Grid.toRows)
private def box27773_9_gram26_run0 : Option (Grid 12) := box27773_9_gram26_run0Rows.map Grid.ofRows
private theorem box27773_9_gram26_run0_eq : (box27773_9_gram16_right.bind (run row27773Orientation.signs 3 0x905340515310)) = box27773_9_gram26_run0 := by decide +kernel

private theorem box27773_9_gram26_run : box27773_9_gram16_right.bind (run row27773Orientation.signs 3 0x905340515310) = box27773_9_gram26_run0 :=
  box27773_9_gram26_run0_eq

private def box27773_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram26_run0 0 0 1 2 (72079053406000) false).map Grid.toRows)
private def box27773_9_gram26_left : Option (Grid 12) := box27773_9_gram26_leftRows.map Grid.ofRows
private theorem box27773_9_gram26_left_eq : splitChild? row27773Orientation.signs box27773_9_gram26_run0 0 0 1 2 (72079053406000) false = box27773_9_gram26_left := by decide +kernel

private def box27773_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram26_run0 0 0 1 2 (72079053406000) true).map Grid.toRows)
private def box27773_9_gram26_right : Option (Grid 12) := box27773_9_gram26_rightRows.map Grid.ofRows
private theorem box27773_9_gram26_right_eq : splitChild? row27773Orientation.signs box27773_9_gram26_run0 0 0 1 2 (72079053406000) true = box27773_9_gram26_right := by decide +kernel

private def box27773_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram26_left.bind (run row27773Orientation.signs 6 0xa2656372a271425152103210))).map Grid.toRows)
private def box27773_9_gram27_run0 : Option (Grid 12) := box27773_9_gram27_run0Rows.map Grid.ofRows
private theorem box27773_9_gram27_run0_eq : (box27773_9_gram26_left.bind (run row27773Orientation.signs 6 0xa2656372a271425152103210)) = box27773_9_gram27_run0 := by decide +kernel

private theorem box27773_9_gram27_run : box27773_9_gram26_left.bind (run row27773Orientation.signs 6 0xa2656372a271425152103210) = box27773_9_gram27_run0 :=
  box27773_9_gram27_run0_eq

private def box27773_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram27_run0 0 0 0 5 (106284359938984) false).map Grid.toRows)
private def box27773_9_gram27_left : Option (Grid 12) := box27773_9_gram27_leftRows.map Grid.ofRows
private theorem box27773_9_gram27_left_eq : splitChild? row27773Orientation.signs box27773_9_gram27_run0 0 0 0 5 (106284359938984) false = box27773_9_gram27_left := by decide +kernel

private def box27773_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram27_run0 0 0 0 5 (106284359938984) true).map Grid.toRows)
private def box27773_9_gram27_right : Option (Grid 12) := box27773_9_gram27_rightRows.map Grid.ofRows
private theorem box27773_9_gram27_right_eq : splitChild? row27773Orientation.signs box27773_9_gram27_run0 0 0 0 5 (106284359938984) true = box27773_9_gram27_right := by decide +kernel

private def box27773_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram27_left.bind (run row27773Orientation.signs 32 0x52b6b5a6b2a5b265b593a271a6216150b5a6b376b7a5a165b764b59361a2b36276327532a781a2716051a6216321b490645063506150b3407194b064975361a26072b062a152b342a781a271a721b490645073a860a571947094b06497549154a083975390536072b062a352a1527532a781a271a721a321954073a860a57194709497549154a083807397539053b4926072a352a1527532a781a271a721a621a32173219250954073a8709497547154975392539053a352a1527532a781a271a721a3217321954073a871549053a352a1527532a781a2818271a7217321954073a8715490537532a72173a8a352a152a2818271a721a32191509540a26571547532a62173214350b264615240514231435053105210))).map Grid.toRows)
private def box27773_9_gram28_run0 : Option (Grid 12) := box27773_9_gram28_run0Rows.map Grid.ofRows
private theorem box27773_9_gram28_run0_eq : (box27773_9_gram27_left.bind (run row27773Orientation.signs 32 0x52b6b5a6b2a5b265b593a271a6216150b5a6b376b7a5a165b764b59361a2b36276327532a781a2716051a6216321b490645063506150b3407194b064975361a26072b062a152b342a781a271a721b490645073a860a571947094b06497549154a083975390536072b062a352a1527532a781a271a721a321954073a860a57194709497549154a083807397539053b4926072a352a1527532a781a271a721a621a32173219250954073a8709497547154975392539053a352a1527532a781a271a721a3217321954073a871549053a352a1527532a781a2818271a7217321954073a8715490537532a72173a8a352a152a2818271a721a32191509540a26571547532a62173214350b264615240514231435053105210)) = box27773_9_gram28_run0 := by decide +kernel

private def box27773_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram28_run0.bind (run row27773Orientation.signs 32 0x52b6b5a6b2a5b265b593a271a6216150b5a6b376b7a5a165b764b59361a2b36276327532a781a2716051a6216321b490645063506150b3407194b064975361a26072b062a152b342a781a271a721b490645073a860a571947094b06497549154a083975390536072b062a352a1527532a781a271a721a321954073a860a57194709497549154a083807397539053b4926072a352a1527532a781a271a721a621a32173219250954073a8709497547154975392539053a352a1527532a781a271a721a3217321954073a871549053a352a1527532a781))).map Grid.toRows)
private def box27773_9_gram28_run32 : Option (Grid 12) := box27773_9_gram28_run32Rows.map Grid.ofRows
private theorem box27773_9_gram28_run32_eq : (box27773_9_gram28_run0.bind (run row27773Orientation.signs 32 0x52b6b5a6b2a5b265b593a271a6216150b5a6b376b7a5a165b764b59361a2b36276327532a781a2716051a6216321b490645063506150b3407194b064975361a26072b062a152b342a781a271a721b490645073a860a571947094b06497549154a083975390536072b062a352a1527532a781a271a721a321954073a860a57194709497549154a083807397539053b4926072a352a1527532a781a271a721a621a32173219250954073a8709497547154975392539053a352a1527532a781a271a721a3217321954073a871549053a352a1527532a781)) = box27773_9_gram28_run32 := by decide +kernel

private def box27773_9_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram28_run32.bind (run row27773Orientation.signs 32 0x52b6b5a6b2a5b265b593a271a6216150b5a6b376b7a5a165b764b59361a2b36276327532a781a2716051a6216321b490645063506150b3407194b064975361a26072b062a152b342a781a271a721b490645073a860a571947094b06497549154a083975390536072b062a352a1527532a781a271a721a321954073a860a57194709497549154a083807397539053b4926072a352a152))).map Grid.toRows)
private def box27773_9_gram28_run64 : Option (Grid 12) := box27773_9_gram28_run64Rows.map Grid.ofRows
private theorem box27773_9_gram28_run64_eq : (box27773_9_gram28_run32.bind (run row27773Orientation.signs 32 0x52b6b5a6b2a5b265b593a271a6216150b5a6b376b7a5a165b764b59361a2b36276327532a781a2716051a6216321b490645063506150b3407194b064975361a26072b062a152b342a781a271a721b490645073a860a571947094b06497549154a083975390536072b062a352a1527532a781a271a721a321954073a860a57194709497549154a083807397539053b4926072a352a152)) = box27773_9_gram28_run64 := by decide +kernel

private def box27773_9_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram28_run64.bind (run row27773Orientation.signs 32 0x52b6b5a6b2a5b265b593a271a6216150b5a6b376b7a5a165b764b59361a2b36276327532a781a2716051a6216321b490645063506150b3407194b064975361a26072b062a152b342a781a271a721b490645073a860a5))).map Grid.toRows)
private def box27773_9_gram28_run96 : Option (Grid 12) := box27773_9_gram28_run96Rows.map Grid.ofRows
private theorem box27773_9_gram28_run96_eq : (box27773_9_gram28_run64.bind (run row27773Orientation.signs 32 0x52b6b5a6b2a5b265b593a271a6216150b5a6b376b7a5a165b764b59361a2b36276327532a781a2716051a6216321b490645063506150b3407194b064975361a26072b062a152b342a781a271a721b490645073a860a5)) = box27773_9_gram28_run96 := by decide +kernel

private def box27773_9_gram28_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram28_run96.bind (run row27773Orientation.signs 11 0x52b6b5a6b2a5b265b593a271a6216150b5a6b376b7a5))).map Grid.toRows)
private def box27773_9_gram28_run128 : Option (Grid 12) := box27773_9_gram28_run128Rows.map Grid.ofRows
private theorem box27773_9_gram28_run128_eq : (box27773_9_gram28_run96.bind (run row27773Orientation.signs 11 0x52b6b5a6b2a5b265b593a271a6216150b5a6b376b7a5)) = box27773_9_gram28_run128 := by decide +kernel

private theorem box27773_9_gram28_run : box27773_9_gram27_left.bind (run row27773Orientation.signs 139 0x52b6b5a6b2a5b265b593a271a6216150b5a6b376b7a5a165b764b59361a2b36276327532a781a2716051a6216321b490645063506150b3407194b064975361a26072b062a152b342a781a271a721b490645073a860a571947094b06497549154a083975390536072b062a352a1527532a781a271a721a321954073a860a57194709497549154a083807397539053b4926072a352a1527532a781a271a721a621a32173219250954073a8709497547154975392539053a352a1527532a781a271a721a3217321954073a871549053a352a1527532a781a2818271a7217321954073a8715490537532a72173a8a352a152a2818271a721a32191509540a26571547532a62173214350b264615240514231435053105210) = box27773_9_gram28_run128 :=
  run_from_eq row27773Orientation.signs 32 107 0x52b6b5a6b2a5b265b593a271a6216150b5a6b376b7a5a165b764b59361a2b36276327532a781a2716051a6216321b490645063506150b3407194b064975361a26072b062a152b342a781a271a721b490645073a860a571947094b06497549154a083975390536072b062a352a1527532a781a271a721a321954073a860a57194709497549154a083807397539053b4926072a352a1527532a781a271a721a621a32173219250954073a8709497547154975392539053a352a1527532a781a271a721a3217321954073a871549053a352a1527532a781a2818271a7217321954073a8715490537532a72173a8a352a152a2818271a721a32191509540a26571547532a62173214350b264615240514231435053105210 box27773_9_gram28_run0_eq (run_from_eq row27773Orientation.signs 32 75 0x52b6b5a6b2a5b265b593a271a6216150b5a6b376b7a5a165b764b59361a2b36276327532a781a2716051a6216321b490645063506150b3407194b064975361a26072b062a152b342a781a271a721b490645073a860a571947094b06497549154a083975390536072b062a352a1527532a781a271a721a321954073a860a57194709497549154a083807397539053b4926072a352a1527532a781a271a721a621a32173219250954073a8709497547154975392539053a352a1527532a781a271a721a3217321954073a871549053a352a1527532a781 box27773_9_gram28_run32_eq (run_from_eq row27773Orientation.signs 32 43 0x52b6b5a6b2a5b265b593a271a6216150b5a6b376b7a5a165b764b59361a2b36276327532a781a2716051a6216321b490645063506150b3407194b064975361a26072b062a152b342a781a271a721b490645073a860a571947094b06497549154a083975390536072b062a352a1527532a781a271a721a321954073a860a57194709497549154a083807397539053b4926072a352a152 box27773_9_gram28_run64_eq (run_from_eq row27773Orientation.signs 32 11 0x52b6b5a6b2a5b265b593a271a6216150b5a6b376b7a5a165b764b59361a2b36276327532a781a2716051a6216321b490645063506150b3407194b064975361a26072b062a152b342a781a271a721b490645073a860a5 box27773_9_gram28_run96_eq (box27773_9_gram28_run128_eq))))

def box27773_9_gram28 : Tree 12 := .close 139 0x52b6b5a6b2a5b265b593a271a6216150b5a6b376b7a5a165b764b59361a2b36276327532a781a2716051a6216321b490645063506150b3407194b064975361a26072b062a152b342a781a271a721b490645073a860a571947094b06497549154a083975390536072b062a352a1527532a781a271a721a321954073a860a57194709497549154a083807397539053b4926072a352a1527532a781a271a721a621a32173219250954073a8709497547154975392539053a352a1527532a781a271a721a3217321954073a871549053a352a1527532a781a2818271a7217321954073a8715490537532a72173a8a352a152a2818271a721a32191509540a26571547532a62173214350b264615240514231435053105210
private theorem box27773_9_gram28_checked : box27773_9_gram28.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box27773_9_gram28_run (by decide +kernel)

private def box27773_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram27_right.bind (run row27773Orientation.signs 32 0x105353a2a38282a1a281827171547543a1527532a2818271732173a87154a352a1527532a2818271a72173a87154753282a1a721a32173a8a265a721a621a3214350a265a653a35263526152405153105210))).map Grid.toRows)
private def box27773_9_gram29_run0 : Option (Grid 12) := box27773_9_gram29_run0Rows.map Grid.ofRows
private theorem box27773_9_gram29_run0_eq : (box27773_9_gram27_right.bind (run row27773Orientation.signs 32 0x105353a2a38282a1a281827171547543a1527532a2818271732173a87154a352a1527532a2818271a72173a87154753282a1a721a32173a8a265a721a621a3214350a265a653a35263526152405153105210)) = box27773_9_gram29_run0 := by decide +kernel

private def box27773_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram29_run0.bind (run row27773Orientation.signs 9 0x105353a2a38282a1a281827171547543a152))).map Grid.toRows)
private def box27773_9_gram29_run32 : Option (Grid 12) := box27773_9_gram29_run32Rows.map Grid.ofRows
private theorem box27773_9_gram29_run32_eq : (box27773_9_gram29_run0.bind (run row27773Orientation.signs 9 0x105353a2a38282a1a281827171547543a152)) = box27773_9_gram29_run32 := by decide +kernel

private theorem box27773_9_gram29_run : box27773_9_gram27_right.bind (run row27773Orientation.signs 41 0x105353a2a38282a1a281827171547543a1527532a2818271732173a87154a352a1527532a2818271a72173a87154753282a1a721a32173a8a265a721a621a3214350a265a653a35263526152405153105210) = box27773_9_gram29_run32 :=
  run_from_eq row27773Orientation.signs 32 9 0x105353a2a38282a1a281827171547543a1527532a2818271732173a87154a352a1527532a2818271a72173a87154753282a1a721a32173a8a265a721a621a3214350a265a653a35263526152405153105210 box27773_9_gram29_run0_eq (box27773_9_gram29_run32_eq)

def box27773_9_gram29 : Tree 12 := .close 41 0x105353a2a38282a1a281827171547543a1527532a2818271732173a87154a352a1527532a2818271a72173a87154753282a1a721a32173a8a265a721a621a3214350a265a653a35263526152405153105210
private theorem box27773_9_gram29_checked : box27773_9_gram29.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box27773_9_gram29_run (by decide +kernel)

def box27773_9_gram27 : Tree 12 := .split 6 0xa2656372a271425152103210 0 5 (106284359938984) box27773_9_gram28 box27773_9_gram29
private theorem box27773_9_gram27_checked : box27773_9_gram27.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box27773_9_gram27_run box27773_9_gram27_left_eq box27773_9_gram27_right_eq box27773_9_gram28_checked box27773_9_gram29_checked

private def box27773_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram26_right.bind (run row27773Orientation.signs 16 0xa2818132803282a1a621a321a265a621a2656152a28142518231732152103210))).map Grid.toRows)
private def box27773_9_gram30_run0 : Option (Grid 12) := box27773_9_gram30_run0Rows.map Grid.ofRows
private theorem box27773_9_gram30_run0_eq : (box27773_9_gram26_right.bind (run row27773Orientation.signs 16 0xa2818132803282a1a621a321a265a621a2656152a28142518231732152103210)) = box27773_9_gram30_run0 := by decide +kernel

private theorem box27773_9_gram30_run : box27773_9_gram26_right.bind (run row27773Orientation.signs 16 0xa2818132803282a1a621a321a265a621a2656152a28142518231732152103210) = box27773_9_gram30_run0 :=
  box27773_9_gram30_run0_eq

private def box27773_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram30_run0 0 0 0 5 (106284359938984) false).map Grid.toRows)
private def box27773_9_gram30_left : Option (Grid 12) := box27773_9_gram30_leftRows.map Grid.ofRows
private theorem box27773_9_gram30_left_eq : splitChild? row27773Orientation.signs box27773_9_gram30_run0 0 0 0 5 (106284359938984) false = box27773_9_gram30_left := by decide +kernel

private def box27773_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram30_run0 0 0 0 5 (106284359938984) true).map Grid.toRows)
private def box27773_9_gram30_right : Option (Grid 12) := box27773_9_gram30_rightRows.map Grid.ofRows
private theorem box27773_9_gram30_right_eq : splitChild? row27773Orientation.signs box27773_9_gram30_run0 0 0 0 5 (106284359938984) true = box27773_9_gram30_right := by decide +kernel

private def box27773_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram30_left.bind (run row27773Orientation.signs 32 0xb563b5a2b3626352b2a1a2818271a15063b9a098a9b6a2b652b6b26596b47194b593b193985397539053b243b34285328132803282a1b490965064509840a6409540843073a8b29660a5b0649154a08392539053b062a721a321b4a09650a4506450435091509640954060a5a265a065b264b0647154a0839053a3526052604275324051423143509540853053105210))).map Grid.toRows)
private def box27773_9_gram31_run0 : Option (Grid 12) := box27773_9_gram31_run0Rows.map Grid.ofRows
private theorem box27773_9_gram31_run0_eq : (box27773_9_gram30_left.bind (run row27773Orientation.signs 32 0xb563b5a2b3626352b2a1a2818271a15063b9a098a9b6a2b652b6b26596b47194b593b193985397539053b243b34285328132803282a1b490965064509840a6409540843073a8b29660a5b0649154a08392539053b062a721a321b4a09650a4506450435091509640954060a5a265a065b264b0647154a0839053a3526052604275324051423143509540853053105210)) = box27773_9_gram31_run0 := by decide +kernel

private def box27773_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram31_run0.bind (run row27773Orientation.signs 32 0xb563b5a2b3626352b2a1a2818271a15063b9a098a9b6a2b652b6b26596b47194b593b193985397539053b243b34285328132803282a1b490965064509840a6409540843073a8b29660a5b0649154a083))).map Grid.toRows)
private def box27773_9_gram31_run32 : Option (Grid 12) := box27773_9_gram31_run32Rows.map Grid.ofRows
private theorem box27773_9_gram31_run32_eq : (box27773_9_gram31_run0.bind (run row27773Orientation.signs 32 0xb563b5a2b3626352b2a1a2818271a15063b9a098a9b6a2b652b6b26596b47194b593b193985397539053b243b34285328132803282a1b490965064509840a6409540843073a8b29660a5b0649154a083)) = box27773_9_gram31_run32 := by decide +kernel

private def box27773_9_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram31_run32.bind (run row27773Orientation.signs 8 0xb563b5a2b3626352b2a1a2818271a150))).map Grid.toRows)
private def box27773_9_gram31_run64 : Option (Grid 12) := box27773_9_gram31_run64Rows.map Grid.ofRows
private theorem box27773_9_gram31_run64_eq : (box27773_9_gram31_run32.bind (run row27773Orientation.signs 8 0xb563b5a2b3626352b2a1a2818271a150)) = box27773_9_gram31_run64 := by decide +kernel

private theorem box27773_9_gram31_run : box27773_9_gram30_left.bind (run row27773Orientation.signs 72 0xb563b5a2b3626352b2a1a2818271a15063b9a098a9b6a2b652b6b26596b47194b593b193985397539053b243b34285328132803282a1b490965064509840a6409540843073a8b29660a5b0649154a08392539053b062a721a321b4a09650a4506450435091509640954060a5a265a065b264b0647154a0839053a3526052604275324051423143509540853053105210) = box27773_9_gram31_run64 :=
  run_from_eq row27773Orientation.signs 32 40 0xb563b5a2b3626352b2a1a2818271a15063b9a098a9b6a2b652b6b26596b47194b593b193985397539053b243b34285328132803282a1b490965064509840a6409540843073a8b29660a5b0649154a08392539053b062a721a321b4a09650a4506450435091509640954060a5a265a065b264b0647154a0839053a3526052604275324051423143509540853053105210 box27773_9_gram31_run0_eq (run_from_eq row27773Orientation.signs 32 8 0xb563b5a2b3626352b2a1a2818271a15063b9a098a9b6a2b652b6b26596b47194b593b193985397539053b243b34285328132803282a1b490965064509840a6409540843073a8b29660a5b0649154a083 box27773_9_gram31_run32_eq (box27773_9_gram31_run64_eq))

def box27773_9_gram31 : Tree 12 := .close 72 0xb563b5a2b3626352b2a1a2818271a15063b9a098a9b6a2b652b6b26596b47194b593b193985397539053b243b34285328132803282a1b490965064509840a6409540843073a8b29660a5b0649154a08392539053b062a721a321b4a09650a4506450435091509640954060a5a265a065b264b0647154a0839053a3526052604275324051423143509540853053105210
private theorem box27773_9_gram31_checked : box27773_9_gram31.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box27773_9_gram31_run (by decide +kernel)

private def box27773_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram30_right.bind (run row27773Orientation.signs 32 0x50b6b576b7a5b764b59375636053b043b3627632a781b4906450635063b973a8b365b265b0657194b064b593975390536053b243b342a732b49063b973a8b296b065b064b593b243b342a732b4909650954073a8b2969053b062a732b4a09650a45096409540b5a6b296a08392539053b032a621a3219650645063504350915096409540a265a065b2649053615260526042753242514051954053105210))).map Grid.toRows)
private def box27773_9_gram32_run0 : Option (Grid 12) := box27773_9_gram32_run0Rows.map Grid.ofRows
private theorem box27773_9_gram32_run0_eq : (box27773_9_gram30_right.bind (run row27773Orientation.signs 32 0x50b6b576b7a5b764b59375636053b043b3627632a781b4906450635063b973a8b365b265b0657194b064b593975390536053b243b342a732b49063b973a8b296b065b064b593b243b342a732b4909650954073a8b2969053b062a732b4a09650a45096409540b5a6b296a08392539053b032a621a3219650645063504350915096409540a265a065b2649053615260526042753242514051954053105210)) = box27773_9_gram32_run0 := by decide +kernel

private def box27773_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram32_run0.bind (run row27773Orientation.signs 32 0x50b6b576b7a5b764b59375636053b043b3627632a781b4906450635063b973a8b365b265b0657194b064b593975390536053b243b342a732b49063b973a8b296b065b064b593b243b342a732b4909650954073a8b2969053b062a732b4a0))).map Grid.toRows)
private def box27773_9_gram32_run32 : Option (Grid 12) := box27773_9_gram32_run32Rows.map Grid.ofRows
private theorem box27773_9_gram32_run32_eq : (box27773_9_gram32_run0.bind (run row27773Orientation.signs 32 0x50b6b576b7a5b764b59375636053b043b3627632a781b4906450635063b973a8b365b265b0657194b064b593975390536053b243b342a732b49063b973a8b296b065b064b593b243b342a732b4909650954073a8b2969053b062a732b4a0)) = box27773_9_gram32_run32 := by decide +kernel

private def box27773_9_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram32_run32.bind (run row27773Orientation.signs 15 0x50b6b576b7a5b764b59375636053b043b3627632a781b4906450635063b9))).map Grid.toRows)
private def box27773_9_gram32_run64 : Option (Grid 12) := box27773_9_gram32_run64Rows.map Grid.ofRows
private theorem box27773_9_gram32_run64_eq : (box27773_9_gram32_run32.bind (run row27773Orientation.signs 15 0x50b6b576b7a5b764b59375636053b043b3627632a781b4906450635063b9)) = box27773_9_gram32_run64 := by decide +kernel

private theorem box27773_9_gram32_run : box27773_9_gram30_right.bind (run row27773Orientation.signs 79 0x50b6b576b7a5b764b59375636053b043b3627632a781b4906450635063b973a8b365b265b0657194b064b593975390536053b243b342a732b49063b973a8b296b065b064b593b243b342a732b4909650954073a8b2969053b062a732b4a09650a45096409540b5a6b296a08392539053b032a621a3219650645063504350915096409540a265a065b2649053615260526042753242514051954053105210) = box27773_9_gram32_run64 :=
  run_from_eq row27773Orientation.signs 32 47 0x50b6b576b7a5b764b59375636053b043b3627632a781b4906450635063b973a8b365b265b0657194b064b593975390536053b243b342a732b49063b973a8b296b065b064b593b243b342a732b4909650954073a8b2969053b062a732b4a09650a45096409540b5a6b296a08392539053b032a621a3219650645063504350915096409540a265a065b2649053615260526042753242514051954053105210 box27773_9_gram32_run0_eq (run_from_eq row27773Orientation.signs 32 15 0x50b6b576b7a5b764b59375636053b043b3627632a781b4906450635063b973a8b365b265b0657194b064b593975390536053b243b342a732b49063b973a8b296b065b064b593b243b342a732b4909650954073a8b2969053b062a732b4a0 box27773_9_gram32_run32_eq (box27773_9_gram32_run64_eq))

def box27773_9_gram32 : Tree 12 := .close 79 0x50b6b576b7a5b764b59375636053b043b3627632a781b4906450635063b973a8b365b265b0657194b064b593975390536053b243b342a732b49063b973a8b296b065b064b593b243b342a732b4909650954073a8b2969053b062a732b4a09650a45096409540b5a6b296a08392539053b032a621a3219650645063504350915096409540a265a065b2649053615260526042753242514051954053105210
private theorem box27773_9_gram32_checked : box27773_9_gram32.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box27773_9_gram32_run (by decide +kernel)

def box27773_9_gram30 : Tree 12 := .split 16 0xa2818132803282a1a621a321a265a621a2656152a28142518231732152103210 0 5 (106284359938984) box27773_9_gram31 box27773_9_gram32
private theorem box27773_9_gram30_checked : box27773_9_gram30.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box27773_9_gram30_run box27773_9_gram30_left_eq box27773_9_gram30_right_eq box27773_9_gram31_checked box27773_9_gram32_checked

def box27773_9_gram26 : Tree 12 := .split 3 0x905340515310 1 2 (72079053406000) box27773_9_gram27 box27773_9_gram30
private theorem box27773_9_gram26_checked : box27773_9_gram26.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box27773_9_gram26_run box27773_9_gram26_left_eq box27773_9_gram26_right_eq box27773_9_gram27_checked box27773_9_gram30_checked

def box27773_9_gram16 : Tree 12 := .split 3 0x637273213210 0 5 (95040150798000) box27773_9_gram17 box27773_9_gram26
theorem box27773_9_gram16_checked : box27773_9_gram16.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box27773_9_gram16_run box27773_9_gram16_left_eq box27773_9_gram16_right_eq box27773_9_gram17_checked box27773_9_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
