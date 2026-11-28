module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram256_left.bind (run row36647Orientation.signs 4 0x9864a49686946194))).map Grid.toRows)
private def box36647_12_gram257_run0 : Option (Grid 11) := box36647_12_gram257_run0Rows.map Grid.ofRows
private theorem box36647_12_gram257_run0_eq : (box36647_12_gram256_left.bind (run row36647Orientation.signs 4 0x9864a49686946194)) = box36647_12_gram257_run0 := by decide +kernel

private theorem box36647_12_gram257_run : box36647_12_gram256_left.bind (run row36647Orientation.signs 4 0x9864a49686946194) = box36647_12_gram257_run0 :=
  box36647_12_gram257_run0_eq

private def box36647_12_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram257_run0 0 0 5 6 (125243122861795) false).map Grid.toRows)
private def box36647_12_gram257_left : Option (Grid 11) := box36647_12_gram257_leftRows.map Grid.ofRows
private theorem box36647_12_gram257_left_eq : splitChild? row36647Orientation.signs box36647_12_gram257_run0 0 0 5 6 (125243122861795) false = box36647_12_gram257_left := by decide +kernel

private def box36647_12_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram257_run0 0 0 5 6 (125243122861795) true).map Grid.toRows)
private def box36647_12_gram257_right : Option (Grid 11) := box36647_12_gram257_rightRows.map Grid.ofRows
private theorem box36647_12_gram257_right_eq : splitChild? row36647Orientation.signs box36647_12_gram257_run0 0 0 5 6 (125243122861795) true = box36647_12_gram257_right := by decide +kernel

private def box36647_12_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram257_left.bind (run row36647Orientation.signs 8 0x6152216586a46194915443a821a6a465a2659564))).map Grid.toRows)
private def box36647_12_gram258_run0 : Option (Grid 11) := box36647_12_gram258_run0Rows.map Grid.ofRows
private theorem box36647_12_gram258_run0_eq : (box36647_12_gram257_left.bind (run row36647Orientation.signs 8 0x6152216586a46194915443a821a6a465a2659564)) = box36647_12_gram258_run0 := by decide +kernel

private def box36647_12_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram258_run0.bind (run row36647Orientation.signs 2 0x61522165))).map Grid.toRows)
private def box36647_12_gram258_run8 : Option (Grid 11) := box36647_12_gram258_run8Rows.map Grid.ofRows
private theorem box36647_12_gram258_run8_eq : (box36647_12_gram258_run0.bind (run row36647Orientation.signs 2 0x61522165)) = box36647_12_gram258_run8 := by decide +kernel

private theorem box36647_12_gram258_run : box36647_12_gram257_left.bind (run row36647Orientation.signs 10 0x6152216586a46194915443a821a6a465a2659564) = box36647_12_gram258_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6152216586a46194915443a821a6a465a2659564 box36647_12_gram258_run0_eq (box36647_12_gram258_run8_eq)

private def box36647_12_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram258_run8 0 0 4 5 (13398837472052) false).map Grid.toRows)
private def box36647_12_gram258_left : Option (Grid 11) := box36647_12_gram258_leftRows.map Grid.ofRows
private theorem box36647_12_gram258_left_eq : splitChild? row36647Orientation.signs box36647_12_gram258_run8 0 0 4 5 (13398837472052) false = box36647_12_gram258_left := by decide +kernel

private def box36647_12_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram258_run8 0 0 4 5 (13398837472052) true).map Grid.toRows)
private def box36647_12_gram258_right : Option (Grid 11) := box36647_12_gram258_rightRows.map Grid.ofRows
private theorem box36647_12_gram258_right_eq : splitChild? row36647Orientation.signs box36647_12_gram258_run8 0 0 4 5 (13398837472052) true = box36647_12_gram258_right := by decide +kernel

private def box36647_12_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram258_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a660525041))).map Grid.toRows)
private def box36647_12_gram259_run0 : Option (Grid 11) := box36647_12_gram259_run0Rows.map Grid.ofRows
private theorem box36647_12_gram259_run0_eq : (box36647_12_gram258_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a660525041)) = box36647_12_gram259_run0 := by decide +kernel

private def box36647_12_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram259_run0.bind (run row36647Orientation.signs 3 0x85a6865485a6))).map Grid.toRows)
private def box36647_12_gram259_run8 : Option (Grid 11) := box36647_12_gram259_run8Rows.map Grid.ofRows
private theorem box36647_12_gram259_run8_eq : (box36647_12_gram259_run0.bind (run row36647Orientation.signs 3 0x85a6865485a6)) = box36647_12_gram259_run8 := by decide +kernel

private theorem box36647_12_gram259_run : box36647_12_gram258_left.bind (run row36647Orientation.signs 11 0x85a6865485a6865485a6865485a6865485a660525041) = box36647_12_gram259_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x85a6865485a6865485a6865485a6865485a660525041 box36647_12_gram259_run0_eq (box36647_12_gram259_run8_eq)

private def box36647_12_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram259_run8 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram259_left : Option (Grid 11) := box36647_12_gram259_leftRows.map Grid.ofRows
private theorem box36647_12_gram259_left_eq : splitChild? row36647Orientation.signs box36647_12_gram259_run8 0 0 4 6 (-187378836967209) false = box36647_12_gram259_left := by decide +kernel

private def box36647_12_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram259_run8 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram259_right : Option (Grid 11) := box36647_12_gram259_rightRows.map Grid.ofRows
private theorem box36647_12_gram259_right_eq : splitChild? row36647Orientation.signs box36647_12_gram259_run8 0 0 4 6 (-187378836967209) true = box36647_12_gram259_right := by decide +kernel

private def box36647_12_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram259_left.bind (run row36647Orientation.signs 8 0x9587879695867685987598648754865487538542534232708210539785a642a695867495816580658194865491547083938243828210a49885a642a6a9869586a4868795806581949864856487548654925482549154506185a682a642a681a67495a4658694859461949864956486546154))).map Grid.toRows)
private def box36647_12_gram260_run0 : Option (Grid 11) := box36647_12_gram260_run0Rows.map Grid.ofRows
private theorem box36647_12_gram260_run0_eq : (box36647_12_gram259_left.bind (run row36647Orientation.signs 8 0x9587879695867685987598648754865487538542534232708210539785a642a695867495816580658194865491547083938243828210a49885a642a6a9869586a4868795806581949864856487548654925482549154506185a682a642a681a67495a4658694859461949864956486546154)) = box36647_12_gram260_run0 := by decide +kernel

private def box36647_12_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram260_run0.bind (run row36647Orientation.signs 8 0x9587879695867685987598648754865487538542534232708210539785a642a695867495816580658194865491547083938243828210a49885a642a6a9869586a4868795806581949864856487548654925482549154506185a682a642a681a67495))).map Grid.toRows)
private def box36647_12_gram260_run8 : Option (Grid 11) := box36647_12_gram260_run8Rows.map Grid.ofRows
private theorem box36647_12_gram260_run8_eq : (box36647_12_gram260_run0.bind (run row36647Orientation.signs 8 0x9587879695867685987598648754865487538542534232708210539785a642a695867495816580658194865491547083938243828210a49885a642a6a9869586a4868795806581949864856487548654925482549154506185a682a642a681a67495)) = box36647_12_gram260_run8 := by decide +kernel

private def box36647_12_gram260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram260_run8.bind (run row36647Orientation.signs 8 0x9587879695867685987598648754865487538542534232708210539785a642a695867495816580658194865491547083938243828210a49885a642a6a9869586a48687958065819498648564875486549254))).map Grid.toRows)
private def box36647_12_gram260_run16 : Option (Grid 11) := box36647_12_gram260_run16Rows.map Grid.ofRows
private theorem box36647_12_gram260_run16_eq : (box36647_12_gram260_run8.bind (run row36647Orientation.signs 8 0x9587879695867685987598648754865487538542534232708210539785a642a695867495816580658194865491547083938243828210a49885a642a6a9869586a48687958065819498648564875486549254)) = box36647_12_gram260_run16 := by decide +kernel

private def box36647_12_gram260_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram260_run16.bind (run row36647Orientation.signs 8 0x9587879695867685987598648754865487538542534232708210539785a642a695867495816580658194865491547083938243828210a49885a642a6a9869586a486))).map Grid.toRows)
private def box36647_12_gram260_run24 : Option (Grid 11) := box36647_12_gram260_run24Rows.map Grid.ofRows
private theorem box36647_12_gram260_run24_eq : (box36647_12_gram260_run16.bind (run row36647Orientation.signs 8 0x9587879695867685987598648754865487538542534232708210539785a642a695867495816580658194865491547083938243828210a49885a642a6a9869586a486)) = box36647_12_gram260_run24 := by decide +kernel

private def box36647_12_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram260_run24.bind (run row36647Orientation.signs 8 0x9587879695867685987598648754865487538542534232708210539785a642a6958674958165806581948654915470839382))).map Grid.toRows)
private def box36647_12_gram260_run32 : Option (Grid 11) := box36647_12_gram260_run32Rows.map Grid.ofRows
private theorem box36647_12_gram260_run32_eq : (box36647_12_gram260_run24.bind (run row36647Orientation.signs 8 0x9587879695867685987598648754865487538542534232708210539785a642a6958674958165806581948654915470839382)) = box36647_12_gram260_run32 := by decide +kernel

private def box36647_12_gram260_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram260_run32.bind (run row36647Orientation.signs 8 0x9587879695867685987598648754865487538542534232708210539785a642a69586))).map Grid.toRows)
private def box36647_12_gram260_run40 : Option (Grid 11) := box36647_12_gram260_run40Rows.map Grid.ofRows
private theorem box36647_12_gram260_run40_eq : (box36647_12_gram260_run32.bind (run row36647Orientation.signs 8 0x9587879695867685987598648754865487538542534232708210539785a642a69586)) = box36647_12_gram260_run40 := by decide +kernel

private def box36647_12_gram260_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram260_run40.bind (run row36647Orientation.signs 8 0x958787969586768598759864875486548753))).map Grid.toRows)
private def box36647_12_gram260_run48 : Option (Grid 11) := box36647_12_gram260_run48Rows.map Grid.ofRows
private theorem box36647_12_gram260_run48_eq : (box36647_12_gram260_run40.bind (run row36647Orientation.signs 8 0x958787969586768598759864875486548753)) = box36647_12_gram260_run48 := by decide +kernel

private def box36647_12_gram260_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram260_run48.bind (run row36647Orientation.signs 1 0x9587))).map Grid.toRows)
private def box36647_12_gram260_run56 : Option (Grid 11) := box36647_12_gram260_run56Rows.map Grid.ofRows
private theorem box36647_12_gram260_run56_eq : (box36647_12_gram260_run48.bind (run row36647Orientation.signs 1 0x9587)) = box36647_12_gram260_run56 := by decide +kernel

private theorem box36647_12_gram260_run : box36647_12_gram259_left.bind (run row36647Orientation.signs 57 0x9587879695867685987598648754865487538542534232708210539785a642a695867495816580658194865491547083938243828210a49885a642a6a9869586a4868795806581949864856487548654925482549154506185a682a642a681a67495a4658694859461949864956486546154) = box36647_12_gram260_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x9587879695867685987598648754865487538542534232708210539785a642a695867495816580658194865491547083938243828210a49885a642a6a9869586a4868795806581949864856487548654925482549154506185a682a642a681a67495a4658694859461949864956486546154 box36647_12_gram260_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x9587879695867685987598648754865487538542534232708210539785a642a695867495816580658194865491547083938243828210a49885a642a6a9869586a4868795806581949864856487548654925482549154506185a682a642a681a67495 box36647_12_gram260_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x9587879695867685987598648754865487538542534232708210539785a642a695867495816580658194865491547083938243828210a49885a642a6a9869586a48687958065819498648564875486549254 box36647_12_gram260_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x9587879695867685987598648754865487538542534232708210539785a642a695867495816580658194865491547083938243828210a49885a642a6a9869586a486 box36647_12_gram260_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x9587879695867685987598648754865487538542534232708210539785a642a6958674958165806581948654915470839382 box36647_12_gram260_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x9587879695867685987598648754865487538542534232708210539785a642a69586 box36647_12_gram260_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x958787969586768598759864875486548753 box36647_12_gram260_run48_eq (box36647_12_gram260_run56_eq)))))))

def box36647_12_gram260 : Tree 11 := .close 57 0x9587879695867685987598648754865487538542534232708210539785a642a695867495816580658194865491547083938243828210a49885a642a6a9869586a4868795806581949864856487548654925482549154506185a682a642a681a67495a4658694859461949864956486546154
private theorem box36647_12_gram260_checked : box36647_12_gram260.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram259_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram260_run (by decide +kernel)

private def box36647_12_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram259_right.bind (run row36647Orientation.signs 8 0x8230825432548061539785a6865493824382821085a682a68165806581949864865492549154506185a642a66194956485648654))).map Grid.toRows)
private def box36647_12_gram261_run0 : Option (Grid 11) := box36647_12_gram261_run0Rows.map Grid.ofRows
private theorem box36647_12_gram261_run0_eq : (box36647_12_gram259_right.bind (run row36647Orientation.signs 8 0x8230825432548061539785a6865493824382821085a682a68165806581949864865492549154506185a642a66194956485648654)) = box36647_12_gram261_run0 := by decide +kernel

private def box36647_12_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram261_run0.bind (run row36647Orientation.signs 8 0x8230825432548061539785a6865493824382821085a682a6816580658194986486549254))).map Grid.toRows)
private def box36647_12_gram261_run8 : Option (Grid 11) := box36647_12_gram261_run8Rows.map Grid.ofRows
private theorem box36647_12_gram261_run8_eq : (box36647_12_gram261_run0.bind (run row36647Orientation.signs 8 0x8230825432548061539785a6865493824382821085a682a6816580658194986486549254)) = box36647_12_gram261_run8 := by decide +kernel

private def box36647_12_gram261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram261_run8.bind (run row36647Orientation.signs 8 0x8230825432548061539785a68654938243828210))).map Grid.toRows)
private def box36647_12_gram261_run16 : Option (Grid 11) := box36647_12_gram261_run16Rows.map Grid.ofRows
private theorem box36647_12_gram261_run16_eq : (box36647_12_gram261_run8.bind (run row36647Orientation.signs 8 0x8230825432548061539785a68654938243828210)) = box36647_12_gram261_run16 := by decide +kernel

private def box36647_12_gram261_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram261_run16.bind (run row36647Orientation.signs 2 0x82308254))).map Grid.toRows)
private def box36647_12_gram261_run24 : Option (Grid 11) := box36647_12_gram261_run24Rows.map Grid.ofRows
private theorem box36647_12_gram261_run24_eq : (box36647_12_gram261_run16.bind (run row36647Orientation.signs 2 0x82308254)) = box36647_12_gram261_run24 := by decide +kernel

private theorem box36647_12_gram261_run : box36647_12_gram259_right.bind (run row36647Orientation.signs 26 0x8230825432548061539785a6865493824382821085a682a68165806581949864865492549154506185a642a66194956485648654) = box36647_12_gram261_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x8230825432548061539785a6865493824382821085a682a68165806581949864865492549154506185a642a66194956485648654 box36647_12_gram261_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x8230825432548061539785a6865493824382821085a682a6816580658194986486549254 box36647_12_gram261_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x8230825432548061539785a68654938243828210 box36647_12_gram261_run16_eq (box36647_12_gram261_run24_eq)))

def box36647_12_gram261 : Tree 11 := .close 26 0x8230825432548061539785a6865493824382821085a682a68165806581949864865492549154506185a642a66194956485648654
private theorem box36647_12_gram261_checked : box36647_12_gram261.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram259_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram261_run (by decide +kernel)

def box36647_12_gram259 : Tree 11 := .split 11 0x85a6865485a6865485a6865485a6865485a660525041 4 6 (-187378836967209) box36647_12_gram260 box36647_12_gram261
private theorem box36647_12_gram259_checked : box36647_12_gram259.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram258_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram259_run box36647_12_gram259_left_eq box36647_12_gram259_right_eq box36647_12_gram260_checked box36647_12_gram261_checked

private def box36647_12_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram258_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_12_gram262_run0 : Option (Grid 11) := box36647_12_gram262_run0Rows.map Grid.ofRows
private theorem box36647_12_gram262_run0_eq : (box36647_12_gram258_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_12_gram262_run0 := by decide +kernel

private theorem box36647_12_gram262_run : box36647_12_gram258_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_12_gram262_run0 :=
  box36647_12_gram262_run0_eq

private def box36647_12_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram262_run0 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram262_left : Option (Grid 11) := box36647_12_gram262_leftRows.map Grid.ofRows
private theorem box36647_12_gram262_left_eq : splitChild? row36647Orientation.signs box36647_12_gram262_run0 0 0 4 6 (-187378836967209) false = box36647_12_gram262_left := by decide +kernel

private def box36647_12_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram262_run0 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram262_right : Option (Grid 11) := box36647_12_gram262_rightRows.map Grid.ofRows
private theorem box36647_12_gram262_right_eq : splitChild? row36647Orientation.signs box36647_12_gram262_run0 0 0 4 6 (-187378836967209) true = box36647_12_gram262_right := by decide +kernel

private def box36647_12_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram262_left.bind (run row36647Orientation.signs 8 0x85a6865485a6819485648654915485a686949564))).map Grid.toRows)
private def box36647_12_gram263_run0 : Option (Grid 11) := box36647_12_gram263_run0Rows.map Grid.ofRows
private theorem box36647_12_gram263_run0_eq : (box36647_12_gram262_left.bind (run row36647Orientation.signs 8 0x85a6865485a6819485648654915485a686949564)) = box36647_12_gram263_run0 := by decide +kernel

private def box36647_12_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram263_run0.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_12_gram263_run8 : Option (Grid 11) := box36647_12_gram263_run8Rows.map Grid.ofRows
private theorem box36647_12_gram263_run8_eq : (box36647_12_gram263_run0.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_12_gram263_run8 := by decide +kernel

private theorem box36647_12_gram263_run : box36647_12_gram262_left.bind (run row36647Orientation.signs 10 0x85a6865485a6819485648654915485a686949564) = box36647_12_gram263_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6819485648654915485a686949564 box36647_12_gram263_run0_eq (box36647_12_gram263_run8_eq)

private def box36647_12_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram263_run8 0 0 5 6 (112815980040712) false).map Grid.toRows)
private def box36647_12_gram263_left : Option (Grid 11) := box36647_12_gram263_leftRows.map Grid.ofRows
private theorem box36647_12_gram263_left_eq : splitChild? row36647Orientation.signs box36647_12_gram263_run8 0 0 5 6 (112815980040712) false = box36647_12_gram263_left := by decide +kernel

private def box36647_12_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram263_run8 0 0 5 6 (112815980040712) true).map Grid.toRows)
private def box36647_12_gram263_right : Option (Grid 11) := box36647_12_gram263_rightRows.map Grid.ofRows
private theorem box36647_12_gram263_right_eq : splitChild? row36647Orientation.signs box36647_12_gram263_run8 0 0 5 6 (112815980040712) true = box36647_12_gram263_right := by decide +kernel

private def box36647_12_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram263_left.bind (run row36647Orientation.signs 8 0x807387428042704240818120821082a642a6a48680658194865472549154605250614051502185a67495a465a2654265816521659564856486546154))).map Grid.toRows)
private def box36647_12_gram264_run0 : Option (Grid 11) := box36647_12_gram264_run0Rows.map Grid.ofRows
private theorem box36647_12_gram264_run0_eq : (box36647_12_gram263_left.bind (run row36647Orientation.signs 8 0x807387428042704240818120821082a642a6a48680658194865472549154605250614051502185a67495a465a2654265816521659564856486546154)) = box36647_12_gram264_run0 := by decide +kernel

private def box36647_12_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram264_run0.bind (run row36647Orientation.signs 8 0x807387428042704240818120821082a642a6a48680658194865472549154605250614051502185a67495a465))).map Grid.toRows)
private def box36647_12_gram264_run8 : Option (Grid 11) := box36647_12_gram264_run8Rows.map Grid.ofRows
private theorem box36647_12_gram264_run8_eq : (box36647_12_gram264_run0.bind (run row36647Orientation.signs 8 0x807387428042704240818120821082a642a6a48680658194865472549154605250614051502185a67495a465)) = box36647_12_gram264_run8 := by decide +kernel

private def box36647_12_gram264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram264_run8.bind (run row36647Orientation.signs 8 0x807387428042704240818120821082a642a6a4868065819486547254))).map Grid.toRows)
private def box36647_12_gram264_run16 : Option (Grid 11) := box36647_12_gram264_run16Rows.map Grid.ofRows
private theorem box36647_12_gram264_run16_eq : (box36647_12_gram264_run8.bind (run row36647Orientation.signs 8 0x807387428042704240818120821082a642a6a4868065819486547254)) = box36647_12_gram264_run16 := by decide +kernel

private def box36647_12_gram264_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram264_run16.bind (run row36647Orientation.signs 6 0x807387428042704240818120))).map Grid.toRows)
private def box36647_12_gram264_run24 : Option (Grid 11) := box36647_12_gram264_run24Rows.map Grid.ofRows
private theorem box36647_12_gram264_run24_eq : (box36647_12_gram264_run16.bind (run row36647Orientation.signs 6 0x807387428042704240818120)) = box36647_12_gram264_run24 := by decide +kernel

private theorem box36647_12_gram264_run : box36647_12_gram263_left.bind (run row36647Orientation.signs 30 0x807387428042704240818120821082a642a6a48680658194865472549154605250614051502185a67495a465a2654265816521659564856486546154) = box36647_12_gram264_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x807387428042704240818120821082a642a6a48680658194865472549154605250614051502185a67495a465a2654265816521659564856486546154 box36647_12_gram264_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x807387428042704240818120821082a642a6a48680658194865472549154605250614051502185a67495a465 box36647_12_gram264_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x807387428042704240818120821082a642a6a4868065819486547254 box36647_12_gram264_run16_eq (box36647_12_gram264_run24_eq)))

def box36647_12_gram264 : Tree 11 := .close 30 0x807387428042704240818120821082a642a6a48680658194865472549154605250614051502185a67495a465a2654265816521659564856486546154
private theorem box36647_12_gram264_checked : box36647_12_gram264.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram263_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram264_run (by decide +kernel)

private def box36647_12_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram263_right.bind (run row36647Orientation.signs 8 0x8054807387427042504240818120821082a642a6a4868165806586547254605250614051502185a67495a465a265426521659564865461546152))).map Grid.toRows)
private def box36647_12_gram265_run0 : Option (Grid 11) := box36647_12_gram265_run0Rows.map Grid.ofRows
private theorem box36647_12_gram265_run0_eq : (box36647_12_gram263_right.bind (run row36647Orientation.signs 8 0x8054807387427042504240818120821082a642a6a4868165806586547254605250614051502185a67495a465a265426521659564865461546152)) = box36647_12_gram265_run0 := by decide +kernel

private def box36647_12_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram265_run0.bind (run row36647Orientation.signs 8 0x8054807387427042504240818120821082a642a6a4868165806586547254605250614051502185a67495))).map Grid.toRows)
private def box36647_12_gram265_run8 : Option (Grid 11) := box36647_12_gram265_run8Rows.map Grid.ofRows
private theorem box36647_12_gram265_run8_eq : (box36647_12_gram265_run0.bind (run row36647Orientation.signs 8 0x8054807387427042504240818120821082a642a6a4868165806586547254605250614051502185a67495)) = box36647_12_gram265_run8 := by decide +kernel

private def box36647_12_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram265_run8.bind (run row36647Orientation.signs 8 0x8054807387427042504240818120821082a642a6a48681658065))).map Grid.toRows)
private def box36647_12_gram265_run16 : Option (Grid 11) := box36647_12_gram265_run16Rows.map Grid.ofRows
private theorem box36647_12_gram265_run16_eq : (box36647_12_gram265_run8.bind (run row36647Orientation.signs 8 0x8054807387427042504240818120821082a642a6a48681658065)) = box36647_12_gram265_run16 := by decide +kernel

private def box36647_12_gram265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram265_run16.bind (run row36647Orientation.signs 5 0x80548073874270425042))).map Grid.toRows)
private def box36647_12_gram265_run24 : Option (Grid 11) := box36647_12_gram265_run24Rows.map Grid.ofRows
private theorem box36647_12_gram265_run24_eq : (box36647_12_gram265_run16.bind (run row36647Orientation.signs 5 0x80548073874270425042)) = box36647_12_gram265_run24 := by decide +kernel

private theorem box36647_12_gram265_run : box36647_12_gram263_right.bind (run row36647Orientation.signs 29 0x8054807387427042504240818120821082a642a6a4868165806586547254605250614051502185a67495a465a265426521659564865461546152) = box36647_12_gram265_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x8054807387427042504240818120821082a642a6a4868165806586547254605250614051502185a67495a465a265426521659564865461546152 box36647_12_gram265_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x8054807387427042504240818120821082a642a6a4868165806586547254605250614051502185a67495 box36647_12_gram265_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x8054807387427042504240818120821082a642a6a48681658065 box36647_12_gram265_run16_eq (box36647_12_gram265_run24_eq)))

def box36647_12_gram265 : Tree 11 := .close 29 0x8054807387427042504240818120821082a642a6a4868165806586547254605250614051502185a67495a465a265426521659564865461546152
private theorem box36647_12_gram265_checked : box36647_12_gram265.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram263_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram265_run (by decide +kernel)

def box36647_12_gram263 : Tree 11 := .split 10 0x85a6865485a6819485648654915485a686949564 5 6 (112815980040712) box36647_12_gram264 box36647_12_gram265
private theorem box36647_12_gram263_checked : box36647_12_gram263.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram262_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram263_run box36647_12_gram263_left_eq box36647_12_gram263_right_eq box36647_12_gram264_checked box36647_12_gram265_checked

private def box36647_12_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram262_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686546052502185a68654215485a62165819486549154615485a642a6619495648564))).map Grid.toRows)
private def box36647_12_gram266_run0 : Option (Grid 11) := box36647_12_gram266_run0Rows.map Grid.ofRows
private theorem box36647_12_gram266_run0_eq : (box36647_12_gram262_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686546052502185a68654215485a62165819486549154615485a642a6619495648564)) = box36647_12_gram266_run0 := by decide +kernel

private def box36647_12_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram266_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686546052502185a68654215485a621658194))).map Grid.toRows)
private def box36647_12_gram266_run8 : Option (Grid 11) := box36647_12_gram266_run8Rows.map Grid.ofRows
private theorem box36647_12_gram266_run8_eq : (box36647_12_gram266_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686546052502185a68654215485a621658194)) = box36647_12_gram266_run8 := by decide +kernel

private def box36647_12_gram266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram266_run8.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654))).map Grid.toRows)
private def box36647_12_gram266_run16 : Option (Grid 11) := box36647_12_gram266_run16Rows.map Grid.ofRows
private theorem box36647_12_gram266_run16_eq : (box36647_12_gram266_run8.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654)) = box36647_12_gram266_run16 := by decide +kernel

private theorem box36647_12_gram266_run : box36647_12_gram262_right.bind (run row36647Orientation.signs 22 0x85a6865485a6865485a686546052502185a68654215485a62165819486549154615485a642a6619495648564) = box36647_12_gram266_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x85a6865485a6865485a686546052502185a68654215485a62165819486549154615485a642a6619495648564 box36647_12_gram266_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x85a6865485a6865485a686546052502185a68654215485a621658194 box36647_12_gram266_run8_eq (box36647_12_gram266_run16_eq))

private def box36647_12_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram266_run16 0 0 5 6 (112815980040712) false).map Grid.toRows)
private def box36647_12_gram266_left : Option (Grid 11) := box36647_12_gram266_leftRows.map Grid.ofRows
private theorem box36647_12_gram266_left_eq : splitChild? row36647Orientation.signs box36647_12_gram266_run16 0 0 5 6 (112815980040712) false = box36647_12_gram266_left := by decide +kernel

private def box36647_12_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram266_run16 0 0 5 6 (112815980040712) true).map Grid.toRows)
private def box36647_12_gram266_right : Option (Grid 11) := box36647_12_gram266_rightRows.map Grid.ofRows
private theorem box36647_12_gram266_right_eq : splitChild? row36647Orientation.signs box36647_12_gram266_run16 0 0 5 6 (112815980040712) true = box36647_12_gram266_right := by decide +kernel

private def box36647_12_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram266_left.bind (run row36647Orientation.signs 8 0x705470838073874270425042408180418120821082a6816580658194865472549154605250614051502185a67495a26542652165956485648654615461526052))).map Grid.toRows)
private def box36647_12_gram267_run0 : Option (Grid 11) := box36647_12_gram267_run0Rows.map Grid.ofRows
private theorem box36647_12_gram267_run0_eq : (box36647_12_gram266_left.bind (run row36647Orientation.signs 8 0x705470838073874270425042408180418120821082a6816580658194865472549154605250614051502185a67495a26542652165956485648654615461526052)) = box36647_12_gram267_run0 := by decide +kernel

private def box36647_12_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram267_run0.bind (run row36647Orientation.signs 8 0x705470838073874270425042408180418120821082a6816580658194865472549154605250614051502185a67495a265))).map Grid.toRows)
private def box36647_12_gram267_run8 : Option (Grid 11) := box36647_12_gram267_run8Rows.map Grid.ofRows
private theorem box36647_12_gram267_run8_eq : (box36647_12_gram267_run0.bind (run row36647Orientation.signs 8 0x705470838073874270425042408180418120821082a6816580658194865472549154605250614051502185a67495a265)) = box36647_12_gram267_run8 := by decide +kernel

private def box36647_12_gram267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram267_run8.bind (run row36647Orientation.signs 8 0x705470838073874270425042408180418120821082a681658065819486547254))).map Grid.toRows)
private def box36647_12_gram267_run16 : Option (Grid 11) := box36647_12_gram267_run16Rows.map Grid.ofRows
private theorem box36647_12_gram267_run16_eq : (box36647_12_gram267_run8.bind (run row36647Orientation.signs 8 0x705470838073874270425042408180418120821082a681658065819486547254)) = box36647_12_gram267_run16 := by decide +kernel

private def box36647_12_gram267_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram267_run16.bind (run row36647Orientation.signs 8 0x70547083807387427042504240818041))).map Grid.toRows)
private def box36647_12_gram267_run24 : Option (Grid 11) := box36647_12_gram267_run24Rows.map Grid.ofRows
private theorem box36647_12_gram267_run24_eq : (box36647_12_gram267_run16.bind (run row36647Orientation.signs 8 0x70547083807387427042504240818041)) = box36647_12_gram267_run24 := by decide +kernel

private theorem box36647_12_gram267_run : box36647_12_gram266_left.bind (run row36647Orientation.signs 32 0x705470838073874270425042408180418120821082a6816580658194865472549154605250614051502185a67495a26542652165956485648654615461526052) = box36647_12_gram267_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x705470838073874270425042408180418120821082a6816580658194865472549154605250614051502185a67495a26542652165956485648654615461526052 box36647_12_gram267_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x705470838073874270425042408180418120821082a6816580658194865472549154605250614051502185a67495a265 box36647_12_gram267_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x705470838073874270425042408180418120821082a681658065819486547254 box36647_12_gram267_run16_eq (box36647_12_gram267_run24_eq)))

def box36647_12_gram267 : Tree 11 := .close 32 0x705470838073874270425042408180418120821082a6816580658194865472549154605250614051502185a67495a26542652165956485648654615461526052
private theorem box36647_12_gram267_checked : box36647_12_gram267.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram266_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram267_run (by decide +kernel)

private def box36647_12_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram266_right.bind (run row36647Orientation.signs 8 0x80737042408187208120821082a68065875486547254708360528742806150615021821085a682a681a67495a2654265a1652165806595646154615260525061))).map Grid.toRows)
private def box36647_12_gram268_run0 : Option (Grid 11) := box36647_12_gram268_run0Rows.map Grid.ofRows
private theorem box36647_12_gram268_run0_eq : (box36647_12_gram266_right.bind (run row36647Orientation.signs 8 0x80737042408187208120821082a68065875486547254708360528742806150615021821085a682a681a67495a2654265a1652165806595646154615260525061)) = box36647_12_gram268_run0 := by decide +kernel

private def box36647_12_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram268_run0.bind (run row36647Orientation.signs 8 0x80737042408187208120821082a68065875486547254708360528742806150615021821085a682a681a67495a2654265))).map Grid.toRows)
private def box36647_12_gram268_run8 : Option (Grid 11) := box36647_12_gram268_run8Rows.map Grid.ofRows
private theorem box36647_12_gram268_run8_eq : (box36647_12_gram268_run0.bind (run row36647Orientation.signs 8 0x80737042408187208120821082a68065875486547254708360528742806150615021821085a682a681a67495a2654265)) = box36647_12_gram268_run8 := by decide +kernel

private def box36647_12_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram268_run8.bind (run row36647Orientation.signs 8 0x80737042408187208120821082a6806587548654725470836052874280615061))).map Grid.toRows)
private def box36647_12_gram268_run16 : Option (Grid 11) := box36647_12_gram268_run16Rows.map Grid.ofRows
private theorem box36647_12_gram268_run16_eq : (box36647_12_gram268_run8.bind (run row36647Orientation.signs 8 0x80737042408187208120821082a6806587548654725470836052874280615061)) = box36647_12_gram268_run16 := by decide +kernel

private def box36647_12_gram268_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram268_run16.bind (run row36647Orientation.signs 8 0x80737042408187208120821082a68065))).map Grid.toRows)
private def box36647_12_gram268_run24 : Option (Grid 11) := box36647_12_gram268_run24Rows.map Grid.ofRows
private theorem box36647_12_gram268_run24_eq : (box36647_12_gram268_run16.bind (run row36647Orientation.signs 8 0x80737042408187208120821082a68065)) = box36647_12_gram268_run24 := by decide +kernel

private theorem box36647_12_gram268_run : box36647_12_gram266_right.bind (run row36647Orientation.signs 32 0x80737042408187208120821082a68065875486547254708360528742806150615021821085a682a681a67495a2654265a1652165806595646154615260525061) = box36647_12_gram268_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x80737042408187208120821082a68065875486547254708360528742806150615021821085a682a681a67495a2654265a1652165806595646154615260525061 box36647_12_gram268_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x80737042408187208120821082a68065875486547254708360528742806150615021821085a682a681a67495a2654265 box36647_12_gram268_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x80737042408187208120821082a6806587548654725470836052874280615061 box36647_12_gram268_run16_eq (box36647_12_gram268_run24_eq)))

def box36647_12_gram268 : Tree 11 := .close 32 0x80737042408187208120821082a68065875486547254708360528742806150615021821085a682a681a67495a2654265a1652165806595646154615260525061
private theorem box36647_12_gram268_checked : box36647_12_gram268.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram266_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram268_run (by decide +kernel)

def box36647_12_gram266 : Tree 11 := .split 22 0x85a6865485a6865485a686546052502185a68654215485a62165819486549154615485a642a6619495648564 5 6 (112815980040712) box36647_12_gram267 box36647_12_gram268
private theorem box36647_12_gram266_checked : box36647_12_gram266.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram262_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram266_run box36647_12_gram266_left_eq box36647_12_gram266_right_eq box36647_12_gram267_checked box36647_12_gram268_checked

def box36647_12_gram262 : Tree 11 := .split 1 0x4251 4 6 (-187378836967209) box36647_12_gram263 box36647_12_gram266
private theorem box36647_12_gram262_checked : box36647_12_gram262.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram258_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram262_run box36647_12_gram262_left_eq box36647_12_gram262_right_eq box36647_12_gram263_checked box36647_12_gram266_checked

def box36647_12_gram258 : Tree 11 := .split 10 0x6152216586a46194915443a821a6a465a2659564 4 5 (13398837472052) box36647_12_gram259 box36647_12_gram262
private theorem box36647_12_gram258_checked : box36647_12_gram258.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram257_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram258_run box36647_12_gram258_left_eq box36647_12_gram258_right_eq box36647_12_gram259_checked box36647_12_gram262_checked

private def box36647_12_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram257_right.bind (run row36647Orientation.signs 4 0x82a642a6a2655062))).map Grid.toRows)
private def box36647_12_gram269_run0 : Option (Grid 11) := box36647_12_gram269_run0Rows.map Grid.ofRows
private theorem box36647_12_gram269_run0_eq : (box36647_12_gram257_right.bind (run row36647Orientation.signs 4 0x82a642a6a2655062)) = box36647_12_gram269_run0 := by decide +kernel

private theorem box36647_12_gram269_run : box36647_12_gram257_right.bind (run row36647Orientation.signs 4 0x82a642a6a2655062) = box36647_12_gram269_run0 :=
  box36647_12_gram269_run0_eq

private def box36647_12_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram269_run0 0 0 4 5 (13398837472052) false).map Grid.toRows)
private def box36647_12_gram269_left : Option (Grid 11) := box36647_12_gram269_leftRows.map Grid.ofRows
private theorem box36647_12_gram269_left_eq : splitChild? row36647Orientation.signs box36647_12_gram269_run0 0 0 4 5 (13398837472052) false = box36647_12_gram269_left := by decide +kernel

private def box36647_12_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram269_run0 0 0 4 5 (13398837472052) true).map Grid.toRows)
private def box36647_12_gram269_right : Option (Grid 11) := box36647_12_gram269_rightRows.map Grid.ofRows
private theorem box36647_12_gram269_right_eq : splitChild? row36647Orientation.signs box36647_12_gram269_run0 0 0 4 5 (13398837472052) true = box36647_12_gram269_right := by decide +kernel

private def box36647_12_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram269_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a686a4915443a8a46560525041))).map Grid.toRows)
private def box36647_12_gram270_run0 : Option (Grid 11) := box36647_12_gram270_run0Rows.map Grid.ofRows
private theorem box36647_12_gram270_run0_eq : (box36647_12_gram269_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a686a4915443a8a46560525041)) = box36647_12_gram270_run0 := by decide +kernel

private def box36647_12_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram270_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_12_gram270_run8 : Option (Grid 11) := box36647_12_gram270_run8Rows.map Grid.ofRows
private theorem box36647_12_gram270_run8_eq : (box36647_12_gram270_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6)) = box36647_12_gram270_run8 := by decide +kernel

private def box36647_12_gram270_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram270_run8.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_12_gram270_run16 : Option (Grid 11) := box36647_12_gram270_run16Rows.map Grid.ofRows
private theorem box36647_12_gram270_run16_eq : (box36647_12_gram270_run8.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_12_gram270_run16 := by decide +kernel

private theorem box36647_12_gram270_run : box36647_12_gram269_left.bind (run row36647Orientation.signs 17 0x85a6865485a6865485a6865485a6865485a6865485a686a4915443a8a46560525041) = box36647_12_gram270_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x85a6865485a6865485a6865485a6865485a6865485a686a4915443a8a46560525041 box36647_12_gram270_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x85a6865485a6865485a6865485a6865485a6 box36647_12_gram270_run8_eq (box36647_12_gram270_run16_eq))

private def box36647_12_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram270_run16 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram270_left : Option (Grid 11) := box36647_12_gram270_leftRows.map Grid.ofRows
private theorem box36647_12_gram270_left_eq : splitChild? row36647Orientation.signs box36647_12_gram270_run16 0 0 4 6 (-187378836967209) false = box36647_12_gram270_left := by decide +kernel

private def box36647_12_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram270_run16 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram270_right : Option (Grid 11) := box36647_12_gram270_rightRows.map Grid.ofRows
private theorem box36647_12_gram270_right_eq : splitChild? row36647Orientation.signs box36647_12_gram270_run16 0 0 4 6 (-187378836967209) true = box36647_12_gram270_right := by decide +kernel

private def box36647_12_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram270_left.bind (run row36647Orientation.signs 8 0x823121a03280816031606320821080a9a098a9869086806563849854815421549054a06260524052904195865086865482546052405285a65086865485a6865485a6865485a6426586946194))).map Grid.toRows)
private def box36647_12_gram271_run0 : Option (Grid 11) := box36647_12_gram271_run0Rows.map Grid.ofRows
private theorem box36647_12_gram271_run0_eq : (box36647_12_gram270_left.bind (run row36647Orientation.signs 8 0x823121a03280816031606320821080a9a098a9869086806563849854815421549054a06260524052904195865086865482546052405285a65086865485a6865485a6865485a6426586946194)) = box36647_12_gram271_run0 := by decide +kernel

private def box36647_12_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram271_run0.bind (run row36647Orientation.signs 8 0x823121a03280816031606320821080a9a098a9869086806563849854815421549054a06260524052904195865086865482546052405285a650868654))).map Grid.toRows)
private def box36647_12_gram271_run8 : Option (Grid 11) := box36647_12_gram271_run8Rows.map Grid.ofRows
private theorem box36647_12_gram271_run8_eq : (box36647_12_gram271_run0.bind (run row36647Orientation.signs 8 0x823121a03280816031606320821080a9a098a9869086806563849854815421549054a06260524052904195865086865482546052405285a650868654)) = box36647_12_gram271_run8 := by decide +kernel

private def box36647_12_gram271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram271_run8.bind (run row36647Orientation.signs 8 0x823121a03280816031606320821080a9a098a9869086806563849854815421549054a0626052405290419586))).map Grid.toRows)
private def box36647_12_gram271_run16 : Option (Grid 11) := box36647_12_gram271_run16Rows.map Grid.ofRows
private theorem box36647_12_gram271_run16_eq : (box36647_12_gram271_run8.bind (run row36647Orientation.signs 8 0x823121a03280816031606320821080a9a098a9869086806563849854815421549054a0626052405290419586)) = box36647_12_gram271_run16 := by decide +kernel

private def box36647_12_gram271_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram271_run16.bind (run row36647Orientation.signs 8 0x823121a03280816031606320821080a9a098a9869086806563849854))).map Grid.toRows)
private def box36647_12_gram271_run24 : Option (Grid 11) := box36647_12_gram271_run24Rows.map Grid.ofRows
private theorem box36647_12_gram271_run24_eq : (box36647_12_gram271_run16.bind (run row36647Orientation.signs 8 0x823121a03280816031606320821080a9a098a9869086806563849854)) = box36647_12_gram271_run24 := by decide +kernel

private def box36647_12_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram271_run24.bind (run row36647Orientation.signs 6 0x823121a03280816031606320))).map Grid.toRows)
private def box36647_12_gram271_run32 : Option (Grid 11) := box36647_12_gram271_run32Rows.map Grid.ofRows
private theorem box36647_12_gram271_run32_eq : (box36647_12_gram271_run24.bind (run row36647Orientation.signs 6 0x823121a03280816031606320)) = box36647_12_gram271_run32 := by decide +kernel

private theorem box36647_12_gram271_run : box36647_12_gram270_left.bind (run row36647Orientation.signs 38 0x823121a03280816031606320821080a9a098a9869086806563849854815421549054a06260524052904195865086865482546052405285a65086865485a6865485a6865485a6426586946194) = box36647_12_gram271_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x823121a03280816031606320821080a9a098a9869086806563849854815421549054a06260524052904195865086865482546052405285a65086865485a6865485a6865485a6426586946194 box36647_12_gram271_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x823121a03280816031606320821080a9a098a9869086806563849854815421549054a06260524052904195865086865482546052405285a650868654 box36647_12_gram271_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x823121a03280816031606320821080a9a098a9869086806563849854815421549054a0626052405290419586 box36647_12_gram271_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x823121a03280816031606320821080a9a098a9869086806563849854 box36647_12_gram271_run24_eq (box36647_12_gram271_run32_eq))))

def box36647_12_gram271 : Tree 11 := .close 38 0x823121a03280816031606320821080a9a098a9869086806563849854815421549054a06260524052904195865086865482546052405285a65086865485a6865485a6865485a6426586946194
private theorem box36647_12_gram271_checked : box36647_12_gram271.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram270_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram271_run (by decide +kernel)

private def box36647_12_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram270_right.bind (run row36647Orientation.signs 8 0x85738753536263a132a1a3818751854187608160316063208096768598548654815470626052904185a650868654605285a6508686546052405285a650868654605285a650868654605285a65086865485a6865485a68194638486549154715485a642656194956485648654))).map Grid.toRows)
private def box36647_12_gram272_run0 : Option (Grid 11) := box36647_12_gram272_run0Rows.map Grid.ofRows
private theorem box36647_12_gram272_run0_eq : (box36647_12_gram270_right.bind (run row36647Orientation.signs 8 0x85738753536263a132a1a3818751854187608160316063208096768598548654815470626052904185a650868654605285a6508686546052405285a650868654605285a650868654605285a65086865485a6865485a68194638486549154715485a642656194956485648654)) = box36647_12_gram272_run0 := by decide +kernel

private def box36647_12_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram272_run0.bind (run row36647Orientation.signs 8 0x85738753536263a132a1a3818751854187608160316063208096768598548654815470626052904185a650868654605285a6508686546052405285a650868654605285a650868654605285a65086865485a6865485a6819463848654))).map Grid.toRows)
private def box36647_12_gram272_run8 : Option (Grid 11) := box36647_12_gram272_run8Rows.map Grid.ofRows
private theorem box36647_12_gram272_run8_eq : (box36647_12_gram272_run0.bind (run row36647Orientation.signs 8 0x85738753536263a132a1a3818751854187608160316063208096768598548654815470626052904185a650868654605285a6508686546052405285a650868654605285a650868654605285a65086865485a6865485a6819463848654)) = box36647_12_gram272_run8 := by decide +kernel

private def box36647_12_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram272_run8.bind (run row36647Orientation.signs 8 0x85738753536263a132a1a3818751854187608160316063208096768598548654815470626052904185a650868654605285a6508686546052405285a650868654605285a650868654605285a6))).map Grid.toRows)
private def box36647_12_gram272_run16 : Option (Grid 11) := box36647_12_gram272_run16Rows.map Grid.ofRows
private theorem box36647_12_gram272_run16_eq : (box36647_12_gram272_run8.bind (run row36647Orientation.signs 8 0x85738753536263a132a1a3818751854187608160316063208096768598548654815470626052904185a650868654605285a6508686546052405285a650868654605285a650868654605285a6)) = box36647_12_gram272_run16 := by decide +kernel

private def box36647_12_gram272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram272_run16.bind (run row36647Orientation.signs 8 0x85738753536263a132a1a3818751854187608160316063208096768598548654815470626052904185a650868654605285a6508686546052405285a6))).map Grid.toRows)
private def box36647_12_gram272_run24 : Option (Grid 11) := box36647_12_gram272_run24Rows.map Grid.ofRows
private theorem box36647_12_gram272_run24_eq : (box36647_12_gram272_run16.bind (run row36647Orientation.signs 8 0x85738753536263a132a1a3818751854187608160316063208096768598548654815470626052904185a650868654605285a6508686546052405285a6)) = box36647_12_gram272_run24 := by decide +kernel

private def box36647_12_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram272_run24.bind (run row36647Orientation.signs 8 0x85738753536263a132a1a3818751854187608160316063208096768598548654815470626052904185a65086))).map Grid.toRows)
private def box36647_12_gram272_run32 : Option (Grid 11) := box36647_12_gram272_run32Rows.map Grid.ofRows
private theorem box36647_12_gram272_run32_eq : (box36647_12_gram272_run24.bind (run row36647Orientation.signs 8 0x85738753536263a132a1a3818751854187608160316063208096768598548654815470626052904185a65086)) = box36647_12_gram272_run32 := by decide +kernel

private def box36647_12_gram272_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram272_run32.bind (run row36647Orientation.signs 8 0x85738753536263a132a1a38187518541876081603160632080967685))).map Grid.toRows)
private def box36647_12_gram272_run40 : Option (Grid 11) := box36647_12_gram272_run40Rows.map Grid.ofRows
private theorem box36647_12_gram272_run40_eq : (box36647_12_gram272_run32.bind (run row36647Orientation.signs 8 0x85738753536263a132a1a38187518541876081603160632080967685)) = box36647_12_gram272_run40 := by decide +kernel

private def box36647_12_gram272_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram272_run40.bind (run row36647Orientation.signs 6 0x85738753536263a132a1a381))).map Grid.toRows)
private def box36647_12_gram272_run48 : Option (Grid 11) := box36647_12_gram272_run48Rows.map Grid.ofRows
private theorem box36647_12_gram272_run48_eq : (box36647_12_gram272_run40.bind (run row36647Orientation.signs 6 0x85738753536263a132a1a381)) = box36647_12_gram272_run48 := by decide +kernel

private theorem box36647_12_gram272_run : box36647_12_gram270_right.bind (run row36647Orientation.signs 54 0x85738753536263a132a1a3818751854187608160316063208096768598548654815470626052904185a650868654605285a6508686546052405285a650868654605285a650868654605285a65086865485a6865485a68194638486549154715485a642656194956485648654) = box36647_12_gram272_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x85738753536263a132a1a3818751854187608160316063208096768598548654815470626052904185a650868654605285a6508686546052405285a650868654605285a650868654605285a65086865485a6865485a68194638486549154715485a642656194956485648654 box36647_12_gram272_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x85738753536263a132a1a3818751854187608160316063208096768598548654815470626052904185a650868654605285a6508686546052405285a650868654605285a650868654605285a65086865485a6865485a6819463848654 box36647_12_gram272_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x85738753536263a132a1a3818751854187608160316063208096768598548654815470626052904185a650868654605285a6508686546052405285a650868654605285a650868654605285a6 box36647_12_gram272_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x85738753536263a132a1a3818751854187608160316063208096768598548654815470626052904185a650868654605285a6508686546052405285a6 box36647_12_gram272_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x85738753536263a132a1a3818751854187608160316063208096768598548654815470626052904185a65086 box36647_12_gram272_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x85738753536263a132a1a38187518541876081603160632080967685 box36647_12_gram272_run40_eq (box36647_12_gram272_run48_eq))))))

def box36647_12_gram272 : Tree 11 := .close 54 0x85738753536263a132a1a3818751854187608160316063208096768598548654815470626052904185a650868654605285a6508686546052405285a650868654605285a650868654605285a65086865485a6865485a68194638486549154715485a642656194956485648654
private theorem box36647_12_gram272_checked : box36647_12_gram272.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram270_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram272_run (by decide +kernel)

def box36647_12_gram270 : Tree 11 := .split 17 0x85a6865485a6865485a6865485a6865485a6865485a686a4915443a8a46560525041 4 6 (-187378836967209) box36647_12_gram271 box36647_12_gram272
private theorem box36647_12_gram270_checked : box36647_12_gram270.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram269_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram270_run box36647_12_gram270_left_eq box36647_12_gram270_right_eq box36647_12_gram271_checked box36647_12_gram272_checked

private def box36647_12_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram269_right.bind (run row36647Orientation.signs 3 0x915495644051))).map Grid.toRows)
private def box36647_12_gram273_run0 : Option (Grid 11) := box36647_12_gram273_run0Rows.map Grid.ofRows
private theorem box36647_12_gram273_run0_eq : (box36647_12_gram269_right.bind (run row36647Orientation.signs 3 0x915495644051)) = box36647_12_gram273_run0 := by decide +kernel

private theorem box36647_12_gram273_run : box36647_12_gram269_right.bind (run row36647Orientation.signs 3 0x915495644051) = box36647_12_gram273_run0 :=
  box36647_12_gram273_run0_eq

private def box36647_12_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram273_run0 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram273_left : Option (Grid 11) := box36647_12_gram273_leftRows.map Grid.ofRows
private theorem box36647_12_gram273_left_eq : splitChild? row36647Orientation.signs box36647_12_gram273_run0 0 0 4 6 (-187378836967209) false = box36647_12_gram273_left := by decide +kernel

private def box36647_12_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram273_run0 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram273_right : Option (Grid 11) := box36647_12_gram273_rightRows.map Grid.ofRows
private theorem box36647_12_gram273_right_eq : splitChild? row36647Orientation.signs box36647_12_gram273_run0 0 0 4 6 (-187378836967209) true = box36647_12_gram273_right := by decide +kernel

private def box36647_12_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram273_left.bind (run row36647Orientation.signs 8 0x985485a621a66194a9649154a46586949564))).map Grid.toRows)
private def box36647_12_gram274_run0 : Option (Grid 11) := box36647_12_gram274_run0Rows.map Grid.ofRows
private theorem box36647_12_gram274_run0_eq : (box36647_12_gram273_left.bind (run row36647Orientation.signs 8 0x985485a621a66194a9649154a46586949564)) = box36647_12_gram274_run0 := by decide +kernel

private def box36647_12_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram274_run0.bind (run row36647Orientation.signs 1 0x9854))).map Grid.toRows)
private def box36647_12_gram274_run8 : Option (Grid 11) := box36647_12_gram274_run8Rows.map Grid.ofRows
private theorem box36647_12_gram274_run8_eq : (box36647_12_gram274_run0.bind (run row36647Orientation.signs 1 0x9854)) = box36647_12_gram274_run8 := by decide +kernel

private theorem box36647_12_gram274_run : box36647_12_gram273_left.bind (run row36647Orientation.signs 9 0x985485a621a66194a9649154a46586949564) = box36647_12_gram274_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x985485a621a66194a9649154a46586949564 box36647_12_gram274_run0_eq (box36647_12_gram274_run8_eq)

private def box36647_12_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram274_run8 0 0 5 6 (137670265682877) false).map Grid.toRows)
private def box36647_12_gram274_left : Option (Grid 11) := box36647_12_gram274_leftRows.map Grid.ofRows
private theorem box36647_12_gram274_left_eq : splitChild? row36647Orientation.signs box36647_12_gram274_run8 0 0 5 6 (137670265682877) false = box36647_12_gram274_left := by decide +kernel

private def box36647_12_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram274_run8 0 0 5 6 (137670265682877) true).map Grid.toRows)
private def box36647_12_gram274_right : Option (Grid 11) := box36647_12_gram274_rightRows.map Grid.ofRows
private theorem box36647_12_gram274_right_eq : splitChild? row36647Orientation.signs box36647_12_gram274_run8 0 0 5 6 (137670265682877) true = box36647_12_gram274_right := by decide +kernel

private def box36647_12_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram274_left.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a165a065806561949184a084508498548654905480546052504290a1408150614051a02150218120821085a682a6a1658165806586546154215460525061904185a6216581946194865491546152a052506185a6a2654265216595648654))).map Grid.toRows)
private def box36647_12_gram275_run0 : Option (Grid 11) := box36647_12_gram275_run0Rows.map Grid.ofRows
private theorem box36647_12_gram275_run0_eq : (box36647_12_gram274_left.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a165a065806561949184a084508498548654905480546052504290a1408150614051a02150218120821085a682a6a1658165806586546154215460525061904185a6216581946194865491546152a052506185a6a2654265216595648654)) = box36647_12_gram275_run0 := by decide +kernel

private def box36647_12_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram275_run0.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a165a065806561949184a084508498548654905480546052504290a1408150614051a02150218120821085a682a6a1658165806586546154215460525061904185a6216581946194865491546152))).map Grid.toRows)
private def box36647_12_gram275_run8 : Option (Grid 11) := box36647_12_gram275_run8Rows.map Grid.ofRows
private theorem box36647_12_gram275_run8_eq : (box36647_12_gram275_run0.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a165a065806561949184a084508498548654905480546052504290a1408150614051a02150218120821085a682a6a1658165806586546154215460525061904185a6216581946194865491546152)) = box36647_12_gram275_run8 := by decide +kernel

private def box36647_12_gram275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram275_run8.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a165a065806561949184a084508498548654905480546052504290a1408150614051a02150218120821085a682a6a1658165806586546154215460525061))).map Grid.toRows)
private def box36647_12_gram275_run16 : Option (Grid 11) := box36647_12_gram275_run16Rows.map Grid.ofRows
private theorem box36647_12_gram275_run16_eq : (box36647_12_gram275_run8.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a165a065806561949184a084508498548654905480546052504290a1408150614051a02150218120821085a682a6a1658165806586546154215460525061)) = box36647_12_gram275_run16 := by decide +kernel

private def box36647_12_gram275_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram275_run16.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a165a065806561949184a084508498548654905480546052504290a1408150614051a02150218120821085a682a6))).map Grid.toRows)
private def box36647_12_gram275_run24 : Option (Grid 11) := box36647_12_gram275_run24Rows.map Grid.ofRows
private theorem box36647_12_gram275_run24_eq : (box36647_12_gram275_run16.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a165a065806561949184a084508498548654905480546052504290a1408150614051a02150218120821085a682a6)) = box36647_12_gram275_run24 := by decide +kernel

private def box36647_12_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram275_run24.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a165a065806561949184a084508498548654905480546052504290a14081))).map Grid.toRows)
private def box36647_12_gram275_run32 : Option (Grid 11) := box36647_12_gram275_run32Rows.map Grid.ofRows
private theorem box36647_12_gram275_run32_eq : (box36647_12_gram275_run24.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a165a065806561949184a084508498548654905480546052504290a14081)) = box36647_12_gram275_run32 := by decide +kernel

private def box36647_12_gram275_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram275_run32.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a165a065806561949184a0845084))).map Grid.toRows)
private def box36647_12_gram275_run40 : Option (Grid 11) := box36647_12_gram275_run40Rows.map Grid.ofRows
private theorem box36647_12_gram275_run40_eq : (box36647_12_gram275_run32.bind (run row36647Orientation.signs 8 0x21a02180a120a210a098a9869085a165a065806561949184a0845084)) = box36647_12_gram275_run40 := by decide +kernel

private def box36647_12_gram275_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram275_run40.bind (run row36647Orientation.signs 6 0x21a02180a120a210a098a986))).map Grid.toRows)
private def box36647_12_gram275_run48 : Option (Grid 11) := box36647_12_gram275_run48Rows.map Grid.ofRows
private theorem box36647_12_gram275_run48_eq : (box36647_12_gram275_run40.bind (run row36647Orientation.signs 6 0x21a02180a120a210a098a986)) = box36647_12_gram275_run48 := by decide +kernel

private theorem box36647_12_gram275_run : box36647_12_gram274_left.bind (run row36647Orientation.signs 54 0x21a02180a120a210a098a9869085a165a065806561949184a084508498548654905480546052504290a1408150614051a02150218120821085a682a6a1658165806586546154215460525061904185a6216581946194865491546152a052506185a6a2654265216595648654) = box36647_12_gram275_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x21a02180a120a210a098a9869085a165a065806561949184a084508498548654905480546052504290a1408150614051a02150218120821085a682a6a1658165806586546154215460525061904185a6216581946194865491546152a052506185a6a2654265216595648654 box36647_12_gram275_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x21a02180a120a210a098a9869085a165a065806561949184a084508498548654905480546052504290a1408150614051a02150218120821085a682a6a1658165806586546154215460525061904185a6216581946194865491546152 box36647_12_gram275_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x21a02180a120a210a098a9869085a165a065806561949184a084508498548654905480546052504290a1408150614051a02150218120821085a682a6a1658165806586546154215460525061 box36647_12_gram275_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x21a02180a120a210a098a9869085a165a065806561949184a084508498548654905480546052504290a1408150614051a02150218120821085a682a6 box36647_12_gram275_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x21a02180a120a210a098a9869085a165a065806561949184a084508498548654905480546052504290a14081 box36647_12_gram275_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x21a02180a120a210a098a9869085a165a065806561949184a0845084 box36647_12_gram275_run40_eq (box36647_12_gram275_run48_eq))))))

def box36647_12_gram275 : Tree 11 := .close 54 0x21a02180a120a210a098a9869085a165a065806561949184a084508498548654905480546052504290a1408150614051a02150218120821085a682a6a1658165806586546154215460525061904185a6216581946194865491546152a052506185a6a2654265216595648654
private theorem box36647_12_gram275_checked : box36647_12_gram275.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram274_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram275_run (by decide +kernel)

private def box36647_12_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram274_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6605250618654615285a62165619486549154867282a985a69276a265426595645062))).map Grid.toRows)
private def box36647_12_gram276_run0 : Option (Grid 11) := box36647_12_gram276_run0Rows.map Grid.ofRows
private theorem box36647_12_gram276_run0_eq : (box36647_12_gram274_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6605250618654615285a62165619486549154867282a985a69276a265426595645062)) = box36647_12_gram276_run0 := by decide +kernel

private def box36647_12_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram276_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6605250618654615285a62165619486549154))).map Grid.toRows)
private def box36647_12_gram276_run8 : Option (Grid 11) := box36647_12_gram276_run8Rows.map Grid.ofRows
private theorem box36647_12_gram276_run8_eq : (box36647_12_gram276_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6605250618654615285a62165619486549154)) = box36647_12_gram276_run8 := by decide +kernel

private def box36647_12_gram276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram276_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a66052))).map Grid.toRows)
private def box36647_12_gram276_run16 : Option (Grid 11) := box36647_12_gram276_run16Rows.map Grid.ofRows
private theorem box36647_12_gram276_run16_eq : (box36647_12_gram276_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a66052)) = box36647_12_gram276_run16 := by decide +kernel

private def box36647_12_gram276_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram276_run16.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_12_gram276_run24 : Option (Grid 11) := box36647_12_gram276_run24Rows.map Grid.ofRows
private theorem box36647_12_gram276_run24_eq : (box36647_12_gram276_run16.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_12_gram276_run24 := by decide +kernel

private theorem box36647_12_gram276_run : box36647_12_gram274_right.bind (run row36647Orientation.signs 26 0x85a6865485a6865485a6865485a6865485a6605250618654615285a62165619486549154867282a985a69276a265426595645062) = box36647_12_gram276_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x85a6865485a6865485a6865485a6865485a6605250618654615285a62165619486549154867282a985a69276a265426595645062 box36647_12_gram276_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x85a6865485a6865485a6865485a6865485a6605250618654615285a62165619486549154 box36647_12_gram276_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6865485a6865485a6865485a66052 box36647_12_gram276_run16_eq (box36647_12_gram276_run24_eq)))

private def box36647_12_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram276_run24 0 0 4 5 (19612408882593) false).map Grid.toRows)
private def box36647_12_gram276_left : Option (Grid 11) := box36647_12_gram276_leftRows.map Grid.ofRows
private theorem box36647_12_gram276_left_eq : splitChild? row36647Orientation.signs box36647_12_gram276_run24 0 0 4 5 (19612408882593) false = box36647_12_gram276_left := by decide +kernel

private def box36647_12_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram276_run24 0 0 4 5 (19612408882593) true).map Grid.toRows)
private def box36647_12_gram276_right : Option (Grid 11) := box36647_12_gram276_rightRows.map Grid.ofRows
private theorem box36647_12_gram276_right_eq : splitChild? row36647Orientation.signs box36647_12_gram276_run24 0 0 4 5 (19612408882593) true = box36647_12_gram276_right := by decide +kernel

private def box36647_12_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram276_left.bind (run row36647Orientation.signs 8 0x504240818120821081a6508680658654825481546052506185a642656194865491546154))).map Grid.toRows)
private def box36647_12_gram277_run0 : Option (Grid 11) := box36647_12_gram277_run0Rows.map Grid.ofRows
private theorem box36647_12_gram277_run0_eq : (box36647_12_gram276_left.bind (run row36647Orientation.signs 8 0x504240818120821081a6508680658654825481546052506185a642656194865491546154)) = box36647_12_gram277_run0 := by decide +kernel

private def box36647_12_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram277_run0.bind (run row36647Orientation.signs 8 0x504240818120821081a650868065865482548154))).map Grid.toRows)
private def box36647_12_gram277_run8 : Option (Grid 11) := box36647_12_gram277_run8Rows.map Grid.ofRows
private theorem box36647_12_gram277_run8_eq : (box36647_12_gram277_run0.bind (run row36647Orientation.signs 8 0x504240818120821081a650868065865482548154)) = box36647_12_gram277_run8 := by decide +kernel

private def box36647_12_gram277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram277_run8.bind (run row36647Orientation.signs 2 0x50424081))).map Grid.toRows)
private def box36647_12_gram277_run16 : Option (Grid 11) := box36647_12_gram277_run16Rows.map Grid.ofRows
private theorem box36647_12_gram277_run16_eq : (box36647_12_gram277_run8.bind (run row36647Orientation.signs 2 0x50424081)) = box36647_12_gram277_run16 := by decide +kernel

private theorem box36647_12_gram277_run : box36647_12_gram276_left.bind (run row36647Orientation.signs 18 0x504240818120821081a6508680658654825481546052506185a642656194865491546154) = box36647_12_gram277_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x504240818120821081a6508680658654825481546052506185a642656194865491546154 box36647_12_gram277_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x504240818120821081a650868065865482548154 box36647_12_gram277_run8_eq (box36647_12_gram277_run16_eq))

def box36647_12_gram277 : Tree 11 := .close 18 0x504240818120821081a6508680658654825481546052506185a642656194865491546154
private theorem box36647_12_gram277_checked : box36647_12_gram277.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram276_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram277_run (by decide +kernel)

private def box36647_12_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram276_right.bind (run row36647Orientation.signs 8 0x605460525042408181208065508482546052408180615061405150218120821085a681a642658065865482548154615421544251))).map Grid.toRows)
private def box36647_12_gram278_run0 : Option (Grid 11) := box36647_12_gram278_run0Rows.map Grid.ofRows
private theorem box36647_12_gram278_run0_eq : (box36647_12_gram276_right.bind (run row36647Orientation.signs 8 0x605460525042408181208065508482546052408180615061405150218120821085a681a642658065865482548154615421544251)) = box36647_12_gram278_run0 := by decide +kernel

private def box36647_12_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram278_run0.bind (run row36647Orientation.signs 8 0x605460525042408181208065508482546052408180615061405150218120821085a681a6))).map Grid.toRows)
private def box36647_12_gram278_run8 : Option (Grid 11) := box36647_12_gram278_run8Rows.map Grid.ofRows
private theorem box36647_12_gram278_run8_eq : (box36647_12_gram278_run0.bind (run row36647Orientation.signs 8 0x605460525042408181208065508482546052408180615061405150218120821085a681a6)) = box36647_12_gram278_run8 := by decide +kernel

private def box36647_12_gram278_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram278_run8.bind (run row36647Orientation.signs 8 0x6054605250424081812080655084825460524081))).map Grid.toRows)
private def box36647_12_gram278_run16 : Option (Grid 11) := box36647_12_gram278_run16Rows.map Grid.ofRows
private theorem box36647_12_gram278_run16_eq : (box36647_12_gram278_run8.bind (run row36647Orientation.signs 8 0x6054605250424081812080655084825460524081)) = box36647_12_gram278_run16 := by decide +kernel

private def box36647_12_gram278_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram278_run16.bind (run row36647Orientation.signs 2 0x60546052))).map Grid.toRows)
private def box36647_12_gram278_run24 : Option (Grid 11) := box36647_12_gram278_run24Rows.map Grid.ofRows
private theorem box36647_12_gram278_run24_eq : (box36647_12_gram278_run16.bind (run row36647Orientation.signs 2 0x60546052)) = box36647_12_gram278_run24 := by decide +kernel

private theorem box36647_12_gram278_run : box36647_12_gram276_right.bind (run row36647Orientation.signs 26 0x605460525042408181208065508482546052408180615061405150218120821085a681a642658065865482548154615421544251) = box36647_12_gram278_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x605460525042408181208065508482546052408180615061405150218120821085a681a642658065865482548154615421544251 box36647_12_gram278_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x605460525042408181208065508482546052408180615061405150218120821085a681a6 box36647_12_gram278_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x6054605250424081812080655084825460524081 box36647_12_gram278_run16_eq (box36647_12_gram278_run24_eq)))

def box36647_12_gram278 : Tree 11 := .close 26 0x605460525042408181208065508482546052408180615061405150218120821085a681a642658065865482548154615421544251
private theorem box36647_12_gram278_checked : box36647_12_gram278.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram276_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram278_run (by decide +kernel)

def box36647_12_gram276 : Tree 11 := .split 26 0x85a6865485a6865485a6865485a6865485a6605250618654615285a62165619486549154867282a985a69276a265426595645062 4 5 (19612408882593) box36647_12_gram277 box36647_12_gram278
private theorem box36647_12_gram276_checked : box36647_12_gram276.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram274_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram276_run box36647_12_gram276_left_eq box36647_12_gram276_right_eq box36647_12_gram277_checked box36647_12_gram278_checked

def box36647_12_gram274 : Tree 11 := .split 9 0x985485a621a66194a9649154a46586949564 5 6 (137670265682877) box36647_12_gram275 box36647_12_gram276
private theorem box36647_12_gram274_checked : box36647_12_gram274.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram273_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram274_run box36647_12_gram274_left_eq box36647_12_gram274_right_eq box36647_12_gram275_checked box36647_12_gram276_checked

private def box36647_12_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram273_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654425185a6216586a461949154615221a6a46561949564))).map Grid.toRows)
private def box36647_12_gram279_run0 : Option (Grid 11) := box36647_12_gram279_run0Rows.map Grid.ofRows
private theorem box36647_12_gram279_run0_eq : (box36647_12_gram273_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654425185a6216586a461949154615221a6a46561949564)) = box36647_12_gram279_run0 := by decide +kernel

private def box36647_12_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram279_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654425185a62165))).map Grid.toRows)
private def box36647_12_gram279_run8 : Option (Grid 11) := box36647_12_gram279_run8Rows.map Grid.ofRows
private theorem box36647_12_gram279_run8_eq : (box36647_12_gram279_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654425185a62165)) = box36647_12_gram279_run8 := by decide +kernel

private def box36647_12_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram279_run8.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_12_gram279_run16 : Option (Grid 11) := box36647_12_gram279_run16Rows.map Grid.ofRows
private theorem box36647_12_gram279_run16_eq : (box36647_12_gram279_run8.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_12_gram279_run16 := by decide +kernel

private theorem box36647_12_gram279_run : box36647_12_gram273_right.bind (run row36647Orientation.signs 17 0x85a6865485a6865485a68654425185a6216586a461949154615221a6a46561949564) = box36647_12_gram279_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x85a6865485a6865485a68654425185a6216586a461949154615221a6a46561949564 box36647_12_gram279_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x85a6865485a6865485a68654425185a62165 box36647_12_gram279_run8_eq (box36647_12_gram279_run16_eq))

private def box36647_12_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram279_run16 0 0 5 6 (137670265682877) false).map Grid.toRows)
private def box36647_12_gram279_left : Option (Grid 11) := box36647_12_gram279_leftRows.map Grid.ofRows
private theorem box36647_12_gram279_left_eq : splitChild? row36647Orientation.signs box36647_12_gram279_run16 0 0 5 6 (137670265682877) false = box36647_12_gram279_left := by decide +kernel

private def box36647_12_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram279_run16 0 0 5 6 (137670265682877) true).map Grid.toRows)
private def box36647_12_gram279_right : Option (Grid 11) := box36647_12_gram279_rightRows.map Grid.ofRows
private theorem box36647_12_gram279_right_eq : splitChild? row36647Orientation.signs box36647_12_gram279_run16 0 0 5 6 (137670265682877) true = box36647_12_gram279_right := by decide +kernel

private def box36647_12_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram279_left.bind (run row36647Orientation.signs 8 0x40a84085a065a084508485425042408140518120821085a682a681a6806581948654915460525061502185a6a465a2654265a16521659564865461546152))).map Grid.toRows)
private def box36647_12_gram280_run0 : Option (Grid 11) := box36647_12_gram280_run0Rows.map Grid.ofRows
private theorem box36647_12_gram280_run0_eq : (box36647_12_gram279_left.bind (run row36647Orientation.signs 8 0x40a84085a065a084508485425042408140518120821085a682a681a6806581948654915460525061502185a6a465a2654265a16521659564865461546152)) = box36647_12_gram280_run0 := by decide +kernel

private def box36647_12_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram280_run0.bind (run row36647Orientation.signs 8 0x40a84085a065a084508485425042408140518120821085a682a681a6806581948654915460525061502185a6a465))).map Grid.toRows)
private def box36647_12_gram280_run8 : Option (Grid 11) := box36647_12_gram280_run8Rows.map Grid.ofRows
private theorem box36647_12_gram280_run8_eq : (box36647_12_gram280_run0.bind (run row36647Orientation.signs 8 0x40a84085a065a084508485425042408140518120821085a682a681a6806581948654915460525061502185a6a465)) = box36647_12_gram280_run8 := by decide +kernel

private def box36647_12_gram280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram280_run8.bind (run row36647Orientation.signs 8 0x40a84085a065a084508485425042408140518120821085a682a681a68065))).map Grid.toRows)
private def box36647_12_gram280_run16 : Option (Grid 11) := box36647_12_gram280_run16Rows.map Grid.ofRows
private theorem box36647_12_gram280_run16_eq : (box36647_12_gram280_run8.bind (run row36647Orientation.signs 8 0x40a84085a065a084508485425042408140518120821085a682a681a68065)) = box36647_12_gram280_run16 := by decide +kernel

private def box36647_12_gram280_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram280_run16.bind (run row36647Orientation.signs 7 0x40a84085a065a084508485425042))).map Grid.toRows)
private def box36647_12_gram280_run24 : Option (Grid 11) := box36647_12_gram280_run24Rows.map Grid.ofRows
private theorem box36647_12_gram280_run24_eq : (box36647_12_gram280_run16.bind (run row36647Orientation.signs 7 0x40a84085a065a084508485425042)) = box36647_12_gram280_run24 := by decide +kernel

private theorem box36647_12_gram280_run : box36647_12_gram279_left.bind (run row36647Orientation.signs 31 0x40a84085a065a084508485425042408140518120821085a682a681a6806581948654915460525061502185a6a465a2654265a16521659564865461546152) = box36647_12_gram280_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x40a84085a065a084508485425042408140518120821085a682a681a6806581948654915460525061502185a6a465a2654265a16521659564865461546152 box36647_12_gram280_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x40a84085a065a084508485425042408140518120821085a682a681a6806581948654915460525061502185a6a465 box36647_12_gram280_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x40a84085a065a084508485425042408140518120821085a682a681a68065 box36647_12_gram280_run16_eq (box36647_12_gram280_run24_eq)))

def box36647_12_gram280 : Tree 11 := .close 31 0x40a84085a065a084508485425042408140518120821085a682a681a6806581948654915460525061502185a6a465a2654265a16521659564865461546152
private theorem box36647_12_gram280_checked : box36647_12_gram280.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram279_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram280_run (by decide +kernel)

private def box36647_12_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram279_right.bind (run row36647Orientation.signs 8 0x40a84085a0658065a0845084805485425042408140518120821085a681a6a1658065865482546052506185a68654615461526052506185a62165619486549154615285a64265216595648654))).map Grid.toRows)
private def box36647_12_gram281_run0 : Option (Grid 11) := box36647_12_gram281_run0Rows.map Grid.ofRows
private theorem box36647_12_gram281_run0_eq : (box36647_12_gram279_right.bind (run row36647Orientation.signs 8 0x40a84085a0658065a0845084805485425042408140518120821085a681a6a1658065865482546052506185a68654615461526052506185a62165619486549154615285a64265216595648654)) = box36647_12_gram281_run0 := by decide +kernel

private def box36647_12_gram281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram281_run0.bind (run row36647Orientation.signs 8 0x40a84085a0658065a0845084805485425042408140518120821085a681a6a1658065865482546052506185a68654615461526052506185a621656194))).map Grid.toRows)
private def box36647_12_gram281_run8 : Option (Grid 11) := box36647_12_gram281_run8Rows.map Grid.ofRows
private theorem box36647_12_gram281_run8_eq : (box36647_12_gram281_run0.bind (run row36647Orientation.signs 8 0x40a84085a0658065a0845084805485425042408140518120821085a681a6a1658065865482546052506185a68654615461526052506185a621656194)) = box36647_12_gram281_run8 := by decide +kernel

private def box36647_12_gram281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram281_run8.bind (run row36647Orientation.signs 8 0x40a84085a0658065a0845084805485425042408140518120821085a681a6a1658065865482546052506185a6))).map Grid.toRows)
private def box36647_12_gram281_run16 : Option (Grid 11) := box36647_12_gram281_run16Rows.map Grid.ofRows
private theorem box36647_12_gram281_run16_eq : (box36647_12_gram281_run8.bind (run row36647Orientation.signs 8 0x40a84085a0658065a0845084805485425042408140518120821085a681a6a1658065865482546052506185a6)) = box36647_12_gram281_run16 := by decide +kernel

private def box36647_12_gram281_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram281_run16.bind (run row36647Orientation.signs 8 0x40a84085a0658065a0845084805485425042408140518120821085a6))).map Grid.toRows)
private def box36647_12_gram281_run24 : Option (Grid 11) := box36647_12_gram281_run24Rows.map Grid.ofRows
private theorem box36647_12_gram281_run24_eq : (box36647_12_gram281_run16.bind (run row36647Orientation.signs 8 0x40a84085a0658065a0845084805485425042408140518120821085a6)) = box36647_12_gram281_run24 := by decide +kernel

private def box36647_12_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram281_run24.bind (run row36647Orientation.signs 6 0x40a84085a0658065a0845084))).map Grid.toRows)
private def box36647_12_gram281_run32 : Option (Grid 11) := box36647_12_gram281_run32Rows.map Grid.ofRows
private theorem box36647_12_gram281_run32_eq : (box36647_12_gram281_run24.bind (run row36647Orientation.signs 6 0x40a84085a0658065a0845084)) = box36647_12_gram281_run32 := by decide +kernel

private theorem box36647_12_gram281_run : box36647_12_gram279_right.bind (run row36647Orientation.signs 38 0x40a84085a0658065a0845084805485425042408140518120821085a681a6a1658065865482546052506185a68654615461526052506185a62165619486549154615285a64265216595648654) = box36647_12_gram281_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x40a84085a0658065a0845084805485425042408140518120821085a681a6a1658065865482546052506185a68654615461526052506185a62165619486549154615285a64265216595648654 box36647_12_gram281_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x40a84085a0658065a0845084805485425042408140518120821085a681a6a1658065865482546052506185a68654615461526052506185a621656194 box36647_12_gram281_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x40a84085a0658065a0845084805485425042408140518120821085a681a6a1658065865482546052506185a6 box36647_12_gram281_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x40a84085a0658065a0845084805485425042408140518120821085a6 box36647_12_gram281_run24_eq (box36647_12_gram281_run32_eq))))

def box36647_12_gram281 : Tree 11 := .close 38 0x40a84085a0658065a0845084805485425042408140518120821085a681a6a1658065865482546052506185a68654615461526052506185a62165619486549154615285a64265216595648654
private theorem box36647_12_gram281_checked : box36647_12_gram281.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram279_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram281_run (by decide +kernel)

def box36647_12_gram279 : Tree 11 := .split 17 0x85a6865485a6865485a68654425185a6216586a461949154615221a6a46561949564 5 6 (137670265682877) box36647_12_gram280 box36647_12_gram281
private theorem box36647_12_gram279_checked : box36647_12_gram279.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram273_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram279_run box36647_12_gram279_left_eq box36647_12_gram279_right_eq box36647_12_gram280_checked box36647_12_gram281_checked

def box36647_12_gram273 : Tree 11 := .split 3 0x915495644051 4 6 (-187378836967209) box36647_12_gram274 box36647_12_gram279
private theorem box36647_12_gram273_checked : box36647_12_gram273.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram269_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram273_run box36647_12_gram273_left_eq box36647_12_gram273_right_eq box36647_12_gram274_checked box36647_12_gram279_checked

def box36647_12_gram269 : Tree 11 := .split 4 0x82a642a6a2655062 4 5 (13398837472052) box36647_12_gram270 box36647_12_gram273
private theorem box36647_12_gram269_checked : box36647_12_gram269.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram257_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram269_run box36647_12_gram269_left_eq box36647_12_gram269_right_eq box36647_12_gram270_checked box36647_12_gram273_checked

def box36647_12_gram257 : Tree 11 := .split 4 0x9864a49686946194 5 6 (125243122861795) box36647_12_gram258 box36647_12_gram269
theorem box36647_12_gram257_checked : box36647_12_gram257.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram256_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram257_run box36647_12_gram257_left_eq box36647_12_gram257_right_eq box36647_12_gram258_checked box36647_12_gram269_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
