module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13.Bounds

/-! # Gram checks for row 27768 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram22_right.bind (run row27768Orientation.signs 10 0x735473a27532a3214350a271a251405153105210))).map Grid.toRows)
private def box27768_13_gram34_run0 : Option (Grid 12) := box27768_13_gram34_run0Rows.map Grid.ofRows
private theorem box27768_13_gram34_run0_eq : (box27768_13_gram22_right.bind (run row27768Orientation.signs 10 0x735473a27532a3214350a271a251405153105210)) = box27768_13_gram34_run0 := by decide +kernel

private theorem box27768_13_gram34_run : box27768_13_gram22_right.bind (run row27768Orientation.signs 10 0x735473a27532a3214350a271a251405153105210) = box27768_13_gram34_run0 :=
  box27768_13_gram34_run0_eq

private def box27768_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram34_run0 0 0 1 2 (75629228445363) false).map Grid.toRows)
private def box27768_13_gram34_left : Option (Grid 12) := box27768_13_gram34_leftRows.map Grid.ofRows
private theorem box27768_13_gram34_left_eq : splitChild? row27768Orientation.signs box27768_13_gram34_run0 0 0 1 2 (75629228445363) false = box27768_13_gram34_left := by decide +kernel

private def box27768_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram34_run0 0 0 1 2 (75629228445363) true).map Grid.toRows)
private def box27768_13_gram34_right : Option (Grid 12) := box27768_13_gram34_rightRows.map Grid.ofRows
private theorem box27768_13_gram34_right_eq : splitChild? row27768Orientation.signs box27768_13_gram34_run0 0 0 1 2 (75629228445363) true = box27768_13_gram34_right := by decide +kernel

private def box27768_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram34_left.bind (run row27768Orientation.signs 7 0xa321a0216372a032a27173213210))).map Grid.toRows)
private def box27768_13_gram35_run0 : Option (Grid 12) := box27768_13_gram35_run0Rows.map Grid.ofRows
private theorem box27768_13_gram35_run0_eq : (box27768_13_gram34_left.bind (run row27768Orientation.signs 7 0xa321a0216372a032a27173213210)) = box27768_13_gram35_run0 := by decide +kernel

private theorem box27768_13_gram35_run : box27768_13_gram34_left.bind (run row27768Orientation.signs 7 0xa321a0216372a032a27173213210) = box27768_13_gram35_run0 :=
  box27768_13_gram35_run0_eq

private def box27768_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram35_run0 0 0 0 5 (109242110007976) false).map Grid.toRows)
private def box27768_13_gram35_left : Option (Grid 12) := box27768_13_gram35_leftRows.map Grid.ofRows
private theorem box27768_13_gram35_left_eq : splitChild? row27768Orientation.signs box27768_13_gram35_run0 0 0 0 5 (109242110007976) false = box27768_13_gram35_left := by decide +kernel

private def box27768_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram35_run0 0 0 0 5 (109242110007976) true).map Grid.toRows)
private def box27768_13_gram35_right : Option (Grid 12) := box27768_13_gram35_rightRows.map Grid.ofRows
private theorem box27768_13_gram35_right_eq : splitChild? row27768Orientation.signs box27768_13_gram35_run0 0 0 0 5 (109242110007976) true = box27768_13_gram35_right := by decide +kernel

private def box27768_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram35_left.bind (run row27768Orientation.signs 26 0x87a191549540905387a282a1a271915095408230715480a390539540b264a0549053a45261527642753240514231435053105210))).map Grid.toRows)
private def box27768_13_gram36_run0 : Option (Grid 12) := box27768_13_gram36_run0Rows.map Grid.ofRows
private theorem box27768_13_gram36_run0_eq : (box27768_13_gram35_left.bind (run row27768Orientation.signs 26 0x87a191549540905387a282a1a271915095408230715480a390539540b264a0549053a45261527642753240514231435053105210)) = box27768_13_gram36_run0 := by decide +kernel

private theorem box27768_13_gram36_run : box27768_13_gram35_left.bind (run row27768Orientation.signs 26 0x87a191549540905387a282a1a271915095408230715480a390539540b264a0549053a45261527642753240514231435053105210) = box27768_13_gram36_run0 :=
  box27768_13_gram36_run0_eq

private def box27768_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram36_run0 0 0 1 2 (67638072388190) false).map Grid.toRows)
private def box27768_13_gram36_left : Option (Grid 12) := box27768_13_gram36_leftRows.map Grid.ofRows
private theorem box27768_13_gram36_left_eq : splitChild? row27768Orientation.signs box27768_13_gram36_run0 0 0 1 2 (67638072388190) false = box27768_13_gram36_left := by decide +kernel

private def box27768_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram36_run0 0 0 1 2 (67638072388190) true).map Grid.toRows)
private def box27768_13_gram36_right : Option (Grid 12) := box27768_13_gram36_rightRows.map Grid.ofRows
private theorem box27768_13_gram36_right_eq : splitChild? row27768Orientation.signs box27768_13_gram36_run0 0 0 1 2 (67638072388190) true = box27768_13_gram36_right := by decide +kernel

private def box27768_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram36_left.bind (run row27768Orientation.signs 32 0xb3a8ba65b365b593b362b2818271a621a321954082b6b193819386739053b362b16298327632a271b264715463526152753282a1a2714251923173216321532152103210))).map Grid.toRows)
private def box27768_13_gram37_run0 : Option (Grid 12) := box27768_13_gram37_run0Rows.map Grid.ofRows
private theorem box27768_13_gram37_run0_eq : (box27768_13_gram36_left.bind (run row27768Orientation.signs 32 0xb3a8ba65b365b593b362b2818271a621a321954082b6b193819386739053b362b16298327632a271b264715463526152753282a1a2714251923173216321532152103210)) = box27768_13_gram37_run0 := by decide +kernel

private def box27768_13_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram37_run0.bind (run row27768Orientation.signs 2 0xb3a8ba65))).map Grid.toRows)
private def box27768_13_gram37_run32 : Option (Grid 12) := box27768_13_gram37_run32Rows.map Grid.ofRows
private theorem box27768_13_gram37_run32_eq : (box27768_13_gram37_run0.bind (run row27768Orientation.signs 2 0xb3a8ba65)) = box27768_13_gram37_run32 := by decide +kernel

private theorem box27768_13_gram37_run : box27768_13_gram36_left.bind (run row27768Orientation.signs 34 0xb3a8ba65b365b593b362b2818271a621a321954082b6b193819386739053b362b16298327632a271b264715463526152753282a1a2714251923173216321532152103210) = box27768_13_gram37_run32 :=
  run_from_eq row27768Orientation.signs 32 2 0xb3a8ba65b365b593b362b2818271a621a321954082b6b193819386739053b362b16298327632a271b264715463526152753282a1a2714251923173216321532152103210 box27768_13_gram37_run0_eq (box27768_13_gram37_run32_eq)

def box27768_13_gram37 : Tree 12 := .close 34 0xb3a8ba65b365b593b362b2818271a621a321954082b6b193819386739053b362b16298327632a271b264715463526152753282a1a2714251923173216321532152103210
private theorem box27768_13_gram37_checked : box27768_13_gram37.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box27768_13_gram37_run (by decide +kernel)

private def box27768_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram36_right.bind (run row27768Orientation.signs 32 0x863282a1a271826186b963b996b898b696b4b364715481938673b362b3429832753287a18271762173216321b4909650645043509540b264b0647154819392539053b492b06263526152605260429832753282a1a271425173215321925052103210))).map Grid.toRows)
private def box27768_13_gram38_run0 : Option (Grid 12) := box27768_13_gram38_run0Rows.map Grid.ofRows
private theorem box27768_13_gram38_run0_eq : (box27768_13_gram36_right.bind (run row27768Orientation.signs 32 0x863282a1a271826186b963b996b898b696b4b364715481938673b362b3429832753287a18271762173216321b4909650645043509540b264b0647154819392539053b492b06263526152605260429832753282a1a271425173215321925052103210)) = box27768_13_gram38_run0 := by decide +kernel

private def box27768_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram38_run0.bind (run row27768Orientation.signs 17 0x863282a1a271826186b963b996b898b696b4b364715481938673b362b34298327532))).map Grid.toRows)
private def box27768_13_gram38_run32 : Option (Grid 12) := box27768_13_gram38_run32Rows.map Grid.ofRows
private theorem box27768_13_gram38_run32_eq : (box27768_13_gram38_run0.bind (run row27768Orientation.signs 17 0x863282a1a271826186b963b996b898b696b4b364715481938673b362b34298327532)) = box27768_13_gram38_run32 := by decide +kernel

private theorem box27768_13_gram38_run : box27768_13_gram36_right.bind (run row27768Orientation.signs 49 0x863282a1a271826186b963b996b898b696b4b364715481938673b362b3429832753287a18271762173216321b4909650645043509540b264b0647154819392539053b492b06263526152605260429832753282a1a271425173215321925052103210) = box27768_13_gram38_run32 :=
  run_from_eq row27768Orientation.signs 32 17 0x863282a1a271826186b963b996b898b696b4b364715481938673b362b3429832753287a18271762173216321b4909650645043509540b264b0647154819392539053b492b06263526152605260429832753282a1a271425173215321925052103210 box27768_13_gram38_run0_eq (box27768_13_gram38_run32_eq)

def box27768_13_gram38 : Tree 12 := .close 49 0x863282a1a271826186b963b996b898b696b4b364715481938673b362b3429832753287a18271762173216321b4909650645043509540b264b0647154819392539053b492b06263526152605260429832753282a1a271425173215321925052103210
private theorem box27768_13_gram38_checked : box27768_13_gram38.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box27768_13_gram38_run (by decide +kernel)

def box27768_13_gram36 : Tree 12 := .split 26 0x87a191549540905387a282a1a271915095408230715480a390539540b264a0549053a45261527642753240514231435053105210 1 2 (67638072388190) box27768_13_gram37 box27768_13_gram38
private theorem box27768_13_gram36_checked : box27768_13_gram36.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box27768_13_gram36_run box27768_13_gram36_left_eq box27768_13_gram36_right_eq box27768_13_gram37_checked box27768_13_gram38_checked

private def box27768_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram35_right.bind (run row27768Orientation.signs 14 0x9540905387a1872182a19540823080a39053a0547642405191505310))).map Grid.toRows)
private def box27768_13_gram39_run0 : Option (Grid 12) := box27768_13_gram39_run0Rows.map Grid.ofRows
private theorem box27768_13_gram39_run0_eq : (box27768_13_gram35_right.bind (run row27768Orientation.signs 14 0x9540905387a1872182a19540823080a39053a0547642405191505310)) = box27768_13_gram39_run0 := by decide +kernel

private theorem box27768_13_gram39_run : box27768_13_gram35_right.bind (run row27768Orientation.signs 14 0x9540905387a1872182a19540823080a39053a0547642405191505310) = box27768_13_gram39_run0 :=
  box27768_13_gram39_run0_eq

private def box27768_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram39_run0 0 0 1 2 (67638072388190) false).map Grid.toRows)
private def box27768_13_gram39_left : Option (Grid 12) := box27768_13_gram39_leftRows.map Grid.ofRows
private theorem box27768_13_gram39_left_eq : splitChild? row27768Orientation.signs box27768_13_gram39_run0 0 0 1 2 (67638072388190) false = box27768_13_gram39_left := by decide +kernel

private def box27768_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram39_run0 0 0 1 2 (67638072388190) true).map Grid.toRows)
private def box27768_13_gram39_right : Option (Grid 12) := box27768_13_gram39_rightRows.map Grid.ofRows
private theorem box27768_13_gram39_right_eq : splitChild? row27768Orientation.signs box27768_13_gram39_run0 0 0 1 2 (67638072388190) true = box27768_13_gram39_right := by decide +kernel

private def box27768_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram39_left.bind (run row27768Orientation.signs 32 0xb286b26586b4b59386736453b562b362763284b187a182a1b281b490849086b963b996b8b3a898b682b6b17686a584a5ba6596b4b764b364b064b5938593b1938193b043b362983282a1b781b2818271a621a321b49086b9b3a898b682b6b17686a5b764b06471548593b1938193b083b3429832753287a1a2718271a621a32173218021b4909650964086b998b6b064915471549053b492b0629832753287a182a18671a27176217321632196506450435096409540b264715492539053a4526352615260526042753242517321532152103210))).map Grid.toRows)
private def box27768_13_gram40_run0 : Option (Grid 12) := box27768_13_gram40_run0Rows.map Grid.ofRows
private theorem box27768_13_gram40_run0_eq : (box27768_13_gram39_left.bind (run row27768Orientation.signs 32 0xb286b26586b4b59386736453b562b362763284b187a182a1b281b490849086b963b996b8b3a898b682b6b17686a584a5ba6596b4b764b364b064b5938593b1938193b043b362983282a1b781b2818271a621a321b49086b9b3a898b682b6b17686a5b764b06471548593b1938193b083b3429832753287a1a2718271a621a32173218021b4909650964086b998b6b064915471549053b492b0629832753287a182a18671a27176217321632196506450435096409540b264715492539053a4526352615260526042753242517321532152103210)) = box27768_13_gram40_run0 := by decide +kernel

private def box27768_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram40_run0.bind (run row27768Orientation.signs 32 0xb286b26586b4b59386736453b562b362763284b187a182a1b281b490849086b963b996b8b3a898b682b6b17686a584a5ba6596b4b764b364b064b5938593b1938193b043b362983282a1b781b2818271a621a321b49086b9b3a898b682b6b17686a5b764b06471548593b1938193b083b3429832753287a1a2718271a621a32173218021b4909650964086b998b6b06491547154))).map Grid.toRows)
private def box27768_13_gram40_run32 : Option (Grid 12) := box27768_13_gram40_run32Rows.map Grid.ofRows
private theorem box27768_13_gram40_run32_eq : (box27768_13_gram40_run0.bind (run row27768Orientation.signs 32 0xb286b26586b4b59386736453b562b362763284b187a182a1b281b490849086b963b996b8b3a898b682b6b17686a584a5ba6596b4b764b364b064b5938593b1938193b043b362983282a1b781b2818271a621a321b49086b9b3a898b682b6b17686a5b764b06471548593b1938193b083b3429832753287a1a2718271a621a32173218021b4909650964086b998b6b06491547154)) = box27768_13_gram40_run32 := by decide +kernel

private def box27768_13_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram40_run32.bind (run row27768Orientation.signs 32 0xb286b26586b4b59386736453b562b362763284b187a182a1b281b490849086b963b996b8b3a898b682b6b17686a584a5ba6596b4b764b364b064b5938593b1938193b043b362983282a1b781b2818271a621a321))).map Grid.toRows)
private def box27768_13_gram40_run64 : Option (Grid 12) := box27768_13_gram40_run64Rows.map Grid.ofRows
private theorem box27768_13_gram40_run64_eq : (box27768_13_gram40_run32.bind (run row27768Orientation.signs 32 0xb286b26586b4b59386736453b562b362763284b187a182a1b281b490849086b963b996b8b3a898b682b6b17686a584a5ba6596b4b764b364b064b5938593b1938193b043b362983282a1b781b2818271a621a321)) = box27768_13_gram40_run64 := by decide +kernel

private def box27768_13_gram40_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram40_run64.bind (run row27768Orientation.signs 10 0xb286b26586b4b59386736453b562b362763284b1))).map Grid.toRows)
private def box27768_13_gram40_run96 : Option (Grid 12) := box27768_13_gram40_run96Rows.map Grid.ofRows
private theorem box27768_13_gram40_run96_eq : (box27768_13_gram40_run64.bind (run row27768Orientation.signs 10 0xb286b26586b4b59386736453b562b362763284b1)) = box27768_13_gram40_run96 := by decide +kernel

private theorem box27768_13_gram40_run : box27768_13_gram39_left.bind (run row27768Orientation.signs 106 0xb286b26586b4b59386736453b562b362763284b187a182a1b281b490849086b963b996b8b3a898b682b6b17686a584a5ba6596b4b764b364b064b5938593b1938193b043b362983282a1b781b2818271a621a321b49086b9b3a898b682b6b17686a5b764b06471548593b1938193b083b3429832753287a1a2718271a621a32173218021b4909650964086b998b6b064915471549053b492b0629832753287a182a18671a27176217321632196506450435096409540b264715492539053a4526352615260526042753242517321532152103210) = box27768_13_gram40_run96 :=
  run_from_eq row27768Orientation.signs 32 74 0xb286b26586b4b59386736453b562b362763284b187a182a1b281b490849086b963b996b8b3a898b682b6b17686a584a5ba6596b4b764b364b064b5938593b1938193b043b362983282a1b781b2818271a621a321b49086b9b3a898b682b6b17686a5b764b06471548593b1938193b083b3429832753287a1a2718271a621a32173218021b4909650964086b998b6b064915471549053b492b0629832753287a182a18671a27176217321632196506450435096409540b264715492539053a4526352615260526042753242517321532152103210 box27768_13_gram40_run0_eq (run_from_eq row27768Orientation.signs 32 42 0xb286b26586b4b59386736453b562b362763284b187a182a1b281b490849086b963b996b8b3a898b682b6b17686a584a5ba6596b4b764b364b064b5938593b1938193b043b362983282a1b781b2818271a621a321b49086b9b3a898b682b6b17686a5b764b06471548593b1938193b083b3429832753287a1a2718271a621a32173218021b4909650964086b998b6b06491547154 box27768_13_gram40_run32_eq (run_from_eq row27768Orientation.signs 32 10 0xb286b26586b4b59386736453b562b362763284b187a182a1b281b490849086b963b996b8b3a898b682b6b17686a584a5ba6596b4b764b364b064b5938593b1938193b043b362983282a1b781b2818271a621a321 box27768_13_gram40_run64_eq (box27768_13_gram40_run96_eq)))

def box27768_13_gram40 : Tree 12 := .close 106 0xb286b26586b4b59386736453b562b362763284b187a182a1b281b490849086b963b996b8b3a898b682b6b17686a584a5ba6596b4b764b364b064b5938593b1938193b043b362983282a1b781b2818271a621a321b49086b9b3a898b682b6b17686a5b764b06471548593b1938193b083b3429832753287a1a2718271a621a32173218021b4909650964086b998b6b064915471549053b492b0629832753287a182a18671a27176217321632196506450435096409540b264715492539053a4526352615260526042753242517321532152103210
private theorem box27768_13_gram40_checked : box27768_13_gram40.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box27768_13_gram40_run (by decide +kernel)

private def box27768_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram39_right.bind (run row27768Orientation.signs 27 0x81628132826186b996b898b6983286b998b68273983287a182a18671a271762173219650964071549253615260527532732152103210))).map Grid.toRows)
private def box27768_13_gram41_run0 : Option (Grid 12) := box27768_13_gram41_run0Rows.map Grid.ofRows
private theorem box27768_13_gram41_run0_eq : (box27768_13_gram39_right.bind (run row27768Orientation.signs 27 0x81628132826186b996b898b6983286b998b68273983287a182a18671a271762173219650964071549253615260527532732152103210)) = box27768_13_gram41_run0 := by decide +kernel

private theorem box27768_13_gram41_run : box27768_13_gram39_right.bind (run row27768Orientation.signs 27 0x81628132826186b996b898b6983286b998b68273983287a182a18671a271762173219650964071549253615260527532732152103210) = box27768_13_gram41_run0 :=
  box27768_13_gram41_run0_eq

def box27768_13_gram41 : Tree 12 := .close 27 0x81628132826186b996b898b6983286b998b68273983287a182a18671a271762173219650964071549253615260527532732152103210
private theorem box27768_13_gram41_checked : box27768_13_gram41.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box27768_13_gram41_run (by decide +kernel)

def box27768_13_gram39 : Tree 12 := .split 14 0x9540905387a1872182a19540823080a39053a0547642405191505310 1 2 (67638072388190) box27768_13_gram40 box27768_13_gram41
private theorem box27768_13_gram39_checked : box27768_13_gram39.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box27768_13_gram39_run box27768_13_gram39_left_eq box27768_13_gram39_right_eq box27768_13_gram40_checked box27768_13_gram41_checked

def box27768_13_gram35 : Tree 12 := .split 7 0xa321a0216372a032a27173213210 0 5 (109242110007976) box27768_13_gram36 box27768_13_gram39
private theorem box27768_13_gram35_checked : box27768_13_gram35.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box27768_13_gram35_run box27768_13_gram35_left_eq box27768_13_gram35_right_eq box27768_13_gram36_checked box27768_13_gram39_checked

private def box27768_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram34_right.bind (run row27768Orientation.signs 4 0x4251632052103210))).map Grid.toRows)
private def box27768_13_gram42_run0 : Option (Grid 12) := box27768_13_gram42_run0Rows.map Grid.ofRows
private theorem box27768_13_gram42_run0_eq : (box27768_13_gram34_right.bind (run row27768Orientation.signs 4 0x4251632052103210)) = box27768_13_gram42_run0 := by decide +kernel

private theorem box27768_13_gram42_run : box27768_13_gram34_right.bind (run row27768Orientation.signs 4 0x4251632052103210) = box27768_13_gram42_run0 :=
  box27768_13_gram42_run0_eq

private def box27768_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram42_run0 0 0 0 5 (109242110007976) false).map Grid.toRows)
private def box27768_13_gram42_left : Option (Grid 12) := box27768_13_gram42_leftRows.map Grid.ofRows
private theorem box27768_13_gram42_left_eq : splitChild? row27768Orientation.signs box27768_13_gram42_run0 0 0 0 5 (109242110007976) false = box27768_13_gram42_left := by decide +kernel

private def box27768_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram42_run0 0 0 0 5 (109242110007976) true).map Grid.toRows)
private def box27768_13_gram42_right : Option (Grid 12) := box27768_13_gram42_rightRows.map Grid.ofRows
private theorem box27768_13_gram42_right_eq : splitChild? row27768Orientation.signs box27768_13_gram42_run0 0 0 0 5 (109242110007976) true = box27768_13_gram42_right := by decide +kernel

private def box27768_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram42_left.bind (run row27768Orientation.signs 32 0x536263b9b3a8ba65b36596b4b593954063b9b365b593a6539053b342a321b49063b9b296b06596b4b064b593b243b342a271b49096509540b296b065b0647154b5939053b34275327321b490965096409540b496b296b06471549253905375327321965096409540b4969053b0629650645063504350964095406340b264905360526042405142314350954053105210))).map Grid.toRows)
private def box27768_13_gram43_run0 : Option (Grid 12) := box27768_13_gram43_run0Rows.map Grid.ofRows
private theorem box27768_13_gram43_run0_eq : (box27768_13_gram42_left.bind (run row27768Orientation.signs 32 0x536263b9b3a8ba65b36596b4b593954063b9b365b593a6539053b342a321b49063b9b296b06596b4b064b593b243b342a271b49096509540b296b065b0647154b5939053b34275327321b490965096409540b496b296b06471549253905375327321965096409540b4969053b0629650645063504350964095406340b264905360526042405142314350954053105210)) = box27768_13_gram43_run0 := by decide +kernel

private def box27768_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram43_run0.bind (run row27768Orientation.signs 32 0x536263b9b3a8ba65b36596b4b593954063b9b365b593a6539053b342a321b49063b9b296b06596b4b064b593b243b342a271b49096509540b296b065b0647154b5939053b34275327321b49096509640))).map Grid.toRows)
private def box27768_13_gram43_run32 : Option (Grid 12) := box27768_13_gram43_run32Rows.map Grid.ofRows
private theorem box27768_13_gram43_run32_eq : (box27768_13_gram43_run0.bind (run row27768Orientation.signs 32 0x536263b9b3a8ba65b36596b4b593954063b9b365b593a6539053b342a321b49063b9b296b06596b4b064b593b243b342a271b49096509540b296b065b0647154b5939053b34275327321b49096509640)) = box27768_13_gram43_run32 := by decide +kernel

private def box27768_13_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram43_run32.bind (run row27768Orientation.signs 8 0x536263b9b3a8ba65b36596b4b5939540))).map Grid.toRows)
private def box27768_13_gram43_run64 : Option (Grid 12) := box27768_13_gram43_run64Rows.map Grid.ofRows
private theorem box27768_13_gram43_run64_eq : (box27768_13_gram43_run32.bind (run row27768Orientation.signs 8 0x536263b9b3a8ba65b36596b4b5939540)) = box27768_13_gram43_run64 := by decide +kernel

private theorem box27768_13_gram43_run : box27768_13_gram42_left.bind (run row27768Orientation.signs 72 0x536263b9b3a8ba65b36596b4b593954063b9b365b593a6539053b342a321b49063b9b296b06596b4b064b593b243b342a271b49096509540b296b065b0647154b5939053b34275327321b490965096409540b496b296b06471549253905375327321965096409540b4969053b0629650645063504350964095406340b264905360526042405142314350954053105210) = box27768_13_gram43_run64 :=
  run_from_eq row27768Orientation.signs 32 40 0x536263b9b3a8ba65b36596b4b593954063b9b365b593a6539053b342a321b49063b9b296b06596b4b064b593b243b342a271b49096509540b296b065b0647154b5939053b34275327321b490965096409540b496b296b06471549253905375327321965096409540b4969053b0629650645063504350964095406340b264905360526042405142314350954053105210 box27768_13_gram43_run0_eq (run_from_eq row27768Orientation.signs 32 8 0x536263b9b3a8ba65b36596b4b593954063b9b365b593a6539053b342a321b49063b9b296b06596b4b064b593b243b342a271b49096509540b296b065b0647154b5939053b34275327321b49096509640 box27768_13_gram43_run32_eq (box27768_13_gram43_run64_eq))

def box27768_13_gram43 : Tree 12 := .close 72 0x536263b9b3a8ba65b36596b4b593954063b9b365b593a6539053b342a321b49063b9b296b06596b4b064b593b243b342a271b49096509540b296b065b0647154b5939053b34275327321b490965096409540b496b296b06471549253905375327321965096409540b4969053b0629650645063504350964095406340b264905360526042405142314350954053105210
private theorem box27768_13_gram43_checked : box27768_13_gram43.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box27768_13_gram43_run (by decide +kernel)

private def box27768_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram42_right.bind (run row27768Orientation.signs 10 0x9053954090539540905395409053435040515310))).map Grid.toRows)
private def box27768_13_gram44_run0 : Option (Grid 12) := box27768_13_gram44_run0Rows.map Grid.ofRows
private theorem box27768_13_gram44_run0_eq : (box27768_13_gram42_right.bind (run row27768Orientation.signs 10 0x9053954090539540905395409053435040515310)) = box27768_13_gram44_run0 := by decide +kernel

private theorem box27768_13_gram44_run : box27768_13_gram42_right.bind (run row27768Orientation.signs 10 0x9053954090539540905395409053435040515310) = box27768_13_gram44_run0 :=
  box27768_13_gram44_run0_eq

private def box27768_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram44_run0 0 0 1 2 (83620384502535) false).map Grid.toRows)
private def box27768_13_gram44_left : Option (Grid 12) := box27768_13_gram44_leftRows.map Grid.ofRows
private theorem box27768_13_gram44_left_eq : splitChild? row27768Orientation.signs box27768_13_gram44_run0 0 0 1 2 (83620384502535) false = box27768_13_gram44_left := by decide +kernel

private def box27768_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram44_run0 0 0 1 2 (83620384502535) true).map Grid.toRows)
private def box27768_13_gram44_right : Option (Grid 12) := box27768_13_gram44_rightRows.map Grid.ofRows
private theorem box27768_13_gram44_right_eq : splitChild? row27768Orientation.signs box27768_13_gram44_run0 0 0 1 2 (83620384502535) true = box27768_13_gram44_right := by decide +kernel

private def box27768_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram44_left.bind (run row27768Orientation.signs 32 0x63b8b3a8b39898b6ba65b593a653b34298328621a321b49086b998b682b6b496b296b08386738273b0629832803287a182a1a271827176217321632196509640b264715492536152605276426042753242518231732152103210))).map Grid.toRows)
private def box27768_13_gram45_run0 : Option (Grid 12) := box27768_13_gram45_run0Rows.map Grid.ofRows
private theorem box27768_13_gram45_run0_eq : (box27768_13_gram44_left.bind (run row27768Orientation.signs 32 0x63b8b3a8b39898b6ba65b593a653b34298328621a321b49086b998b682b6b496b296b08386738273b0629832803287a182a1a271827176217321632196509640b264715492536152605276426042753242518231732152103210)) = box27768_13_gram45_run0 := by decide +kernel

private def box27768_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram45_run0.bind (run row27768Orientation.signs 13 0x63b8b3a8b39898b6ba65b593a653b34298328621a321b49086b9))).map Grid.toRows)
private def box27768_13_gram45_run32 : Option (Grid 12) := box27768_13_gram45_run32Rows.map Grid.ofRows
private theorem box27768_13_gram45_run32_eq : (box27768_13_gram45_run0.bind (run row27768Orientation.signs 13 0x63b8b3a8b39898b6ba65b593a653b34298328621a321b49086b9)) = box27768_13_gram45_run32 := by decide +kernel

private theorem box27768_13_gram45_run : box27768_13_gram44_left.bind (run row27768Orientation.signs 45 0x63b8b3a8b39898b6ba65b593a653b34298328621a321b49086b998b682b6b496b296b08386738273b0629832803287a182a1a271827176217321632196509640b264715492536152605276426042753242518231732152103210) = box27768_13_gram45_run32 :=
  run_from_eq row27768Orientation.signs 32 13 0x63b8b3a8b39898b6ba65b593a653b34298328621a321b49086b998b682b6b496b296b08386738273b0629832803287a182a1a271827176217321632196509640b264715492536152605276426042753242518231732152103210 box27768_13_gram45_run0_eq (box27768_13_gram45_run32_eq)

def box27768_13_gram45 : Tree 12 := .close 45 0x63b8b3a8b39898b6ba65b593a653b34298328621a321b49086b998b682b6b496b296b08386738273b0629832803287a182a1a271827176217321632196509640b264715492536152605276426042753242518231732152103210
private theorem box27768_13_gram45_checked : box27768_13_gram45.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box27768_13_gram45_run (by decide +kernel)

private def box27768_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram44_right.bind (run row27768Orientation.signs 32 0x52b6b593b283b34282618621b49086b998b682b6b496b296b0838273b0629832803287a1872186217321965064509640b26471549253615260526042753282a18271a25142518231732152103210))).map Grid.toRows)
private def box27768_13_gram46_run0 : Option (Grid 12) := box27768_13_gram46_run0Rows.map Grid.ofRows
private theorem box27768_13_gram46_run0_eq : (box27768_13_gram44_right.bind (run row27768Orientation.signs 32 0x52b6b593b283b34282618621b49086b998b682b6b496b296b0838273b0629832803287a1872186217321965064509640b26471549253615260526042753282a18271a25142518231732152103210)) = box27768_13_gram46_run0 := by decide +kernel

private def box27768_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram46_run0.bind (run row27768Orientation.signs 7 0x52b6b593b283b34282618621b490))).map Grid.toRows)
private def box27768_13_gram46_run32 : Option (Grid 12) := box27768_13_gram46_run32Rows.map Grid.ofRows
private theorem box27768_13_gram46_run32_eq : (box27768_13_gram46_run0.bind (run row27768Orientation.signs 7 0x52b6b593b283b34282618621b490)) = box27768_13_gram46_run32 := by decide +kernel

private theorem box27768_13_gram46_run : box27768_13_gram44_right.bind (run row27768Orientation.signs 39 0x52b6b593b283b34282618621b49086b998b682b6b496b296b0838273b0629832803287a1872186217321965064509640b26471549253615260526042753282a18271a25142518231732152103210) = box27768_13_gram46_run32 :=
  run_from_eq row27768Orientation.signs 32 7 0x52b6b593b283b34282618621b49086b998b682b6b496b296b0838273b0629832803287a1872186217321965064509640b26471549253615260526042753282a18271a25142518231732152103210 box27768_13_gram46_run0_eq (box27768_13_gram46_run32_eq)

def box27768_13_gram46 : Tree 12 := .close 39 0x52b6b593b283b34282618621b49086b998b682b6b496b296b0838273b0629832803287a1872186217321965064509640b26471549253615260526042753282a18271a25142518231732152103210
private theorem box27768_13_gram46_checked : box27768_13_gram46.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box27768_13_gram46_run (by decide +kernel)

def box27768_13_gram44 : Tree 12 := .split 10 0x9053954090539540905395409053435040515310 1 2 (83620384502535) box27768_13_gram45 box27768_13_gram46
private theorem box27768_13_gram44_checked : box27768_13_gram44.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box27768_13_gram44_run box27768_13_gram44_left_eq box27768_13_gram44_right_eq box27768_13_gram45_checked box27768_13_gram46_checked

def box27768_13_gram42 : Tree 12 := .split 4 0x4251632052103210 0 5 (109242110007976) box27768_13_gram43 box27768_13_gram44
private theorem box27768_13_gram42_checked : box27768_13_gram42.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box27768_13_gram42_run box27768_13_gram42_left_eq box27768_13_gram42_right_eq box27768_13_gram43_checked box27768_13_gram44_checked

def box27768_13_gram34 : Tree 12 := .split 10 0x735473a27532a3214350a271a251405153105210 1 2 (75629228445363) box27768_13_gram35 box27768_13_gram42
theorem box27768_13_gram34_checked : box27768_13_gram34.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box27768_13_gram34_run box27768_13_gram34_left_eq box27768_13_gram34_right_eq box27768_13_gram35_checked box27768_13_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
