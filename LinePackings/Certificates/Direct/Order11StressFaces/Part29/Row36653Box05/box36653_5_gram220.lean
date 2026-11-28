module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.Bounds

/-! # Gram checks for row 36653 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_5_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram219_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_5_gram220_run0 : Option (Grid 11) := box36653_5_gram220_run0Rows.map Grid.ofRows
private theorem box36653_5_gram220_run0_eq : (box36653_5_gram219_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_5_gram220_run0 := by decide +kernel

private theorem box36653_5_gram220_run : box36653_5_gram219_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_5_gram220_run0 :=
  box36653_5_gram220_run0_eq

private def box36653_5_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram220_run0 0 0 0 8 (43582074770383) false).map Grid.toRows)
private def box36653_5_gram220_left : Option (Grid 11) := box36653_5_gram220_leftRows.map Grid.ofRows
private theorem box36653_5_gram220_left_eq : splitChild? row36653Orientation.signs box36653_5_gram220_run0 0 0 0 8 (43582074770383) false = box36653_5_gram220_left := by decide +kernel

private def box36653_5_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram220_run0 0 0 0 8 (43582074770383) true).map Grid.toRows)
private def box36653_5_gram220_right : Option (Grid 11) := box36653_5_gram220_rightRows.map Grid.ofRows
private theorem box36653_5_gram220_right_eq : splitChild? row36653Orientation.signs box36653_5_gram220_run0 0 0 0 8 (43582074770383) true = box36653_5_gram220_right := by decide +kernel

private def box36653_5_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram220_left.bind (run row36653Orientation.signs 4 0x5310a08331808150))).map Grid.toRows)
private def box36653_5_gram221_run0 : Option (Grid 11) := box36653_5_gram221_run0Rows.map Grid.ofRows
private theorem box36653_5_gram221_run0_eq : (box36653_5_gram220_left.bind (run row36653Orientation.signs 4 0x5310a08331808150)) = box36653_5_gram221_run0 := by decide +kernel

private theorem box36653_5_gram221_run : box36653_5_gram220_left.bind (run row36653Orientation.signs 4 0x5310a08331808150) = box36653_5_gram221_run0 :=
  box36653_5_gram221_run0_eq

private def box36653_5_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram221_run0 0 0 5 8 (-43582074770383) false).map Grid.toRows)
private def box36653_5_gram221_left : Option (Grid 11) := box36653_5_gram221_leftRows.map Grid.ofRows
private theorem box36653_5_gram221_left_eq : splitChild? row36653Orientation.signs box36653_5_gram221_run0 0 0 5 8 (-43582074770383) false = box36653_5_gram221_left := by decide +kernel

private def box36653_5_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram221_run0 0 0 5 8 (-43582074770383) true).map Grid.toRows)
private def box36653_5_gram221_right : Option (Grid 11) := box36653_5_gram221_rightRows.map Grid.ofRows
private theorem box36653_5_gram221_right_eq : splitChild? row36653Orientation.signs box36653_5_gram221_run0 0 0 5 8 (-43582074770383) true = box36653_5_gram221_right := by decide +kernel

private def box36653_5_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram221_left.bind (run row36653Orientation.signs 8 0x53a8a36553a8a685a365652053a8a685608560323260652060856520608565206085a3806520a0856085a0526520a285608565828250))).map Grid.toRows)
private def box36653_5_gram222_run0 : Option (Grid 11) := box36653_5_gram222_run0Rows.map Grid.ofRows
private theorem box36653_5_gram222_run0_eq : (box36653_5_gram221_left.bind (run row36653Orientation.signs 8 0x53a8a36553a8a685a365652053a8a685608560323260652060856520608565206085a3806520a0856085a0526520a285608565828250)) = box36653_5_gram222_run0 := by decide +kernel

private def box36653_5_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram222_run0.bind (run row36653Orientation.signs 8 0x53a8a36553a8a685a365652053a8a685608560323260652060856520608565206085a3806520))).map Grid.toRows)
private def box36653_5_gram222_run8 : Option (Grid 11) := box36653_5_gram222_run8Rows.map Grid.ofRows
private theorem box36653_5_gram222_run8_eq : (box36653_5_gram222_run0.bind (run row36653Orientation.signs 8 0x53a8a36553a8a685a365652053a8a685608560323260652060856520608565206085a3806520)) = box36653_5_gram222_run8 := by decide +kernel

private def box36653_5_gram222_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram222_run8.bind (run row36653Orientation.signs 8 0x53a8a36553a8a685a365652053a8a685608560323260))).map Grid.toRows)
private def box36653_5_gram222_run16 : Option (Grid 11) := box36653_5_gram222_run16Rows.map Grid.ofRows
private theorem box36653_5_gram222_run16_eq : (box36653_5_gram222_run8.bind (run row36653Orientation.signs 8 0x53a8a36553a8a685a365652053a8a685608560323260)) = box36653_5_gram222_run16 := by decide +kernel

private def box36653_5_gram222_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram222_run16.bind (run row36653Orientation.signs 3 0x53a8a36553a8))).map Grid.toRows)
private def box36653_5_gram222_run24 : Option (Grid 11) := box36653_5_gram222_run24Rows.map Grid.ofRows
private theorem box36653_5_gram222_run24_eq : (box36653_5_gram222_run16.bind (run row36653Orientation.signs 3 0x53a8a36553a8)) = box36653_5_gram222_run24 := by decide +kernel

private theorem box36653_5_gram222_run : box36653_5_gram221_left.bind (run row36653Orientation.signs 27 0x53a8a36553a8a685a365652053a8a685608560323260652060856520608565206085a3806520a0856085a0526520a285608565828250) = box36653_5_gram222_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x53a8a36553a8a685a365652053a8a685608560323260652060856520608565206085a3806520a0856085a0526520a285608565828250 box36653_5_gram222_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x53a8a36553a8a685a365652053a8a685608560323260652060856520608565206085a3806520 box36653_5_gram222_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x53a8a36553a8a685a365652053a8a685608560323260 box36653_5_gram222_run16_eq (box36653_5_gram222_run24_eq)))

private def box36653_5_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram222_run24 0 0 0 5 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram222_left : Option (Grid 11) := box36653_5_gram222_leftRows.map Grid.ofRows
private theorem box36653_5_gram222_left_eq : splitChild? row36653Orientation.signs box36653_5_gram222_run24 0 0 0 5 (120189499548353) false = box36653_5_gram222_left := by decide +kernel

private def box36653_5_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram222_run24 0 0 0 5 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram222_right : Option (Grid 11) := box36653_5_gram222_rightRows.map Grid.ofRows
private theorem box36653_5_gram222_right_eq : splitChild? row36653Orientation.signs box36653_5_gram222_run24 0 0 0 5 (120189499548353) true = box36653_5_gram222_right := by decide +kernel

private def box36653_5_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram222_left.bind (run row36653Orientation.signs 8 0xa654653264a154a1a4616451a6416120321054a6a6856385a1656184605365326432603242513150532061203120321053a854a6428664a5a685a3653152653254a1a1803250815021505310))).map Grid.toRows)
private def box36653_5_gram223_run0 : Option (Grid 11) := box36653_5_gram223_run0Rows.map Grid.ofRows
private theorem box36653_5_gram223_run0_eq : (box36653_5_gram222_left.bind (run row36653Orientation.signs 8 0xa654653264a154a1a4616451a6416120321054a6a6856385a1656184605365326432603242513150532061203120321053a854a6428664a5a685a3653152653254a1a1803250815021505310)) = box36653_5_gram223_run0 := by decide +kernel

private def box36653_5_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram223_run0.bind (run row36653Orientation.signs 8 0xa654653264a154a1a4616451a6416120321054a6a6856385a1656184605365326432603242513150532061203120321053a854a6428664a5a685a365))).map Grid.toRows)
private def box36653_5_gram223_run8 : Option (Grid 11) := box36653_5_gram223_run8Rows.map Grid.ofRows
private theorem box36653_5_gram223_run8_eq : (box36653_5_gram223_run0.bind (run row36653Orientation.signs 8 0xa654653264a154a1a4616451a6416120321054a6a6856385a1656184605365326432603242513150532061203120321053a854a6428664a5a685a365)) = box36653_5_gram223_run8 := by decide +kernel

private def box36653_5_gram223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram223_run8.bind (run row36653Orientation.signs 8 0xa654653264a154a1a4616451a6416120321054a6a6856385a165618460536532643260324251315053206120))).map Grid.toRows)
private def box36653_5_gram223_run16 : Option (Grid 11) := box36653_5_gram223_run16Rows.map Grid.ofRows
private theorem box36653_5_gram223_run16_eq : (box36653_5_gram223_run8.bind (run row36653Orientation.signs 8 0xa654653264a154a1a4616451a6416120321054a6a6856385a165618460536532643260324251315053206120)) = box36653_5_gram223_run16 := by decide +kernel

private def box36653_5_gram223_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram223_run16.bind (run row36653Orientation.signs 8 0xa654653264a154a1a4616451a6416120321054a6a6856385a1656184))).map Grid.toRows)
private def box36653_5_gram223_run24 : Option (Grid 11) := box36653_5_gram223_run24Rows.map Grid.ofRows
private theorem box36653_5_gram223_run24_eq : (box36653_5_gram223_run16.bind (run row36653Orientation.signs 8 0xa654653264a154a1a4616451a6416120321054a6a6856385a1656184)) = box36653_5_gram223_run24 := by decide +kernel

private def box36653_5_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram223_run24.bind (run row36653Orientation.signs 6 0xa654653264a154a1a4616451))).map Grid.toRows)
private def box36653_5_gram223_run32 : Option (Grid 11) := box36653_5_gram223_run32Rows.map Grid.ofRows
private theorem box36653_5_gram223_run32_eq : (box36653_5_gram223_run24.bind (run row36653Orientation.signs 6 0xa654653264a154a1a4616451)) = box36653_5_gram223_run32 := by decide +kernel

private theorem box36653_5_gram223_run : box36653_5_gram222_left.bind (run row36653Orientation.signs 38 0xa654653264a154a1a4616451a6416120321054a6a6856385a1656184605365326432603242513150532061203120321053a854a6428664a5a685a3653152653254a1a1803250815021505310) = box36653_5_gram223_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0xa654653264a154a1a4616451a6416120321054a6a6856385a1656184605365326432603242513150532061203120321053a854a6428664a5a685a3653152653254a1a1803250815021505310 box36653_5_gram223_run0_eq (run_from_eq row36653Orientation.signs 8 22 0xa654653264a154a1a4616451a6416120321054a6a6856385a1656184605365326432603242513150532061203120321053a854a6428664a5a685a365 box36653_5_gram223_run8_eq (run_from_eq row36653Orientation.signs 8 14 0xa654653264a154a1a4616451a6416120321054a6a6856385a165618460536532643260324251315053206120 box36653_5_gram223_run16_eq (run_from_eq row36653Orientation.signs 8 6 0xa654653264a154a1a4616451a6416120321054a6a6856385a1656184 box36653_5_gram223_run24_eq (box36653_5_gram223_run32_eq))))

def box36653_5_gram223 : Tree 11 := .close 38 0xa654653264a154a1a4616451a6416120321054a6a6856385a1656184605365326432603242513150532061203120321053a854a6428664a5a685a3653152653254a1a1803250815021505310
private theorem box36653_5_gram223_checked : box36653_5_gram223.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram222_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram223_run (by decide +kernel)

private def box36653_5_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram222_right.bind (run row36653Orientation.signs 8 0x651061a460846532603240516480548064503210a685a16561846453653254a14051a180325031506120531053a854a6a685a365653231803250815021505310))).map Grid.toRows)
private def box36653_5_gram224_run0 : Option (Grid 11) := box36653_5_gram224_run0Rows.map Grid.ofRows
private theorem box36653_5_gram224_run0_eq : (box36653_5_gram222_right.bind (run row36653Orientation.signs 8 0x651061a460846532603240516480548064503210a685a16561846453653254a14051a180325031506120531053a854a6a685a365653231803250815021505310)) = box36653_5_gram224_run0 := by decide +kernel

private def box36653_5_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram224_run0.bind (run row36653Orientation.signs 8 0x651061a460846532603240516480548064503210a685a16561846453653254a14051a180325031506120531053a854a6))).map Grid.toRows)
private def box36653_5_gram224_run8 : Option (Grid 11) := box36653_5_gram224_run8Rows.map Grid.ofRows
private theorem box36653_5_gram224_run8_eq : (box36653_5_gram224_run0.bind (run row36653Orientation.signs 8 0x651061a460846532603240516480548064503210a685a16561846453653254a14051a180325031506120531053a854a6)) = box36653_5_gram224_run8 := by decide +kernel

private def box36653_5_gram224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram224_run8.bind (run row36653Orientation.signs 8 0x651061a460846532603240516480548064503210a685a16561846453653254a1))).map Grid.toRows)
private def box36653_5_gram224_run16 : Option (Grid 11) := box36653_5_gram224_run16Rows.map Grid.ofRows
private theorem box36653_5_gram224_run16_eq : (box36653_5_gram224_run8.bind (run row36653Orientation.signs 8 0x651061a460846532603240516480548064503210a685a16561846453653254a1)) = box36653_5_gram224_run16 := by decide +kernel

private def box36653_5_gram224_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram224_run16.bind (run row36653Orientation.signs 8 0x651061a4608465326032405164805480))).map Grid.toRows)
private def box36653_5_gram224_run24 : Option (Grid 11) := box36653_5_gram224_run24Rows.map Grid.ofRows
private theorem box36653_5_gram224_run24_eq : (box36653_5_gram224_run16.bind (run row36653Orientation.signs 8 0x651061a4608465326032405164805480)) = box36653_5_gram224_run24 := by decide +kernel

private theorem box36653_5_gram224_run : box36653_5_gram222_right.bind (run row36653Orientation.signs 32 0x651061a460846532603240516480548064503210a685a16561846453653254a14051a180325031506120531053a854a6a685a365653231803250815021505310) = box36653_5_gram224_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x651061a460846532603240516480548064503210a685a16561846453653254a14051a180325031506120531053a854a6a685a365653231803250815021505310 box36653_5_gram224_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x651061a460846532603240516480548064503210a685a16561846453653254a14051a180325031506120531053a854a6 box36653_5_gram224_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x651061a460846532603240516480548064503210a685a16561846453653254a1 box36653_5_gram224_run16_eq (box36653_5_gram224_run24_eq)))

def box36653_5_gram224 : Tree 11 := .close 32 0x651061a460846532603240516480548064503210a685a16561846453653254a14051a180325031506120531053a854a6a685a365653231803250815021505310
private theorem box36653_5_gram224_checked : box36653_5_gram224.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram222_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram224_run (by decide +kernel)

def box36653_5_gram222 : Tree 11 := .split 27 0x53a8a36553a8a685a365652053a8a685608560323260652060856520608565206085a3806520a0856085a0526520a285608565828250 0 5 (120189499548353) box36653_5_gram223 box36653_5_gram224
private theorem box36653_5_gram222_checked : box36653_5_gram222.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram221_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram222_run box36653_5_gram222_left_eq box36653_5_gram222_right_eq box36653_5_gram223_checked box36653_5_gram224_checked

private def box36653_5_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram221_right.bind (run row36653Orientation.signs 8 0x504254a140515480426042866084a15454a1425140515480645065206085a154603254a14051548065203210a185608565824081318082508150))).map Grid.toRows)
private def box36653_5_gram225_run0 : Option (Grid 11) := box36653_5_gram225_run0Rows.map Grid.ofRows
private theorem box36653_5_gram225_run0_eq : (box36653_5_gram221_right.bind (run row36653Orientation.signs 8 0x504254a140515480426042866084a15454a1425140515480645065206085a154603254a14051548065203210a185608565824081318082508150)) = box36653_5_gram225_run0 := by decide +kernel

private def box36653_5_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram225_run0.bind (run row36653Orientation.signs 8 0x504254a140515480426042866084a15454a1425140515480645065206085a154603254a1405154806520))).map Grid.toRows)
private def box36653_5_gram225_run8 : Option (Grid 11) := box36653_5_gram225_run8Rows.map Grid.ofRows
private theorem box36653_5_gram225_run8_eq : (box36653_5_gram225_run0.bind (run row36653Orientation.signs 8 0x504254a140515480426042866084a15454a1425140515480645065206085a154603254a1405154806520)) = box36653_5_gram225_run8 := by decide +kernel

private def box36653_5_gram225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram225_run8.bind (run row36653Orientation.signs 8 0x504254a140515480426042866084a15454a14251405154806450))).map Grid.toRows)
private def box36653_5_gram225_run16 : Option (Grid 11) := box36653_5_gram225_run16Rows.map Grid.ofRows
private theorem box36653_5_gram225_run16_eq : (box36653_5_gram225_run8.bind (run row36653Orientation.signs 8 0x504254a140515480426042866084a15454a14251405154806450)) = box36653_5_gram225_run16 := by decide +kernel

private def box36653_5_gram225_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram225_run16.bind (run row36653Orientation.signs 5 0x504254a1405154804260))).map Grid.toRows)
private def box36653_5_gram225_run24 : Option (Grid 11) := box36653_5_gram225_run24Rows.map Grid.ofRows
private theorem box36653_5_gram225_run24_eq : (box36653_5_gram225_run16.bind (run row36653Orientation.signs 5 0x504254a1405154804260)) = box36653_5_gram225_run24 := by decide +kernel

private theorem box36653_5_gram225_run : box36653_5_gram221_right.bind (run row36653Orientation.signs 29 0x504254a140515480426042866084a15454a1425140515480645065206085a154603254a14051548065203210a185608565824081318082508150) = box36653_5_gram225_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x504254a140515480426042866084a15454a1425140515480645065206085a154603254a14051548065203210a185608565824081318082508150 box36653_5_gram225_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x504254a140515480426042866084a15454a1425140515480645065206085a154603254a1405154806520 box36653_5_gram225_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x504254a140515480426042866084a15454a14251405154806450 box36653_5_gram225_run16_eq (box36653_5_gram225_run24_eq)))

def box36653_5_gram225 : Tree 11 := .close 29 0x504254a140515480426042866084a15454a1425140515480645065206085a154603254a14051548065203210a185608565824081318082508150
private theorem box36653_5_gram225_checked : box36653_5_gram225.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram221_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram225_run (by decide +kernel)

def box36653_5_gram221 : Tree 11 := .split 4 0x5310a08331808150 5 8 (-43582074770383) box36653_5_gram222 box36653_5_gram225
private theorem box36653_5_gram221_checked : box36653_5_gram221.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram220_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram221_run box36653_5_gram221_left_eq box36653_5_gram221_right_eq box36653_5_gram222_checked box36653_5_gram225_checked

private theorem box36653_5_gram226_run : box36653_5_gram220_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram220_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram220_right

private def box36653_5_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram220_right 0 0 5 8 (-43582074770383) false).map Grid.toRows)
private def box36653_5_gram226_left : Option (Grid 11) := box36653_5_gram226_leftRows.map Grid.ofRows
private theorem box36653_5_gram226_left_eq : splitChild? row36653Orientation.signs box36653_5_gram220_right 0 0 5 8 (-43582074770383) false = box36653_5_gram226_left := by decide +kernel

private def box36653_5_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram220_right 0 0 5 8 (-43582074770383) true).map Grid.toRows)
private def box36653_5_gram226_right : Option (Grid 11) := box36653_5_gram226_rightRows.map Grid.ofRows
private theorem box36653_5_gram226_right_eq : splitChild? row36653Orientation.signs box36653_5_gram220_right 0 0 5 8 (-43582074770383) true = box36653_5_gram226_right := by decide +kernel

private theorem box36653_5_gram227_run : box36653_5_gram226_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram226_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram226_left

private def box36653_5_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram226_left 0 0 0 5 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram227_left : Option (Grid 11) := box36653_5_gram227_leftRows.map Grid.ofRows
private theorem box36653_5_gram227_left_eq : splitChild? row36653Orientation.signs box36653_5_gram226_left 0 0 0 5 (120189499548353) false = box36653_5_gram227_left := by decide +kernel

private def box36653_5_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram226_left 0 0 0 5 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram227_right : Option (Grid 11) := box36653_5_gram227_rightRows.map Grid.ofRows
private theorem box36653_5_gram227_right_eq : splitChild? row36653Orientation.signs box36653_5_gram226_left 0 0 0 5 (120189499548353) true = box36653_5_gram227_right := by decide +kernel

private def box36653_5_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram227_left.bind (run row36653Orientation.signs 6 0x5310a052a285318082508150))).map Grid.toRows)
private def box36653_5_gram228_run0 : Option (Grid 11) := box36653_5_gram228_run0Rows.map Grid.ofRows
private theorem box36653_5_gram228_run0_eq : (box36653_5_gram227_left.bind (run row36653Orientation.signs 6 0x5310a052a285318082508150)) = box36653_5_gram228_run0 := by decide +kernel

private theorem box36653_5_gram228_run : box36653_5_gram227_left.bind (run row36653Orientation.signs 6 0x5310a052a285318082508150) = box36653_5_gram228_run0 :=
  box36653_5_gram228_run0_eq

private def box36653_5_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram228_run0 0 0 0 8 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram228_left : Option (Grid 11) := box36653_5_gram228_leftRows.map Grid.ofRows
private theorem box36653_5_gram228_left_eq : splitChild? row36653Orientation.signs box36653_5_gram228_run0 0 0 0 8 (69117883029706) false = box36653_5_gram228_left := by decide +kernel

private def box36653_5_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram228_run0 0 0 0 8 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram228_right : Option (Grid 11) := box36653_5_gram228_rightRows.map Grid.ofRows
private theorem box36653_5_gram228_right_eq : splitChild? row36653Orientation.signs box36653_5_gram228_run0 0 0 0 8 (69117883029706) true = box36653_5_gram228_right := by decide +kernel

private def box36653_5_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram228_left.bind (run row36653Orientation.signs 8 0xa083a340a083405154804380a08540515480))).map Grid.toRows)
private def box36653_5_gram229_run0 : Option (Grid 11) := box36653_5_gram229_run0Rows.map Grid.ofRows
private theorem box36653_5_gram229_run0_eq : (box36653_5_gram228_left.bind (run row36653Orientation.signs 8 0xa083a340a083405154804380a08540515480)) = box36653_5_gram229_run0 := by decide +kernel

private def box36653_5_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram229_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_5_gram229_run8 : Option (Grid 11) := box36653_5_gram229_run8Rows.map Grid.ofRows
private theorem box36653_5_gram229_run8_eq : (box36653_5_gram229_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_5_gram229_run8 := by decide +kernel

private theorem box36653_5_gram229_run : box36653_5_gram228_left.bind (run row36653Orientation.signs 9 0xa083a340a083405154804380a08540515480) = box36653_5_gram229_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a340a083405154804380a08540515480 box36653_5_gram229_run0_eq (box36653_5_gram229_run8_eq)

def box36653_5_gram229 : Tree 11 := .close 9 0xa083a340a083405154804380a08540515480
private theorem box36653_5_gram229_checked : box36653_5_gram229.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram228_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram229_run (by decide +kernel)

private def box36653_5_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram228_right.bind (run row36653Orientation.signs 8 0x853053a8a384438040515480405154805380))).map Grid.toRows)
private def box36653_5_gram230_run0 : Option (Grid 11) := box36653_5_gram230_run0Rows.map Grid.ofRows
private theorem box36653_5_gram230_run0_eq : (box36653_5_gram228_right.bind (run row36653Orientation.signs 8 0x853053a8a384438040515480405154805380)) = box36653_5_gram230_run0 := by decide +kernel

private def box36653_5_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram230_run0.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_5_gram230_run8 : Option (Grid 11) := box36653_5_gram230_run8Rows.map Grid.ofRows
private theorem box36653_5_gram230_run8_eq : (box36653_5_gram230_run0.bind (run row36653Orientation.signs 1 0x8530)) = box36653_5_gram230_run8 := by decide +kernel

private theorem box36653_5_gram230_run : box36653_5_gram228_right.bind (run row36653Orientation.signs 9 0x853053a8a384438040515480405154805380) = box36653_5_gram230_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x853053a8a384438040515480405154805380 box36653_5_gram230_run0_eq (box36653_5_gram230_run8_eq)

def box36653_5_gram230 : Tree 11 := .close 9 0x853053a8a384438040515480405154805380
private theorem box36653_5_gram230_checked : box36653_5_gram230.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram228_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram230_run (by decide +kernel)

def box36653_5_gram228 : Tree 11 := .split 6 0x5310a052a285318082508150 0 8 (69117883029706) box36653_5_gram229 box36653_5_gram230
private theorem box36653_5_gram228_checked : box36653_5_gram228.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram227_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram228_run box36653_5_gram228_left_eq box36653_5_gram228_right_eq box36653_5_gram229_checked box36653_5_gram230_checked

private def box36653_5_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram227_right.bind (run row36653Orientation.signs 4 0x5310405131808150))).map Grid.toRows)
private def box36653_5_gram231_run0 : Option (Grid 11) := box36653_5_gram231_run0Rows.map Grid.ofRows
private theorem box36653_5_gram231_run0_eq : (box36653_5_gram227_right.bind (run row36653Orientation.signs 4 0x5310405131808150)) = box36653_5_gram231_run0 := by decide +kernel

private theorem box36653_5_gram231_run : box36653_5_gram227_right.bind (run row36653Orientation.signs 4 0x5310405131808150) = box36653_5_gram231_run0 :=
  box36653_5_gram231_run0_eq

private def box36653_5_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram231_run0 0 0 0 8 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram231_left : Option (Grid 11) := box36653_5_gram231_leftRows.map Grid.ofRows
private theorem box36653_5_gram231_left_eq : splitChild? row36653Orientation.signs box36653_5_gram231_run0 0 0 0 8 (69117883029706) false = box36653_5_gram231_left := by decide +kernel

private def box36653_5_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram231_run0 0 0 0 8 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram231_right : Option (Grid 11) := box36653_5_gram231_rightRows.map Grid.ofRows
private theorem box36653_5_gram231_right_eq : splitChild? row36653Orientation.signs box36653_5_gram231_run0 0 0 0 8 (69117883029706) true = box36653_5_gram231_right := by decide +kernel

private def box36653_5_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram231_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a384a0524380a285405154808250))).map Grid.toRows)
private def box36653_5_gram232_run0 : Option (Grid 11) := box36653_5_gram232_run0Rows.map Grid.ofRows
private theorem box36653_5_gram232_run0_eq : (box36653_5_gram231_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a384a0524380a285405154808250)) = box36653_5_gram232_run0 := by decide +kernel

private def box36653_5_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram232_run0.bind (run row36653Orientation.signs 3 0x80a5a083a340))).map Grid.toRows)
private def box36653_5_gram232_run8 : Option (Grid 11) := box36653_5_gram232_run8Rows.map Grid.ofRows
private theorem box36653_5_gram232_run8_eq : (box36653_5_gram232_run0.bind (run row36653Orientation.signs 3 0x80a5a083a340)) = box36653_5_gram232_run8 := by decide +kernel

private theorem box36653_5_gram232_run : box36653_5_gram231_left.bind (run row36653Orientation.signs 11 0x80a5a083a340a085a384a0524380a285405154808250) = box36653_5_gram232_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a340a085a384a0524380a285405154808250 box36653_5_gram232_run0_eq (box36653_5_gram232_run8_eq)

def box36653_5_gram232 : Tree 11 := .close 11 0x80a5a083a340a085a384a0524380a285405154808250
private theorem box36653_5_gram232_checked : box36653_5_gram232.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram231_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram232_run (by decide +kernel)

private def box36653_5_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram231_right.bind (run row36653Orientation.signs 5 0xa052a285a08343808250))).map Grid.toRows)
private def box36653_5_gram233_run0 : Option (Grid 11) := box36653_5_gram233_run0Rows.map Grid.ofRows
private theorem box36653_5_gram233_run0_eq : (box36653_5_gram231_right.bind (run row36653Orientation.signs 5 0xa052a285a08343808250)) = box36653_5_gram233_run0 := by decide +kernel

private theorem box36653_5_gram233_run : box36653_5_gram231_right.bind (run row36653Orientation.signs 5 0xa052a285a08343808250) = box36653_5_gram233_run0 :=
  box36653_5_gram233_run0_eq

private def box36653_5_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram233_run0 0 0 5 8 (-69117883029707) false).map Grid.toRows)
private def box36653_5_gram233_left : Option (Grid 11) := box36653_5_gram233_leftRows.map Grid.ofRows
private theorem box36653_5_gram233_left_eq : splitChild? row36653Orientation.signs box36653_5_gram233_run0 0 0 5 8 (-69117883029707) false = box36653_5_gram233_left := by decide +kernel

private def box36653_5_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram233_run0 0 0 5 8 (-69117883029707) true).map Grid.toRows)
private def box36653_5_gram233_right : Option (Grid 11) := box36653_5_gram233_rightRows.map Grid.ofRows
private theorem box36653_5_gram233_right_eq : splitChild? row36653Orientation.signs box36653_5_gram233_run0 0 0 5 8 (-69117883029707) true = box36653_5_gram233_right := by decide +kernel

private def box36653_5_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram233_left.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380))).map Grid.toRows)
private def box36653_5_gram234_run0 : Option (Grid 11) := box36653_5_gram234_run0Rows.map Grid.ofRows
private theorem box36653_5_gram234_run0_eq : (box36653_5_gram233_left.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380)) = box36653_5_gram234_run0 := by decide +kernel

private theorem box36653_5_gram234_run : box36653_5_gram233_left.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380) = box36653_5_gram234_run0 :=
  box36653_5_gram234_run0_eq

def box36653_5_gram234 : Tree 11 := .close 5 0x80a5a083a350a0855380
private theorem box36653_5_gram234_checked : box36653_5_gram234.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram233_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram234_run (by decide +kernel)

private def box36653_5_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram233_right.bind (run row36653Orientation.signs 5 0xa083a340a08540515480))).map Grid.toRows)
private def box36653_5_gram235_run0 : Option (Grid 11) := box36653_5_gram235_run0Rows.map Grid.ofRows
private theorem box36653_5_gram235_run0_eq : (box36653_5_gram233_right.bind (run row36653Orientation.signs 5 0xa083a340a08540515480)) = box36653_5_gram235_run0 := by decide +kernel

private theorem box36653_5_gram235_run : box36653_5_gram233_right.bind (run row36653Orientation.signs 5 0xa083a340a08540515480) = box36653_5_gram235_run0 :=
  box36653_5_gram235_run0_eq

def box36653_5_gram235 : Tree 11 := .close 5 0xa083a340a08540515480
private theorem box36653_5_gram235_checked : box36653_5_gram235.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram233_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram235_run (by decide +kernel)

def box36653_5_gram233 : Tree 11 := .split 5 0xa052a285a08343808250 5 8 (-69117883029707) box36653_5_gram234 box36653_5_gram235
private theorem box36653_5_gram233_checked : box36653_5_gram233.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram231_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram233_run box36653_5_gram233_left_eq box36653_5_gram233_right_eq box36653_5_gram234_checked box36653_5_gram235_checked

def box36653_5_gram231 : Tree 11 := .split 4 0x5310405131808150 0 8 (69117883029706) box36653_5_gram232 box36653_5_gram233
private theorem box36653_5_gram231_checked : box36653_5_gram231.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram227_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram231_run box36653_5_gram231_left_eq box36653_5_gram231_right_eq box36653_5_gram232_checked box36653_5_gram233_checked

def box36653_5_gram227 : Tree 11 := .split 0 0x0 0 5 (120189499548353) box36653_5_gram228 box36653_5_gram231
private theorem box36653_5_gram227_checked : box36653_5_gram227.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram226_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram227_run box36653_5_gram227_left_eq box36653_5_gram227_right_eq box36653_5_gram228_checked box36653_5_gram231_checked

private def box36653_5_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram226_right.bind (run row36653Orientation.signs 8 0xa254426354a1a4514380a24032405420a154426354a1405154a04380425032404286a154a05254a14251405164a054a0a2404286a1546483a08343804250a340405154804380a083425140515480a0526032405154a8a2858250))).map Grid.toRows)
private def box36653_5_gram236_run0 : Option (Grid 11) := box36653_5_gram236_run0Rows.map Grid.ofRows
private theorem box36653_5_gram236_run0_eq : (box36653_5_gram226_right.bind (run row36653Orientation.signs 8 0xa254426354a1a4514380a24032405420a154426354a1405154a04380425032404286a154a05254a14251405164a054a0a2404286a1546483a08343804250a340405154804380a083425140515480a0526032405154a8a2858250)) = box36653_5_gram236_run0 := by decide +kernel

private def box36653_5_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram236_run0.bind (run row36653Orientation.signs 8 0xa254426354a1a4514380a24032405420a154426354a1405154a04380425032404286a154a05254a14251405164a054a0a2404286a1546483a08343804250a340405154804380a0834251))).map Grid.toRows)
private def box36653_5_gram236_run8 : Option (Grid 11) := box36653_5_gram236_run8Rows.map Grid.ofRows
private theorem box36653_5_gram236_run8_eq : (box36653_5_gram236_run0.bind (run row36653Orientation.signs 8 0xa254426354a1a4514380a24032405420a154426354a1405154a04380425032404286a154a05254a14251405164a054a0a2404286a1546483a08343804250a340405154804380a0834251)) = box36653_5_gram236_run8 := by decide +kernel

private def box36653_5_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram236_run8.bind (run row36653Orientation.signs 8 0xa254426354a1a4514380a24032405420a154426354a1405154a04380425032404286a154a05254a14251405164a054a0a2404286a1546483a083))).map Grid.toRows)
private def box36653_5_gram236_run16 : Option (Grid 11) := box36653_5_gram236_run16Rows.map Grid.ofRows
private theorem box36653_5_gram236_run16_eq : (box36653_5_gram236_run8.bind (run row36653Orientation.signs 8 0xa254426354a1a4514380a24032405420a154426354a1405154a04380425032404286a154a05254a14251405164a054a0a2404286a1546483a083)) = box36653_5_gram236_run16 := by decide +kernel

private def box36653_5_gram236_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram236_run16.bind (run row36653Orientation.signs 8 0xa254426354a1a4514380a24032405420a154426354a1405154a04380425032404286a154a05254a14251))).map Grid.toRows)
private def box36653_5_gram236_run24 : Option (Grid 11) := box36653_5_gram236_run24Rows.map Grid.ofRows
private theorem box36653_5_gram236_run24_eq : (box36653_5_gram236_run16.bind (run row36653Orientation.signs 8 0xa254426354a1a4514380a24032405420a154426354a1405154a04380425032404286a154a05254a14251)) = box36653_5_gram236_run24 := by decide +kernel

private def box36653_5_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram236_run24.bind (run row36653Orientation.signs 8 0xa254426354a1a4514380a24032405420a154426354a1405154a0))).map Grid.toRows)
private def box36653_5_gram236_run32 : Option (Grid 11) := box36653_5_gram236_run32Rows.map Grid.ofRows
private theorem box36653_5_gram236_run32_eq : (box36653_5_gram236_run24.bind (run row36653Orientation.signs 8 0xa254426354a1a4514380a24032405420a154426354a1405154a0)) = box36653_5_gram236_run32 := by decide +kernel

private def box36653_5_gram236_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram236_run32.bind (run row36653Orientation.signs 5 0xa254426354a1a4514380))).map Grid.toRows)
private def box36653_5_gram236_run40 : Option (Grid 11) := box36653_5_gram236_run40Rows.map Grid.ofRows
private theorem box36653_5_gram236_run40_eq : (box36653_5_gram236_run32.bind (run row36653Orientation.signs 5 0xa254426354a1a4514380)) = box36653_5_gram236_run40 := by decide +kernel

private theorem box36653_5_gram236_run : box36653_5_gram226_right.bind (run row36653Orientation.signs 45 0xa254426354a1a4514380a24032405420a154426354a1405154a04380425032404286a154a05254a14251405164a054a0a2404286a1546483a08343804250a340405154804380a083425140515480a0526032405154a8a2858250) = box36653_5_gram236_run40 :=
  run_from_eq row36653Orientation.signs 8 37 0xa254426354a1a4514380a24032405420a154426354a1405154a04380425032404286a154a05254a14251405164a054a0a2404286a1546483a08343804250a340405154804380a083425140515480a0526032405154a8a2858250 box36653_5_gram236_run0_eq (run_from_eq row36653Orientation.signs 8 29 0xa254426354a1a4514380a24032405420a154426354a1405154a04380425032404286a154a05254a14251405164a054a0a2404286a1546483a08343804250a340405154804380a0834251 box36653_5_gram236_run8_eq (run_from_eq row36653Orientation.signs 8 21 0xa254426354a1a4514380a24032405420a154426354a1405154a04380425032404286a154a05254a14251405164a054a0a2404286a1546483a083 box36653_5_gram236_run16_eq (run_from_eq row36653Orientation.signs 8 13 0xa254426354a1a4514380a24032405420a154426354a1405154a04380425032404286a154a05254a14251 box36653_5_gram236_run24_eq (run_from_eq row36653Orientation.signs 8 5 0xa254426354a1a4514380a24032405420a154426354a1405154a0 box36653_5_gram236_run32_eq (box36653_5_gram236_run40_eq)))))

def box36653_5_gram236 : Tree 11 := .close 45 0xa254426354a1a4514380a24032405420a154426354a1405154a04380425032404286a154a05254a14251405164a054a0a2404286a1546483a08343804250a340405154804380a083425140515480a0526032405154a8a2858250
private theorem box36653_5_gram236_checked : box36653_5_gram236.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram226_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram236_run (by decide +kernel)

def box36653_5_gram226 : Tree 11 := .split 0 0x0 5 8 (-43582074770383) box36653_5_gram227 box36653_5_gram236
private theorem box36653_5_gram226_checked : box36653_5_gram226.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram220_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram226_run box36653_5_gram226_left_eq box36653_5_gram226_right_eq box36653_5_gram227_checked box36653_5_gram236_checked

def box36653_5_gram220 : Tree 11 := .split 1 0x2150 0 8 (43582074770383) box36653_5_gram221 box36653_5_gram226
theorem box36653_5_gram220_checked : box36653_5_gram220.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram219_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram220_run box36653_5_gram220_left_eq box36653_5_gram220_right_eq box36653_5_gram221_checked box36653_5_gram226_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
