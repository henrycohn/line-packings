module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

/-! # Gram checks for row 36653 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_10_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram295_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_10_gram296_run0 : Option (Grid 11) := box36653_10_gram296_run0Rows.map Grid.ofRows
private theorem box36653_10_gram296_run0_eq : (box36653_10_gram295_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_10_gram296_run0 := by decide +kernel

private theorem box36653_10_gram296_run : box36653_10_gram295_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_10_gram296_run0 :=
  box36653_10_gram296_run0_eq

private def box36653_10_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram296_run0 0 0 0 8 (48642364048420) false).map Grid.toRows)
private def box36653_10_gram296_left : Option (Grid 11) := box36653_10_gram296_leftRows.map Grid.ofRows
private theorem box36653_10_gram296_left_eq : splitChild? row36653Orientation.signs box36653_10_gram296_run0 0 0 0 8 (48642364048420) false = box36653_10_gram296_left := by decide +kernel

private def box36653_10_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram296_run0 0 0 0 8 (48642364048420) true).map Grid.toRows)
private def box36653_10_gram296_right : Option (Grid 11) := box36653_10_gram296_rightRows.map Grid.ofRows
private theorem box36653_10_gram296_right_eq : splitChild? row36653Orientation.signs box36653_10_gram296_run0 0 0 0 8 (48642364048420) true = box36653_10_gram296_right := by decide +kernel

private theorem box36653_10_gram297_run : box36653_10_gram296_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram296_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram296_left

private def box36653_10_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram296_left 0 0 5 8 (-48642364048421) false).map Grid.toRows)
private def box36653_10_gram297_left : Option (Grid 11) := box36653_10_gram297_leftRows.map Grid.ofRows
private theorem box36653_10_gram297_left_eq : splitChild? row36653Orientation.signs box36653_10_gram296_left 0 0 5 8 (-48642364048421) false = box36653_10_gram297_left := by decide +kernel

private def box36653_10_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram296_left 0 0 5 8 (-48642364048421) true).map Grid.toRows)
private def box36653_10_gram297_right : Option (Grid 11) := box36653_10_gram297_rightRows.map Grid.ofRows
private theorem box36653_10_gram297_right_eq : splitChild? row36653Orientation.signs box36653_10_gram296_left 0 0 5 8 (-48642364048421) true = box36653_10_gram297_right := by decide +kernel

private def box36653_10_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram297_left.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_10_gram298_run0 : Option (Grid 11) := box36653_10_gram298_run0Rows.map Grid.ofRows
private theorem box36653_10_gram298_run0_eq : (box36653_10_gram297_left.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_10_gram298_run0 := by decide +kernel

private theorem box36653_10_gram298_run : box36653_10_gram297_left.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_10_gram298_run0 :=
  box36653_10_gram298_run0_eq

private def box36653_10_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram298_run0 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram298_left : Option (Grid 11) := box36653_10_gram298_leftRows.map Grid.ofRows
private theorem box36653_10_gram298_left_eq : splitChild? row36653Orientation.signs box36653_10_gram298_run0 0 0 0 5 (123794306852360) false = box36653_10_gram298_left := by decide +kernel

private def box36653_10_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram298_run0 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram298_right : Option (Grid 11) := box36653_10_gram298_rightRows.map Grid.ofRows
private theorem box36653_10_gram298_right_eq : splitChild? row36653Orientation.signs box36653_10_gram298_run0 0 0 0 5 (123794306852360) true = box36653_10_gram298_right := by decide +kernel

private def box36653_10_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram298_left.bind (run row36653Orientation.signs 8 0x651061a46084a653653264a1405154a653a6a6856385a16561846532645053203210a685653240515480315053a8a36540515480652053a8a6856085405165805480a1806520532061203120321060856582a05240813180825081502150))).map Grid.toRows)
private def box36653_10_gram299_run0 : Option (Grid 11) := box36653_10_gram299_run0Rows.map Grid.ofRows
private theorem box36653_10_gram299_run0_eq : (box36653_10_gram298_left.bind (run row36653Orientation.signs 8 0x651061a46084a653653264a1405154a653a6a6856385a16561846532645053203210a685653240515480315053a8a36540515480652053a8a6856085405165805480a1806520532061203120321060856582a05240813180825081502150)) = box36653_10_gram299_run0 := by decide +kernel

private def box36653_10_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram299_run0.bind (run row36653Orientation.signs 8 0x651061a46084a653653264a1405154a653a6a6856385a16561846532645053203210a685653240515480315053a8a36540515480652053a8a6856085405165805480a18065205320612031203210))).map Grid.toRows)
private def box36653_10_gram299_run8 : Option (Grid 11) := box36653_10_gram299_run8Rows.map Grid.ofRows
private theorem box36653_10_gram299_run8_eq : (box36653_10_gram299_run0.bind (run row36653Orientation.signs 8 0x651061a46084a653653264a1405154a653a6a6856385a16561846532645053203210a685653240515480315053a8a36540515480652053a8a6856085405165805480a18065205320612031203210)) = box36653_10_gram299_run8 := by decide +kernel

private def box36653_10_gram299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram299_run8.bind (run row36653Orientation.signs 8 0x651061a46084a653653264a1405154a653a6a6856385a16561846532645053203210a685653240515480315053a8a36540515480652053a8a68560854051))).map Grid.toRows)
private def box36653_10_gram299_run16 : Option (Grid 11) := box36653_10_gram299_run16Rows.map Grid.ofRows
private theorem box36653_10_gram299_run16_eq : (box36653_10_gram299_run8.bind (run row36653Orientation.signs 8 0x651061a46084a653653264a1405154a653a6a6856385a16561846532645053203210a685653240515480315053a8a36540515480652053a8a68560854051)) = box36653_10_gram299_run16 := by decide +kernel

private def box36653_10_gram299_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram299_run16.bind (run row36653Orientation.signs 8 0x651061a46084a653653264a1405154a653a6a6856385a16561846532645053203210a685653240515480315053a8))).map Grid.toRows)
private def box36653_10_gram299_run24 : Option (Grid 11) := box36653_10_gram299_run24Rows.map Grid.ofRows
private theorem box36653_10_gram299_run24_eq : (box36653_10_gram299_run16.bind (run row36653Orientation.signs 8 0x651061a46084a653653264a1405154a653a6a6856385a16561846532645053203210a685653240515480315053a8)) = box36653_10_gram299_run24 := by decide +kernel

private def box36653_10_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram299_run24.bind (run row36653Orientation.signs 8 0x651061a46084a653653264a1405154a653a6a6856385a165618465326450))).map Grid.toRows)
private def box36653_10_gram299_run32 : Option (Grid 11) := box36653_10_gram299_run32Rows.map Grid.ofRows
private theorem box36653_10_gram299_run32_eq : (box36653_10_gram299_run24.bind (run row36653Orientation.signs 8 0x651061a46084a653653264a1405154a653a6a6856385a165618465326450)) = box36653_10_gram299_run32 := by decide +kernel

private def box36653_10_gram299_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram299_run32.bind (run row36653Orientation.signs 7 0x651061a46084a653653264a14051))).map Grid.toRows)
private def box36653_10_gram299_run40 : Option (Grid 11) := box36653_10_gram299_run40Rows.map Grid.ofRows
private theorem box36653_10_gram299_run40_eq : (box36653_10_gram299_run32.bind (run row36653Orientation.signs 7 0x651061a46084a653653264a14051)) = box36653_10_gram299_run40 := by decide +kernel

private theorem box36653_10_gram299_run : box36653_10_gram298_left.bind (run row36653Orientation.signs 47 0x651061a46084a653653264a1405154a653a6a6856385a16561846532645053203210a685653240515480315053a8a36540515480652053a8a6856085405165805480a1806520532061203120321060856582a05240813180825081502150) = box36653_10_gram299_run40 :=
  run_from_eq row36653Orientation.signs 8 39 0x651061a46084a653653264a1405154a653a6a6856385a16561846532645053203210a685653240515480315053a8a36540515480652053a8a6856085405165805480a1806520532061203120321060856582a05240813180825081502150 box36653_10_gram299_run0_eq (run_from_eq row36653Orientation.signs 8 31 0x651061a46084a653653264a1405154a653a6a6856385a16561846532645053203210a685653240515480315053a8a36540515480652053a8a6856085405165805480a18065205320612031203210 box36653_10_gram299_run8_eq (run_from_eq row36653Orientation.signs 8 23 0x651061a46084a653653264a1405154a653a6a6856385a16561846532645053203210a685653240515480315053a8a36540515480652053a8a68560854051 box36653_10_gram299_run16_eq (run_from_eq row36653Orientation.signs 8 15 0x651061a46084a653653264a1405154a653a6a6856385a16561846532645053203210a685653240515480315053a8 box36653_10_gram299_run24_eq (run_from_eq row36653Orientation.signs 8 7 0x651061a46084a653653264a1405154a653a6a6856385a165618465326450 box36653_10_gram299_run32_eq (box36653_10_gram299_run40_eq)))))

def box36653_10_gram299 : Tree 11 := .close 47 0x651061a46084a653653264a1405154a653a6a6856385a16561846532645053203210a685653240515480315053a8a36540515480652053a8a6856085405165805480a1806520532061203120321060856582a05240813180825081502150
private theorem box36653_10_gram299_checked : box36653_10_gram299.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram298_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram299_run (by decide +kernel)

private def box36653_10_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram298_right.bind (run row36653Orientation.signs 8 0xa685a36565326032325053a8a36553a8a3656520a685608565206085652053103210a08560856582a052408153803180825081502150))).map Grid.toRows)
private def box36653_10_gram300_run0 : Option (Grid 11) := box36653_10_gram300_run0Rows.map Grid.ofRows
private theorem box36653_10_gram300_run0_eq : (box36653_10_gram298_right.bind (run row36653Orientation.signs 8 0xa685a36565326032325053a8a36553a8a3656520a685608565206085652053103210a08560856582a052408153803180825081502150)) = box36653_10_gram300_run0 := by decide +kernel

private def box36653_10_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram300_run0.bind (run row36653Orientation.signs 8 0xa685a36565326032325053a8a36553a8a3656520a685608565206085652053103210a0856085))).map Grid.toRows)
private def box36653_10_gram300_run8 : Option (Grid 11) := box36653_10_gram300_run8Rows.map Grid.ofRows
private theorem box36653_10_gram300_run8_eq : (box36653_10_gram300_run0.bind (run row36653Orientation.signs 8 0xa685a36565326032325053a8a36553a8a3656520a685608565206085652053103210a0856085)) = box36653_10_gram300_run8 := by decide +kernel

private def box36653_10_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram300_run8.bind (run row36653Orientation.signs 8 0xa685a36565326032325053a8a36553a8a3656520a685))).map Grid.toRows)
private def box36653_10_gram300_run16 : Option (Grid 11) := box36653_10_gram300_run16Rows.map Grid.ofRows
private theorem box36653_10_gram300_run16_eq : (box36653_10_gram300_run8.bind (run row36653Orientation.signs 8 0xa685a36565326032325053a8a36553a8a3656520a685)) = box36653_10_gram300_run16 := by decide +kernel

private def box36653_10_gram300_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram300_run16.bind (run row36653Orientation.signs 3 0xa685a3656532))).map Grid.toRows)
private def box36653_10_gram300_run24 : Option (Grid 11) := box36653_10_gram300_run24Rows.map Grid.ofRows
private theorem box36653_10_gram300_run24_eq : (box36653_10_gram300_run16.bind (run row36653Orientation.signs 3 0xa685a3656532)) = box36653_10_gram300_run24 := by decide +kernel

private theorem box36653_10_gram300_run : box36653_10_gram298_right.bind (run row36653Orientation.signs 27 0xa685a36565326032325053a8a36553a8a3656520a685608565206085652053103210a08560856582a052408153803180825081502150) = box36653_10_gram300_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0xa685a36565326032325053a8a36553a8a3656520a685608565206085652053103210a08560856582a052408153803180825081502150 box36653_10_gram300_run0_eq (run_from_eq row36653Orientation.signs 8 11 0xa685a36565326032325053a8a36553a8a3656520a685608565206085652053103210a0856085 box36653_10_gram300_run8_eq (run_from_eq row36653Orientation.signs 8 3 0xa685a36565326032325053a8a36553a8a3656520a685 box36653_10_gram300_run16_eq (box36653_10_gram300_run24_eq)))

private def box36653_10_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram300_run24 0 0 0 8 (23591716447107) false).map Grid.toRows)
private def box36653_10_gram300_left : Option (Grid 11) := box36653_10_gram300_leftRows.map Grid.ofRows
private theorem box36653_10_gram300_left_eq : splitChild? row36653Orientation.signs box36653_10_gram300_run24 0 0 0 8 (23591716447107) false = box36653_10_gram300_left := by decide +kernel

private def box36653_10_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram300_run24 0 0 0 8 (23591716447107) true).map Grid.toRows)
private def box36653_10_gram300_right : Option (Grid 11) := box36653_10_gram300_rightRows.map Grid.ofRows
private theorem box36653_10_gram300_right_eq : splitChild? row36653Orientation.signs box36653_10_gram300_run24 0 0 0 8 (23591716447107) true = box36653_10_gram300_right := by decide +kernel

private def box36653_10_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram300_left.bind (run row36653Orientation.signs 8 0x42104286408660844051648054806450652054a660854051a68065805480))).map Grid.toRows)
private def box36653_10_gram301_run0 : Option (Grid 11) := box36653_10_gram301_run0Rows.map Grid.ofRows
private theorem box36653_10_gram301_run0_eq : (box36653_10_gram300_left.bind (run row36653Orientation.signs 8 0x42104286408660844051648054806450652054a660854051a68065805480)) = box36653_10_gram301_run0 := by decide +kernel

private def box36653_10_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram301_run0.bind (run row36653Orientation.signs 7 0x4210428640866084405164805480))).map Grid.toRows)
private def box36653_10_gram301_run8 : Option (Grid 11) := box36653_10_gram301_run8Rows.map Grid.ofRows
private theorem box36653_10_gram301_run8_eq : (box36653_10_gram301_run0.bind (run row36653Orientation.signs 7 0x4210428640866084405164805480)) = box36653_10_gram301_run8 := by decide +kernel

private theorem box36653_10_gram301_run : box36653_10_gram300_left.bind (run row36653Orientation.signs 15 0x42104286408660844051648054806450652054a660854051a68065805480) = box36653_10_gram301_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x42104286408660844051648054806450652054a660854051a68065805480 box36653_10_gram301_run0_eq (box36653_10_gram301_run8_eq)

def box36653_10_gram301 : Tree 11 := .close 15 0x42104286408660844051648054806450652054a660854051a68065805480
private theorem box36653_10_gram301_checked : box36653_10_gram301.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram300_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram301_run (by decide +kernel)

private def box36653_10_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram300_right.bind (run row36653Orientation.signs 8 0x654065205410408660a4405164a054a0a680a480a085a08340515480))).map Grid.toRows)
private def box36653_10_gram302_run0 : Option (Grid 11) := box36653_10_gram302_run0Rows.map Grid.ofRows
private theorem box36653_10_gram302_run0_eq : (box36653_10_gram300_right.bind (run row36653Orientation.signs 8 0x654065205410408660a4405164a054a0a680a480a085a08340515480)) = box36653_10_gram302_run0 := by decide +kernel

private def box36653_10_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram302_run0.bind (run row36653Orientation.signs 6 0x654065205410408660a44051))).map Grid.toRows)
private def box36653_10_gram302_run8 : Option (Grid 11) := box36653_10_gram302_run8Rows.map Grid.ofRows
private theorem box36653_10_gram302_run8_eq : (box36653_10_gram302_run0.bind (run row36653Orientation.signs 6 0x654065205410408660a44051)) = box36653_10_gram302_run8 := by decide +kernel

private theorem box36653_10_gram302_run : box36653_10_gram300_right.bind (run row36653Orientation.signs 14 0x654065205410408660a4405164a054a0a680a480a085a08340515480) = box36653_10_gram302_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x654065205410408660a4405164a054a0a680a480a085a08340515480 box36653_10_gram302_run0_eq (box36653_10_gram302_run8_eq)

def box36653_10_gram302 : Tree 11 := .close 14 0x654065205410408660a4405164a054a0a680a480a085a08340515480
private theorem box36653_10_gram302_checked : box36653_10_gram302.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram300_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram302_run (by decide +kernel)

def box36653_10_gram300 : Tree 11 := .split 27 0xa685a36565326032325053a8a36553a8a3656520a685608565206085652053103210a08560856582a052408153803180825081502150 0 8 (23591716447107) box36653_10_gram301 box36653_10_gram302
private theorem box36653_10_gram300_checked : box36653_10_gram300.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram298_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram300_run box36653_10_gram300_left_eq box36653_10_gram300_right_eq box36653_10_gram301_checked box36653_10_gram302_checked

def box36653_10_gram298 : Tree 11 := .split 2 0xa2858250 0 5 (123794306852360) box36653_10_gram299 box36653_10_gram300
private theorem box36653_10_gram298_checked : box36653_10_gram298.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram297_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram298_run box36653_10_gram298_left_eq box36653_10_gram298_right_eq box36653_10_gram299_checked box36653_10_gram300_checked

private def box36653_10_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram297_right.bind (run row36653Orientation.signs 8 0x54205410428640868265658460848064603254a140516580648054803260825085406520642042866084a15442514051548064506520608540515480652060856582408182508150))).map Grid.toRows)
private def box36653_10_gram303_run0 : Option (Grid 11) := box36653_10_gram303_run0Rows.map Grid.ofRows
private theorem box36653_10_gram303_run0_eq : (box36653_10_gram297_right.bind (run row36653Orientation.signs 8 0x54205410428640868265658460848064603254a140516580648054803260825085406520642042866084a15442514051548064506520608540515480652060856582408182508150)) = box36653_10_gram303_run0 := by decide +kernel

private def box36653_10_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram303_run0.bind (run row36653Orientation.signs 8 0x54205410428640868265658460848064603254a140516580648054803260825085406520642042866084a154425140515480645065206085))).map Grid.toRows)
private def box36653_10_gram303_run8 : Option (Grid 11) := box36653_10_gram303_run8Rows.map Grid.ofRows
private theorem box36653_10_gram303_run8_eq : (box36653_10_gram303_run0.bind (run row36653Orientation.signs 8 0x54205410428640868265658460848064603254a140516580648054803260825085406520642042866084a154425140515480645065206085)) = box36653_10_gram303_run8 := by decide +kernel

private def box36653_10_gram303_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram303_run8.bind (run row36653Orientation.signs 8 0x54205410428640868265658460848064603254a14051658064805480326082508540652064204286))).map Grid.toRows)
private def box36653_10_gram303_run16 : Option (Grid 11) := box36653_10_gram303_run16Rows.map Grid.ofRows
private theorem box36653_10_gram303_run16_eq : (box36653_10_gram303_run8.bind (run row36653Orientation.signs 8 0x54205410428640868265658460848064603254a14051658064805480326082508540652064204286)) = box36653_10_gram303_run16 := by decide +kernel

private def box36653_10_gram303_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram303_run16.bind (run row36653Orientation.signs 8 0x54205410428640868265658460848064603254a140516580))).map Grid.toRows)
private def box36653_10_gram303_run24 : Option (Grid 11) := box36653_10_gram303_run24Rows.map Grid.ofRows
private theorem box36653_10_gram303_run24_eq : (box36653_10_gram303_run16.bind (run row36653Orientation.signs 8 0x54205410428640868265658460848064603254a140516580)) = box36653_10_gram303_run24 := by decide +kernel

private def box36653_10_gram303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram303_run24.bind (run row36653Orientation.signs 4 0x5420541042864086))).map Grid.toRows)
private def box36653_10_gram303_run32 : Option (Grid 11) := box36653_10_gram303_run32Rows.map Grid.ofRows
private theorem box36653_10_gram303_run32_eq : (box36653_10_gram303_run24.bind (run row36653Orientation.signs 4 0x5420541042864086)) = box36653_10_gram303_run32 := by decide +kernel

private theorem box36653_10_gram303_run : box36653_10_gram297_right.bind (run row36653Orientation.signs 36 0x54205410428640868265658460848064603254a140516580648054803260825085406520642042866084a15442514051548064506520608540515480652060856582408182508150) = box36653_10_gram303_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x54205410428640868265658460848064603254a140516580648054803260825085406520642042866084a15442514051548064506520608540515480652060856582408182508150 box36653_10_gram303_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x54205410428640868265658460848064603254a140516580648054803260825085406520642042866084a154425140515480645065206085 box36653_10_gram303_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x54205410428640868265658460848064603254a14051658064805480326082508540652064204286 box36653_10_gram303_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x54205410428640868265658460848064603254a140516580 box36653_10_gram303_run24_eq (box36653_10_gram303_run32_eq))))

def box36653_10_gram303 : Tree 11 := .close 36 0x54205410428640868265658460848064603254a140516580648054803260825085406520642042866084a15442514051548064506520608540515480652060856582408182508150
private theorem box36653_10_gram303_checked : box36653_10_gram303.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram297_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram303_run (by decide +kernel)

def box36653_10_gram297 : Tree 11 := .split 0 0x0 5 8 (-48642364048421) box36653_10_gram298 box36653_10_gram303
private theorem box36653_10_gram297_checked : box36653_10_gram297.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram296_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram297_run box36653_10_gram297_left_eq box36653_10_gram297_right_eq box36653_10_gram298_checked box36653_10_gram303_checked

private theorem box36653_10_gram304_run : box36653_10_gram296_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram296_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram296_right

private def box36653_10_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram296_right 0 0 5 8 (-48642364048421) false).map Grid.toRows)
private def box36653_10_gram304_left : Option (Grid 11) := box36653_10_gram304_leftRows.map Grid.ofRows
private theorem box36653_10_gram304_left_eq : splitChild? row36653Orientation.signs box36653_10_gram296_right 0 0 5 8 (-48642364048421) false = box36653_10_gram304_left := by decide +kernel

private def box36653_10_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram296_right 0 0 5 8 (-48642364048421) true).map Grid.toRows)
private def box36653_10_gram304_right : Option (Grid 11) := box36653_10_gram304_rightRows.map Grid.ofRows
private theorem box36653_10_gram304_right_eq : splitChild? row36653Orientation.signs box36653_10_gram296_right 0 0 5 8 (-48642364048421) true = box36653_10_gram304_right := by decide +kernel

private def box36653_10_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram304_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_10_gram305_run0 : Option (Grid 11) := box36653_10_gram305_run0Rows.map Grid.ofRows
private theorem box36653_10_gram305_run0_eq : (box36653_10_gram304_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_10_gram305_run0 := by decide +kernel

private theorem box36653_10_gram305_run : box36653_10_gram304_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_10_gram305_run0 :=
  box36653_10_gram305_run0_eq

private def box36653_10_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram305_run0 0 0 0 8 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram305_left : Option (Grid 11) := box36653_10_gram305_leftRows.map Grid.ofRows
private theorem box36653_10_gram305_left_eq : splitChild? row36653Orientation.signs box36653_10_gram305_run0 0 0 0 8 (73693011649733) false = box36653_10_gram305_left := by decide +kernel

private def box36653_10_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram305_run0 0 0 0 8 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram305_right : Option (Grid 11) := box36653_10_gram305_rightRows.map Grid.ofRows
private theorem box36653_10_gram305_right_eq : splitChild? row36653Orientation.signs box36653_10_gram305_run0 0 0 0 8 (73693011649733) true = box36653_10_gram305_right := by decide +kernel

private def box36653_10_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram305_left.bind (run row36653Orientation.signs 2 0x31808150))).map Grid.toRows)
private def box36653_10_gram306_run0 : Option (Grid 11) := box36653_10_gram306_run0Rows.map Grid.ofRows
private theorem box36653_10_gram306_run0_eq : (box36653_10_gram305_left.bind (run row36653Orientation.signs 2 0x31808150)) = box36653_10_gram306_run0 := by decide +kernel

private theorem box36653_10_gram306_run : box36653_10_gram305_left.bind (run row36653Orientation.signs 2 0x31808150) = box36653_10_gram306_run0 :=
  box36653_10_gram306_run0_eq

private def box36653_10_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram306_run0 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram306_left : Option (Grid 11) := box36653_10_gram306_leftRows.map Grid.ofRows
private theorem box36653_10_gram306_left_eq : splitChild? row36653Orientation.signs box36653_10_gram306_run0 0 0 0 5 (123794306852360) false = box36653_10_gram306_left := by decide +kernel

private def box36653_10_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram306_run0 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram306_right : Option (Grid 11) := box36653_10_gram306_rightRows.map Grid.ofRows
private theorem box36653_10_gram306_right_eq : splitChild? row36653Orientation.signs box36653_10_gram306_run0 0 0 0 5 (123794306852360) true = box36653_10_gram306_right := by decide +kernel

private def box36653_10_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram306_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a083405154804380a085a05240515480a285408182508150))).map Grid.toRows)
private def box36653_10_gram307_run0 : Option (Grid 11) := box36653_10_gram307_run0Rows.map Grid.ofRows
private theorem box36653_10_gram307_run0_eq : (box36653_10_gram306_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a083405154804380a085a05240515480a285408182508150)) = box36653_10_gram307_run0 := by decide +kernel

private def box36653_10_gram307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram307_run0.bind (run row36653Orientation.signs 7 0x80a5a083a340a083405154804380))).map Grid.toRows)
private def box36653_10_gram307_run8 : Option (Grid 11) := box36653_10_gram307_run8Rows.map Grid.ofRows
private theorem box36653_10_gram307_run8_eq : (box36653_10_gram307_run0.bind (run row36653Orientation.signs 7 0x80a5a083a340a083405154804380)) = box36653_10_gram307_run8 := by decide +kernel

private theorem box36653_10_gram307_run : box36653_10_gram306_left.bind (run row36653Orientation.signs 15 0x80a5a083a340a083405154804380a085a05240515480a285408182508150) = box36653_10_gram307_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x80a5a083a340a083405154804380a085a05240515480a285408182508150 box36653_10_gram307_run0_eq (box36653_10_gram307_run8_eq)

def box36653_10_gram307 : Tree 11 := .close 15 0x80a5a083a340a083405154804380a085a05240515480a285408182508150
private theorem box36653_10_gram307_checked : box36653_10_gram307.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram306_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram307_run (by decide +kernel)

private def box36653_10_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram306_right.bind (run row36653Orientation.signs 3 0x405121505310))).map Grid.toRows)
private def box36653_10_gram308_run0 : Option (Grid 11) := box36653_10_gram308_run0Rows.map Grid.ofRows
private theorem box36653_10_gram308_run0_eq : (box36653_10_gram306_right.bind (run row36653Orientation.signs 3 0x405121505310)) = box36653_10_gram308_run0 := by decide +kernel

private theorem box36653_10_gram308_run : box36653_10_gram306_right.bind (run row36653Orientation.signs 3 0x405121505310) = box36653_10_gram308_run0 :=
  box36653_10_gram308_run0_eq

private def box36653_10_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram308_run0 0 0 5 8 (-73693011649734) false).map Grid.toRows)
private def box36653_10_gram308_left : Option (Grid 11) := box36653_10_gram308_leftRows.map Grid.ofRows
private theorem box36653_10_gram308_left_eq : splitChild? row36653Orientation.signs box36653_10_gram308_run0 0 0 5 8 (-73693011649734) false = box36653_10_gram308_left := by decide +kernel

private def box36653_10_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram308_run0 0 0 5 8 (-73693011649734) true).map Grid.toRows)
private def box36653_10_gram308_right : Option (Grid 11) := box36653_10_gram308_rightRows.map Grid.ofRows
private theorem box36653_10_gram308_right_eq : splitChild? row36653Orientation.signs box36653_10_gram308_run0 0 0 5 8 (-73693011649734) true = box36653_10_gram308_right := by decide +kernel

private def box36653_10_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram308_left.bind (run row36653Orientation.signs 8 0x853053a8a365a364438053a840515480a68565824081538082508150))).map Grid.toRows)
private def box36653_10_gram309_run0 : Option (Grid 11) := box36653_10_gram309_run0Rows.map Grid.ofRows
private theorem box36653_10_gram309_run0_eq : (box36653_10_gram308_left.bind (run row36653Orientation.signs 8 0x853053a8a365a364438053a840515480a68565824081538082508150)) = box36653_10_gram309_run0 := by decide +kernel

private def box36653_10_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram309_run0.bind (run row36653Orientation.signs 6 0x853053a8a365a364438053a8))).map Grid.toRows)
private def box36653_10_gram309_run8 : Option (Grid 11) := box36653_10_gram309_run8Rows.map Grid.ofRows
private theorem box36653_10_gram309_run8_eq : (box36653_10_gram309_run0.bind (run row36653Orientation.signs 6 0x853053a8a365a364438053a8)) = box36653_10_gram309_run8 := by decide +kernel

private theorem box36653_10_gram309_run : box36653_10_gram308_left.bind (run row36653Orientation.signs 14 0x853053a8a365a364438053a840515480a68565824081538082508150) = box36653_10_gram309_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x853053a8a365a364438053a840515480a68565824081538082508150 box36653_10_gram309_run0_eq (box36653_10_gram309_run8_eq)

def box36653_10_gram309 : Tree 11 := .close 14 0x853053a8a365a364438053a840515480a68565824081538082508150
private theorem box36653_10_gram309_checked : box36653_10_gram309.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram308_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram309_run (by decide +kernel)

private def box36653_10_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram308_right.bind (run row36653Orientation.signs 8 0x2154546342636453425365324380325053a8a365a38454a142514051548043806520321053a8a685a1856085658240515480538082508150))).map Grid.toRows)
private def box36653_10_gram310_run0 : Option (Grid 11) := box36653_10_gram310_run0Rows.map Grid.ofRows
private theorem box36653_10_gram310_run0_eq : (box36653_10_gram308_right.bind (run row36653Orientation.signs 8 0x2154546342636453425365324380325053a8a365a38454a142514051548043806520321053a8a685a1856085658240515480538082508150)) = box36653_10_gram310_run0 := by decide +kernel

private def box36653_10_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram310_run0.bind (run row36653Orientation.signs 8 0x2154546342636453425365324380325053a8a365a38454a142514051548043806520321053a8a685))).map Grid.toRows)
private def box36653_10_gram310_run8 : Option (Grid 11) := box36653_10_gram310_run8Rows.map Grid.ofRows
private theorem box36653_10_gram310_run8_eq : (box36653_10_gram310_run0.bind (run row36653Orientation.signs 8 0x2154546342636453425365324380325053a8a365a38454a142514051548043806520321053a8a685)) = box36653_10_gram310_run8 := by decide +kernel

private def box36653_10_gram310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram310_run8.bind (run row36653Orientation.signs 8 0x2154546342636453425365324380325053a8a365a38454a1))).map Grid.toRows)
private def box36653_10_gram310_run16 : Option (Grid 11) := box36653_10_gram310_run16Rows.map Grid.ofRows
private theorem box36653_10_gram310_run16_eq : (box36653_10_gram310_run8.bind (run row36653Orientation.signs 8 0x2154546342636453425365324380325053a8a365a38454a1)) = box36653_10_gram310_run16 := by decide +kernel

private def box36653_10_gram310_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram310_run16.bind (run row36653Orientation.signs 4 0x2154546342636453))).map Grid.toRows)
private def box36653_10_gram310_run24 : Option (Grid 11) := box36653_10_gram310_run24Rows.map Grid.ofRows
private theorem box36653_10_gram310_run24_eq : (box36653_10_gram310_run16.bind (run row36653Orientation.signs 4 0x2154546342636453)) = box36653_10_gram310_run24 := by decide +kernel

private theorem box36653_10_gram310_run : box36653_10_gram308_right.bind (run row36653Orientation.signs 28 0x2154546342636453425365324380325053a8a365a38454a142514051548043806520321053a8a685a1856085658240515480538082508150) = box36653_10_gram310_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x2154546342636453425365324380325053a8a365a38454a142514051548043806520321053a8a685a1856085658240515480538082508150 box36653_10_gram310_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x2154546342636453425365324380325053a8a365a38454a142514051548043806520321053a8a685 box36653_10_gram310_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x2154546342636453425365324380325053a8a365a38454a1 box36653_10_gram310_run16_eq (box36653_10_gram310_run24_eq)))

def box36653_10_gram310 : Tree 11 := .close 28 0x2154546342636453425365324380325053a8a365a38454a142514051548043806520321053a8a685a1856085658240515480538082508150
private theorem box36653_10_gram310_checked : box36653_10_gram310.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram308_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram310_run (by decide +kernel)

def box36653_10_gram308 : Tree 11 := .split 3 0x405121505310 5 8 (-73693011649734) box36653_10_gram309 box36653_10_gram310
private theorem box36653_10_gram308_checked : box36653_10_gram308.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram306_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram308_run box36653_10_gram308_left_eq box36653_10_gram308_right_eq box36653_10_gram309_checked box36653_10_gram310_checked

def box36653_10_gram306 : Tree 11 := .split 2 0x31808150 0 5 (123794306852360) box36653_10_gram307 box36653_10_gram308
private theorem box36653_10_gram306_checked : box36653_10_gram306.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram305_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram306_run box36653_10_gram306_left_eq box36653_10_gram306_right_eq box36653_10_gram307_checked box36653_10_gram308_checked

private def box36653_10_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram305_right.bind (run row36653Orientation.signs 2 0x31808150))).map Grid.toRows)
private def box36653_10_gram311_run0 : Option (Grid 11) := box36653_10_gram311_run0Rows.map Grid.ofRows
private theorem box36653_10_gram311_run0_eq : (box36653_10_gram305_right.bind (run row36653Orientation.signs 2 0x31808150)) = box36653_10_gram311_run0 := by decide +kernel

private theorem box36653_10_gram311_run : box36653_10_gram305_right.bind (run row36653Orientation.signs 2 0x31808150) = box36653_10_gram311_run0 :=
  box36653_10_gram311_run0_eq

private def box36653_10_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram311_run0 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram311_left : Option (Grid 11) := box36653_10_gram311_leftRows.map Grid.ofRows
private theorem box36653_10_gram311_left_eq : splitChild? row36653Orientation.signs box36653_10_gram311_run0 0 0 0 5 (123794306852360) false = box36653_10_gram311_left := by decide +kernel

private def box36653_10_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram311_run0 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram311_right : Option (Grid 11) := box36653_10_gram311_rightRows.map Grid.ofRows
private theorem box36653_10_gram311_right_eq : splitChild? row36653Orientation.signs box36653_10_gram311_run0 0 0 0 5 (123794306852360) true = box36653_10_gram311_right := by decide +kernel

private def box36653_10_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram311_left.bind (run row36653Orientation.signs 1 0x5310))).map Grid.toRows)
private def box36653_10_gram312_run0 : Option (Grid 11) := box36653_10_gram312_run0Rows.map Grid.ofRows
private theorem box36653_10_gram312_run0_eq : (box36653_10_gram311_left.bind (run row36653Orientation.signs 1 0x5310)) = box36653_10_gram312_run0 := by decide +kernel

private theorem box36653_10_gram312_run : box36653_10_gram311_left.bind (run row36653Orientation.signs 1 0x5310) = box36653_10_gram312_run0 :=
  box36653_10_gram312_run0_eq

private def box36653_10_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram312_run0 0 0 5 8 (-73693011649734) false).map Grid.toRows)
private def box36653_10_gram312_left : Option (Grid 11) := box36653_10_gram312_leftRows.map Grid.ofRows
private theorem box36653_10_gram312_left_eq : splitChild? row36653Orientation.signs box36653_10_gram312_run0 0 0 5 8 (-73693011649734) false = box36653_10_gram312_left := by decide +kernel

private def box36653_10_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram312_run0 0 0 5 8 (-73693011649734) true).map Grid.toRows)
private def box36653_10_gram312_right : Option (Grid 11) := box36653_10_gram312_rightRows.map Grid.ofRows
private theorem box36653_10_gram312_right_eq : splitChild? row36653Orientation.signs box36653_10_gram312_run0 0 0 5 8 (-73693011649734) true = box36653_10_gram312_right := by decide +kernel

private def box36653_10_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram312_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_10_gram313_run0 : Option (Grid 11) := box36653_10_gram313_run0Rows.map Grid.ofRows
private theorem box36653_10_gram313_run0_eq : (box36653_10_gram312_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250)) = box36653_10_gram313_run0 := by decide +kernel

private theorem box36653_10_gram313_run : box36653_10_gram312_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250) = box36653_10_gram313_run0 :=
  box36653_10_gram313_run0_eq

def box36653_10_gram313 : Tree 11 := .close 7 0xa083a350a085a052a28553808250
private theorem box36653_10_gram313_checked : box36653_10_gram313.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram312_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram313_run (by decide +kernel)

private def box36653_10_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram312_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_10_gram314_run0 : Option (Grid 11) := box36653_10_gram314_run0Rows.map Grid.ofRows
private theorem box36653_10_gram314_run0_eq : (box36653_10_gram312_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_10_gram314_run0 := by decide +kernel

private theorem box36653_10_gram314_run : box36653_10_gram312_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_10_gram314_run0 :=
  box36653_10_gram314_run0_eq

def box36653_10_gram314 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_10_gram314_checked : box36653_10_gram314.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram312_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram314_run (by decide +kernel)

def box36653_10_gram312 : Tree 11 := .split 1 0x5310 5 8 (-73693011649734) box36653_10_gram313 box36653_10_gram314
private theorem box36653_10_gram312_checked : box36653_10_gram312.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram311_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram312_run box36653_10_gram312_left_eq box36653_10_gram312_right_eq box36653_10_gram313_checked box36653_10_gram314_checked

private def box36653_10_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram311_right.bind (run row36653Orientation.signs 2 0x40515310))).map Grid.toRows)
private def box36653_10_gram315_run0 : Option (Grid 11) := box36653_10_gram315_run0Rows.map Grid.ofRows
private theorem box36653_10_gram315_run0_eq : (box36653_10_gram311_right.bind (run row36653Orientation.signs 2 0x40515310)) = box36653_10_gram315_run0 := by decide +kernel

private theorem box36653_10_gram315_run : box36653_10_gram311_right.bind (run row36653Orientation.signs 2 0x40515310) = box36653_10_gram315_run0 :=
  box36653_10_gram315_run0_eq

private def box36653_10_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram315_run0 0 0 5 8 (-73693011649734) false).map Grid.toRows)
private def box36653_10_gram315_left : Option (Grid 11) := box36653_10_gram315_leftRows.map Grid.ofRows
private theorem box36653_10_gram315_left_eq : splitChild? row36653Orientation.signs box36653_10_gram315_run0 0 0 5 8 (-73693011649734) false = box36653_10_gram315_left := by decide +kernel

private def box36653_10_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram315_run0 0 0 5 8 (-73693011649734) true).map Grid.toRows)
private def box36653_10_gram315_right : Option (Grid 11) := box36653_10_gram315_rightRows.map Grid.ofRows
private theorem box36653_10_gram315_right_eq : splitChild? row36653Orientation.signs box36653_10_gram315_run0 0 0 5 8 (-73693011649734) true = box36653_10_gram315_right := by decide +kernel

private def box36653_10_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram315_left.bind (run row36653Orientation.signs 6 0xa350a085a052a28553808250))).map Grid.toRows)
private def box36653_10_gram316_run0 : Option (Grid 11) := box36653_10_gram316_run0Rows.map Grid.ofRows
private theorem box36653_10_gram316_run0_eq : (box36653_10_gram315_left.bind (run row36653Orientation.signs 6 0xa350a085a052a28553808250)) = box36653_10_gram316_run0 := by decide +kernel

private theorem box36653_10_gram316_run : box36653_10_gram315_left.bind (run row36653Orientation.signs 6 0xa350a085a052a28553808250) = box36653_10_gram316_run0 :=
  box36653_10_gram316_run0_eq

private def box36653_10_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram316_run0 0 0 0 8 (86218335450390) false).map Grid.toRows)
private def box36653_10_gram316_left : Option (Grid 11) := box36653_10_gram316_leftRows.map Grid.ofRows
private theorem box36653_10_gram316_left_eq : splitChild? row36653Orientation.signs box36653_10_gram316_run0 0 0 0 8 (86218335450390) false = box36653_10_gram316_left := by decide +kernel

private def box36653_10_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram316_run0 0 0 0 8 (86218335450390) true).map Grid.toRows)
private def box36653_10_gram316_right : Option (Grid 11) := box36653_10_gram316_rightRows.map Grid.ofRows
private theorem box36653_10_gram316_right_eq : splitChild? row36653Orientation.signs box36653_10_gram316_run0 0 0 0 8 (86218335450390) true = box36653_10_gram316_right := by decide +kernel

private def box36653_10_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram316_left.bind (run row36653Orientation.signs 8 0x83a0a380a340a085a083408143808150))).map Grid.toRows)
private def box36653_10_gram317_run0 : Option (Grid 11) := box36653_10_gram317_run0Rows.map Grid.ofRows
private theorem box36653_10_gram317_run0_eq : (box36653_10_gram316_left.bind (run row36653Orientation.signs 8 0x83a0a380a340a085a083408143808150)) = box36653_10_gram317_run0 := by decide +kernel

private theorem box36653_10_gram317_run : box36653_10_gram316_left.bind (run row36653Orientation.signs 8 0x83a0a380a340a085a083408143808150) = box36653_10_gram317_run0 :=
  box36653_10_gram317_run0_eq

def box36653_10_gram317 : Tree 11 := .close 8 0x83a0a380a340a085a083408143808150
private theorem box36653_10_gram317_checked : box36653_10_gram317.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram316_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram317_run (by decide +kernel)

private def box36653_10_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram316_right.bind (run row36653Orientation.signs 6 0x83a0a380a340a085a0834380))).map Grid.toRows)
private def box36653_10_gram318_run0 : Option (Grid 11) := box36653_10_gram318_run0Rows.map Grid.ofRows
private theorem box36653_10_gram318_run0_eq : (box36653_10_gram316_right.bind (run row36653Orientation.signs 6 0x83a0a380a340a085a0834380)) = box36653_10_gram318_run0 := by decide +kernel

private theorem box36653_10_gram318_run : box36653_10_gram316_right.bind (run row36653Orientation.signs 6 0x83a0a380a340a085a0834380) = box36653_10_gram318_run0 :=
  box36653_10_gram318_run0_eq

def box36653_10_gram318 : Tree 11 := .close 6 0x83a0a380a340a085a0834380
private theorem box36653_10_gram318_checked : box36653_10_gram318.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram316_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram318_run (by decide +kernel)

def box36653_10_gram316 : Tree 11 := .split 6 0xa350a085a052a28553808250 0 8 (86218335450390) box36653_10_gram317 box36653_10_gram318
private theorem box36653_10_gram316_checked : box36653_10_gram316.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram315_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram316_run box36653_10_gram316_left_eq box36653_10_gram316_right_eq box36653_10_gram317_checked box36653_10_gram318_checked

private def box36653_10_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram315_right.bind (run row36653Orientation.signs 8 0xa083a340a085a0524380a285405154808250))).map Grid.toRows)
private def box36653_10_gram319_run0 : Option (Grid 11) := box36653_10_gram319_run0Rows.map Grid.ofRows
private theorem box36653_10_gram319_run0_eq : (box36653_10_gram315_right.bind (run row36653Orientation.signs 8 0xa083a340a085a0524380a285405154808250)) = box36653_10_gram319_run0 := by decide +kernel

private def box36653_10_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram319_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_10_gram319_run8 : Option (Grid 11) := box36653_10_gram319_run8Rows.map Grid.ofRows
private theorem box36653_10_gram319_run8_eq : (box36653_10_gram319_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_10_gram319_run8 := by decide +kernel

private theorem box36653_10_gram319_run : box36653_10_gram315_right.bind (run row36653Orientation.signs 9 0xa083a340a085a0524380a285405154808250) = box36653_10_gram319_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a340a085a0524380a285405154808250 box36653_10_gram319_run0_eq (box36653_10_gram319_run8_eq)

def box36653_10_gram319 : Tree 11 := .close 9 0xa083a340a085a0524380a285405154808250
private theorem box36653_10_gram319_checked : box36653_10_gram319.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram315_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram319_run (by decide +kernel)

def box36653_10_gram315 : Tree 11 := .split 2 0x40515310 5 8 (-73693011649734) box36653_10_gram316 box36653_10_gram319
private theorem box36653_10_gram315_checked : box36653_10_gram315.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram311_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram315_run box36653_10_gram315_left_eq box36653_10_gram315_right_eq box36653_10_gram316_checked box36653_10_gram319_checked

def box36653_10_gram311 : Tree 11 := .split 2 0x31808150 0 5 (123794306852360) box36653_10_gram312 box36653_10_gram315
private theorem box36653_10_gram311_checked : box36653_10_gram311.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram305_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram311_run box36653_10_gram311_left_eq box36653_10_gram311_right_eq box36653_10_gram312_checked box36653_10_gram315_checked

def box36653_10_gram305 : Tree 11 := .split 1 0x53a8 0 8 (73693011649733) box36653_10_gram306 box36653_10_gram311
private theorem box36653_10_gram305_checked : box36653_10_gram305.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram304_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram305_run box36653_10_gram305_left_eq box36653_10_gram305_right_eq box36653_10_gram306_checked box36653_10_gram311_checked

private theorem box36653_10_gram320_run : box36653_10_gram304_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram304_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram304_right

private def box36653_10_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram304_right 0 0 0 8 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram320_left : Option (Grid 11) := box36653_10_gram320_leftRows.map Grid.ofRows
private theorem box36653_10_gram320_left_eq : splitChild? row36653Orientation.signs box36653_10_gram304_right 0 0 0 8 (73693011649733) false = box36653_10_gram320_left := by decide +kernel

private def box36653_10_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram304_right 0 0 0 8 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram320_right : Option (Grid 11) := box36653_10_gram320_rightRows.map Grid.ofRows
private theorem box36653_10_gram320_right_eq : splitChild? row36653Orientation.signs box36653_10_gram304_right 0 0 0 8 (73693011649733) true = box36653_10_gram320_right := by decide +kernel

private def box36653_10_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram320_left.bind (run row36653Orientation.signs 8 0x20a4a25442634051a480324054204263a052a240324042866483a0834380a340a0524251405154804380a285405154808250))).map Grid.toRows)
private def box36653_10_gram321_run0 : Option (Grid 11) := box36653_10_gram321_run0Rows.map Grid.ofRows
private theorem box36653_10_gram321_run0_eq : (box36653_10_gram320_left.bind (run row36653Orientation.signs 8 0x20a4a25442634051a480324054204263a052a240324042866483a0834380a340a0524251405154804380a285405154808250)) = box36653_10_gram321_run0 := by decide +kernel

private def box36653_10_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram321_run0.bind (run row36653Orientation.signs 8 0x20a4a25442634051a480324054204263a052a240324042866483a0834380a340a052))).map Grid.toRows)
private def box36653_10_gram321_run8 : Option (Grid 11) := box36653_10_gram321_run8Rows.map Grid.ofRows
private theorem box36653_10_gram321_run8_eq : (box36653_10_gram321_run0.bind (run row36653Orientation.signs 8 0x20a4a25442634051a480324054204263a052a240324042866483a0834380a340a052)) = box36653_10_gram321_run8 := by decide +kernel

private def box36653_10_gram321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram321_run8.bind (run row36653Orientation.signs 8 0x20a4a25442634051a480324054204263a052))).map Grid.toRows)
private def box36653_10_gram321_run16 : Option (Grid 11) := box36653_10_gram321_run16Rows.map Grid.ofRows
private theorem box36653_10_gram321_run16_eq : (box36653_10_gram321_run8.bind (run row36653Orientation.signs 8 0x20a4a25442634051a480324054204263a052)) = box36653_10_gram321_run16 := by decide +kernel

private def box36653_10_gram321_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram321_run16.bind (run row36653Orientation.signs 1 0x20a4))).map Grid.toRows)
private def box36653_10_gram321_run24 : Option (Grid 11) := box36653_10_gram321_run24Rows.map Grid.ofRows
private theorem box36653_10_gram321_run24_eq : (box36653_10_gram321_run16.bind (run row36653Orientation.signs 1 0x20a4)) = box36653_10_gram321_run24 := by decide +kernel

private theorem box36653_10_gram321_run : box36653_10_gram320_left.bind (run row36653Orientation.signs 25 0x20a4a25442634051a480324054204263a052a240324042866483a0834380a340a0524251405154804380a285405154808250) = box36653_10_gram321_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x20a4a25442634051a480324054204263a052a240324042866483a0834380a340a0524251405154804380a285405154808250 box36653_10_gram321_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x20a4a25442634051a480324054204263a052a240324042866483a0834380a340a052 box36653_10_gram321_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x20a4a25442634051a480324054204263a052 box36653_10_gram321_run16_eq (box36653_10_gram321_run24_eq)))

def box36653_10_gram321 : Tree 11 := .close 25 0x20a4a25442634051a480324054204263a052a240324042866483a0834380a340a0524251405154804380a285405154808250
private theorem box36653_10_gram321_checked : box36653_10_gram321.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram320_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram321_run (by decide +kernel)

private def box36653_10_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram320_right.bind (run row36653Orientation.signs 8 0x4251542021a521a4a1544263425140514380a240324054204263405154a0438032404286a05254a14251405164a054a0a2404286a1546483a0834380a340a083a052405154804380a2854251405154808250))).map Grid.toRows)
private def box36653_10_gram322_run0 : Option (Grid 11) := box36653_10_gram322_run0Rows.map Grid.ofRows
private theorem box36653_10_gram322_run0_eq : (box36653_10_gram320_right.bind (run row36653Orientation.signs 8 0x4251542021a521a4a1544263425140514380a240324054204263405154a0438032404286a05254a14251405164a054a0a2404286a1546483a0834380a340a083a052405154804380a2854251405154808250)) = box36653_10_gram322_run0 := by decide +kernel

private def box36653_10_gram322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram322_run0.bind (run row36653Orientation.signs 8 0x4251542021a521a4a1544263425140514380a240324054204263405154a0438032404286a05254a14251405164a054a0a2404286a1546483a0834380a340a083a052))).map Grid.toRows)
private def box36653_10_gram322_run8 : Option (Grid 11) := box36653_10_gram322_run8Rows.map Grid.ofRows
private theorem box36653_10_gram322_run8_eq : (box36653_10_gram322_run0.bind (run row36653Orientation.signs 8 0x4251542021a521a4a1544263425140514380a240324054204263405154a0438032404286a05254a14251405164a054a0a2404286a1546483a0834380a340a083a052)) = box36653_10_gram322_run8 := by decide +kernel

private def box36653_10_gram322_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram322_run8.bind (run row36653Orientation.signs 8 0x4251542021a521a4a1544263425140514380a240324054204263405154a0438032404286a05254a14251405164a054a0a240))).map Grid.toRows)
private def box36653_10_gram322_run16 : Option (Grid 11) := box36653_10_gram322_run16Rows.map Grid.ofRows
private theorem box36653_10_gram322_run16_eq : (box36653_10_gram322_run8.bind (run row36653Orientation.signs 8 0x4251542021a521a4a1544263425140514380a240324054204263405154a0438032404286a05254a14251405164a054a0a240)) = box36653_10_gram322_run16 := by decide +kernel

private def box36653_10_gram322_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram322_run16.bind (run row36653Orientation.signs 8 0x4251542021a521a4a1544263425140514380a240324054204263405154a043803240))).map Grid.toRows)
private def box36653_10_gram322_run24 : Option (Grid 11) := box36653_10_gram322_run24Rows.map Grid.ofRows
private theorem box36653_10_gram322_run24_eq : (box36653_10_gram322_run16.bind (run row36653Orientation.signs 8 0x4251542021a521a4a1544263425140514380a240324054204263405154a043803240)) = box36653_10_gram322_run24 := by decide +kernel

private def box36653_10_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram322_run24.bind (run row36653Orientation.signs 8 0x4251542021a521a4a1544263425140514380))).map Grid.toRows)
private def box36653_10_gram322_run32 : Option (Grid 11) := box36653_10_gram322_run32Rows.map Grid.ofRows
private theorem box36653_10_gram322_run32_eq : (box36653_10_gram322_run24.bind (run row36653Orientation.signs 8 0x4251542021a521a4a1544263425140514380)) = box36653_10_gram322_run32 := by decide +kernel

private def box36653_10_gram322_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram322_run32.bind (run row36653Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36653_10_gram322_run40 : Option (Grid 11) := box36653_10_gram322_run40Rows.map Grid.ofRows
private theorem box36653_10_gram322_run40_eq : (box36653_10_gram322_run32.bind (run row36653Orientation.signs 1 0x4251)) = box36653_10_gram322_run40 := by decide +kernel

private theorem box36653_10_gram322_run : box36653_10_gram320_right.bind (run row36653Orientation.signs 41 0x4251542021a521a4a1544263425140514380a240324054204263405154a0438032404286a05254a14251405164a054a0a2404286a1546483a0834380a340a083a052405154804380a2854251405154808250) = box36653_10_gram322_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x4251542021a521a4a1544263425140514380a240324054204263405154a0438032404286a05254a14251405164a054a0a2404286a1546483a0834380a340a083a052405154804380a2854251405154808250 box36653_10_gram322_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x4251542021a521a4a1544263425140514380a240324054204263405154a0438032404286a05254a14251405164a054a0a2404286a1546483a0834380a340a083a052 box36653_10_gram322_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x4251542021a521a4a1544263425140514380a240324054204263405154a0438032404286a05254a14251405164a054a0a240 box36653_10_gram322_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x4251542021a521a4a1544263425140514380a240324054204263405154a043803240 box36653_10_gram322_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x4251542021a521a4a1544263425140514380 box36653_10_gram322_run32_eq (box36653_10_gram322_run40_eq)))))

def box36653_10_gram322 : Tree 11 := .close 41 0x4251542021a521a4a1544263425140514380a240324054204263405154a0438032404286a05254a14251405164a054a0a2404286a1546483a0834380a340a083a052405154804380a2854251405154808250
private theorem box36653_10_gram322_checked : box36653_10_gram322.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram320_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram322_run (by decide +kernel)

def box36653_10_gram320 : Tree 11 := .split 0 0x0 0 8 (73693011649733) box36653_10_gram321 box36653_10_gram322
private theorem box36653_10_gram320_checked : box36653_10_gram320.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram304_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram320_run box36653_10_gram320_left_eq box36653_10_gram320_right_eq box36653_10_gram321_checked box36653_10_gram322_checked

def box36653_10_gram304 : Tree 11 := .split 0 0x0 5 8 (-48642364048421) box36653_10_gram305 box36653_10_gram320
private theorem box36653_10_gram304_checked : box36653_10_gram304.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram296_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram304_run box36653_10_gram304_left_eq box36653_10_gram304_right_eq box36653_10_gram305_checked box36653_10_gram320_checked

def box36653_10_gram296 : Tree 11 := .split 1 0x2150 0 8 (48642364048420) box36653_10_gram297 box36653_10_gram304
theorem box36653_10_gram296_checked : box36653_10_gram296.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram295_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram296_run box36653_10_gram296_left_eq box36653_10_gram296_right_eq box36653_10_gram297_checked box36653_10_gram304_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
