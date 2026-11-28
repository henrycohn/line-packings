module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

/-! # Gram checks for row 36653 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_9_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram257_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_9_gram258_run0 : Option (Grid 11) := box36653_9_gram258_run0Rows.map Grid.ofRows
private theorem box36653_9_gram258_run0_eq : (box36653_9_gram257_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_9_gram258_run0 := by decide +kernel

private theorem box36653_9_gram258_run : box36653_9_gram257_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_9_gram258_run0 :=
  box36653_9_gram258_run0_eq

private def box36653_9_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram258_run0 0 0 5 8 (-47626367285480) false).map Grid.toRows)
private def box36653_9_gram258_left : Option (Grid 11) := box36653_9_gram258_leftRows.map Grid.ofRows
private theorem box36653_9_gram258_left_eq : splitChild? row36653Orientation.signs box36653_9_gram258_run0 0 0 5 8 (-47626367285480) false = box36653_9_gram258_left := by decide +kernel

private def box36653_9_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram258_run0 0 0 5 8 (-47626367285480) true).map Grid.toRows)
private def box36653_9_gram258_right : Option (Grid 11) := box36653_9_gram258_rightRows.map Grid.ofRows
private theorem box36653_9_gram258_right_eq : splitChild? row36653Orientation.signs box36653_9_gram258_run0 0 0 5 8 (-47626367285480) true = box36653_9_gram258_right := by decide +kernel

private theorem box36653_9_gram259_run : box36653_9_gram258_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram258_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram258_left

private def box36653_9_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram258_left 0 0 0 8 (47626367285479) false).map Grid.toRows)
private def box36653_9_gram259_left : Option (Grid 11) := box36653_9_gram259_leftRows.map Grid.ofRows
private theorem box36653_9_gram259_left_eq : splitChild? row36653Orientation.signs box36653_9_gram258_left 0 0 0 8 (47626367285479) false = box36653_9_gram259_left := by decide +kernel

private def box36653_9_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram258_left 0 0 0 8 (47626367285479) true).map Grid.toRows)
private def box36653_9_gram259_right : Option (Grid 11) := box36653_9_gram259_rightRows.map Grid.ofRows
private theorem box36653_9_gram259_right_eq : splitChild? row36653Orientation.signs box36653_9_gram258_left 0 0 0 8 (47626367285479) true = box36653_9_gram259_right := by decide +kernel

private def box36653_9_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram259_left.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_9_gram260_run0 : Option (Grid 11) := box36653_9_gram260_run0Rows.map Grid.ofRows
private theorem box36653_9_gram260_run0_eq : (box36653_9_gram259_left.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_9_gram260_run0 := by decide +kernel

private theorem box36653_9_gram260_run : box36653_9_gram259_left.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_9_gram260_run0 :=
  box36653_9_gram260_run0_eq

private def box36653_9_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram260_run0 0 0 0 5 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram260_left : Option (Grid 11) := box36653_9_gram260_leftRows.map Grid.ofRows
private theorem box36653_9_gram260_left_eq : splitChild? row36653Orientation.signs box36653_9_gram260_run0 0 0 0 5 (123071375937892) false = box36653_9_gram260_left := by decide +kernel

private def box36653_9_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram260_run0 0 0 0 5 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram260_right : Option (Grid 11) := box36653_9_gram260_rightRows.map Grid.ofRows
private theorem box36653_9_gram260_right_eq : splitChild? row36653Orientation.signs box36653_9_gram260_run0 0 0 0 5 (123071375937892) true = box36653_9_gram260_right := by decide +kernel

private def box36653_9_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram260_left.bind (run row36653Orientation.signs 8 0x6341632143214380216042302130612042864365316561a46084a6536532603254a1405164805480645053203210a685a16561846532405154806450315053a8a685a3654051548065206120531053a8a6856085603254a140515480a180652031203210a08560856582a05240813180825081502150))).map Grid.toRows)
private def box36653_9_gram261_run0 : Option (Grid 11) := box36653_9_gram261_run0Rows.map Grid.ofRows
private theorem box36653_9_gram261_run0_eq : (box36653_9_gram260_left.bind (run row36653Orientation.signs 8 0x6341632143214380216042302130612042864365316561a46084a6536532603254a1405164805480645053203210a685a16561846532405154806450315053a8a685a3654051548065206120531053a8a6856085603254a140515480a180652031203210a08560856582a05240813180825081502150)) = box36653_9_gram261_run0 := by decide +kernel

private def box36653_9_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram261_run0.bind (run row36653Orientation.signs 8 0x6341632143214380216042302130612042864365316561a46084a6536532603254a1405164805480645053203210a685a16561846532405154806450315053a8a685a3654051548065206120531053a8a6856085603254a140515480a180652031203210a085))).map Grid.toRows)
private def box36653_9_gram261_run8 : Option (Grid 11) := box36653_9_gram261_run8Rows.map Grid.ofRows
private theorem box36653_9_gram261_run8_eq : (box36653_9_gram261_run0.bind (run row36653Orientation.signs 8 0x6341632143214380216042302130612042864365316561a46084a6536532603254a1405164805480645053203210a685a16561846532405154806450315053a8a685a3654051548065206120531053a8a6856085603254a140515480a180652031203210a085)) = box36653_9_gram261_run8 := by decide +kernel

private def box36653_9_gram261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram261_run8.bind (run row36653Orientation.signs 8 0x6341632143214380216042302130612042864365316561a46084a6536532603254a1405164805480645053203210a685a16561846532405154806450315053a8a685a3654051548065206120531053a8a68560856032))).map Grid.toRows)
private def box36653_9_gram261_run16 : Option (Grid 11) := box36653_9_gram261_run16Rows.map Grid.ofRows
private theorem box36653_9_gram261_run16_eq : (box36653_9_gram261_run8.bind (run row36653Orientation.signs 8 0x6341632143214380216042302130612042864365316561a46084a6536532603254a1405164805480645053203210a685a16561846532405154806450315053a8a685a3654051548065206120531053a8a68560856032)) = box36653_9_gram261_run16 := by decide +kernel

private def box36653_9_gram261_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram261_run16.bind (run row36653Orientation.signs 8 0x6341632143214380216042302130612042864365316561a46084a6536532603254a1405164805480645053203210a685a16561846532405154806450315053a8a685a3654051))).map Grid.toRows)
private def box36653_9_gram261_run24 : Option (Grid 11) := box36653_9_gram261_run24Rows.map Grid.ofRows
private theorem box36653_9_gram261_run24_eq : (box36653_9_gram261_run16.bind (run row36653Orientation.signs 8 0x6341632143214380216042302130612042864365316561a46084a6536532603254a1405164805480645053203210a685a16561846532405154806450315053a8a685a3654051)) = box36653_9_gram261_run24 := by decide +kernel

private def box36653_9_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram261_run24.bind (run row36653Orientation.signs 8 0x6341632143214380216042302130612042864365316561a46084a6536532603254a1405164805480645053203210a685a16561846532))).map Grid.toRows)
private def box36653_9_gram261_run32 : Option (Grid 11) := box36653_9_gram261_run32Rows.map Grid.ofRows
private theorem box36653_9_gram261_run32_eq : (box36653_9_gram261_run24.bind (run row36653Orientation.signs 8 0x6341632143214380216042302130612042864365316561a46084a6536532603254a1405164805480645053203210a685a16561846532)) = box36653_9_gram261_run32 := by decide +kernel

private def box36653_9_gram261_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram261_run32.bind (run row36653Orientation.signs 8 0x6341632143214380216042302130612042864365316561a46084a6536532603254a140516480))).map Grid.toRows)
private def box36653_9_gram261_run40 : Option (Grid 11) := box36653_9_gram261_run40Rows.map Grid.ofRows
private theorem box36653_9_gram261_run40_eq : (box36653_9_gram261_run32.bind (run row36653Orientation.signs 8 0x6341632143214380216042302130612042864365316561a46084a6536532603254a140516480)) = box36653_9_gram261_run40 := by decide +kernel

private def box36653_9_gram261_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram261_run40.bind (run row36653Orientation.signs 8 0x63416321432143802160423021306120428643653165))).map Grid.toRows)
private def box36653_9_gram261_run48 : Option (Grid 11) := box36653_9_gram261_run48Rows.map Grid.ofRows
private theorem box36653_9_gram261_run48_eq : (box36653_9_gram261_run40.bind (run row36653Orientation.signs 8 0x63416321432143802160423021306120428643653165)) = box36653_9_gram261_run48 := by decide +kernel

private def box36653_9_gram261_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram261_run48.bind (run row36653Orientation.signs 3 0x634163214321))).map Grid.toRows)
private def box36653_9_gram261_run56 : Option (Grid 11) := box36653_9_gram261_run56Rows.map Grid.ofRows
private theorem box36653_9_gram261_run56_eq : (box36653_9_gram261_run48.bind (run row36653Orientation.signs 3 0x634163214321)) = box36653_9_gram261_run56 := by decide +kernel

private theorem box36653_9_gram261_run : box36653_9_gram260_left.bind (run row36653Orientation.signs 59 0x6341632143214380216042302130612042864365316561a46084a6536532603254a1405164805480645053203210a685a16561846532405154806450315053a8a685a3654051548065206120531053a8a6856085603254a140515480a180652031203210a08560856582a05240813180825081502150) = box36653_9_gram261_run56 :=
  run_from_eq row36653Orientation.signs 8 51 0x6341632143214380216042302130612042864365316561a46084a6536532603254a1405164805480645053203210a685a16561846532405154806450315053a8a685a3654051548065206120531053a8a6856085603254a140515480a180652031203210a08560856582a05240813180825081502150 box36653_9_gram261_run0_eq (run_from_eq row36653Orientation.signs 8 43 0x6341632143214380216042302130612042864365316561a46084a6536532603254a1405164805480645053203210a685a16561846532405154806450315053a8a685a3654051548065206120531053a8a6856085603254a140515480a180652031203210a085 box36653_9_gram261_run8_eq (run_from_eq row36653Orientation.signs 8 35 0x6341632143214380216042302130612042864365316561a46084a6536532603254a1405164805480645053203210a685a16561846532405154806450315053a8a685a3654051548065206120531053a8a68560856032 box36653_9_gram261_run16_eq (run_from_eq row36653Orientation.signs 8 27 0x6341632143214380216042302130612042864365316561a46084a6536532603254a1405164805480645053203210a685a16561846532405154806450315053a8a685a3654051 box36653_9_gram261_run24_eq (run_from_eq row36653Orientation.signs 8 19 0x6341632143214380216042302130612042864365316561a46084a6536532603254a1405164805480645053203210a685a16561846532 box36653_9_gram261_run32_eq (run_from_eq row36653Orientation.signs 8 11 0x6341632143214380216042302130612042864365316561a46084a6536532603254a140516480 box36653_9_gram261_run40_eq (run_from_eq row36653Orientation.signs 8 3 0x63416321432143802160423021306120428643653165 box36653_9_gram261_run48_eq (box36653_9_gram261_run56_eq)))))))

def box36653_9_gram261 : Tree 11 := .close 59 0x6341632143214380216042302130612042864365316561a46084a6536532603254a1405164805480645053203210a685a16561846532405154806450315053a8a685a3654051548065206120531053a8a6856085603254a140515480a180652031203210a08560856582a05240813180825081502150
private theorem box36653_9_gram261_checked : box36653_9_gram261.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram260_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram261_run (by decide +kernel)

private def box36653_9_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram260_right.bind (run row36653Orientation.signs 8 0x654065205410408660846032405164806450542032104286316561846084425140515480645040515480612065324051325053a854a6a685a3656532325053a8a36564a853a8a386a685652060856032652053103210608565823180825081502150))).map Grid.toRows)
private def box36653_9_gram262_run0 : Option (Grid 11) := box36653_9_gram262_run0Rows.map Grid.ofRows
private theorem box36653_9_gram262_run0_eq : (box36653_9_gram260_right.bind (run row36653Orientation.signs 8 0x654065205410408660846032405164806450542032104286316561846084425140515480645040515480612065324051325053a854a6a685a3656532325053a8a36564a853a8a386a685652060856032652053103210608565823180825081502150)) = box36653_9_gram262_run0 := by decide +kernel

private def box36653_9_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram262_run0.bind (run row36653Orientation.signs 8 0x654065205410408660846032405164806450542032104286316561846084425140515480645040515480612065324051325053a854a6a685a3656532325053a8a36564a853a8a386a6856520608560326520))).map Grid.toRows)
private def box36653_9_gram262_run8 : Option (Grid 11) := box36653_9_gram262_run8Rows.map Grid.ofRows
private theorem box36653_9_gram262_run8_eq : (box36653_9_gram262_run0.bind (run row36653Orientation.signs 8 0x654065205410408660846032405164806450542032104286316561846084425140515480645040515480612065324051325053a854a6a685a3656532325053a8a36564a853a8a386a6856520608560326520)) = box36653_9_gram262_run8 := by decide +kernel

private def box36653_9_gram262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram262_run8.bind (run row36653Orientation.signs 8 0x654065205410408660846032405164806450542032104286316561846084425140515480645040515480612065324051325053a854a6a685a3656532325053a8a365))).map Grid.toRows)
private def box36653_9_gram262_run16 : Option (Grid 11) := box36653_9_gram262_run16Rows.map Grid.ofRows
private theorem box36653_9_gram262_run16_eq : (box36653_9_gram262_run8.bind (run row36653Orientation.signs 8 0x654065205410408660846032405164806450542032104286316561846084425140515480645040515480612065324051325053a854a6a685a3656532325053a8a365)) = box36653_9_gram262_run16 := by decide +kernel

private def box36653_9_gram262_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram262_run16.bind (run row36653Orientation.signs 8 0x6540652054104086608460324051648064505420321042863165618460844251405154806450405154806120653240513250))).map Grid.toRows)
private def box36653_9_gram262_run24 : Option (Grid 11) := box36653_9_gram262_run24Rows.map Grid.ofRows
private theorem box36653_9_gram262_run24_eq : (box36653_9_gram262_run16.bind (run row36653Orientation.signs 8 0x6540652054104086608460324051648064505420321042863165618460844251405154806450405154806120653240513250)) = box36653_9_gram262_run24 := by decide +kernel

private def box36653_9_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram262_run24.bind (run row36653Orientation.signs 8 0x65406520541040866084603240516480645054203210428631656184608442514051))).map Grid.toRows)
private def box36653_9_gram262_run32 : Option (Grid 11) := box36653_9_gram262_run32Rows.map Grid.ofRows
private theorem box36653_9_gram262_run32_eq : (box36653_9_gram262_run24.bind (run row36653Orientation.signs 8 0x65406520541040866084603240516480645054203210428631656184608442514051)) = box36653_9_gram262_run32 := by decide +kernel

private def box36653_9_gram262_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram262_run32.bind (run row36653Orientation.signs 8 0x654065205410408660846032405164806450))).map Grid.toRows)
private def box36653_9_gram262_run40 : Option (Grid 11) := box36653_9_gram262_run40Rows.map Grid.ofRows
private theorem box36653_9_gram262_run40_eq : (box36653_9_gram262_run32.bind (run row36653Orientation.signs 8 0x654065205410408660846032405164806450)) = box36653_9_gram262_run40 := by decide +kernel

private def box36653_9_gram262_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram262_run40.bind (run row36653Orientation.signs 1 0x6540))).map Grid.toRows)
private def box36653_9_gram262_run48 : Option (Grid 11) := box36653_9_gram262_run48Rows.map Grid.ofRows
private theorem box36653_9_gram262_run48_eq : (box36653_9_gram262_run40.bind (run row36653Orientation.signs 1 0x6540)) = box36653_9_gram262_run48 := by decide +kernel

private theorem box36653_9_gram262_run : box36653_9_gram260_right.bind (run row36653Orientation.signs 49 0x654065205410408660846032405164806450542032104286316561846084425140515480645040515480612065324051325053a854a6a685a3656532325053a8a36564a853a8a386a685652060856032652053103210608565823180825081502150) = box36653_9_gram262_run48 :=
  run_from_eq row36653Orientation.signs 8 41 0x654065205410408660846032405164806450542032104286316561846084425140515480645040515480612065324051325053a854a6a685a3656532325053a8a36564a853a8a386a685652060856032652053103210608565823180825081502150 box36653_9_gram262_run0_eq (run_from_eq row36653Orientation.signs 8 33 0x654065205410408660846032405164806450542032104286316561846084425140515480645040515480612065324051325053a854a6a685a3656532325053a8a36564a853a8a386a6856520608560326520 box36653_9_gram262_run8_eq (run_from_eq row36653Orientation.signs 8 25 0x654065205410408660846032405164806450542032104286316561846084425140515480645040515480612065324051325053a854a6a685a3656532325053a8a365 box36653_9_gram262_run16_eq (run_from_eq row36653Orientation.signs 8 17 0x6540652054104086608460324051648064505420321042863165618460844251405154806450405154806120653240513250 box36653_9_gram262_run24_eq (run_from_eq row36653Orientation.signs 8 9 0x65406520541040866084603240516480645054203210428631656184608442514051 box36653_9_gram262_run32_eq (run_from_eq row36653Orientation.signs 8 1 0x654065205410408660846032405164806450 box36653_9_gram262_run40_eq (box36653_9_gram262_run48_eq))))))

def box36653_9_gram262 : Tree 11 := .close 49 0x654065205410408660846032405164806450542032104286316561846084425140515480645040515480612065324051325053a854a6a685a3656532325053a8a36564a853a8a386a685652060856032652053103210608565823180825081502150
private theorem box36653_9_gram262_checked : box36653_9_gram262.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram260_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram262_run (by decide +kernel)

def box36653_9_gram260 : Tree 11 := .split 2 0xa2858250 0 5 (123071375937892) box36653_9_gram261 box36653_9_gram262
private theorem box36653_9_gram260_checked : box36653_9_gram260.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram259_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram260_run box36653_9_gram260_left_eq box36653_9_gram260_right_eq box36653_9_gram261_checked box36653_9_gram262_checked

private theorem box36653_9_gram263_run : box36653_9_gram259_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram259_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram259_right

private def box36653_9_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram259_right 0 0 0 5 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram263_left : Option (Grid 11) := box36653_9_gram263_leftRows.map Grid.ofRows
private theorem box36653_9_gram263_left_eq : splitChild? row36653Orientation.signs box36653_9_gram259_right 0 0 0 5 (123071375937892) false = box36653_9_gram263_left := by decide +kernel

private def box36653_9_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram259_right 0 0 0 5 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram263_right : Option (Grid 11) := box36653_9_gram263_rightRows.map Grid.ofRows
private theorem box36653_9_gram263_right_eq : splitChild? row36653Orientation.signs box36653_9_gram259_right 0 0 0 5 (123071375937892) true = box36653_9_gram263_right := by decide +kernel

private def box36653_9_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram263_left.bind (run row36653Orientation.signs 5 0x53103120318081502150))).map Grid.toRows)
private def box36653_9_gram264_run0 : Option (Grid 11) := box36653_9_gram264_run0Rows.map Grid.ofRows
private theorem box36653_9_gram264_run0_eq : (box36653_9_gram263_left.bind (run row36653Orientation.signs 5 0x53103120318081502150)) = box36653_9_gram264_run0 := by decide +kernel

private theorem box36653_9_gram264_run : box36653_9_gram263_left.bind (run row36653Orientation.signs 5 0x53103120318081502150) = box36653_9_gram264_run0 :=
  box36653_9_gram264_run0_eq

private def box36653_9_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram264_run0 0 0 0 8 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram264_left : Option (Grid 11) := box36653_9_gram264_leftRows.map Grid.ofRows
private theorem box36653_9_gram264_left_eq : splitChild? row36653Orientation.signs box36653_9_gram264_run0 0 0 0 8 (72774703502950) false = box36653_9_gram264_left := by decide +kernel

private def box36653_9_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram264_run0 0 0 0 8 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram264_right : Option (Grid 11) := box36653_9_gram264_rightRows.map Grid.ofRows
private theorem box36653_9_gram264_right_eq : splitChild? row36653Orientation.signs box36653_9_gram264_run0 0 0 0 8 (72774703502950) true = box36653_9_gram264_right := by decide +kernel

private def box36653_9_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram264_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a0834380a085a05240515480a285408182508150))).map Grid.toRows)
private def box36653_9_gram265_run0 : Option (Grid 11) := box36653_9_gram265_run0Rows.map Grid.ofRows
private theorem box36653_9_gram265_run0_eq : (box36653_9_gram264_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a0834380a085a05240515480a285408182508150)) = box36653_9_gram265_run0 := by decide +kernel

private def box36653_9_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram265_run0.bind (run row36653Orientation.signs 5 0x80a5a083a340a0834380))).map Grid.toRows)
private def box36653_9_gram265_run8 : Option (Grid 11) := box36653_9_gram265_run8Rows.map Grid.ofRows
private theorem box36653_9_gram265_run8_eq : (box36653_9_gram265_run0.bind (run row36653Orientation.signs 5 0x80a5a083a340a0834380)) = box36653_9_gram265_run8 := by decide +kernel

private theorem box36653_9_gram265_run : box36653_9_gram264_left.bind (run row36653Orientation.signs 13 0x80a5a083a340a0834380a085a05240515480a285408182508150) = box36653_9_gram265_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x80a5a083a340a0834380a085a05240515480a285408182508150 box36653_9_gram265_run0_eq (box36653_9_gram265_run8_eq)

def box36653_9_gram265 : Tree 11 := .close 13 0x80a5a083a340a0834380a085a05240515480a285408182508150
private theorem box36653_9_gram265_checked : box36653_9_gram265.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram264_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram265_run (by decide +kernel)

private def box36653_9_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram264_right.bind (run row36653Orientation.signs 3 0xa052a2858250))).map Grid.toRows)
private def box36653_9_gram266_run0 : Option (Grid 11) := box36653_9_gram266_run0Rows.map Grid.ofRows
private theorem box36653_9_gram266_run0_eq : (box36653_9_gram264_right.bind (run row36653Orientation.signs 3 0xa052a2858250)) = box36653_9_gram266_run0 := by decide +kernel

private theorem box36653_9_gram266_run : box36653_9_gram264_right.bind (run row36653Orientation.signs 3 0xa052a2858250) = box36653_9_gram266_run0 :=
  box36653_9_gram266_run0_eq

private def box36653_9_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram266_run0 0 0 5 8 (-72774703502951) false).map Grid.toRows)
private def box36653_9_gram266_left : Option (Grid 11) := box36653_9_gram266_leftRows.map Grid.ofRows
private theorem box36653_9_gram266_left_eq : splitChild? row36653Orientation.signs box36653_9_gram266_run0 0 0 5 8 (-72774703502951) false = box36653_9_gram266_left := by decide +kernel

private def box36653_9_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram266_run0 0 0 5 8 (-72774703502951) true).map Grid.toRows)
private def box36653_9_gram266_right : Option (Grid 11) := box36653_9_gram266_rightRows.map Grid.ofRows
private theorem box36653_9_gram266_right_eq : splitChild? row36653Orientation.signs box36653_9_gram266_run0 0 0 5 8 (-72774703502951) true = box36653_9_gram266_right := by decide +kernel

private def box36653_9_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram266_left.bind (run row36653Orientation.signs 4 0xa083a350a0855380))).map Grid.toRows)
private def box36653_9_gram267_run0 : Option (Grid 11) := box36653_9_gram267_run0Rows.map Grid.ofRows
private theorem box36653_9_gram267_run0_eq : (box36653_9_gram266_left.bind (run row36653Orientation.signs 4 0xa083a350a0855380)) = box36653_9_gram267_run0 := by decide +kernel

private theorem box36653_9_gram267_run : box36653_9_gram266_left.bind (run row36653Orientation.signs 4 0xa083a350a0855380) = box36653_9_gram267_run0 :=
  box36653_9_gram267_run0_eq

def box36653_9_gram267 : Tree 11 := .close 4 0xa083a350a0855380
private theorem box36653_9_gram267_checked : box36653_9_gram267.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram266_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram267_run (by decide +kernel)

private def box36653_9_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram266_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_9_gram268_run0 : Option (Grid 11) := box36653_9_gram268_run0Rows.map Grid.ofRows
private theorem box36653_9_gram268_run0_eq : (box36653_9_gram266_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_9_gram268_run0 := by decide +kernel

private theorem box36653_9_gram268_run : box36653_9_gram266_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_9_gram268_run0 :=
  box36653_9_gram268_run0_eq

def box36653_9_gram268 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_9_gram268_checked : box36653_9_gram268.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram266_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram268_run (by decide +kernel)

def box36653_9_gram266 : Tree 11 := .split 3 0xa052a2858250 5 8 (-72774703502951) box36653_9_gram267 box36653_9_gram268
private theorem box36653_9_gram266_checked : box36653_9_gram266.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram264_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram266_run box36653_9_gram266_left_eq box36653_9_gram266_right_eq box36653_9_gram267_checked box36653_9_gram268_checked

def box36653_9_gram264 : Tree 11 := .split 5 0x53103120318081502150 0 8 (72774703502950) box36653_9_gram265 box36653_9_gram266
private theorem box36653_9_gram264_checked : box36653_9_gram264.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram263_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram264_run box36653_9_gram264_left_eq box36653_9_gram264_right_eq box36653_9_gram265_checked box36653_9_gram266_checked

private def box36653_9_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram263_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_9_gram269_run0 : Option (Grid 11) := box36653_9_gram269_run0Rows.map Grid.ofRows
private theorem box36653_9_gram269_run0_eq : (box36653_9_gram263_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_9_gram269_run0 := by decide +kernel

private theorem box36653_9_gram269_run : box36653_9_gram263_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_9_gram269_run0 :=
  box36653_9_gram269_run0_eq

private def box36653_9_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram269_run0 0 0 0 8 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram269_left : Option (Grid 11) := box36653_9_gram269_leftRows.map Grid.ofRows
private theorem box36653_9_gram269_left_eq : splitChild? row36653Orientation.signs box36653_9_gram269_run0 0 0 0 8 (72774703502950) false = box36653_9_gram269_left := by decide +kernel

private def box36653_9_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram269_run0 0 0 0 8 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram269_right : Option (Grid 11) := box36653_9_gram269_rightRows.map Grid.ofRows
private theorem box36653_9_gram269_right_eq : splitChild? row36653Orientation.signs box36653_9_gram269_run0 0 0 0 8 (72774703502950) true = box36653_9_gram269_right := by decide +kernel

private def box36653_9_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram269_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a052405154804380a285a083405154808250))).map Grid.toRows)
private def box36653_9_gram270_run0 : Option (Grid 11) := box36653_9_gram270_run0Rows.map Grid.ofRows
private theorem box36653_9_gram270_run0_eq : (box36653_9_gram269_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a052405154804380a285a083405154808250)) = box36653_9_gram270_run0 := by decide +kernel

private def box36653_9_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram270_run0.bind (run row36653Orientation.signs 5 0x80a5a083a340a085a052))).map Grid.toRows)
private def box36653_9_gram270_run8 : Option (Grid 11) := box36653_9_gram270_run8Rows.map Grid.ofRows
private theorem box36653_9_gram270_run8_eq : (box36653_9_gram270_run0.bind (run row36653Orientation.signs 5 0x80a5a083a340a085a052)) = box36653_9_gram270_run8 := by decide +kernel

private theorem box36653_9_gram270_run : box36653_9_gram269_left.bind (run row36653Orientation.signs 13 0x80a5a083a340a085a052405154804380a285a083405154808250) = box36653_9_gram270_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x80a5a083a340a085a052405154804380a285a083405154808250 box36653_9_gram270_run0_eq (box36653_9_gram270_run8_eq)

def box36653_9_gram270 : Tree 11 := .close 13 0x80a5a083a340a085a052405154804380a285a083405154808250
private theorem box36653_9_gram270_checked : box36653_9_gram270.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram269_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram270_run (by decide +kernel)

private def box36653_9_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram269_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_9_gram271_run0 : Option (Grid 11) := box36653_9_gram271_run0Rows.map Grid.ofRows
private theorem box36653_9_gram271_run0_eq : (box36653_9_gram269_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_9_gram271_run0 := by decide +kernel

private theorem box36653_9_gram271_run : box36653_9_gram269_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_9_gram271_run0 :=
  box36653_9_gram271_run0_eq

private def box36653_9_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram271_run0 0 0 5 8 (-72774703502951) false).map Grid.toRows)
private def box36653_9_gram271_left : Option (Grid 11) := box36653_9_gram271_leftRows.map Grid.ofRows
private theorem box36653_9_gram271_left_eq : splitChild? row36653Orientation.signs box36653_9_gram271_run0 0 0 5 8 (-72774703502951) false = box36653_9_gram271_left := by decide +kernel

private def box36653_9_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram271_run0 0 0 5 8 (-72774703502951) true).map Grid.toRows)
private def box36653_9_gram271_right : Option (Grid 11) := box36653_9_gram271_rightRows.map Grid.ofRows
private theorem box36653_9_gram271_right_eq : splitChild? row36653Orientation.signs box36653_9_gram271_run0 0 0 5 8 (-72774703502951) true = box36653_9_gram271_right := by decide +kernel

private def box36653_9_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram271_left.bind (run row36653Orientation.signs 7 0x53a8a350a085a052a28553808250))).map Grid.toRows)
private def box36653_9_gram272_run0 : Option (Grid 11) := box36653_9_gram272_run0Rows.map Grid.ofRows
private theorem box36653_9_gram272_run0_eq : (box36653_9_gram271_left.bind (run row36653Orientation.signs 7 0x53a8a350a085a052a28553808250)) = box36653_9_gram272_run0 := by decide +kernel

private theorem box36653_9_gram272_run : box36653_9_gram271_left.bind (run row36653Orientation.signs 7 0x53a8a350a085a052a28553808250) = box36653_9_gram272_run0 :=
  box36653_9_gram272_run0_eq

private def box36653_9_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram272_run0 0 0 0 5 (135645544046627) false).map Grid.toRows)
private def box36653_9_gram272_left : Option (Grid 11) := box36653_9_gram272_leftRows.map Grid.ofRows
private theorem box36653_9_gram272_left_eq : splitChild? row36653Orientation.signs box36653_9_gram272_run0 0 0 0 5 (135645544046627) false = box36653_9_gram272_left := by decide +kernel

private def box36653_9_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram272_run0 0 0 0 5 (135645544046627) true).map Grid.toRows)
private def box36653_9_gram272_right : Option (Grid 11) := box36653_9_gram272_rightRows.map Grid.ofRows
private theorem box36653_9_gram272_right_eq : splitChild? row36653Orientation.signs box36653_9_gram272_run0 0 0 0 5 (135645544046627) true = box36653_9_gram272_right := by decide +kernel

private def box36653_9_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram272_left.bind (run row36653Orientation.signs 4 0xa085a08380538530))).map Grid.toRows)
private def box36653_9_gram273_run0 : Option (Grid 11) := box36653_9_gram273_run0Rows.map Grid.ofRows
private theorem box36653_9_gram273_run0_eq : (box36653_9_gram272_left.bind (run row36653Orientation.signs 4 0xa085a08380538530)) = box36653_9_gram273_run0 := by decide +kernel

private theorem box36653_9_gram273_run : box36653_9_gram272_left.bind (run row36653Orientation.signs 4 0xa085a08380538530) = box36653_9_gram273_run0 :=
  box36653_9_gram273_run0_eq

def box36653_9_gram273 : Tree 11 := .close 4 0xa085a08380538530
private theorem box36653_9_gram273_checked : box36653_9_gram273.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram272_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram273_run (by decide +kernel)

private def box36653_9_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram272_right.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_9_gram274_run0 : Option (Grid 11) := box36653_9_gram274_run0Rows.map Grid.ofRows
private theorem box36653_9_gram274_run0_eq : (box36653_9_gram272_right.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_9_gram274_run0 := by decide +kernel

private theorem box36653_9_gram274_run : box36653_9_gram272_right.bind (run row36653Orientation.signs 3 0x80a5a083a350) = box36653_9_gram274_run0 :=
  box36653_9_gram274_run0_eq

def box36653_9_gram274 : Tree 11 := .close 3 0x80a5a083a350
private theorem box36653_9_gram274_checked : box36653_9_gram274.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram272_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram274_run (by decide +kernel)

def box36653_9_gram272 : Tree 11 := .split 7 0x53a8a350a085a052a28553808250 0 5 (135645544046627) box36653_9_gram273 box36653_9_gram274
private theorem box36653_9_gram272_checked : box36653_9_gram272.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram271_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram272_run box36653_9_gram272_left_eq box36653_9_gram272_right_eq box36653_9_gram273_checked box36653_9_gram274_checked

private def box36653_9_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram271_right.bind (run row36653Orientation.signs 8 0xa083a340a085a083a052405154804380a2858250))).map Grid.toRows)
private def box36653_9_gram275_run0 : Option (Grid 11) := box36653_9_gram275_run0Rows.map Grid.ofRows
private theorem box36653_9_gram275_run0_eq : (box36653_9_gram271_right.bind (run row36653Orientation.signs 8 0xa083a340a085a083a052405154804380a2858250)) = box36653_9_gram275_run0 := by decide +kernel

private def box36653_9_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram275_run0.bind (run row36653Orientation.signs 2 0xa083a340))).map Grid.toRows)
private def box36653_9_gram275_run8 : Option (Grid 11) := box36653_9_gram275_run8Rows.map Grid.ofRows
private theorem box36653_9_gram275_run8_eq : (box36653_9_gram275_run0.bind (run row36653Orientation.signs 2 0xa083a340)) = box36653_9_gram275_run8 := by decide +kernel

private theorem box36653_9_gram275_run : box36653_9_gram271_right.bind (run row36653Orientation.signs 10 0xa083a340a085a083a052405154804380a2858250) = box36653_9_gram275_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a340a085a083a052405154804380a2858250 box36653_9_gram275_run0_eq (box36653_9_gram275_run8_eq)

def box36653_9_gram275 : Tree 11 := .close 10 0xa083a340a085a083a052405154804380a2858250
private theorem box36653_9_gram275_checked : box36653_9_gram275.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram271_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram275_run (by decide +kernel)

def box36653_9_gram271 : Tree 11 := .split 3 0x531031808150 5 8 (-72774703502951) box36653_9_gram272 box36653_9_gram275
private theorem box36653_9_gram271_checked : box36653_9_gram271.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram269_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram271_run box36653_9_gram271_left_eq box36653_9_gram271_right_eq box36653_9_gram272_checked box36653_9_gram275_checked

def box36653_9_gram269 : Tree 11 := .split 1 0x4051 0 8 (72774703502950) box36653_9_gram270 box36653_9_gram271
private theorem box36653_9_gram269_checked : box36653_9_gram269.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram263_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram269_run box36653_9_gram269_left_eq box36653_9_gram269_right_eq box36653_9_gram270_checked box36653_9_gram271_checked

def box36653_9_gram263 : Tree 11 := .split 0 0x0 0 5 (123071375937892) box36653_9_gram264 box36653_9_gram269
private theorem box36653_9_gram263_checked : box36653_9_gram263.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram259_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram263_run box36653_9_gram263_left_eq box36653_9_gram263_right_eq box36653_9_gram264_checked box36653_9_gram269_checked

def box36653_9_gram259 : Tree 11 := .split 0 0x0 0 8 (47626367285479) box36653_9_gram260 box36653_9_gram263
private theorem box36653_9_gram259_checked : box36653_9_gram259.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram258_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram259_run box36653_9_gram259_left_eq box36653_9_gram259_right_eq box36653_9_gram260_checked box36653_9_gram263_checked

private theorem box36653_9_gram276_run : box36653_9_gram258_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram258_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram258_right

private def box36653_9_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram258_right 0 0 0 8 (47626367285479) false).map Grid.toRows)
private def box36653_9_gram276_left : Option (Grid 11) := box36653_9_gram276_leftRows.map Grid.ofRows
private theorem box36653_9_gram276_left_eq : splitChild? row36653Orientation.signs box36653_9_gram258_right 0 0 0 8 (47626367285479) false = box36653_9_gram276_left := by decide +kernel

private def box36653_9_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram258_right 0 0 0 8 (47626367285479) true).map Grid.toRows)
private def box36653_9_gram276_right : Option (Grid 11) := box36653_9_gram276_rightRows.map Grid.ofRows
private theorem box36653_9_gram276_right_eq : splitChild? row36653Orientation.signs box36653_9_gram258_right 0 0 0 8 (47626367285479) true = box36653_9_gram276_right := by decide +kernel

private def box36653_9_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram276_left.bind (run row36653Orientation.signs 8 0x4086608480646032405164805480326064204286608442514051548064506520608560324051548065203210608565824081318082508150))).map Grid.toRows)
private def box36653_9_gram277_run0 : Option (Grid 11) := box36653_9_gram277_run0Rows.map Grid.ofRows
private theorem box36653_9_gram277_run0_eq : (box36653_9_gram276_left.bind (run row36653Orientation.signs 8 0x4086608480646032405164805480326064204286608442514051548064506520608560324051548065203210608565824081318082508150)) = box36653_9_gram277_run0 := by decide +kernel

private def box36653_9_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram277_run0.bind (run row36653Orientation.signs 8 0x40866084806460324051648054803260642042866084425140515480645065206085603240515480))).map Grid.toRows)
private def box36653_9_gram277_run8 : Option (Grid 11) := box36653_9_gram277_run8Rows.map Grid.ofRows
private theorem box36653_9_gram277_run8_eq : (box36653_9_gram277_run0.bind (run row36653Orientation.signs 8 0x40866084806460324051648054803260642042866084425140515480645065206085603240515480)) = box36653_9_gram277_run8 := by decide +kernel

private def box36653_9_gram277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram277_run8.bind (run row36653Orientation.signs 8 0x408660848064603240516480548032606420428660844251))).map Grid.toRows)
private def box36653_9_gram277_run16 : Option (Grid 11) := box36653_9_gram277_run16Rows.map Grid.ofRows
private theorem box36653_9_gram277_run16_eq : (box36653_9_gram277_run8.bind (run row36653Orientation.signs 8 0x408660848064603240516480548032606420428660844251)) = box36653_9_gram277_run16 := by decide +kernel

private def box36653_9_gram277_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram277_run16.bind (run row36653Orientation.signs 4 0x4086608480646032))).map Grid.toRows)
private def box36653_9_gram277_run24 : Option (Grid 11) := box36653_9_gram277_run24Rows.map Grid.ofRows
private theorem box36653_9_gram277_run24_eq : (box36653_9_gram277_run16.bind (run row36653Orientation.signs 4 0x4086608480646032)) = box36653_9_gram277_run24 := by decide +kernel

private theorem box36653_9_gram277_run : box36653_9_gram276_left.bind (run row36653Orientation.signs 28 0x4086608480646032405164805480326064204286608442514051548064506520608560324051548065203210608565824081318082508150) = box36653_9_gram277_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x4086608480646032405164805480326064204286608442514051548064506520608560324051548065203210608565824081318082508150 box36653_9_gram277_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x40866084806460324051648054803260642042866084425140515480645065206085603240515480 box36653_9_gram277_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x408660848064603240516480548032606420428660844251 box36653_9_gram277_run16_eq (box36653_9_gram277_run24_eq)))

def box36653_9_gram277 : Tree 11 := .close 28 0x4086608480646032405164805480326064204286608442514051548064506520608560324051548065203210608565824081318082508150
private theorem box36653_9_gram277_checked : box36653_9_gram277.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram276_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram277_run (by decide +kernel)

private theorem box36653_9_gram278_run : box36653_9_gram276_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram276_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram276_right

private def box36653_9_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram276_right 0 0 0 5 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram278_left : Option (Grid 11) := box36653_9_gram278_leftRows.map Grid.ofRows
private theorem box36653_9_gram278_left_eq : splitChild? row36653Orientation.signs box36653_9_gram276_right 0 0 0 5 (123071375937892) false = box36653_9_gram278_left := by decide +kernel

private def box36653_9_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram276_right 0 0 0 5 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram278_right : Option (Grid 11) := box36653_9_gram278_rightRows.map Grid.ofRows
private theorem box36653_9_gram278_right_eq : splitChild? row36653Orientation.signs box36653_9_gram276_right 0 0 0 5 (123071375937892) true = box36653_9_gram278_right := by decide +kernel

private def box36653_9_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram278_left.bind (run row36653Orientation.signs 8 0x6342425143803240542021a54263643254a14251405164a054a0a250a1503210a154a0834380a3403140a083a052405154804380a2854051548082502150))).map Grid.toRows)
private def box36653_9_gram279_run0 : Option (Grid 11) := box36653_9_gram279_run0Rows.map Grid.ofRows
private theorem box36653_9_gram279_run0_eq : (box36653_9_gram278_left.bind (run row36653Orientation.signs 8 0x6342425143803240542021a54263643254a14251405164a054a0a250a1503210a154a0834380a3403140a083a052405154804380a2854051548082502150)) = box36653_9_gram279_run0 := by decide +kernel

private def box36653_9_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram279_run0.bind (run row36653Orientation.signs 8 0x6342425143803240542021a54263643254a14251405164a054a0a250a1503210a154a0834380a3403140a083a052))).map Grid.toRows)
private def box36653_9_gram279_run8 : Option (Grid 11) := box36653_9_gram279_run8Rows.map Grid.ofRows
private theorem box36653_9_gram279_run8_eq : (box36653_9_gram279_run0.bind (run row36653Orientation.signs 8 0x6342425143803240542021a54263643254a14251405164a054a0a250a1503210a154a0834380a3403140a083a052)) = box36653_9_gram279_run8 := by decide +kernel

private def box36653_9_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram279_run8.bind (run row36653Orientation.signs 8 0x6342425143803240542021a54263643254a14251405164a054a0a250a150))).map Grid.toRows)
private def box36653_9_gram279_run16 : Option (Grid 11) := box36653_9_gram279_run16Rows.map Grid.ofRows
private theorem box36653_9_gram279_run16_eq : (box36653_9_gram279_run8.bind (run row36653Orientation.signs 8 0x6342425143803240542021a54263643254a14251405164a054a0a250a150)) = box36653_9_gram279_run16 := by decide +kernel

private def box36653_9_gram279_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram279_run16.bind (run row36653Orientation.signs 7 0x6342425143803240542021a54263))).map Grid.toRows)
private def box36653_9_gram279_run24 : Option (Grid 11) := box36653_9_gram279_run24Rows.map Grid.ofRows
private theorem box36653_9_gram279_run24_eq : (box36653_9_gram279_run16.bind (run row36653Orientation.signs 7 0x6342425143803240542021a54263)) = box36653_9_gram279_run24 := by decide +kernel

private theorem box36653_9_gram279_run : box36653_9_gram278_left.bind (run row36653Orientation.signs 31 0x6342425143803240542021a54263643254a14251405164a054a0a250a1503210a154a0834380a3403140a083a052405154804380a2854051548082502150) = box36653_9_gram279_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x6342425143803240542021a54263643254a14251405164a054a0a250a1503210a154a0834380a3403140a083a052405154804380a2854051548082502150 box36653_9_gram279_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x6342425143803240542021a54263643254a14251405164a054a0a250a1503210a154a0834380a3403140a083a052 box36653_9_gram279_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x6342425143803240542021a54263643254a14251405164a054a0a250a150 box36653_9_gram279_run16_eq (box36653_9_gram279_run24_eq)))

def box36653_9_gram279 : Tree 11 := .close 31 0x6342425143803240542021a54263643254a14251405164a054a0a250a1503210a154a0834380a3403140a083a052405154804380a2854051548082502150
private theorem box36653_9_gram279_checked : box36653_9_gram279.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram278_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram279_run (by decide +kernel)

private def box36653_9_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram278_right.bind (run row36653Orientation.signs 8 0x50424051542042636432324042864380643040515480438042504051548040814251825081502150))).map Grid.toRows)
private def box36653_9_gram280_run0 : Option (Grid 11) := box36653_9_gram280_run0Rows.map Grid.ofRows
private theorem box36653_9_gram280_run0_eq : (box36653_9_gram278_right.bind (run row36653Orientation.signs 8 0x50424051542042636432324042864380643040515480438042504051548040814251825081502150)) = box36653_9_gram280_run0 := by decide +kernel

private def box36653_9_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram280_run0.bind (run row36653Orientation.signs 8 0x504240515420426364323240428643806430405154804380))).map Grid.toRows)
private def box36653_9_gram280_run8 : Option (Grid 11) := box36653_9_gram280_run8Rows.map Grid.ofRows
private theorem box36653_9_gram280_run8_eq : (box36653_9_gram280_run0.bind (run row36653Orientation.signs 8 0x504240515420426364323240428643806430405154804380)) = box36653_9_gram280_run8 := by decide +kernel

private def box36653_9_gram280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram280_run8.bind (run row36653Orientation.signs 4 0x5042405154204263))).map Grid.toRows)
private def box36653_9_gram280_run16 : Option (Grid 11) := box36653_9_gram280_run16Rows.map Grid.ofRows
private theorem box36653_9_gram280_run16_eq : (box36653_9_gram280_run8.bind (run row36653Orientation.signs 4 0x5042405154204263)) = box36653_9_gram280_run16 := by decide +kernel

private theorem box36653_9_gram280_run : box36653_9_gram278_right.bind (run row36653Orientation.signs 20 0x50424051542042636432324042864380643040515480438042504051548040814251825081502150) = box36653_9_gram280_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x50424051542042636432324042864380643040515480438042504051548040814251825081502150 box36653_9_gram280_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x504240515420426364323240428643806430405154804380 box36653_9_gram280_run8_eq (box36653_9_gram280_run16_eq))

def box36653_9_gram280 : Tree 11 := .close 20 0x50424051542042636432324042864380643040515480438042504051548040814251825081502150
private theorem box36653_9_gram280_checked : box36653_9_gram280.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram278_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram280_run (by decide +kernel)

def box36653_9_gram278 : Tree 11 := .split 0 0x0 0 5 (123071375937892) box36653_9_gram279 box36653_9_gram280
private theorem box36653_9_gram278_checked : box36653_9_gram278.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram276_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram278_run box36653_9_gram278_left_eq box36653_9_gram278_right_eq box36653_9_gram279_checked box36653_9_gram280_checked

def box36653_9_gram276 : Tree 11 := .split 0 0x0 0 8 (47626367285479) box36653_9_gram277 box36653_9_gram278
private theorem box36653_9_gram276_checked : box36653_9_gram276.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram258_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram276_run box36653_9_gram276_left_eq box36653_9_gram276_right_eq box36653_9_gram277_checked box36653_9_gram278_checked

def box36653_9_gram258 : Tree 11 := .split 1 0x2150 5 8 (-47626367285480) box36653_9_gram259 box36653_9_gram276
theorem box36653_9_gram258_checked : box36653_9_gram258.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram257_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram258_run box36653_9_gram258_left_eq box36653_9_gram258_right_eq box36653_9_gram259_checked box36653_9_gram276_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
