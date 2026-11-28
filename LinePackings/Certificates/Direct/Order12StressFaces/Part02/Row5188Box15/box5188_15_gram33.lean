module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box15.Bounds

/-! # Gram checks for row 5188 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5188_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram11_right.bind (run row5188Orientation.signs 2 0x72954295))).map Grid.toRows)
private def box5188_15_gram33_run0 : Option (Grid 12) := box5188_15_gram33_run0Rows.map Grid.ofRows
private theorem box5188_15_gram33_run0_eq : (box5188_15_gram11_right.bind (run row5188Orientation.signs 2 0x72954295)) = box5188_15_gram33_run0 := by decide +kernel

private theorem box5188_15_gram33_run : box5188_15_gram11_right.bind (run row5188Orientation.signs 2 0x72954295) = box5188_15_gram33_run0 :=
  box5188_15_gram33_run0_eq

private def box5188_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram33_run0 0 0 3 9 (-70103727813815) false).map Grid.toRows)
private def box5188_15_gram33_left : Option (Grid 12) := box5188_15_gram33_leftRows.map Grid.ofRows
private theorem box5188_15_gram33_left_eq : splitChild? row5188Orientation.signs box5188_15_gram33_run0 0 0 3 9 (-70103727813815) false = box5188_15_gram33_left := by decide +kernel

private def box5188_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram33_run0 0 0 3 9 (-70103727813815) true).map Grid.toRows)
private def box5188_15_gram33_right : Option (Grid 12) := box5188_15_gram33_rightRows.map Grid.ofRows
private theorem box5188_15_gram33_right_eq : splitChild? row5188Orientation.signs box5188_15_gram33_run0 0 0 3 9 (-70103727813815) true = box5188_15_gram33_right := by decide +kernel

private def box5188_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram33_left.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_15_gram34_run0 : Option (Grid 12) := box5188_15_gram34_run0Rows.map Grid.ofRows
private theorem box5188_15_gram34_run0_eq : (box5188_15_gram33_left.bind (run row5188Orientation.signs 1 0x5397)) = box5188_15_gram34_run0 := by decide +kernel

private theorem box5188_15_gram34_run : box5188_15_gram33_left.bind (run row5188Orientation.signs 1 0x5397) = box5188_15_gram34_run0 :=
  box5188_15_gram34_run0_eq

private def box5188_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram34_run0 0 0 2 3 (88202709844687) false).map Grid.toRows)
private def box5188_15_gram34_left : Option (Grid 12) := box5188_15_gram34_leftRows.map Grid.ofRows
private theorem box5188_15_gram34_left_eq : splitChild? row5188Orientation.signs box5188_15_gram34_run0 0 0 2 3 (88202709844687) false = box5188_15_gram34_left := by decide +kernel

private def box5188_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram34_run0 0 0 2 3 (88202709844687) true).map Grid.toRows)
private def box5188_15_gram34_right : Option (Grid 12) := box5188_15_gram34_rightRows.map Grid.ofRows
private theorem box5188_15_gram34_right_eq : splitChild? row5188Orientation.signs box5188_15_gram34_run0 0 0 2 3 (88202709844687) true = box5188_15_gram34_right := by decide +kernel

private def box5188_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram34_left.bind (run row5188Orientation.signs 8 0x432142703261403143214270613042106032326140314321421021637230))).map Grid.toRows)
private def box5188_15_gram35_run0 : Option (Grid 12) := box5188_15_gram35_run0Rows.map Grid.ofRows
private theorem box5188_15_gram35_run0_eq : (box5188_15_gram34_left.bind (run row5188Orientation.signs 8 0x432142703261403143214270613042106032326140314321421021637230)) = box5188_15_gram35_run0 := by decide +kernel

private def box5188_15_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram35_run0.bind (run row5188Orientation.signs 7 0x4321427032614031432142706130))).map Grid.toRows)
private def box5188_15_gram35_run8 : Option (Grid 12) := box5188_15_gram35_run8Rows.map Grid.ofRows
private theorem box5188_15_gram35_run8_eq : (box5188_15_gram35_run0.bind (run row5188Orientation.signs 7 0x4321427032614031432142706130)) = box5188_15_gram35_run8 := by decide +kernel

private theorem box5188_15_gram35_run : box5188_15_gram34_left.bind (run row5188Orientation.signs 15 0x432142703261403143214270613042106032326140314321421021637230) = box5188_15_gram35_run8 :=
  run_from_eq row5188Orientation.signs 8 7 0x432142703261403143214270613042106032326140314321421021637230 box5188_15_gram35_run0_eq (box5188_15_gram35_run8_eq)

private def box5188_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram35_run8 0 0 2 9 (93977199178329) false).map Grid.toRows)
private def box5188_15_gram35_left : Option (Grid 12) := box5188_15_gram35_leftRows.map Grid.ofRows
private theorem box5188_15_gram35_left_eq : splitChild? row5188Orientation.signs box5188_15_gram35_run8 0 0 2 9 (93977199178329) false = box5188_15_gram35_left := by decide +kernel

private def box5188_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram35_run8 0 0 2 9 (93977199178329) true).map Grid.toRows)
private def box5188_15_gram35_right : Option (Grid 12) := box5188_15_gram35_rightRows.map Grid.ofRows
private theorem box5188_15_gram35_right_eq : splitChild? row5188Orientation.signs box5188_15_gram35_run8 0 0 2 9 (93977199178329) true = box5188_15_gram35_right := by decide +kernel

private def box5188_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram35_left.bind (run row5188Orientation.signs 8 0x729572939273754354925392937253626521432142302130512032977295729372435062514243214230))).map Grid.toRows)
private def box5188_15_gram36_run0 : Option (Grid 12) := box5188_15_gram36_run0Rows.map Grid.ofRows
private theorem box5188_15_gram36_run0_eq : (box5188_15_gram35_left.bind (run row5188Orientation.signs 8 0x729572939273754354925392937253626521432142302130512032977295729372435062514243214230)) = box5188_15_gram36_run0 := by decide +kernel

private def box5188_15_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram36_run0.bind (run row5188Orientation.signs 8 0x7295729392737543549253929372536265214321423021305120))).map Grid.toRows)
private def box5188_15_gram36_run8 : Option (Grid 12) := box5188_15_gram36_run8Rows.map Grid.ofRows
private theorem box5188_15_gram36_run8_eq : (box5188_15_gram36_run0.bind (run row5188Orientation.signs 8 0x7295729392737543549253929372536265214321423021305120)) = box5188_15_gram36_run8 := by decide +kernel

private def box5188_15_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram36_run8.bind (run row5188Orientation.signs 5 0x72957293927375435492))).map Grid.toRows)
private def box5188_15_gram36_run16 : Option (Grid 12) := box5188_15_gram36_run16Rows.map Grid.ofRows
private theorem box5188_15_gram36_run16_eq : (box5188_15_gram36_run8.bind (run row5188Orientation.signs 5 0x72957293927375435492)) = box5188_15_gram36_run16 := by decide +kernel

private theorem box5188_15_gram36_run : box5188_15_gram35_left.bind (run row5188Orientation.signs 21 0x729572939273754354925392937253626521432142302130512032977295729372435062514243214230) = box5188_15_gram36_run16 :=
  run_from_eq row5188Orientation.signs 8 13 0x729572939273754354925392937253626521432142302130512032977295729372435062514243214230 box5188_15_gram36_run0_eq (run_from_eq row5188Orientation.signs 8 5 0x7295729392737543549253929372536265214321423021305120 box5188_15_gram36_run8_eq (box5188_15_gram36_run16_eq))

def box5188_15_gram36 : Tree 12 := .close 21 0x729572939273754354925392937253626521432142302130512032977295729372435062514243214230
private theorem box5188_15_gram36_checked : box5188_15_gram36.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box5188_15_gram36_run (by decide +kernel)

private def box5188_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram35_right.bind (run row5188Orientation.signs 8 0x3297729572937543724354924321429553624230))).map Grid.toRows)
private def box5188_15_gram37_run0 : Option (Grid 12) := box5188_15_gram37_run0Rows.map Grid.ofRows
private theorem box5188_15_gram37_run0_eq : (box5188_15_gram35_right.bind (run row5188Orientation.signs 8 0x3297729572937543724354924321429553624230)) = box5188_15_gram37_run0 := by decide +kernel

private def box5188_15_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram37_run0.bind (run row5188Orientation.signs 2 0x32977295))).map Grid.toRows)
private def box5188_15_gram37_run8 : Option (Grid 12) := box5188_15_gram37_run8Rows.map Grid.ofRows
private theorem box5188_15_gram37_run8_eq : (box5188_15_gram37_run0.bind (run row5188Orientation.signs 2 0x32977295)) = box5188_15_gram37_run8 := by decide +kernel

private theorem box5188_15_gram37_run : box5188_15_gram35_right.bind (run row5188Orientation.signs 10 0x3297729572937543724354924321429553624230) = box5188_15_gram37_run8 :=
  run_from_eq row5188Orientation.signs 8 2 0x3297729572937543724354924321429553624230 box5188_15_gram37_run0_eq (box5188_15_gram37_run8_eq)

def box5188_15_gram37 : Tree 12 := .close 10 0x3297729572937543724354924321429553624230
private theorem box5188_15_gram37_checked : box5188_15_gram37.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box5188_15_gram37_run (by decide +kernel)

def box5188_15_gram35 : Tree 12 := .split 15 0x432142703261403143214270613042106032326140314321421021637230 2 9 (93977199178329) box5188_15_gram36 box5188_15_gram37
private theorem box5188_15_gram35_checked : box5188_15_gram35.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box5188_15_gram35_run box5188_15_gram35_left_eq box5188_15_gram35_right_eq box5188_15_gram36_checked box5188_15_gram37_checked

private def box5188_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram34_right.bind (run row5188Orientation.signs 8 0x9352321053977543539253626521542151929142514291324321423021305120321050626032403143212130421032102130))).map Grid.toRows)
private def box5188_15_gram38_run0 : Option (Grid 12) := box5188_15_gram38_run0Rows.map Grid.ofRows
private theorem box5188_15_gram38_run0_eq : (box5188_15_gram34_right.bind (run row5188Orientation.signs 8 0x9352321053977543539253626521542151929142514291324321423021305120321050626032403143212130421032102130)) = box5188_15_gram38_run0 := by decide +kernel

private def box5188_15_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram38_run0.bind (run row5188Orientation.signs 8 0x93523210539775435392536265215421519291425142913243214230213051203210))).map Grid.toRows)
private def box5188_15_gram38_run8 : Option (Grid 12) := box5188_15_gram38_run8Rows.map Grid.ofRows
private theorem box5188_15_gram38_run8_eq : (box5188_15_gram38_run0.bind (run row5188Orientation.signs 8 0x93523210539775435392536265215421519291425142913243214230213051203210)) = box5188_15_gram38_run8 := by decide +kernel

private def box5188_15_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram38_run8.bind (run row5188Orientation.signs 8 0x935232105397754353925362652154215192))).map Grid.toRows)
private def box5188_15_gram38_run16 : Option (Grid 12) := box5188_15_gram38_run16Rows.map Grid.ofRows
private theorem box5188_15_gram38_run16_eq : (box5188_15_gram38_run8.bind (run row5188Orientation.signs 8 0x935232105397754353925362652154215192)) = box5188_15_gram38_run16 := by decide +kernel

private def box5188_15_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram38_run16.bind (run row5188Orientation.signs 1 0x9352))).map Grid.toRows)
private def box5188_15_gram38_run24 : Option (Grid 12) := box5188_15_gram38_run24Rows.map Grid.ofRows
private theorem box5188_15_gram38_run24_eq : (box5188_15_gram38_run16.bind (run row5188Orientation.signs 1 0x9352)) = box5188_15_gram38_run24 := by decide +kernel

private theorem box5188_15_gram38_run : box5188_15_gram34_right.bind (run row5188Orientation.signs 25 0x9352321053977543539253626521542151929142514291324321423021305120321050626032403143212130421032102130) = box5188_15_gram38_run24 :=
  run_from_eq row5188Orientation.signs 8 17 0x9352321053977543539253626521542151929142514291324321423021305120321050626032403143212130421032102130 box5188_15_gram38_run0_eq (run_from_eq row5188Orientation.signs 8 9 0x93523210539775435392536265215421519291425142913243214230213051203210 box5188_15_gram38_run8_eq (run_from_eq row5188Orientation.signs 8 1 0x935232105397754353925362652154215192 box5188_15_gram38_run16_eq (box5188_15_gram38_run24_eq)))

def box5188_15_gram38 : Tree 12 := .close 25 0x9352321053977543539253626521542151929142514291324321423021305120321050626032403143212130421032102130
private theorem box5188_15_gram38_checked : box5188_15_gram38.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box5188_15_gram38_run (by decide +kernel)

def box5188_15_gram34 : Tree 12 := .split 1 0x5397 2 3 (88202709844687) box5188_15_gram35 box5188_15_gram38
private theorem box5188_15_gram34_checked : box5188_15_gram34.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box5188_15_gram34_run box5188_15_gram34_left_eq box5188_15_gram34_right_eq box5188_15_gram35_checked box5188_15_gram38_checked

private def box5188_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram33_right.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_15_gram39_run0 : Option (Grid 12) := box5188_15_gram39_run0Rows.map Grid.ofRows
private theorem box5188_15_gram39_run0_eq : (box5188_15_gram33_right.bind (run row5188Orientation.signs 1 0x5397)) = box5188_15_gram39_run0 := by decide +kernel

private theorem box5188_15_gram39_run : box5188_15_gram33_right.bind (run row5188Orientation.signs 1 0x5397) = box5188_15_gram39_run0 :=
  box5188_15_gram39_run0_eq

private def box5188_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram39_run0 0 0 2 3 (88202709844687) false).map Grid.toRows)
private def box5188_15_gram39_left : Option (Grid 12) := box5188_15_gram39_leftRows.map Grid.ofRows
private theorem box5188_15_gram39_left_eq : splitChild? row5188Orientation.signs box5188_15_gram39_run0 0 0 2 3 (88202709844687) false = box5188_15_gram39_left := by decide +kernel

private def box5188_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram39_run0 0 0 2 3 (88202709844687) true).map Grid.toRows)
private def box5188_15_gram39_right : Option (Grid 12) := box5188_15_gram39_rightRows.map Grid.ofRows
private theorem box5188_15_gram39_right_eq : splitChild? row5188Orientation.signs box5188_15_gram39_run0 0 0 2 3 (88202709844687) true = box5188_15_gram39_right := by decide +kernel

private def box5188_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram39_left.bind (run row5188Orientation.signs 8 0x4271713272434321213042713261713261307295754372437594549354925392603232614321613042934321423042935362603232614031652143216130512042105194216350629132603232614031432172302130))).map Grid.toRows)
private def box5188_15_gram40_run0 : Option (Grid 12) := box5188_15_gram40_run0Rows.map Grid.ofRows
private theorem box5188_15_gram40_run0_eq : (box5188_15_gram39_left.bind (run row5188Orientation.signs 8 0x4271713272434321213042713261713261307295754372437594549354925392603232614321613042934321423042935362603232614031652143216130512042105194216350629132603232614031432172302130)) = box5188_15_gram40_run0 := by decide +kernel

private def box5188_15_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram40_run0.bind (run row5188Orientation.signs 8 0x42717132724343212130427132617132613072957543724375945493549253926032326143216130429343214230429353626032326140316521432161305120421051942163))).map Grid.toRows)
private def box5188_15_gram40_run8 : Option (Grid 12) := box5188_15_gram40_run8Rows.map Grid.ofRows
private theorem box5188_15_gram40_run8_eq : (box5188_15_gram40_run0.bind (run row5188Orientation.signs 8 0x42717132724343212130427132617132613072957543724375945493549253926032326143216130429343214230429353626032326140316521432161305120421051942163)) = box5188_15_gram40_run8 := by decide +kernel

private def box5188_15_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram40_run8.bind (run row5188Orientation.signs 8 0x427171327243432121304271326171326130729575437243759454935492539260323261432161304293432142304293536260323261))).map Grid.toRows)
private def box5188_15_gram40_run16 : Option (Grid 12) := box5188_15_gram40_run16Rows.map Grid.ofRows
private theorem box5188_15_gram40_run16_eq : (box5188_15_gram40_run8.bind (run row5188Orientation.signs 8 0x427171327243432121304271326171326130729575437243759454935492539260323261432161304293432142304293536260323261)) = box5188_15_gram40_run16 := by decide +kernel

private def box5188_15_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram40_run16.bind (run row5188Orientation.signs 8 0x4271713272434321213042713261713261307295754372437594549354925392603232614321))).map Grid.toRows)
private def box5188_15_gram40_run24 : Option (Grid 12) := box5188_15_gram40_run24Rows.map Grid.ofRows
private theorem box5188_15_gram40_run24_eq : (box5188_15_gram40_run16.bind (run row5188Orientation.signs 8 0x4271713272434321213042713261713261307295754372437594549354925392603232614321)) = box5188_15_gram40_run24 := by decide +kernel

private def box5188_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram40_run24.bind (run row5188Orientation.signs 8 0x42717132724343212130427132617132613072957543))).map Grid.toRows)
private def box5188_15_gram40_run32 : Option (Grid 12) := box5188_15_gram40_run32Rows.map Grid.ofRows
private theorem box5188_15_gram40_run32_eq : (box5188_15_gram40_run24.bind (run row5188Orientation.signs 8 0x42717132724343212130427132617132613072957543)) = box5188_15_gram40_run32 := by decide +kernel

private def box5188_15_gram40_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram40_run32.bind (run row5188Orientation.signs 3 0x427171327243))).map Grid.toRows)
private def box5188_15_gram40_run40 : Option (Grid 12) := box5188_15_gram40_run40Rows.map Grid.ofRows
private theorem box5188_15_gram40_run40_eq : (box5188_15_gram40_run32.bind (run row5188Orientation.signs 3 0x427171327243)) = box5188_15_gram40_run40 := by decide +kernel

private theorem box5188_15_gram40_run : box5188_15_gram39_left.bind (run row5188Orientation.signs 43 0x4271713272434321213042713261713261307295754372437594549354925392603232614321613042934321423042935362603232614031652143216130512042105194216350629132603232614031432172302130) = box5188_15_gram40_run40 :=
  run_from_eq row5188Orientation.signs 8 35 0x4271713272434321213042713261713261307295754372437594549354925392603232614321613042934321423042935362603232614031652143216130512042105194216350629132603232614031432172302130 box5188_15_gram40_run0_eq (run_from_eq row5188Orientation.signs 8 27 0x42717132724343212130427132617132613072957543724375945493549253926032326143216130429343214230429353626032326140316521432161305120421051942163 box5188_15_gram40_run8_eq (run_from_eq row5188Orientation.signs 8 19 0x427171327243432121304271326171326130729575437243759454935492539260323261432161304293432142304293536260323261 box5188_15_gram40_run16_eq (run_from_eq row5188Orientation.signs 8 11 0x4271713272434321213042713261713261307295754372437594549354925392603232614321 box5188_15_gram40_run24_eq (run_from_eq row5188Orientation.signs 8 3 0x42717132724343212130427132617132613072957543 box5188_15_gram40_run32_eq (box5188_15_gram40_run40_eq)))))

private def box5188_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram40_run40 0 0 2 9 (93977199178329) false).map Grid.toRows)
private def box5188_15_gram40_left : Option (Grid 12) := box5188_15_gram40_leftRows.map Grid.ofRows
private theorem box5188_15_gram40_left_eq : splitChild? row5188Orientation.signs box5188_15_gram40_run40 0 0 2 9 (93977199178329) false = box5188_15_gram40_left := by decide +kernel

private def box5188_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram40_run40 0 0 2 9 (93977199178329) true).map Grid.toRows)
private def box5188_15_gram40_right : Option (Grid 12) := box5188_15_gram40_rightRows.map Grid.ofRows
private theorem box5188_15_gram40_right_eq : splitChild? row5188Orientation.signs box5188_15_gram40_run40 0 0 2 9 (93977199178329) true = box5188_15_gram40_right := by decide +kernel

private def box5188_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram40_left.bind (run row5188Orientation.signs 8 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194537454937243b13271325132b26165214321b487b195b394b19453745493724351424271b72174214321b495b265b19453745493759271427432713242716521b396b4957295b195519453745493754372435392519291427142963291324321))).map Grid.toRows)
private def box5188_15_gram41_run0 : Option (Grid 12) := box5188_15_gram41_run0Rows.map Grid.ofRows
private theorem box5188_15_gram41_run0_eq : (box5188_15_gram40_left.bind (run row5188Orientation.signs 8 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194537454937243b13271325132b26165214321b487b195b394b19453745493724351424271b72174214321b495b265b19453745493759271427432713242716521b396b4957295b195519453745493754372435392519291427142963291324321)) = box5188_15_gram41_run0 := by decide +kernel

private def box5188_15_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram41_run0.bind (run row5188Orientation.signs 8 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194537454937243b13271325132b26165214321b487b195b394b19453745493724351424271b72174214321b495b265b19453745493759271427432713242716521b396b4957295b1955194537454937543))).map Grid.toRows)
private def box5188_15_gram41_run8 : Option (Grid 12) := box5188_15_gram41_run8Rows.map Grid.ofRows
private theorem box5188_15_gram41_run8_eq : (box5188_15_gram41_run0.bind (run row5188Orientation.signs 8 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194537454937243b13271325132b26165214321b487b195b394b19453745493724351424271b72174214321b495b265b19453745493759271427432713242716521b396b4957295b1955194537454937543)) = box5188_15_gram41_run8 := by decide +kernel

private def box5188_15_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram41_run8.bind (run row5188Orientation.signs 8 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194537454937243b13271325132b26165214321b487b195b394b19453745493724351424271b72174214321b495b265b19453745493759271427432713242716521))).map Grid.toRows)
private def box5188_15_gram41_run16 : Option (Grid 12) := box5188_15_gram41_run16Rows.map Grid.ofRows
private theorem box5188_15_gram41_run16_eq : (box5188_15_gram41_run8.bind (run row5188Orientation.signs 8 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194537454937243b13271325132b26165214321b487b195b394b19453745493724351424271b72174214321b495b265b19453745493759271427432713242716521)) = box5188_15_gram41_run16 := by decide +kernel

private def box5188_15_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram41_run16.bind (run row5188Orientation.signs 8 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194537454937243b13271325132b26165214321b487b195b394b19453745493724351424271b72174214321b495b265b194))).map Grid.toRows)
private def box5188_15_gram41_run24 : Option (Grid 12) := box5188_15_gram41_run24Rows.map Grid.ofRows
private theorem box5188_15_gram41_run24_eq : (box5188_15_gram41_run16.bind (run row5188Orientation.signs 8 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194537454937243b13271325132b26165214321b487b195b394b19453745493724351424271b72174214321b495b265b194)) = box5188_15_gram41_run24 := by decide +kernel

private def box5188_15_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram41_run24.bind (run row5188Orientation.signs 8 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194537454937243b13271325132b26165214321b487b195b394b194537454937243))).map Grid.toRows)
private def box5188_15_gram41_run32 : Option (Grid 12) := box5188_15_gram41_run32Rows.map Grid.ofRows
private theorem box5188_15_gram41_run32_eq : (box5188_15_gram41_run24.bind (run row5188Orientation.signs 8 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194537454937243b13271325132b26165214321b487b195b394b194537454937243)) = box5188_15_gram41_run32 := by decide +kernel

private def box5188_15_gram41_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram41_run32.bind (run row5188Orientation.signs 8 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194537454937243b13271325132b2616521))).map Grid.toRows)
private def box5188_15_gram41_run40 : Option (Grid 12) := box5188_15_gram41_run40Rows.map Grid.ofRows
private theorem box5188_15_gram41_run40_eq : (box5188_15_gram41_run32.bind (run row5188Orientation.signs 8 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194537454937243b13271325132b2616521)) = box5188_15_gram41_run40 := by decide +kernel

private def box5188_15_gram41_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram41_run40.bind (run row5188Orientation.signs 8 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194))).map Grid.toRows)
private def box5188_15_gram41_run48 : Option (Grid 12) := box5188_15_gram41_run48Rows.map Grid.ofRows
private theorem box5188_15_gram41_run48_eq : (box5188_15_gram41_run40.bind (run row5188Orientation.signs 8 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194)) = box5188_15_gram41_run48 := by decide +kernel

private def box5188_15_gram41_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram41_run48.bind (run row5188Orientation.signs 8 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b1727132))).map Grid.toRows)
private def box5188_15_gram41_run56 : Option (Grid 12) := box5188_15_gram41_run56Rows.map Grid.ofRows
private theorem box5188_15_gram41_run56_eq : (box5188_15_gram41_run48.bind (run row5188Orientation.signs 8 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b1727132)) = box5188_15_gram41_run56 := by decide +kernel

private def box5188_15_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram41_run56.bind (run row5188Orientation.signs 8 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b194))).map Grid.toRows)
private def box5188_15_gram41_run64 : Option (Grid 12) := box5188_15_gram41_run64Rows.map Grid.ofRows
private theorem box5188_15_gram41_run64_eq : (box5188_15_gram41_run56.bind (run row5188Orientation.signs 8 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b194)) = box5188_15_gram41_run64 := by decide +kernel

private def box5188_15_gram41_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram41_run64.bind (run row5188Orientation.signs 8 0x93b2b392b372b261b251b165b1949154))).map Grid.toRows)
private def box5188_15_gram41_run72 : Option (Grid 12) := box5188_15_gram41_run72Rows.map Grid.ofRows
private theorem box5188_15_gram41_run72_eq : (box5188_15_gram41_run64.bind (run row5188Orientation.signs 8 0x93b2b392b372b261b251b165b1949154)) = box5188_15_gram41_run72 := by decide +kernel

private theorem box5188_15_gram41_run : box5188_15_gram40_left.bind (run row5188Orientation.signs 80 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194537454937243b13271325132b26165214321b487b195b394b19453745493724351424271b72174214321b495b265b19453745493759271427432713242716521b396b4957295b195519453745493754372435392519291427142963291324321) = box5188_15_gram41_run72 :=
  run_from_eq row5188Orientation.signs 8 72 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194537454937243b13271325132b26165214321b487b195b394b19453745493724351424271b72174214321b495b265b19453745493759271427432713242716521b396b4957295b195519453745493754372435392519291427142963291324321 box5188_15_gram41_run0_eq (run_from_eq row5188Orientation.signs 8 64 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194537454937243b13271325132b26165214321b487b195b394b19453745493724351424271b72174214321b495b265b19453745493759271427432713242716521b396b4957295b1955194537454937543 box5188_15_gram41_run8_eq (run_from_eq row5188Orientation.signs 8 56 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194537454937243b13271325132b26165214321b487b195b394b19453745493724351424271b72174214321b495b265b19453745493759271427432713242716521 box5188_15_gram41_run16_eq (run_from_eq row5188Orientation.signs 8 48 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194537454937243b13271325132b26165214321b487b195b394b19453745493724351424271b72174214321b495b265b194 box5188_15_gram41_run24_eq (run_from_eq row5188Orientation.signs 8 40 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194537454937243b13271325132b26165214321b487b195b394b194537454937243 box5188_15_gram41_run32_eq (run_from_eq row5188Orientation.signs 8 32 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194537454937243b13271325132b2616521 box5188_15_gram41_run40_eq (run_from_eq row5188Orientation.signs 8 24 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194 box5188_15_gram41_run48_eq (run_from_eq row5188Orientation.signs 8 16 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b1727132 box5188_15_gram41_run56_eq (run_from_eq row5188Orientation.signs 8 8 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b194 box5188_15_gram41_run64_eq (box5188_15_gram41_run72_eq)))))))))

def box5188_15_gram41 : Tree 12 := .close 80 0x93b2b392b372b261b251b165b194915451b2b4725132b261b251b7216521b19453749154549351b27592b472b172713251324271b261b251b7217421b165b194537454937243b13271325132b26165214321b487b195b394b19453745493724351424271b72174214321b495b265b19453745493759271427432713242716521b396b4957295b195519453745493754372435392519291427142963291324321
private theorem box5188_15_gram41_checked : box5188_15_gram41.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box5188_15_gram41_run (by decide +kernel)

private def box5188_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram40_right.bind (run row5188Orientation.signs 6 0x104343724072432172954295))).map Grid.toRows)
private def box5188_15_gram42_run0 : Option (Grid 12) := box5188_15_gram42_run0Rows.map Grid.ofRows
private theorem box5188_15_gram42_run0_eq : (box5188_15_gram40_right.bind (run row5188Orientation.signs 6 0x104343724072432172954295)) = box5188_15_gram42_run0 := by decide +kernel

private theorem box5188_15_gram42_run : box5188_15_gram40_right.bind (run row5188Orientation.signs 6 0x104343724072432172954295) = box5188_15_gram42_run0 :=
  box5188_15_gram42_run0_eq

def box5188_15_gram42 : Tree 12 := .close 6 0x104343724072432172954295
private theorem box5188_15_gram42_checked : box5188_15_gram42.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box5188_15_gram42_run (by decide +kernel)

def box5188_15_gram40 : Tree 12 := .split 43 0x4271713272434321213042713261713261307295754372437594549354925392603232614321613042934321423042935362603232614031652143216130512042105194216350629132603232614031432172302130 2 9 (93977199178329) box5188_15_gram41 box5188_15_gram42
private theorem box5188_15_gram40_checked : box5188_15_gram40.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box5188_15_gram40_run box5188_15_gram40_left_eq box5188_15_gram40_right_eq box5188_15_gram41_checked box5188_15_gram42_checked

private def box5188_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram39_right.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321423021303210b396b4957295537481745493754372437143539251925342514291326132403143214230213032105493549253925362403196216521432142302130512032105192506291326032643140314321402121304210321072632130))).map Grid.toRows)
private def box5188_15_gram43_run0 : Option (Grid 12) := box5188_15_gram43_run0Rows.map Grid.ofRows
private theorem box5188_15_gram43_run0_eq : (box5188_15_gram39_right.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321423021303210b396b4957295537481745493754372437143539251925342514291326132403143214230213032105493549253925362403196216521432142302130512032105192506291326032643140314321402121304210321072632130)) = box5188_15_gram43_run0 := by decide +kernel

private def box5188_15_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run0.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321423021303210b396b49572955374817454937543724371435392519253425142913261324031432142302130321054935492539253624031962165214321423021305120321051925062913260326431))).map Grid.toRows)
private def box5188_15_gram43_run8 : Option (Grid 12) := box5188_15_gram43_run8Rows.map Grid.ofRows
private theorem box5188_15_gram43_run8_eq : (box5188_15_gram43_run0.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321423021303210b396b49572955374817454937543724371435392519253425142913261324031432142302130321054935492539253624031962165214321423021305120321051925062913260326431)) = box5188_15_gram43_run8 := by decide +kernel

private def box5188_15_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run8.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321423021303210b396b495729553748174549375437243714353925192534251429132613240314321423021303210549354925392536240319621652143214230))).map Grid.toRows)
private def box5188_15_gram43_run16 : Option (Grid 12) := box5188_15_gram43_run16Rows.map Grid.ofRows
private theorem box5188_15_gram43_run16_eq : (box5188_15_gram43_run8.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321423021303210b396b495729553748174549375437243714353925192534251429132613240314321423021303210549354925392536240319621652143214230)) = box5188_15_gram43_run16 := by decide +kernel

private def box5188_15_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run16.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321423021303210b396b4957295537481745493754372437143539251925342514291326132403143214230213032105493))).map Grid.toRows)
private def box5188_15_gram43_run24 : Option (Grid 12) := box5188_15_gram43_run24Rows.map Grid.ofRows
private theorem box5188_15_gram43_run24_eq : (box5188_15_gram43_run16.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321423021303210b396b4957295537481745493754372437143539251925342514291326132403143214230213032105493)) = box5188_15_gram43_run24 := by decide +kernel

private def box5188_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run24.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321423021303210b396b49572955374817454937543724371435392519253425142))).map Grid.toRows)
private def box5188_15_gram43_run32 : Option (Grid 12) := box5188_15_gram43_run32Rows.map Grid.ofRows
private theorem box5188_15_gram43_run32_eq : (box5188_15_gram43_run24.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321423021303210b396b49572955374817454937543724371435392519253425142)) = box5188_15_gram43_run32 := by decide +kernel

private def box5188_15_gram43_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run32.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321423021303210b396b495729553748174))).map Grid.toRows)
private def box5188_15_gram43_run40 : Option (Grid 12) := box5188_15_gram43_run40Rows.map Grid.ofRows
private theorem box5188_15_gram43_run40_eq : (box5188_15_gram43_run32.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321423021303210b396b495729553748174)) = box5188_15_gram43_run40 := by decide +kernel

private def box5188_15_gram43_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run40.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321))).map Grid.toRows)
private def box5188_15_gram43_run48 : Option (Grid 12) := box5188_15_gram43_run48Rows.map Grid.ofRows
private theorem box5188_15_gram43_run48_eq : (box5188_15_gram43_run40.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321)) = box5188_15_gram43_run48 := by decide +kernel

private def box5188_15_gram43_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run48.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b39453745493987291427142))).map Grid.toRows)
private def box5188_15_gram43_run56 : Option (Grid 12) := box5188_15_gram43_run56Rows.map Grid.ofRows
private theorem box5188_15_gram43_run56_eq : (box5188_15_gram43_run48.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b39453745493987291427142)) = box5188_15_gram43_run56 := by decide +kernel

private def box5188_15_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run56.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b45375438243))).map Grid.toRows)
private def box5188_15_gram43_run64 : Option (Grid 12) := box5188_15_gram43_run64Rows.map Grid.ofRows
private theorem box5188_15_gram43_run64_eq : (box5188_15_gram43_run56.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b45375438243)) = box5188_15_gram43_run64 := by decide +kernel

private def box5188_15_gram43_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run64.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054))).map Grid.toRows)
private def box5188_15_gram43_run72 : Option (Grid 12) := box5188_15_gram43_run72Rows.map Grid.ofRows
private theorem box5188_15_gram43_run72_eq : (box5188_15_gram43_run64.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054)) = box5188_15_gram43_run72 := by decide +kernel

private def box5188_15_gram43_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run72.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b2614031))).map Grid.toRows)
private def box5188_15_gram43_run80 : Option (Grid 12) := box5188_15_gram43_run80Rows.map Grid.ofRows
private theorem box5188_15_gram43_run80_eq : (box5188_15_gram43_run72.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b2614031)) = box5188_15_gram43_run80 := by decide +kernel

private def box5188_15_gram43_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run80.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192))).map Grid.toRows)
private def box5188_15_gram43_run88 : Option (Grid 12) := box5188_15_gram43_run88Rows.map Grid.ofRows
private theorem box5188_15_gram43_run88_eq : (box5188_15_gram43_run80.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192)) = box5188_15_gram43_run88 := by decide +kernel

private def box5188_15_gram43_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run88.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142))).map Grid.toRows)
private def box5188_15_gram43_run96 : Option (Grid 12) := box5188_15_gram43_run96Rows.map Grid.ofRows
private theorem box5188_15_gram43_run96_eq : (box5188_15_gram43_run88.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142)) = box5188_15_gram43_run96 := by decide +kernel

private def box5188_15_gram43_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run96.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142))).map Grid.toRows)
private def box5188_15_gram43_run104 : Option (Grid 12) := box5188_15_gram43_run104Rows.map Grid.ofRows
private theorem box5188_15_gram43_run104_eq : (box5188_15_gram43_run96.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142)) = box5188_15_gram43_run104 := by decide +kernel

private def box5188_15_gram43_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run104.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130))).map Grid.toRows)
private def box5188_15_gram43_run112 : Option (Grid 12) := box5188_15_gram43_run112Rows.map Grid.ofRows
private theorem box5188_15_gram43_run112_eq : (box5188_15_gram43_run104.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130)) = box5188_15_gram43_run112 := by decide +kernel

private def box5188_15_gram43_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run112.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b261))).map Grid.toRows)
private def box5188_15_gram43_run120 : Option (Grid 12) := box5188_15_gram43_run120Rows.map Grid.ofRows
private theorem box5188_15_gram43_run120_eq : (box5188_15_gram43_run112.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b261)) = box5188_15_gram43_run120 := by decide +kernel

private def box5188_15_gram43_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run120.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b1945374))).map Grid.toRows)
private def box5188_15_gram43_run128 : Option (Grid 12) := box5188_15_gram43_run128Rows.map Grid.ofRows
private theorem box5188_15_gram43_run128_eq : (box5188_15_gram43_run120.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b1945374)) = box5188_15_gram43_run128 := by decide +kernel

private def box5188_15_gram43_run136Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run128.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b4216421))).map Grid.toRows)
private def box5188_15_gram43_run136 : Option (Grid 12) := box5188_15_gram43_run136Rows.map Grid.ofRows
private theorem box5188_15_gram43_run136_eq : (box5188_15_gram43_run128.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b4216421)) = box5188_15_gram43_run136 := by decide +kernel

private def box5188_15_gram43_run144Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run136.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b14291425142))).map Grid.toRows)
private def box5188_15_gram43_run144 : Option (Grid 12) := box5188_15_gram43_run144Rows.map Grid.ofRows
private theorem box5188_15_gram43_run144_eq : (box5188_15_gram43_run136.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b14291425142)) = box5188_15_gram43_run144 := by decide +kernel

private def box5188_15_gram43_run152Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run144.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374))).map Grid.toRows)
private def box5188_15_gram43_run152 : Option (Grid 12) := box5188_15_gram43_run152Rows.map Grid.ofRows
private theorem box5188_15_gram43_run152_eq : (box5188_15_gram43_run144.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374)) = box5188_15_gram43_run152 := by decide +kernel

private def box5188_15_gram43_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run152.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261))).map Grid.toRows)
private def box5188_15_gram43_run160 : Option (Grid 12) := box5188_15_gram43_run160Rows.map Grid.ofRows
private theorem box5188_15_gram43_run160_eq : (box5188_15_gram43_run152.bind (run row5188Orientation.signs 8 0x64b853b6b365b165b194537491545493754386b251b25142b261)) = box5188_15_gram43_run160 := by decide +kernel

private def box5188_15_gram43_run168Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_run160.bind (run row5188Orientation.signs 5 0x64b853b6b365b165b194))).map Grid.toRows)
private def box5188_15_gram43_run168 : Option (Grid 12) := box5188_15_gram43_run168Rows.map Grid.ofRows
private theorem box5188_15_gram43_run168_eq : (box5188_15_gram43_run160.bind (run row5188Orientation.signs 5 0x64b853b6b365b165b194)) = box5188_15_gram43_run168 := by decide +kernel

private theorem box5188_15_gram43_run : box5188_15_gram39_right.bind (run row5188Orientation.signs 173 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321423021303210b396b4957295537481745493754372437143539251925342514291326132403143214230213032105493549253925362403196216521432142302130512032105192506291326032643140314321402121304210321072632130) = box5188_15_gram43_run168 :=
  run_from_eq row5188Orientation.signs 8 165 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321423021303210b396b4957295537481745493754372437143539251925342514291326132403143214230213032105493549253925362403196216521432142302130512032105192506291326032643140314321402121304210321072632130 box5188_15_gram43_run0_eq (run_from_eq row5188Orientation.signs 8 157 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321423021303210b396b49572955374817454937543724371435392519253425142913261324031432142302130321054935492539253624031962165214321423021305120321051925062913260326431 box5188_15_gram43_run8_eq (run_from_eq row5188Orientation.signs 8 149 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321423021303210b396b495729553748174549375437243714353925192534251429132613240314321423021303210549354925392536240319621652143214230 box5188_15_gram43_run16_eq (run_from_eq row5188Orientation.signs 8 141 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321423021303210b396b4957295537481745493754372437143539251925342514291326132403143214230213032105493 box5188_15_gram43_run24_eq (run_from_eq row5188Orientation.signs 8 133 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321423021303210b396b49572955374817454937543724371435392519253425142 box5188_15_gram43_run32_eq (run_from_eq row5188Orientation.signs 8 125 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321423021303210b396b495729553748174 box5188_15_gram43_run40_eq (run_from_eq row5188Orientation.signs 8 117 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321 box5188_15_gram43_run48_eq (run_from_eq row5188Orientation.signs 8 109 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b39453745493987291427142 box5188_15_gram43_run56_eq (run_from_eq row5188Orientation.signs 8 101 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b45375438243 box5188_15_gram43_run64_eq (run_from_eq row5188Orientation.signs 8 93 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054 box5188_15_gram43_run72_eq (run_from_eq row5188Orientation.signs 8 85 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b2614031 box5188_15_gram43_run80_eq (run_from_eq row5188Orientation.signs 8 77 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192 box5188_15_gram43_run88_eq (run_from_eq row5188Orientation.signs 8 69 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142 box5188_15_gram43_run96_eq (run_from_eq row5188Orientation.signs 8 61 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142 box5188_15_gram43_run104_eq (run_from_eq row5188Orientation.signs 8 53 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130 box5188_15_gram43_run112_eq (run_from_eq row5188Orientation.signs 8 45 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b261 box5188_15_gram43_run120_eq (run_from_eq row5188Orientation.signs 8 37 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b1945374 box5188_15_gram43_run128_eq (run_from_eq row5188Orientation.signs 8 29 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b4216421 box5188_15_gram43_run136_eq (run_from_eq row5188Orientation.signs 8 21 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b14291425142 box5188_15_gram43_run144_eq (run_from_eq row5188Orientation.signs 8 13 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374 box5188_15_gram43_run152_eq (run_from_eq row5188Orientation.signs 8 5 0x64b853b6b365b165b194537491545493754386b251b25142b261 box5188_15_gram43_run160_eq (box5188_15_gram43_run168_eq)))))))))))))))))))))

private def box5188_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram43_run168 0 0 2 9 (93977199178329) false).map Grid.toRows)
private def box5188_15_gram43_left : Option (Grid 12) := box5188_15_gram43_leftRows.map Grid.ofRows
private theorem box5188_15_gram43_left_eq : splitChild? row5188Orientation.signs box5188_15_gram43_run168 0 0 2 9 (93977199178329) false = box5188_15_gram43_left := by decide +kernel

private def box5188_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram43_run168 0 0 2 9 (93977199178329) true).map Grid.toRows)
private def box5188_15_gram43_right : Option (Grid 12) := box5188_15_gram43_rightRows.map Grid.ofRows
private theorem box5188_15_gram43_right_eq : splitChild? row5188Orientation.signs box5188_15_gram43_run168 0 0 2 9 (93977199178329) true = box5188_15_gram43_right := by decide +kernel

private def box5188_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_left.bind (run row5188Orientation.signs 8 0x30626042426164b561b5b1949154b493549391b251b2b261b251b5216521))).map Grid.toRows)
private def box5188_15_gram44_run0 : Option (Grid 12) := box5188_15_gram44_run0Rows.map Grid.ofRows
private theorem box5188_15_gram44_run0_eq : (box5188_15_gram43_left.bind (run row5188Orientation.signs 8 0x30626042426164b561b5b1949154b493549391b251b2b261b251b5216521)) = box5188_15_gram44_run0 := by decide +kernel

private def box5188_15_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram44_run0.bind (run row5188Orientation.signs 7 0x30626042426164b561b5b1949154))).map Grid.toRows)
private def box5188_15_gram44_run8 : Option (Grid 12) := box5188_15_gram44_run8Rows.map Grid.ofRows
private theorem box5188_15_gram44_run8_eq : (box5188_15_gram44_run0.bind (run row5188Orientation.signs 7 0x30626042426164b561b5b1949154)) = box5188_15_gram44_run8 := by decide +kernel

private theorem box5188_15_gram44_run : box5188_15_gram43_left.bind (run row5188Orientation.signs 15 0x30626042426164b561b5b1949154b493549391b251b2b261b251b5216521) = box5188_15_gram44_run8 :=
  run_from_eq row5188Orientation.signs 8 7 0x30626042426164b561b5b1949154b493549391b251b2b261b251b5216521 box5188_15_gram44_run0_eq (box5188_15_gram44_run8_eq)

def box5188_15_gram44 : Tree 12 := .close 15 0x30626042426164b561b5b1949154b493549391b251b2b261b251b5216521
private theorem box5188_15_gram44_checked : box5188_15_gram44.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box5188_15_gram44_run (by decide +kernel)

private def box5188_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram43_right.bind (run row5188Orientation.signs 8 0x60426032426132414031432164b54295b493))).map Grid.toRows)
private def box5188_15_gram45_run0 : Option (Grid 12) := box5188_15_gram45_run0Rows.map Grid.ofRows
private theorem box5188_15_gram45_run0_eq : (box5188_15_gram43_right.bind (run row5188Orientation.signs 8 0x60426032426132414031432164b54295b493)) = box5188_15_gram45_run0 := by decide +kernel

private def box5188_15_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram45_run0.bind (run row5188Orientation.signs 1 0x6042))).map Grid.toRows)
private def box5188_15_gram45_run8 : Option (Grid 12) := box5188_15_gram45_run8Rows.map Grid.ofRows
private theorem box5188_15_gram45_run8_eq : (box5188_15_gram45_run0.bind (run row5188Orientation.signs 1 0x6042)) = box5188_15_gram45_run8 := by decide +kernel

private theorem box5188_15_gram45_run : box5188_15_gram43_right.bind (run row5188Orientation.signs 9 0x60426032426132414031432164b54295b493) = box5188_15_gram45_run8 :=
  run_from_eq row5188Orientation.signs 8 1 0x60426032426132414031432164b54295b493 box5188_15_gram45_run0_eq (box5188_15_gram45_run8_eq)

def box5188_15_gram45 : Tree 12 := .close 9 0x60426032426132414031432164b54295b493
private theorem box5188_15_gram45_checked : box5188_15_gram45.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box5188_15_gram45_run (by decide +kernel)

def box5188_15_gram43 : Tree 12 := .split 173 0x64b853b6b365b165b194537491545493754386b251b25142b261b2516521423053b6b165b394b1945374915454937543824351b2b1429142514261326032b261b25140316521b421642143214230321083b953b6b165b194537491545493984351b2b14291425142b2616451b25140316521b421432142302130321083b953b6b165b394537451b2b142b261b25140316521b42151b2b1425142b261b251b42143214230b165b1945192987291425142b13291326132b261403165214321b470423021303210b194b054b173b763b263b0637063b4537543824383b9b365b3945374549398729142714251426032403282414031762165214321423021303210b396b4957295537481745493754372437143539251925342514291326132403143214230213032105493549253925362403196216521432142302130512032105192506291326032643140314321402121304210321072632130 2 9 (93977199178329) box5188_15_gram44 box5188_15_gram45
private theorem box5188_15_gram43_checked : box5188_15_gram43.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box5188_15_gram43_run box5188_15_gram43_left_eq box5188_15_gram43_right_eq box5188_15_gram44_checked box5188_15_gram45_checked

def box5188_15_gram39 : Tree 12 := .split 1 0x5397 2 3 (88202709844687) box5188_15_gram40 box5188_15_gram43
private theorem box5188_15_gram39_checked : box5188_15_gram39.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box5188_15_gram39_run box5188_15_gram39_left_eq box5188_15_gram39_right_eq box5188_15_gram40_checked box5188_15_gram43_checked

def box5188_15_gram33 : Tree 12 := .split 2 0x72954295 3 9 (-70103727813815) box5188_15_gram34 box5188_15_gram39
theorem box5188_15_gram33_checked : box5188_15_gram33.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box5188_15_gram33_run box5188_15_gram33_left_eq box5188_15_gram33_right_eq box5188_15_gram34_checked box5188_15_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
