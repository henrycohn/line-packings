module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.Bounds

/-! # Gram checks for row 5620 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram7_right.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_12_gram21_run0 : Option (Grid 12) := box5620_12_gram21_run0Rows.map Grid.ofRows
private theorem box5620_12_gram21_run0_eq : (box5620_12_gram7_right.bind (run row5620Orientation.signs 1 0xa397)) = box5620_12_gram21_run0 := by decide +kernel

private theorem box5620_12_gram21_run : box5620_12_gram7_right.bind (run row5620Orientation.signs 1 0xa397) = box5620_12_gram21_run0 :=
  box5620_12_gram21_run0_eq

private def box5620_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram21_run0 0 0 1 9 (47077777583876) false).map Grid.toRows)
private def box5620_12_gram21_left : Option (Grid 12) := box5620_12_gram21_leftRows.map Grid.ofRows
private theorem box5620_12_gram21_left_eq : splitChild? row5620Orientation.signs box5620_12_gram21_run0 0 0 1 9 (47077777583876) false = box5620_12_gram21_left := by decide +kernel

private def box5620_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram21_run0 0 0 1 9 (47077777583876) true).map Grid.toRows)
private def box5620_12_gram21_right : Option (Grid 12) := box5620_12_gram21_rightRows.map Grid.ofRows
private theorem box5620_12_gram21_right_eq : splitChild? row5620Orientation.signs box5620_12_gram21_run0 0 0 1 9 (47077777583876) true = box5620_12_gram21_right := by decide +kernel

private def box5620_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram21_left.bind (run row5620Orientation.signs 3 0xa295a1949261))).map Grid.toRows)
private def box5620_12_gram22_run0 : Option (Grid 12) := box5620_12_gram22_run0Rows.map Grid.ofRows
private theorem box5620_12_gram22_run0_eq : (box5620_12_gram21_left.bind (run row5620Orientation.signs 3 0xa295a1949261)) = box5620_12_gram22_run0 := by decide +kernel

private theorem box5620_12_gram22_run : box5620_12_gram21_left.bind (run row5620Orientation.signs 3 0xa295a1949261) = box5620_12_gram22_run0 :=
  box5620_12_gram22_run0_eq

private def box5620_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram22_run0 0 0 3 9 (-149302714259704) false).map Grid.toRows)
private def box5620_12_gram22_left : Option (Grid 12) := box5620_12_gram22_leftRows.map Grid.ofRows
private theorem box5620_12_gram22_left_eq : splitChild? row5620Orientation.signs box5620_12_gram22_run0 0 0 3 9 (-149302714259704) false = box5620_12_gram22_left := by decide +kernel

private def box5620_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram22_run0 0 0 3 9 (-149302714259704) true).map Grid.toRows)
private def box5620_12_gram22_right : Option (Grid 12) := box5620_12_gram22_rightRows.map Grid.ofRows
private theorem box5620_12_gram22_right_eq : splitChild? row5620Orientation.signs box5620_12_gram22_run0 0 0 3 9 (-149302714259704) true = box5620_12_gram22_right := by decide +kernel

private def box5620_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram22_left.bind (run row5620Orientation.signs 5 0x716340317693a1934391))).map Grid.toRows)
private def box5620_12_gram23_run0 : Option (Grid 12) := box5620_12_gram23_run0Rows.map Grid.ofRows
private theorem box5620_12_gram23_run0_eq : (box5620_12_gram22_left.bind (run row5620Orientation.signs 5 0x716340317693a1934391)) = box5620_12_gram23_run0 := by decide +kernel

private theorem box5620_12_gram23_run : box5620_12_gram22_left.bind (run row5620Orientation.signs 5 0x716340317693a1934391) = box5620_12_gram23_run0 :=
  box5620_12_gram23_run0_eq

private def box5620_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram23_run0 0 0 7 9 (-174465102095357) false).map Grid.toRows)
private def box5620_12_gram23_left : Option (Grid 12) := box5620_12_gram23_leftRows.map Grid.ofRows
private theorem box5620_12_gram23_left_eq : splitChild? row5620Orientation.signs box5620_12_gram23_run0 0 0 7 9 (-174465102095357) false = box5620_12_gram23_left := by decide +kernel

private def box5620_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram23_run0 0 0 7 9 (-174465102095357) true).map Grid.toRows)
private def box5620_12_gram23_right : Option (Grid 12) := box5620_12_gram23_rightRows.map Grid.ofRows
private theorem box5620_12_gram23_right_eq : splitChild? row5620Orientation.signs box5620_12_gram23_run0 0 0 7 9 (-174465102095357) true = box5620_12_gram23_right := by decide +kernel

private def box5620_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram23_left.bind (run row5620Orientation.signs 8 0x3210a29595a2a132219092612190a297a2957293906395a260323210a297a176a06392613261219072a9a697a397769372939063))).map Grid.toRows)
private def box5620_12_gram24_run0 : Option (Grid 12) := box5620_12_gram24_run0Rows.map Grid.ofRows
private theorem box5620_12_gram24_run0_eq : (box5620_12_gram23_left.bind (run row5620Orientation.signs 8 0x3210a29595a2a132219092612190a297a2957293906395a260323210a297a176a06392613261219072a9a697a397769372939063)) = box5620_12_gram24_run0 := by decide +kernel

private def box5620_12_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram24_run0.bind (run row5620Orientation.signs 8 0x3210a29595a2a132219092612190a297a2957293906395a260323210a297a176a0639261))).map Grid.toRows)
private def box5620_12_gram24_run8 : Option (Grid 12) := box5620_12_gram24_run8Rows.map Grid.ofRows
private theorem box5620_12_gram24_run8_eq : (box5620_12_gram24_run0.bind (run row5620Orientation.signs 8 0x3210a29595a2a132219092612190a297a2957293906395a260323210a297a176a0639261)) = box5620_12_gram24_run8 := by decide +kernel

private def box5620_12_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram24_run8.bind (run row5620Orientation.signs 8 0x3210a29595a2a132219092612190a297a2957293))).map Grid.toRows)
private def box5620_12_gram24_run16 : Option (Grid 12) := box5620_12_gram24_run16Rows.map Grid.ofRows
private theorem box5620_12_gram24_run16_eq : (box5620_12_gram24_run8.bind (run row5620Orientation.signs 8 0x3210a29595a2a132219092612190a297a2957293)) = box5620_12_gram24_run16 := by decide +kernel

private def box5620_12_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram24_run16.bind (run row5620Orientation.signs 2 0x3210a295))).map Grid.toRows)
private def box5620_12_gram24_run24 : Option (Grid 12) := box5620_12_gram24_run24Rows.map Grid.ofRows
private theorem box5620_12_gram24_run24_eq : (box5620_12_gram24_run16.bind (run row5620Orientation.signs 2 0x3210a295)) = box5620_12_gram24_run24 := by decide +kernel

private theorem box5620_12_gram24_run : box5620_12_gram23_left.bind (run row5620Orientation.signs 26 0x3210a29595a2a132219092612190a297a2957293906395a260323210a297a176a06392613261219072a9a697a397769372939063) = box5620_12_gram24_run24 :=
  run_from_eq row5620Orientation.signs 8 18 0x3210a29595a2a132219092612190a297a2957293906395a260323210a297a176a06392613261219072a9a697a397769372939063 box5620_12_gram24_run0_eq (run_from_eq row5620Orientation.signs 8 10 0x3210a29595a2a132219092612190a297a2957293906395a260323210a297a176a0639261 box5620_12_gram24_run8_eq (run_from_eq row5620Orientation.signs 8 2 0x3210a29595a2a132219092612190a297a2957293 box5620_12_gram24_run16_eq (box5620_12_gram24_run24_eq)))

private def box5620_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram24_run24 0 0 1 9 (36832969534167) false).map Grid.toRows)
private def box5620_12_gram24_left : Option (Grid 12) := box5620_12_gram24_leftRows.map Grid.ofRows
private theorem box5620_12_gram24_left_eq : splitChild? row5620Orientation.signs box5620_12_gram24_run24 0 0 1 9 (36832969534167) false = box5620_12_gram24_left := by decide +kernel

private def box5620_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram24_run24 0 0 1 9 (36832969534167) true).map Grid.toRows)
private def box5620_12_gram24_right : Option (Grid 12) := box5620_12_gram24_rightRows.map Grid.ofRows
private theorem box5620_12_gram24_right_eq : splitChild? row5620Orientation.signs box5620_12_gram24_run24 0 0 1 9 (36832969534167) true = box5620_12_gram24_right := by decide +kernel

private def box5620_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram24_left.bind (run row5620Orientation.signs 8 0x21a992a5a29595a2a132a2919261952121905120321051a9a295a19495a25062a1326032a2919261326190412190))).map Grid.toRows)
private def box5620_12_gram25_run0 : Option (Grid 12) := box5620_12_gram25_run0Rows.map Grid.ofRows
private theorem box5620_12_gram25_run0_eq : (box5620_12_gram24_left.bind (run row5620Orientation.signs 8 0x21a992a5a29595a2a132a2919261952121905120321051a9a295a19495a25062a1326032a2919261326190412190)) = box5620_12_gram25_run0 := by decide +kernel

private def box5620_12_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram25_run0.bind (run row5620Orientation.signs 8 0x21a992a5a29595a2a132a2919261952121905120321051a9a295a19495a2))).map Grid.toRows)
private def box5620_12_gram25_run8 : Option (Grid 12) := box5620_12_gram25_run8Rows.map Grid.ofRows
private theorem box5620_12_gram25_run8_eq : (box5620_12_gram25_run0.bind (run row5620Orientation.signs 8 0x21a992a5a29595a2a132a2919261952121905120321051a9a295a19495a2)) = box5620_12_gram25_run8 := by decide +kernel

private def box5620_12_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram25_run8.bind (run row5620Orientation.signs 7 0x21a992a5a29595a2a132a2919261))).map Grid.toRows)
private def box5620_12_gram25_run16 : Option (Grid 12) := box5620_12_gram25_run16Rows.map Grid.ofRows
private theorem box5620_12_gram25_run16_eq : (box5620_12_gram25_run8.bind (run row5620Orientation.signs 7 0x21a992a5a29595a2a132a2919261)) = box5620_12_gram25_run16 := by decide +kernel

private theorem box5620_12_gram25_run : box5620_12_gram24_left.bind (run row5620Orientation.signs 23 0x21a992a5a29595a2a132a2919261952121905120321051a9a295a19495a25062a1326032a2919261326190412190) = box5620_12_gram25_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x21a992a5a29595a2a132a2919261952121905120321051a9a295a19495a25062a1326032a2919261326190412190 box5620_12_gram25_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x21a992a5a29595a2a132a2919261952121905120321051a9a295a19495a2 box5620_12_gram25_run8_eq (box5620_12_gram25_run16_eq))

def box5620_12_gram25 : Tree 12 := .close 23 0x21a992a5a29595a2a132a2919261952121905120321051a9a295a19495a25062a1326032a2919261326190412190
private theorem box5620_12_gram25_checked : box5620_12_gram25.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram25_run (by decide +kernel)

private def box5620_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram24_right.bind (run row5620Orientation.signs 8 0x92a792a572a57293a253754354925362a2919521652142902190512075a954a953a951a990a595a26592a09250626032952121905120321051a9a29595a2659250626032a291926132614031219074a9a493a193439192619031))).map Grid.toRows)
private def box5620_12_gram26_run0 : Option (Grid 12) := box5620_12_gram26_run0Rows.map Grid.ofRows
private theorem box5620_12_gram26_run0_eq : (box5620_12_gram24_right.bind (run row5620Orientation.signs 8 0x92a792a572a57293a253754354925362a2919521652142902190512075a954a953a951a990a595a26592a09250626032952121905120321051a9a29595a2659250626032a291926132614031219074a9a493a193439192619031)) = box5620_12_gram26_run0 := by decide +kernel

private def box5620_12_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram26_run0.bind (run row5620Orientation.signs 8 0x92a792a572a57293a253754354925362a2919521652142902190512075a954a953a951a990a595a26592a09250626032952121905120321051a9a29595a2659250626032a29192613261))).map Grid.toRows)
private def box5620_12_gram26_run8 : Option (Grid 12) := box5620_12_gram26_run8Rows.map Grid.ofRows
private theorem box5620_12_gram26_run8_eq : (box5620_12_gram26_run0.bind (run row5620Orientation.signs 8 0x92a792a572a57293a253754354925362a2919521652142902190512075a954a953a951a990a595a26592a09250626032952121905120321051a9a29595a2659250626032a29192613261)) = box5620_12_gram26_run8 := by decide +kernel

private def box5620_12_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram26_run8.bind (run row5620Orientation.signs 8 0x92a792a572a57293a253754354925362a2919521652142902190512075a954a953a951a990a595a26592a09250626032952121905120321051a9))).map Grid.toRows)
private def box5620_12_gram26_run16 : Option (Grid 12) := box5620_12_gram26_run16Rows.map Grid.ofRows
private theorem box5620_12_gram26_run16_eq : (box5620_12_gram26_run8.bind (run row5620Orientation.signs 8 0x92a792a572a57293a253754354925362a2919521652142902190512075a954a953a951a990a595a26592a09250626032952121905120321051a9)) = box5620_12_gram26_run16 := by decide +kernel

private def box5620_12_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram26_run16.bind (run row5620Orientation.signs 8 0x92a792a572a57293a253754354925362a2919521652142902190512075a954a953a951a990a595a26592))).map Grid.toRows)
private def box5620_12_gram26_run24 : Option (Grid 12) := box5620_12_gram26_run24Rows.map Grid.ofRows
private theorem box5620_12_gram26_run24_eq : (box5620_12_gram26_run16.bind (run row5620Orientation.signs 8 0x92a792a572a57293a253754354925362a2919521652142902190512075a954a953a951a990a595a26592)) = box5620_12_gram26_run24 := by decide +kernel

private def box5620_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram26_run24.bind (run row5620Orientation.signs 8 0x92a792a572a57293a253754354925362a2919521652142902190))).map Grid.toRows)
private def box5620_12_gram26_run32 : Option (Grid 12) := box5620_12_gram26_run32Rows.map Grid.ofRows
private theorem box5620_12_gram26_run32_eq : (box5620_12_gram26_run24.bind (run row5620Orientation.signs 8 0x92a792a572a57293a253754354925362a2919521652142902190)) = box5620_12_gram26_run32 := by decide +kernel

private def box5620_12_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram26_run32.bind (run row5620Orientation.signs 5 0x92a792a572a57293a253))).map Grid.toRows)
private def box5620_12_gram26_run40 : Option (Grid 12) := box5620_12_gram26_run40Rows.map Grid.ofRows
private theorem box5620_12_gram26_run40_eq : (box5620_12_gram26_run32.bind (run row5620Orientation.signs 5 0x92a792a572a57293a253)) = box5620_12_gram26_run40 := by decide +kernel

private theorem box5620_12_gram26_run : box5620_12_gram24_right.bind (run row5620Orientation.signs 45 0x92a792a572a57293a253754354925362a2919521652142902190512075a954a953a951a990a595a26592a09250626032952121905120321051a9a29595a2659250626032a291926132614031219074a9a493a193439192619031) = box5620_12_gram26_run40 :=
  run_from_eq row5620Orientation.signs 8 37 0x92a792a572a57293a253754354925362a2919521652142902190512075a954a953a951a990a595a26592a09250626032952121905120321051a9a29595a2659250626032a291926132614031219074a9a493a193439192619031 box5620_12_gram26_run0_eq (run_from_eq row5620Orientation.signs 8 29 0x92a792a572a57293a253754354925362a2919521652142902190512075a954a953a951a990a595a26592a09250626032952121905120321051a9a29595a2659250626032a29192613261 box5620_12_gram26_run8_eq (run_from_eq row5620Orientation.signs 8 21 0x92a792a572a57293a253754354925362a2919521652142902190512075a954a953a951a990a595a26592a09250626032952121905120321051a9 box5620_12_gram26_run16_eq (run_from_eq row5620Orientation.signs 8 13 0x92a792a572a57293a253754354925362a2919521652142902190512075a954a953a951a990a595a26592 box5620_12_gram26_run24_eq (run_from_eq row5620Orientation.signs 8 5 0x92a792a572a57293a253754354925362a2919521652142902190 box5620_12_gram26_run32_eq (box5620_12_gram26_run40_eq)))))

def box5620_12_gram26 : Tree 12 := .close 45 0x92a792a572a57293a253754354925362a2919521652142902190512075a954a953a951a990a595a26592a09250626032952121905120321051a9a29595a2659250626032a291926132614031219074a9a493a193439192619031
private theorem box5620_12_gram26_checked : box5620_12_gram26.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram26_run (by decide +kernel)

def box5620_12_gram24 : Tree 12 := .split 26 0x3210a29595a2a132219092612190a297a2957293906395a260323210a297a176a06392613261219072a9a697a397769372939063 1 9 (36832969534167) box5620_12_gram25 box5620_12_gram26
private theorem box5620_12_gram24_checked : box5620_12_gram24.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram24_run box5620_12_gram24_left_eq box5620_12_gram24_right_eq box5620_12_gram25_checked box5620_12_gram26_checked

private def box5620_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram23_right.bind (run row5620Orientation.signs 8 0x9063a13260323210a29595a2a29132612190a295906395a2a1326032a29192613210a2952190906395a2a1326032a291926132613210a17671632190a697a39776939063))).map Grid.toRows)
private def box5620_12_gram27_run0 : Option (Grid 12) := box5620_12_gram27_run0Rows.map Grid.ofRows
private theorem box5620_12_gram27_run0_eq : (box5620_12_gram23_right.bind (run row5620Orientation.signs 8 0x9063a13260323210a29595a2a29132612190a295906395a2a1326032a29192613210a2952190906395a2a1326032a291926132613210a17671632190a697a39776939063)) = box5620_12_gram27_run0 := by decide +kernel

private def box5620_12_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram27_run0.bind (run row5620Orientation.signs 8 0x9063a13260323210a29595a2a29132612190a295906395a2a1326032a29192613210a2952190906395a2a1326032a29192613261))).map Grid.toRows)
private def box5620_12_gram27_run8 : Option (Grid 12) := box5620_12_gram27_run8Rows.map Grid.ofRows
private theorem box5620_12_gram27_run8_eq : (box5620_12_gram27_run0.bind (run row5620Orientation.signs 8 0x9063a13260323210a29595a2a29132612190a295906395a2a1326032a29192613210a2952190906395a2a1326032a29192613261)) = box5620_12_gram27_run8 := by decide +kernel

private def box5620_12_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram27_run8.bind (run row5620Orientation.signs 8 0x9063a13260323210a29595a2a29132612190a295906395a2a1326032a29192613210a295))).map Grid.toRows)
private def box5620_12_gram27_run16 : Option (Grid 12) := box5620_12_gram27_run16Rows.map Grid.ofRows
private theorem box5620_12_gram27_run16_eq : (box5620_12_gram27_run8.bind (run row5620Orientation.signs 8 0x9063a13260323210a29595a2a29132612190a295906395a2a1326032a29192613210a295)) = box5620_12_gram27_run16 := by decide +kernel

private def box5620_12_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram27_run16.bind (run row5620Orientation.signs 8 0x9063a13260323210a29595a2a29132612190a295))).map Grid.toRows)
private def box5620_12_gram27_run24 : Option (Grid 12) := box5620_12_gram27_run24Rows.map Grid.ofRows
private theorem box5620_12_gram27_run24_eq : (box5620_12_gram27_run16.bind (run row5620Orientation.signs 8 0x9063a13260323210a29595a2a29132612190a295)) = box5620_12_gram27_run24 := by decide +kernel

private def box5620_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram27_run24.bind (run row5620Orientation.signs 2 0x9063a132))).map Grid.toRows)
private def box5620_12_gram27_run32 : Option (Grid 12) := box5620_12_gram27_run32Rows.map Grid.ofRows
private theorem box5620_12_gram27_run32_eq : (box5620_12_gram27_run24.bind (run row5620Orientation.signs 2 0x9063a132)) = box5620_12_gram27_run32 := by decide +kernel

private theorem box5620_12_gram27_run : box5620_12_gram23_right.bind (run row5620Orientation.signs 34 0x9063a13260323210a29595a2a29132612190a295906395a2a1326032a29192613210a2952190906395a2a1326032a291926132613210a17671632190a697a39776939063) = box5620_12_gram27_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x9063a13260323210a29595a2a29132612190a295906395a2a1326032a29192613210a2952190906395a2a1326032a291926132613210a17671632190a697a39776939063 box5620_12_gram27_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x9063a13260323210a29595a2a29132612190a295906395a2a1326032a29192613210a2952190906395a2a1326032a29192613261 box5620_12_gram27_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x9063a13260323210a29595a2a29132612190a295906395a2a1326032a29192613210a295 box5620_12_gram27_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x9063a13260323210a29595a2a29132612190a295 box5620_12_gram27_run24_eq (box5620_12_gram27_run32_eq))))

private def box5620_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram27_run32 0 0 1 9 (36832969534167) false).map Grid.toRows)
private def box5620_12_gram27_left : Option (Grid 12) := box5620_12_gram27_leftRows.map Grid.ofRows
private theorem box5620_12_gram27_left_eq : splitChild? row5620Orientation.signs box5620_12_gram27_run32 0 0 1 9 (36832969534167) false = box5620_12_gram27_left := by decide +kernel

private def box5620_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram27_run32 0 0 1 9 (36832969534167) true).map Grid.toRows)
private def box5620_12_gram27_right : Option (Grid 12) := box5620_12_gram27_rightRows.map Grid.ofRows
private theorem box5620_12_gram27_right_eq : splitChild? row5620Orientation.signs box5620_12_gram27_run32 0 0 1 9 (36832969534167) true = box5620_12_gram27_right := by decide +kernel

private def box5620_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram27_left.bind (run row5620Orientation.signs 8 0x32a9a29792a5a295729395a2a2919261952121905120321072a951a9a29595a25062a1326032a2919261326190412190))).map Grid.toRows)
private def box5620_12_gram28_run0 : Option (Grid 12) := box5620_12_gram28_run0Rows.map Grid.ofRows
private theorem box5620_12_gram28_run0_eq : (box5620_12_gram27_left.bind (run row5620Orientation.signs 8 0x32a9a29792a5a295729395a2a2919261952121905120321072a951a9a29595a25062a1326032a2919261326190412190)) = box5620_12_gram28_run0 := by decide +kernel

private def box5620_12_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram28_run0.bind (run row5620Orientation.signs 8 0x32a9a29792a5a295729395a2a2919261952121905120321072a951a9a29595a2))).map Grid.toRows)
private def box5620_12_gram28_run8 : Option (Grid 12) := box5620_12_gram28_run8Rows.map Grid.ofRows
private theorem box5620_12_gram28_run8_eq : (box5620_12_gram28_run0.bind (run row5620Orientation.signs 8 0x32a9a29792a5a295729395a2a2919261952121905120321072a951a9a29595a2)) = box5620_12_gram28_run8 := by decide +kernel

private def box5620_12_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram28_run8.bind (run row5620Orientation.signs 8 0x32a9a29792a5a295729395a2a2919261))).map Grid.toRows)
private def box5620_12_gram28_run16 : Option (Grid 12) := box5620_12_gram28_run16Rows.map Grid.ofRows
private theorem box5620_12_gram28_run16_eq : (box5620_12_gram28_run8.bind (run row5620Orientation.signs 8 0x32a9a29792a5a295729395a2a2919261)) = box5620_12_gram28_run16 := by decide +kernel

private theorem box5620_12_gram28_run : box5620_12_gram27_left.bind (run row5620Orientation.signs 24 0x32a9a29792a5a295729395a2a2919261952121905120321072a951a9a29595a25062a1326032a2919261326190412190) = box5620_12_gram28_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x32a9a29792a5a295729395a2a2919261952121905120321072a951a9a29595a25062a1326032a2919261326190412190 box5620_12_gram28_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x32a9a29792a5a295729395a2a2919261952121905120321072a951a9a29595a2 box5620_12_gram28_run8_eq (box5620_12_gram28_run16_eq))

def box5620_12_gram28 : Tree 12 := .close 24 0x32a9a29792a5a295729395a2a2919261952121905120321072a951a9a29595a25062a1326032a2919261326190412190
private theorem box5620_12_gram28_checked : box5620_12_gram28.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram28_run (by decide +kernel)

private def box5620_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram27_right.bind (run row5620Orientation.signs 8 0x329692a59521512051a950626032a2919521219051203210659250629261219051a9a19392619031))).map Grid.toRows)
private def box5620_12_gram29_run0 : Option (Grid 12) := box5620_12_gram29_run0Rows.map Grid.ofRows
private theorem box5620_12_gram29_run0_eq : (box5620_12_gram27_right.bind (run row5620Orientation.signs 8 0x329692a59521512051a950626032a2919521219051203210659250629261219051a9a19392619031)) = box5620_12_gram29_run0 := by decide +kernel

private def box5620_12_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram29_run0.bind (run row5620Orientation.signs 8 0x329692a59521512051a950626032a2919521219051203210))).map Grid.toRows)
private def box5620_12_gram29_run8 : Option (Grid 12) := box5620_12_gram29_run8Rows.map Grid.ofRows
private theorem box5620_12_gram29_run8_eq : (box5620_12_gram29_run0.bind (run row5620Orientation.signs 8 0x329692a59521512051a950626032a2919521219051203210)) = box5620_12_gram29_run8 := by decide +kernel

private def box5620_12_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram29_run8.bind (run row5620Orientation.signs 4 0x329692a595215120))).map Grid.toRows)
private def box5620_12_gram29_run16 : Option (Grid 12) := box5620_12_gram29_run16Rows.map Grid.ofRows
private theorem box5620_12_gram29_run16_eq : (box5620_12_gram29_run8.bind (run row5620Orientation.signs 4 0x329692a595215120)) = box5620_12_gram29_run16 := by decide +kernel

private theorem box5620_12_gram29_run : box5620_12_gram27_right.bind (run row5620Orientation.signs 20 0x329692a59521512051a950626032a2919521219051203210659250629261219051a9a19392619031) = box5620_12_gram29_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x329692a59521512051a950626032a2919521219051203210659250629261219051a9a19392619031 box5620_12_gram29_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x329692a59521512051a950626032a2919521219051203210 box5620_12_gram29_run8_eq (box5620_12_gram29_run16_eq))

def box5620_12_gram29 : Tree 12 := .close 20 0x329692a59521512051a950626032a2919521219051203210659250629261219051a9a19392619031
private theorem box5620_12_gram29_checked : box5620_12_gram29.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram29_run (by decide +kernel)

def box5620_12_gram27 : Tree 12 := .split 34 0x9063a13260323210a29595a2a29132612190a295906395a2a1326032a29192613210a2952190906395a2a1326032a291926132613210a17671632190a697a39776939063 1 9 (36832969534167) box5620_12_gram28 box5620_12_gram29
private theorem box5620_12_gram27_checked : box5620_12_gram27.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram27_run box5620_12_gram27_left_eq box5620_12_gram27_right_eq box5620_12_gram28_checked box5620_12_gram29_checked

def box5620_12_gram23 : Tree 12 := .split 5 0x716340317693a1934391 7 9 (-174465102095357) box5620_12_gram24 box5620_12_gram27
private theorem box5620_12_gram23_checked : box5620_12_gram23.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram23_run box5620_12_gram23_left_eq box5620_12_gram23_right_eq box5620_12_gram24_checked box5620_12_gram27_checked

private def box5620_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram22_right.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a9329692a5a2935062a13260329261952121305120321051a93296a29595a265925062a13260329261213032103296a295a29395a2659292612130a3973296a293a193))).map Grid.toRows)
private def box5620_12_gram30_run0 : Option (Grid 12) := box5620_12_gram30_run0Rows.map Grid.ofRows
private theorem box5620_12_gram30_run0_eq : (box5620_12_gram22_right.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a9329692a5a2935062a13260329261952121305120321051a93296a29595a265925062a13260329261213032103296a295a29395a2659292612130a3973296a293a193)) = box5620_12_gram30_run0 := by decide +kernel

private def box5620_12_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram30_run0.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a9329692a5a2935062a13260329261952121305120321051a93296a29595a265925062a13260329261213032103296a295a293))).map Grid.toRows)
private def box5620_12_gram30_run8 : Option (Grid 12) := box5620_12_gram30_run8Rows.map Grid.ofRows
private theorem box5620_12_gram30_run8_eq : (box5620_12_gram30_run0.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a9329692a5a2935062a13260329261952121305120321051a93296a29595a265925062a13260329261213032103296a295a293)) = box5620_12_gram30_run8 := by decide +kernel

private def box5620_12_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram30_run8.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a9329692a5a2935062a13260329261952121305120321051a93296a29595a265925062))).map Grid.toRows)
private def box5620_12_gram30_run16 : Option (Grid 12) := box5620_12_gram30_run16Rows.map Grid.ofRows
private theorem box5620_12_gram30_run16_eq : (box5620_12_gram30_run8.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a9329692a5a2935062a13260329261952121305120321051a93296a29595a265925062)) = box5620_12_gram30_run16 := by decide +kernel

private def box5620_12_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram30_run16.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a9329692a5a2935062a1326032926195212130))).map Grid.toRows)
private def box5620_12_gram30_run24 : Option (Grid 12) := box5620_12_gram30_run24Rows.map Grid.ofRows
private theorem box5620_12_gram30_run24_eq : (box5620_12_gram30_run16.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a9329692a5a2935062a1326032926195212130)) = box5620_12_gram30_run24 := by decide +kernel

private def box5620_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram30_run24.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296))).map Grid.toRows)
private def box5620_12_gram30_run32 : Option (Grid 12) := box5620_12_gram30_run32Rows.map Grid.ofRows
private theorem box5620_12_gram30_run32_eq : (box5620_12_gram30_run24.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296)) = box5620_12_gram30_run32 := by decide +kernel

private theorem box5620_12_gram30_run : box5620_12_gram22_right.bind (run row5620Orientation.signs 40 0x92a5a293952121305120321051a9329692a5a2935062a13260329261952121305120321051a93296a29595a265925062a13260329261213032103296a295a29395a2659292612130a3973296a293a193) = box5620_12_gram30_run32 :=
  run_from_eq row5620Orientation.signs 8 32 0x92a5a293952121305120321051a9329692a5a2935062a13260329261952121305120321051a93296a29595a265925062a13260329261213032103296a295a29395a2659292612130a3973296a293a193 box5620_12_gram30_run0_eq (run_from_eq row5620Orientation.signs 8 24 0x92a5a293952121305120321051a9329692a5a2935062a13260329261952121305120321051a93296a29595a265925062a13260329261213032103296a295a293 box5620_12_gram30_run8_eq (run_from_eq row5620Orientation.signs 8 16 0x92a5a293952121305120321051a9329692a5a2935062a13260329261952121305120321051a93296a29595a265925062 box5620_12_gram30_run16_eq (run_from_eq row5620Orientation.signs 8 8 0x92a5a293952121305120321051a9329692a5a2935062a1326032926195212130 box5620_12_gram30_run24_eq (box5620_12_gram30_run32_eq))))

def box5620_12_gram30 : Tree 12 := .close 40 0x92a5a293952121305120321051a9329692a5a2935062a13260329261952121305120321051a93296a29595a265925062a13260329261213032103296a295a29395a2659292612130a3973296a293a193
private theorem box5620_12_gram30_checked : box5620_12_gram30.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram30_run (by decide +kernel)

def box5620_12_gram22 : Tree 12 := .split 3 0xa295a1949261 3 9 (-149302714259704) box5620_12_gram23 box5620_12_gram30
private theorem box5620_12_gram22_checked : box5620_12_gram22.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram22_run box5620_12_gram22_left_eq box5620_12_gram22_right_eq box5620_12_gram23_checked box5620_12_gram30_checked

private def box5620_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram21_right.bind (run row5620Orientation.signs 4 0x8031403181944391))).map Grid.toRows)
private def box5620_12_gram31_run0 : Option (Grid 12) := box5620_12_gram31_run0Rows.map Grid.ofRows
private theorem box5620_12_gram31_run0_eq : (box5620_12_gram21_right.bind (run row5620Orientation.signs 4 0x8031403181944391)) = box5620_12_gram31_run0 := by decide +kernel

private theorem box5620_12_gram31_run : box5620_12_gram21_right.bind (run row5620Orientation.signs 4 0x8031403181944391) = box5620_12_gram31_run0 :=
  box5620_12_gram31_run0_eq

private def box5620_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram31_run0 0 0 3 9 (-149302714259704) false).map Grid.toRows)
private def box5620_12_gram31_left : Option (Grid 12) := box5620_12_gram31_leftRows.map Grid.ofRows
private theorem box5620_12_gram31_left_eq : splitChild? row5620Orientation.signs box5620_12_gram31_run0 0 0 3 9 (-149302714259704) false = box5620_12_gram31_left := by decide +kernel

private def box5620_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram31_run0 0 0 3 9 (-149302714259704) true).map Grid.toRows)
private def box5620_12_gram31_right : Option (Grid 12) := box5620_12_gram31_rightRows.map Grid.ofRows
private theorem box5620_12_gram31_right_eq : splitChild? row5620Orientation.signs box5620_12_gram31_run0 0 0 3 9 (-149302714259704) true = box5620_12_gram31_right := by decide +kernel

private def box5620_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram31_left.bind (run row5620Orientation.signs 8 0x312032969286219442839841324081308396329692868294819442834083806282914291984142908130321080438062829140912190839681949063984343919031))).map Grid.toRows)
private def box5620_12_gram32_run0 : Option (Grid 12) := box5620_12_gram32_run0Rows.map Grid.ofRows
private theorem box5620_12_gram32_run0_eq : (box5620_12_gram31_left.bind (run row5620Orientation.signs 8 0x312032969286219442839841324081308396329692868294819442834083806282914291984142908130321080438062829140912190839681949063984343919031)) = box5620_12_gram32_run0 := by decide +kernel

private def box5620_12_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram32_run0.bind (run row5620Orientation.signs 8 0x3120329692862194428398413240813083963296928682948194428340838062829142919841429081303210804380628291))).map Grid.toRows)
private def box5620_12_gram32_run8 : Option (Grid 12) := box5620_12_gram32_run8Rows.map Grid.ofRows
private theorem box5620_12_gram32_run8_eq : (box5620_12_gram32_run0.bind (run row5620Orientation.signs 8 0x3120329692862194428398413240813083963296928682948194428340838062829142919841429081303210804380628291)) = box5620_12_gram32_run8 := by decide +kernel

private def box5620_12_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram32_run8.bind (run row5620Orientation.signs 8 0x31203296928621944283984132408130839632969286829481944283408380628291))).map Grid.toRows)
private def box5620_12_gram32_run16 : Option (Grid 12) := box5620_12_gram32_run16Rows.map Grid.ofRows
private theorem box5620_12_gram32_run16_eq : (box5620_12_gram32_run8.bind (run row5620Orientation.signs 8 0x31203296928621944283984132408130839632969286829481944283408380628291)) = box5620_12_gram32_run16 := by decide +kernel

private def box5620_12_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram32_run16.bind (run row5620Orientation.signs 8 0x312032969286219442839841324081308396))).map Grid.toRows)
private def box5620_12_gram32_run24 : Option (Grid 12) := box5620_12_gram32_run24Rows.map Grid.ofRows
private theorem box5620_12_gram32_run24_eq : (box5620_12_gram32_run16.bind (run row5620Orientation.signs 8 0x312032969286219442839841324081308396)) = box5620_12_gram32_run24 := by decide +kernel

private def box5620_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram32_run24.bind (run row5620Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5620_12_gram32_run32 : Option (Grid 12) := box5620_12_gram32_run32Rows.map Grid.ofRows
private theorem box5620_12_gram32_run32_eq : (box5620_12_gram32_run24.bind (run row5620Orientation.signs 1 0x3120)) = box5620_12_gram32_run32 := by decide +kernel

private theorem box5620_12_gram32_run : box5620_12_gram31_left.bind (run row5620Orientation.signs 33 0x312032969286219442839841324081308396329692868294819442834083806282914291984142908130321080438062829140912190839681949063984343919031) = box5620_12_gram32_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x312032969286219442839841324081308396329692868294819442834083806282914291984142908130321080438062829140912190839681949063984343919031 box5620_12_gram32_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x3120329692862194428398413240813083963296928682948194428340838062829142919841429081303210804380628291 box5620_12_gram32_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x31203296928621944283984132408130839632969286829481944283408380628291 box5620_12_gram32_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x312032969286219442839841324081308396 box5620_12_gram32_run24_eq (box5620_12_gram32_run32_eq))))

def box5620_12_gram32 : Tree 12 := .close 33 0x312032969286219442839841324081308396329692868294819442834083806282914291984142908130321080438062829140912190839681949063984343919031
private theorem box5620_12_gram32_checked : box5620_12_gram32.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram32_run (by decide +kernel)

private def box5620_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram31_right.bind (run row5620Orientation.signs 8 0x816250626032321021303210829321303210429021303296a1939063))).map Grid.toRows)
private def box5620_12_gram33_run0 : Option (Grid 12) := box5620_12_gram33_run0Rows.map Grid.ofRows
private theorem box5620_12_gram33_run0_eq : (box5620_12_gram31_right.bind (run row5620Orientation.signs 8 0x816250626032321021303210829321303210429021303296a1939063)) = box5620_12_gram33_run0 := by decide +kernel

private def box5620_12_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram33_run0.bind (run row5620Orientation.signs 6 0x816250626032321021303210))).map Grid.toRows)
private def box5620_12_gram33_run8 : Option (Grid 12) := box5620_12_gram33_run8Rows.map Grid.ofRows
private theorem box5620_12_gram33_run8_eq : (box5620_12_gram33_run0.bind (run row5620Orientation.signs 6 0x816250626032321021303210)) = box5620_12_gram33_run8 := by decide +kernel

private theorem box5620_12_gram33_run : box5620_12_gram31_right.bind (run row5620Orientation.signs 14 0x816250626032321021303210829321303210429021303296a1939063) = box5620_12_gram33_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x816250626032321021303210829321303210429021303296a1939063 box5620_12_gram33_run0_eq (box5620_12_gram33_run8_eq)

private def box5620_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram33_run8 0 0 7 9 (-174465102095357) false).map Grid.toRows)
private def box5620_12_gram33_left : Option (Grid 12) := box5620_12_gram33_leftRows.map Grid.ofRows
private theorem box5620_12_gram33_left_eq : splitChild? row5620Orientation.signs box5620_12_gram33_run8 0 0 7 9 (-174465102095357) false = box5620_12_gram33_left := by decide +kernel

private def box5620_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram33_run8 0 0 7 9 (-174465102095357) true).map Grid.toRows)
private def box5620_12_gram33_right : Option (Grid 12) := box5620_12_gram33_rightRows.map Grid.ofRows
private theorem box5620_12_gram33_right_eq : splitChild? row5620Orientation.signs box5620_12_gram33_run8 0 0 7 9 (-174465102095357) true = box5620_12_gram33_right := by decide +kernel

private def box5620_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram33_left.bind (run row5620Orientation.signs 7 0xa29595a2a29595a2a295a293a397))).map Grid.toRows)
private def box5620_12_gram34_run0 : Option (Grid 12) := box5620_12_gram34_run0Rows.map Grid.ofRows
private theorem box5620_12_gram34_run0_eq : (box5620_12_gram33_left.bind (run row5620Orientation.signs 7 0xa29595a2a29595a2a295a293a397)) = box5620_12_gram34_run0 := by decide +kernel

private theorem box5620_12_gram34_run : box5620_12_gram33_left.bind (run row5620Orientation.signs 7 0xa29595a2a29595a2a295a293a397) = box5620_12_gram34_run0 :=
  box5620_12_gram34_run0_eq

private def box5620_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram34_run0 0 0 1 9 (57322585633585) false).map Grid.toRows)
private def box5620_12_gram34_left : Option (Grid 12) := box5620_12_gram34_leftRows.map Grid.ofRows
private theorem box5620_12_gram34_left_eq : splitChild? row5620Orientation.signs box5620_12_gram34_run0 0 0 1 9 (57322585633585) false = box5620_12_gram34_left := by decide +kernel

private def box5620_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram34_run0 0 0 1 9 (57322585633585) true).map Grid.toRows)
private def box5620_12_gram34_right : Option (Grid 12) := box5620_12_gram34_rightRows.map Grid.ofRows
private theorem box5620_12_gram34_right_eq : splitChild? row5620Orientation.signs box5620_12_gram34_run0 0 0 1 9 (57322585633585) true = box5620_12_gram34_right := by decide +kernel

private def box5620_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram34_left.bind (run row5620Orientation.signs 8 0xa87380628291839681949832829198324391))).map Grid.toRows)
private def box5620_12_gram35_run0 : Option (Grid 12) := box5620_12_gram35_run0Rows.map Grid.ofRows
private theorem box5620_12_gram35_run0_eq : (box5620_12_gram34_left.bind (run row5620Orientation.signs 8 0xa87380628291839681949832829198324391)) = box5620_12_gram35_run0 := by decide +kernel

private def box5620_12_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram35_run0.bind (run row5620Orientation.signs 1 0xa873))).map Grid.toRows)
private def box5620_12_gram35_run8 : Option (Grid 12) := box5620_12_gram35_run8Rows.map Grid.ofRows
private theorem box5620_12_gram35_run8_eq : (box5620_12_gram35_run0.bind (run row5620Orientation.signs 1 0xa873)) = box5620_12_gram35_run8 := by decide +kernel

private theorem box5620_12_gram35_run : box5620_12_gram34_left.bind (run row5620Orientation.signs 9 0xa87380628291839681949832829198324391) = box5620_12_gram35_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0xa87380628291839681949832829198324391 box5620_12_gram35_run0_eq (box5620_12_gram35_run8_eq)

private def box5620_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram35_run8 0 0 3 9 (-139421408314881) false).map Grid.toRows)
private def box5620_12_gram35_left : Option (Grid 12) := box5620_12_gram35_leftRows.map Grid.ofRows
private theorem box5620_12_gram35_left_eq : splitChild? row5620Orientation.signs box5620_12_gram35_run8 0 0 3 9 (-139421408314881) false = box5620_12_gram35_left := by decide +kernel

private def box5620_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram35_run8 0 0 3 9 (-139421408314881) true).map Grid.toRows)
private def box5620_12_gram35_right : Option (Grid 12) := box5620_12_gram35_rightRows.map Grid.ofRows
private theorem box5620_12_gram35_right_eq : splitChild? row5620Orientation.signs box5620_12_gram35_run8 0 0 3 9 (-139421408314881) true = box5620_12_gram35_right := by decide +kernel

private def box5620_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram35_left.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a8325432603242919841952154212190813053205120321053a983963296a2869286a29582948194a6934283a8438243804395a2a4928062a832829142914091984142902190813051a9a39783968194a893a293a193906398438043439140919031))).map Grid.toRows)
private def box5620_12_gram36_run0 : Option (Grid 12) := box5620_12_gram36_run0Rows.map Grid.ofRows
private theorem box5620_12_gram36_run0_eq : (box5620_12_gram35_left.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a8325432603242919841952154212190813053205120321053a983963296a2869286a29582948194a6934283a8438243804395a2a4928062a832829142914091984142902190813051a9a39783968194a893a293a193906398438043439140919031)) = box5620_12_gram36_run0 := by decide +kernel

private def box5620_12_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram36_run0.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a8325432603242919841952154212190813053205120321053a983963296a2869286a29582948194a6934283a8438243804395a2a4928062a832829142914091984142902190813051a9a39783968194a893))).map Grid.toRows)
private def box5620_12_gram36_run8 : Option (Grid 12) := box5620_12_gram36_run8Rows.map Grid.ofRows
private theorem box5620_12_gram36_run8_eq : (box5620_12_gram36_run0.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a8325432603242919841952154212190813053205120321053a983963296a2869286a29582948194a6934283a8438243804395a2a4928062a832829142914091984142902190813051a9a39783968194a893)) = box5620_12_gram36_run8 := by decide +kernel

private def box5620_12_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram36_run8.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a8325432603242919841952154212190813053205120321053a983963296a2869286a29582948194a6934283a8438243804395a2a4928062a8328291429140919841))).map Grid.toRows)
private def box5620_12_gram36_run16 : Option (Grid 12) := box5620_12_gram36_run16Rows.map Grid.ofRows
private theorem box5620_12_gram36_run16_eq : (box5620_12_gram36_run8.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a8325432603242919841952154212190813053205120321053a983963296a2869286a29582948194a6934283a8438243804395a2a4928062a8328291429140919841)) = box5620_12_gram36_run16 := by decide +kernel

private def box5620_12_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram36_run16.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a8325432603242919841952154212190813053205120321053a983963296a2869286a29582948194a6934283a84382438043))).map Grid.toRows)
private def box5620_12_gram36_run24 : Option (Grid 12) := box5620_12_gram36_run24Rows.map Grid.ofRows
private theorem box5620_12_gram36_run24_eq : (box5620_12_gram36_run16.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a8325432603242919841952154212190813053205120321053a983963296a2869286a29582948194a6934283a84382438043)) = box5620_12_gram36_run24 := by decide +kernel

private def box5620_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram36_run24.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a8325432603242919841952154212190813053205120321053a983963296a2869286))).map Grid.toRows)
private def box5620_12_gram36_run32 : Option (Grid 12) := box5620_12_gram36_run32Rows.map Grid.ofRows
private theorem box5620_12_gram36_run32_eq : (box5620_12_gram36_run24.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a8325432603242919841952154212190813053205120321053a983963296a2869286)) = box5620_12_gram36_run32 := by decide +kernel

private def box5620_12_gram36_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram36_run32.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a83254326032429198419521542121908130))).map Grid.toRows)
private def box5620_12_gram36_run40 : Option (Grid 12) := box5620_12_gram36_run40Rows.map Grid.ofRows
private theorem box5620_12_gram36_run40_eq : (box5620_12_gram36_run32.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a83254326032429198419521542121908130)) = box5620_12_gram36_run40 := by decide +kernel

private def box5620_12_gram36_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram36_run40.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a832))).map Grid.toRows)
private def box5620_12_gram36_run48 : Option (Grid 12) := box5620_12_gram36_run48Rows.map Grid.ofRows
private theorem box5620_12_gram36_run48_eq : (box5620_12_gram36_run40.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a832)) = box5620_12_gram36_run48 := by decide +kernel

private def box5620_12_gram36_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram36_run48.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a843))).map Grid.toRows)
private def box5620_12_gram36_run56 : Option (Grid 12) := box5620_12_gram36_run56Rows.map Grid.ofRows
private theorem box5620_12_gram36_run56_eq : (box5620_12_gram36_run48.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a843)) = box5620_12_gram36_run56 := by decide +kernel

private def box5620_12_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram36_run56.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a1948194))).map Grid.toRows)
private def box5620_12_gram36_run64 : Option (Grid 12) := box5620_12_gram36_run64Rows.map Grid.ofRows
private theorem box5620_12_gram36_run64_eq : (box5620_12_gram36_run56.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a1948194)) = box5620_12_gram36_run64 := by decide +kernel

private def box5620_12_gram36_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram36_run64.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241982165214321219081305120321053a9))).map Grid.toRows)
private def box5620_12_gram36_run72 : Option (Grid 12) := box5620_12_gram36_run72Rows.map Grid.ofRows
private theorem box5620_12_gram36_run72_eq : (box5620_12_gram36_run64.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241982165214321219081305120321053a9)) = box5620_12_gram36_run72 := by decide +kernel

private def box5620_12_gram36_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram36_run72.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241))).map Grid.toRows)
private def box5620_12_gram36_run80 : Option (Grid 12) := box5620_12_gram36_run80Rows.map Grid.ofRows
private theorem box5620_12_gram36_run80_eq : (box5620_12_gram36_run72.bind (run row5620Orientation.signs 8 0x8143438281626152834251328291429198419241)) = box5620_12_gram36_run80 := by decide +kernel

private def box5620_12_gram36_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram36_run80.bind (run row5620Orientation.signs 2 0x81434382))).map Grid.toRows)
private def box5620_12_gram36_run88 : Option (Grid 12) := box5620_12_gram36_run88Rows.map Grid.ofRows
private theorem box5620_12_gram36_run88_eq : (box5620_12_gram36_run80.bind (run row5620Orientation.signs 2 0x81434382)) = box5620_12_gram36_run88 := by decide +kernel

private theorem box5620_12_gram36_run : box5620_12_gram35_left.bind (run row5620Orientation.signs 90 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a8325432603242919841952154212190813053205120321053a983963296a2869286a29582948194a6934283a8438243804395a2a4928062a832829142914091984142902190813051a9a39783968194a893a293a193906398438043439140919031) = box5620_12_gram36_run88 :=
  run_from_eq row5620Orientation.signs 8 82 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a8325432603242919841952154212190813053205120321053a983963296a2869286a29582948194a6934283a8438243804395a2a4928062a832829142914091984142902190813051a9a39783968194a893a293a193906398438043439140919031 box5620_12_gram36_run0_eq (run_from_eq row5620Orientation.signs 8 74 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a8325432603242919841952154212190813053205120321053a983963296a2869286a29582948194a6934283a8438243804395a2a4928062a832829142914091984142902190813051a9a39783968194a893 box5620_12_gram36_run8_eq (run_from_eq row5620Orientation.signs 8 66 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a8325432603242919841952154212190813053205120321053a983963296a2869286a29582948194a6934283a8438243804395a2a4928062a8328291429140919841 box5620_12_gram36_run16_eq (run_from_eq row5620Orientation.signs 8 58 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a8325432603242919841952154212190813053205120321053a983963296a2869286a29582948194a6934283a84382438043 box5620_12_gram36_run24_eq (run_from_eq row5620Orientation.signs 8 50 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a8325432603242919841952154212190813053205120321053a983963296a2869286 box5620_12_gram36_run32_eq (run_from_eq row5620Orientation.signs 8 42 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a83254326032429198419521542121908130 box5620_12_gram36_run40_eq (run_from_eq row5620Orientation.signs 8 34 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a832 box5620_12_gram36_run48_eq (run_from_eq row5620Orientation.signs 8 26 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a843 box5620_12_gram36_run56_eq (run_from_eq row5620Orientation.signs 8 18 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a1948194 box5620_12_gram36_run64_eq (run_from_eq row5620Orientation.signs 8 10 0x8143438281626152834251328291429198419241982165214321219081305120321053a9 box5620_12_gram36_run72_eq (run_from_eq row5620Orientation.signs 8 2 0x8143438281626152834251328291429198419241 box5620_12_gram36_run80_eq (box5620_12_gram36_run88_eq)))))))))))

def box5620_12_gram36 : Tree 12 := .close 90 0x8143438281626152834251328291429198419241982165214321219081305120321053a951a98396329692a590a58294a194819498a3a893a4834283a0835083a063a8438043504395a2a492549280625062a8325432603242919841952154212190813053205120321053a983963296a2869286a29582948194a6934283a8438243804395a2a4928062a832829142914091984142902190813051a9a39783968194a893a293a193906398438043439140919031
private theorem box5620_12_gram36_checked : box5620_12_gram36.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram36_run (by decide +kernel)

private def box5620_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram35_right.bind (run row5620Orientation.signs 8 0x90a5a083a0639063a8435043a4925492536280625062a832543260324291329195216521542143214021213053205120321053a951a983963296a2958294a693a2934283a843824395a2659250629832a13260324291926142902130a39783963296a493a293619398329031))).map Grid.toRows)
private def box5620_12_gram37_run0 : Option (Grid 12) := box5620_12_gram37_run0Rows.map Grid.ofRows
private theorem box5620_12_gram37_run0_eq : (box5620_12_gram35_right.bind (run row5620Orientation.signs 8 0x90a5a083a0639063a8435043a4925492536280625062a832543260324291329195216521542143214021213053205120321053a951a983963296a2958294a693a2934283a843824395a2659250629832a13260324291926142902130a39783963296a493a293619398329031)) = box5620_12_gram37_run0 := by decide +kernel

private def box5620_12_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram37_run0.bind (run row5620Orientation.signs 8 0x90a5a083a0639063a8435043a4925492536280625062a832543260324291329195216521542143214021213053205120321053a951a983963296a2958294a693a2934283a843824395a2659250629832a13260324291926142902130))).map Grid.toRows)
private def box5620_12_gram37_run8 : Option (Grid 12) := box5620_12_gram37_run8Rows.map Grid.ofRows
private theorem box5620_12_gram37_run8_eq : (box5620_12_gram37_run0.bind (run row5620Orientation.signs 8 0x90a5a083a0639063a8435043a4925492536280625062a832543260324291329195216521542143214021213053205120321053a951a983963296a2958294a693a2934283a843824395a2659250629832a13260324291926142902130)) = box5620_12_gram37_run8 := by decide +kernel

private def box5620_12_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram37_run8.bind (run row5620Orientation.signs 8 0x90a5a083a0639063a8435043a4925492536280625062a832543260324291329195216521542143214021213053205120321053a951a983963296a2958294a693a2934283a843824395a26592))).map Grid.toRows)
private def box5620_12_gram37_run16 : Option (Grid 12) := box5620_12_gram37_run16Rows.map Grid.ofRows
private theorem box5620_12_gram37_run16_eq : (box5620_12_gram37_run8.bind (run row5620Orientation.signs 8 0x90a5a083a0639063a8435043a4925492536280625062a832543260324291329195216521542143214021213053205120321053a951a983963296a2958294a693a2934283a843824395a26592)) = box5620_12_gram37_run16 := by decide +kernel

private def box5620_12_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram37_run16.bind (run row5620Orientation.signs 8 0x90a5a083a0639063a8435043a4925492536280625062a832543260324291329195216521542143214021213053205120321053a951a983963296a295))).map Grid.toRows)
private def box5620_12_gram37_run24 : Option (Grid 12) := box5620_12_gram37_run24Rows.map Grid.ofRows
private theorem box5620_12_gram37_run24_eq : (box5620_12_gram37_run16.bind (run row5620Orientation.signs 8 0x90a5a083a0639063a8435043a4925492536280625062a832543260324291329195216521542143214021213053205120321053a951a983963296a295)) = box5620_12_gram37_run24 := by decide +kernel

private def box5620_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram37_run24.bind (run row5620Orientation.signs 8 0x90a5a083a0639063a8435043a4925492536280625062a8325432603242913291952165215421432140212130))).map Grid.toRows)
private def box5620_12_gram37_run32 : Option (Grid 12) := box5620_12_gram37_run32Rows.map Grid.ofRows
private theorem box5620_12_gram37_run32_eq : (box5620_12_gram37_run24.bind (run row5620Orientation.signs 8 0x90a5a083a0639063a8435043a4925492536280625062a8325432603242913291952165215421432140212130)) = box5620_12_gram37_run32 := by decide +kernel

private def box5620_12_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram37_run32.bind (run row5620Orientation.signs 8 0x90a5a083a0639063a8435043a4925492536280625062a83254326032))).map Grid.toRows)
private def box5620_12_gram37_run40 : Option (Grid 12) := box5620_12_gram37_run40Rows.map Grid.ofRows
private theorem box5620_12_gram37_run40_eq : (box5620_12_gram37_run32.bind (run row5620Orientation.signs 8 0x90a5a083a0639063a8435043a4925492536280625062a83254326032)) = box5620_12_gram37_run40 := by decide +kernel

private def box5620_12_gram37_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram37_run40.bind (run row5620Orientation.signs 6 0x90a5a083a0639063a8435043))).map Grid.toRows)
private def box5620_12_gram37_run48 : Option (Grid 12) := box5620_12_gram37_run48Rows.map Grid.ofRows
private theorem box5620_12_gram37_run48_eq : (box5620_12_gram37_run40.bind (run row5620Orientation.signs 6 0x90a5a083a0639063a8435043)) = box5620_12_gram37_run48 := by decide +kernel

private theorem box5620_12_gram37_run : box5620_12_gram35_right.bind (run row5620Orientation.signs 54 0x90a5a083a0639063a8435043a4925492536280625062a832543260324291329195216521542143214021213053205120321053a951a983963296a2958294a693a2934283a843824395a2659250629832a13260324291926142902130a39783963296a493a293619398329031) = box5620_12_gram37_run48 :=
  run_from_eq row5620Orientation.signs 8 46 0x90a5a083a0639063a8435043a4925492536280625062a832543260324291329195216521542143214021213053205120321053a951a983963296a2958294a693a2934283a843824395a2659250629832a13260324291926142902130a39783963296a493a293619398329031 box5620_12_gram37_run0_eq (run_from_eq row5620Orientation.signs 8 38 0x90a5a083a0639063a8435043a4925492536280625062a832543260324291329195216521542143214021213053205120321053a951a983963296a2958294a693a2934283a843824395a2659250629832a13260324291926142902130 box5620_12_gram37_run8_eq (run_from_eq row5620Orientation.signs 8 30 0x90a5a083a0639063a8435043a4925492536280625062a832543260324291329195216521542143214021213053205120321053a951a983963296a2958294a693a2934283a843824395a26592 box5620_12_gram37_run16_eq (run_from_eq row5620Orientation.signs 8 22 0x90a5a083a0639063a8435043a4925492536280625062a832543260324291329195216521542143214021213053205120321053a951a983963296a295 box5620_12_gram37_run24_eq (run_from_eq row5620Orientation.signs 8 14 0x90a5a083a0639063a8435043a4925492536280625062a8325432603242913291952165215421432140212130 box5620_12_gram37_run32_eq (run_from_eq row5620Orientation.signs 8 6 0x90a5a083a0639063a8435043a4925492536280625062a83254326032 box5620_12_gram37_run40_eq (box5620_12_gram37_run48_eq))))))

def box5620_12_gram37 : Tree 12 := .close 54 0x90a5a083a0639063a8435043a4925492536280625062a832543260324291329195216521542143214021213053205120321053a951a983963296a2958294a693a2934283a843824395a2659250629832a13260324291926142902130a39783963296a493a293619398329031
private theorem box5620_12_gram37_checked : box5620_12_gram37.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram37_run (by decide +kernel)

def box5620_12_gram35 : Tree 12 := .split 9 0xa87380628291839681949832829198324391 3 9 (-139421408314881) box5620_12_gram36 box5620_12_gram37
private theorem box5620_12_gram35_checked : box5620_12_gram35.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram35_run box5620_12_gram35_left_eq box5620_12_gram35_right_eq box5620_12_gram36_checked box5620_12_gram37_checked

private def box5620_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram34_right.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031))).map Grid.toRows)
private def box5620_12_gram38_run0 : Option (Grid 12) := box5620_12_gram38_run0Rows.map Grid.ofRows
private theorem box5620_12_gram38_run0_eq : (box5620_12_gram34_right.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031)) = box5620_12_gram38_run0 := by decide +kernel

private def box5620_12_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram38_run0.bind (run row5620Orientation.signs 8 0x9281984181302130321083963296928681942194428380629832829142919841803142308130213083963296928681948043))).map Grid.toRows)
private def box5620_12_gram38_run8 : Option (Grid 12) := box5620_12_gram38_run8Rows.map Grid.ofRows
private theorem box5620_12_gram38_run8_eq : (box5620_12_gram38_run0.bind (run row5620Orientation.signs 8 0x9281984181302130321083963296928681942194428380629832829142919841803142308130213083963296928681948043)) = box5620_12_gram38_run8 := by decide +kernel

private def box5620_12_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram38_run8.bind (run row5620Orientation.signs 8 0x92819841813021303210839632969286819421944283806298328291429198418031))).map Grid.toRows)
private def box5620_12_gram38_run16 : Option (Grid 12) := box5620_12_gram38_run16Rows.map Grid.ofRows
private theorem box5620_12_gram38_run16_eq : (box5620_12_gram38_run8.bind (run row5620Orientation.signs 8 0x92819841813021303210839632969286819421944283806298328291429198418031)) = box5620_12_gram38_run16 := by decide +kernel

private def box5620_12_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram38_run16.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194))).map Grid.toRows)
private def box5620_12_gram38_run24 : Option (Grid 12) := box5620_12_gram38_run24Rows.map Grid.ofRows
private theorem box5620_12_gram38_run24_eq : (box5620_12_gram38_run16.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194)) = box5620_12_gram38_run24 := by decide +kernel

private def box5620_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram38_run24.bind (run row5620Orientation.signs 1 0x9281))).map Grid.toRows)
private def box5620_12_gram38_run32 : Option (Grid 12) := box5620_12_gram38_run32Rows.map Grid.ofRows
private theorem box5620_12_gram38_run32_eq : (box5620_12_gram38_run24.bind (run row5620Orientation.signs 1 0x9281)) = box5620_12_gram38_run32 := by decide +kernel

private theorem box5620_12_gram38_run : box5620_12_gram34_right.bind (run row5620Orientation.signs 33 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031) = box5620_12_gram38_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031 box5620_12_gram38_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x9281984181302130321083963296928681942194428380629832829142919841803142308130213083963296928681948043 box5620_12_gram38_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x92819841813021303210839632969286819421944283806298328291429198418031 box5620_12_gram38_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x928198418130213032108396329692868194 box5620_12_gram38_run24_eq (box5620_12_gram38_run32_eq))))

def box5620_12_gram38 : Tree 12 := .close 33 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031
private theorem box5620_12_gram38_checked : box5620_12_gram38.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram38_run (by decide +kernel)

def box5620_12_gram34 : Tree 12 := .split 7 0xa29595a2a29595a2a295a293a397 1 9 (57322585633585) box5620_12_gram35 box5620_12_gram38
private theorem box5620_12_gram34_checked : box5620_12_gram34.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram34_run box5620_12_gram34_left_eq box5620_12_gram34_right_eq box5620_12_gram35_checked box5620_12_gram38_checked

private def box5620_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram33_right.bind (run row5620Orientation.signs 5 0xa29595a2a295a293a397))).map Grid.toRows)
private def box5620_12_gram39_run0 : Option (Grid 12) := box5620_12_gram39_run0Rows.map Grid.ofRows
private theorem box5620_12_gram39_run0_eq : (box5620_12_gram33_right.bind (run row5620Orientation.signs 5 0xa29595a2a295a293a397)) = box5620_12_gram39_run0 := by decide +kernel

private theorem box5620_12_gram39_run : box5620_12_gram33_right.bind (run row5620Orientation.signs 5 0xa29595a2a295a293a397) = box5620_12_gram39_run0 :=
  box5620_12_gram39_run0_eq

private def box5620_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram39_run0 0 0 1 9 (57322585633585) false).map Grid.toRows)
private def box5620_12_gram39_left : Option (Grid 12) := box5620_12_gram39_leftRows.map Grid.ofRows
private theorem box5620_12_gram39_left_eq : splitChild? row5620Orientation.signs box5620_12_gram39_run0 0 0 1 9 (57322585633585) false = box5620_12_gram39_left := by decide +kernel

private def box5620_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram39_run0 0 0 1 9 (57322585633585) true).map Grid.toRows)
private def box5620_12_gram39_right : Option (Grid 12) := box5620_12_gram39_rightRows.map Grid.ofRows
private theorem box5620_12_gram39_right_eq : splitChild? row5620Orientation.signs box5620_12_gram39_run0 0 0 1 9 (57322585633585) true = box5620_12_gram39_right := by decide +kernel

private def box5620_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram39_left.bind (run row5620Orientation.signs 7 0xa873806282918194983243918291))).map Grid.toRows)
private def box5620_12_gram40_run0 : Option (Grid 12) := box5620_12_gram40_run0Rows.map Grid.ofRows
private theorem box5620_12_gram40_run0_eq : (box5620_12_gram39_left.bind (run row5620Orientation.signs 7 0xa873806282918194983243918291)) = box5620_12_gram40_run0 := by decide +kernel

private theorem box5620_12_gram40_run : box5620_12_gram39_left.bind (run row5620Orientation.signs 7 0xa873806282918194983243918291) = box5620_12_gram40_run0 :=
  box5620_12_gram40_run0_eq

private def box5620_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram40_run0 0 0 3 9 (-139421408314881) false).map Grid.toRows)
private def box5620_12_gram40_left : Option (Grid 12) := box5620_12_gram40_leftRows.map Grid.ofRows
private theorem box5620_12_gram40_left_eq : splitChild? row5620Orientation.signs box5620_12_gram40_run0 0 0 3 9 (-139421408314881) false = box5620_12_gram40_left := by decide +kernel

private def box5620_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram40_run0 0 0 3 9 (-139421408314881) true).map Grid.toRows)
private def box5620_12_gram40_right : Option (Grid 12) := box5620_12_gram40_rightRows.map Grid.ofRows
private theorem box5620_12_gram40_right_eq : splitChild? row5620Orientation.signs box5620_12_gram40_run0 0 0 3 9 (-139421408314881) true = box5620_12_gram40_right := by decide +kernel

private def box5620_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram40_left.bind (run row5620Orientation.signs 8 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492a832a29142919841952154212190813053205120321053a9839632969286a176a29582948194a48342837163804395a28062a832829142914091984142902190813051a9a697a39783968194a8937693a293a193906398438043439140919031))).map Grid.toRows)
private def box5620_12_gram41_run0 : Option (Grid 12) := box5620_12_gram41_run0Rows.map Grid.ofRows
private theorem box5620_12_gram41_run0_eq : (box5620_12_gram40_left.bind (run row5620Orientation.signs 8 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492a832a29142919841952154212190813053205120321053a9839632969286a176a29582948194a48342837163804395a28062a832829142914091984142902190813051a9a697a39783968194a8937693a293a193906398438043439140919031)) = box5620_12_gram41_run0 := by decide +kernel

private def box5620_12_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram41_run0.bind (run row5620Orientation.signs 8 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492a832a29142919841952154212190813053205120321053a9839632969286a176a29582948194a48342837163804395a28062a832829142914091984142902190813051a9a697a39783968194a8937693))).map Grid.toRows)
private def box5620_12_gram41_run8 : Option (Grid 12) := box5620_12_gram41_run8Rows.map Grid.ofRows
private theorem box5620_12_gram41_run8_eq : (box5620_12_gram41_run0.bind (run row5620Orientation.signs 8 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492a832a29142919841952154212190813053205120321053a9839632969286a176a29582948194a48342837163804395a28062a832829142914091984142902190813051a9a697a39783968194a8937693)) = box5620_12_gram41_run8 := by decide +kernel

private def box5620_12_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram41_run8.bind (run row5620Orientation.signs 8 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492a832a29142919841952154212190813053205120321053a9839632969286a176a29582948194a48342837163804395a28062a832829142914091984142902190))).map Grid.toRows)
private def box5620_12_gram41_run16 : Option (Grid 12) := box5620_12_gram41_run16Rows.map Grid.ofRows
private theorem box5620_12_gram41_run16_eq : (box5620_12_gram41_run8.bind (run row5620Orientation.signs 8 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492a832a29142919841952154212190813053205120321053a9839632969286a176a29582948194a48342837163804395a28062a832829142914091984142902190)) = box5620_12_gram41_run16 := by decide +kernel

private def box5620_12_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram41_run16.bind (run row5620Orientation.signs 8 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492a832a29142919841952154212190813053205120321053a9839632969286a176a29582948194a48342837163804395a2))).map Grid.toRows)
private def box5620_12_gram41_run24 : Option (Grid 12) := box5620_12_gram41_run24Rows.map Grid.ofRows
private theorem box5620_12_gram41_run24_eq : (box5620_12_gram41_run16.bind (run row5620Orientation.signs 8 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492a832a29142919841952154212190813053205120321053a9839632969286a176a29582948194a48342837163804395a2)) = box5620_12_gram41_run24 := by decide +kernel

private def box5620_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram41_run24.bind (run row5620Orientation.signs 8 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492a832a29142919841952154212190813053205120321053a9839632969286a176))).map Grid.toRows)
private def box5620_12_gram41_run32 : Option (Grid 12) := box5620_12_gram41_run32Rows.map Grid.ofRows
private theorem box5620_12_gram41_run32_eq : (box5620_12_gram41_run24.bind (run row5620Orientation.signs 8 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492a832a29142919841952154212190813053205120321053a9839632969286a176)) = box5620_12_gram41_run32 := by decide +kernel

private def box5620_12_gram41_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram41_run32.bind (run row5620Orientation.signs 8 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492a832a291429198419521542121908130))).map Grid.toRows)
private def box5620_12_gram41_run40 : Option (Grid 12) := box5620_12_gram41_run40Rows.map Grid.ofRows
private theorem box5620_12_gram41_run40_eq : (box5620_12_gram41_run32.bind (run row5620Orientation.signs 8 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492a832a291429198419521542121908130)) = box5620_12_gram41_run40 := by decide +kernel

private def box5620_12_gram41_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram41_run40.bind (run row5620Orientation.signs 8 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492))).map Grid.toRows)
private def box5620_12_gram41_run48 : Option (Grid 12) := box5620_12_gram41_run48Rows.map Grid.ofRows
private theorem box5620_12_gram41_run48_eq : (box5620_12_gram41_run40.bind (run row5620Orientation.signs 8 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492)) = box5620_12_gram41_run48 := by decide +kernel

private def box5620_12_gram41_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram41_run48.bind (run row5620Orientation.signs 8 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286))).map Grid.toRows)
private def box5620_12_gram41_run56 : Option (Grid 12) := box5620_12_gram41_run56Rows.map Grid.ofRows
private theorem box5620_12_gram41_run56_eq : (box5620_12_gram41_run48.bind (run row5620Orientation.signs 8 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286)) = box5620_12_gram41_run56 := by decide +kernel

private def box5620_12_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram41_run56.bind (run row5620Orientation.signs 8 0x2194925495a354a34283a492538285625432a2914291))).map Grid.toRows)
private def box5620_12_gram41_run64 : Option (Grid 12) := box5620_12_gram41_run64Rows.map Grid.ofRows
private theorem box5620_12_gram41_run64_eq : (box5620_12_gram41_run56.bind (run row5620Orientation.signs 8 0x2194925495a354a34283a492538285625432a2914291)) = box5620_12_gram41_run64 := by decide +kernel

private def box5620_12_gram41_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram41_run64.bind (run row5620Orientation.signs 3 0x2194925495a3))).map Grid.toRows)
private def box5620_12_gram41_run72 : Option (Grid 12) := box5620_12_gram41_run72Rows.map Grid.ofRows
private theorem box5620_12_gram41_run72_eq : (box5620_12_gram41_run64.bind (run row5620Orientation.signs 3 0x2194925495a3)) = box5620_12_gram41_run72 := by decide +kernel

private theorem box5620_12_gram41_run : box5620_12_gram40_left.bind (run row5620Orientation.signs 75 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492a832a29142919841952154212190813053205120321053a9839632969286a176a29582948194a48342837163804395a28062a832829142914091984142902190813051a9a697a39783968194a8937693a293a193906398438043439140919031) = box5620_12_gram41_run72 :=
  run_from_eq row5620Orientation.signs 8 67 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492a832a29142919841952154212190813053205120321053a9839632969286a176a29582948194a48342837163804395a28062a832829142914091984142902190813051a9a697a39783968194a8937693a293a193906398438043439140919031 box5620_12_gram41_run0_eq (run_from_eq row5620Orientation.signs 8 59 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492a832a29142919841952154212190813053205120321053a9839632969286a176a29582948194a48342837163804395a28062a832829142914091984142902190813051a9a697a39783968194a8937693 box5620_12_gram41_run8_eq (run_from_eq row5620Orientation.signs 8 51 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492a832a29142919841952154212190813053205120321053a9839632969286a176a29582948194a48342837163804395a28062a832829142914091984142902190 box5620_12_gram41_run16_eq (run_from_eq row5620Orientation.signs 8 43 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492a832a29142919841952154212190813053205120321053a9839632969286a176a29582948194a48342837163804395a2 box5620_12_gram41_run24_eq (run_from_eq row5620Orientation.signs 8 35 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492a832a29142919841952154212190813053205120321053a9839632969286a176 box5620_12_gram41_run32_eq (run_from_eq row5620Orientation.signs 8 27 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492a832a291429198419521542121908130 box5620_12_gram41_run40_eq (run_from_eq row5620Orientation.signs 8 19 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492 box5620_12_gram41_run48_eq (run_from_eq row5620Orientation.signs 8 11 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286 box5620_12_gram41_run56_eq (run_from_eq row5620Orientation.signs 8 3 0x2194925495a354a34283a492538285625432a2914291 box5620_12_gram41_run64_eq (box5620_12_gram41_run72_eq)))))))))

def box5620_12_gram41 : Tree 12 := .close 75 0x2194925495a354a34283a492538285625432a2914291432121305320321053a9839632969286a295829498a3a8934283504395a25492a832a29142919841952154212190813053205120321053a9839632969286a176a29582948194a48342837163804395a28062a832829142914091984142902190813051a9a697a39783968194a8937693a293a193906398438043439140919031
private theorem box5620_12_gram41_checked : box5620_12_gram41.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram41_run (by decide +kernel)

private def box5620_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram40_right.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492536280625062a832543260324291329192614031952165215421432151a021305320321053a951a950a983963296a176a2958294a893a693a2934283a063824395a2659250629832a132603242919261429071902130a697a397839632967693a293829361936093906398329031))).map Grid.toRows)
private def box5620_12_gram42_run0 : Option (Grid 12) := box5620_12_gram42_run0Rows.map Grid.ofRows
private theorem box5620_12_gram42_run0_eq : (box5620_12_gram40_right.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492536280625062a832543260324291329192614031952165215421432151a021305320321053a951a950a983963296a176a2958294a893a693a2934283a063824395a2659250629832a132603242919261429071902130a697a397839632967693a293829361936093906398329031)) = box5620_12_gram42_run0 := by decide +kernel

private def box5620_12_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram42_run0.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492536280625062a832543260324291329192614031952165215421432151a021305320321053a951a950a983963296a176a2958294a893a693a2934283a063824395a2659250629832a132603242919261429071902130a697a39783963296))).map Grid.toRows)
private def box5620_12_gram42_run8 : Option (Grid 12) := box5620_12_gram42_run8Rows.map Grid.ofRows
private theorem box5620_12_gram42_run8_eq : (box5620_12_gram42_run0.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492536280625062a832543260324291329192614031952165215421432151a021305320321053a951a950a983963296a176a2958294a893a693a2934283a063824395a2659250629832a132603242919261429071902130a697a39783963296)) = box5620_12_gram42_run8 := by decide +kernel

private def box5620_12_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram42_run8.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492536280625062a832543260324291329192614031952165215421432151a021305320321053a951a950a983963296a176a2958294a893a693a2934283a063824395a2659250629832a13260324291))).map Grid.toRows)
private def box5620_12_gram42_run16 : Option (Grid 12) := box5620_12_gram42_run16Rows.map Grid.ofRows
private theorem box5620_12_gram42_run16_eq : (box5620_12_gram42_run8.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492536280625062a832543260324291329192614031952165215421432151a021305320321053a951a950a983963296a176a2958294a893a693a2934283a063824395a2659250629832a13260324291)) = box5620_12_gram42_run16 := by decide +kernel

private def box5620_12_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram42_run16.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492536280625062a832543260324291329192614031952165215421432151a021305320321053a951a950a983963296a176a2958294a893a693a2934283a063))).map Grid.toRows)
private def box5620_12_gram42_run24 : Option (Grid 12) := box5620_12_gram42_run24Rows.map Grid.ofRows
private theorem box5620_12_gram42_run24_eq : (box5620_12_gram42_run16.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492536280625062a832543260324291329192614031952165215421432151a021305320321053a951a950a983963296a176a2958294a893a693a2934283a063)) = box5620_12_gram42_run24 := by decide +kernel

private def box5620_12_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram42_run24.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492536280625062a832543260324291329192614031952165215421432151a021305320321053a951a950a983963296))).map Grid.toRows)
private def box5620_12_gram42_run32 : Option (Grid 12) := box5620_12_gram42_run32Rows.map Grid.ofRows
private theorem box5620_12_gram42_run32_eq : (box5620_12_gram42_run24.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492536280625062a832543260324291329192614031952165215421432151a021305320321053a951a950a983963296)) = box5620_12_gram42_run32 := by decide +kernel

private def box5620_12_gram42_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram42_run32.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492536280625062a832543260324291329192614031952165215421432151a0))).map Grid.toRows)
private def box5620_12_gram42_run40 : Option (Grid 12) := box5620_12_gram42_run40Rows.map Grid.ofRows
private theorem box5620_12_gram42_run40_eq : (box5620_12_gram42_run32.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492536280625062a832543260324291329192614031952165215421432151a0)) = box5620_12_gram42_run40 := by decide +kernel

private def box5620_12_gram42_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram42_run40.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492536280625062a832543260324291))).map Grid.toRows)
private def box5620_12_gram42_run48 : Option (Grid 12) := box5620_12_gram42_run48Rows.map Grid.ofRows
private theorem box5620_12_gram42_run48_eq : (box5620_12_gram42_run40.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492536280625062a832543260324291)) = box5620_12_gram42_run48 := by decide +kernel

private def box5620_12_gram42_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram42_run48.bind (run row5620Orientation.signs 6 0x90a5a0839063a8435043a492))).map Grid.toRows)
private def box5620_12_gram42_run56 : Option (Grid 12) := box5620_12_gram42_run56Rows.map Grid.ofRows
private theorem box5620_12_gram42_run56_eq : (box5620_12_gram42_run48.bind (run row5620Orientation.signs 6 0x90a5a0839063a8435043a492)) = box5620_12_gram42_run56 := by decide +kernel

private theorem box5620_12_gram42_run : box5620_12_gram40_right.bind (run row5620Orientation.signs 62 0x90a5a0839063a8435043a4925492536280625062a832543260324291329192614031952165215421432151a021305320321053a951a950a983963296a176a2958294a893a693a2934283a063824395a2659250629832a132603242919261429071902130a697a397839632967693a293829361936093906398329031) = box5620_12_gram42_run56 :=
  run_from_eq row5620Orientation.signs 8 54 0x90a5a0839063a8435043a4925492536280625062a832543260324291329192614031952165215421432151a021305320321053a951a950a983963296a176a2958294a893a693a2934283a063824395a2659250629832a132603242919261429071902130a697a397839632967693a293829361936093906398329031 box5620_12_gram42_run0_eq (run_from_eq row5620Orientation.signs 8 46 0x90a5a0839063a8435043a4925492536280625062a832543260324291329192614031952165215421432151a021305320321053a951a950a983963296a176a2958294a893a693a2934283a063824395a2659250629832a132603242919261429071902130a697a39783963296 box5620_12_gram42_run8_eq (run_from_eq row5620Orientation.signs 8 38 0x90a5a0839063a8435043a4925492536280625062a832543260324291329192614031952165215421432151a021305320321053a951a950a983963296a176a2958294a893a693a2934283a063824395a2659250629832a13260324291 box5620_12_gram42_run16_eq (run_from_eq row5620Orientation.signs 8 30 0x90a5a0839063a8435043a4925492536280625062a832543260324291329192614031952165215421432151a021305320321053a951a950a983963296a176a2958294a893a693a2934283a063 box5620_12_gram42_run24_eq (run_from_eq row5620Orientation.signs 8 22 0x90a5a0839063a8435043a4925492536280625062a832543260324291329192614031952165215421432151a021305320321053a951a950a983963296 box5620_12_gram42_run32_eq (run_from_eq row5620Orientation.signs 8 14 0x90a5a0839063a8435043a4925492536280625062a832543260324291329192614031952165215421432151a0 box5620_12_gram42_run40_eq (run_from_eq row5620Orientation.signs 8 6 0x90a5a0839063a8435043a4925492536280625062a832543260324291 box5620_12_gram42_run48_eq (box5620_12_gram42_run56_eq)))))))

def box5620_12_gram42 : Tree 12 := .close 62 0x90a5a0839063a8435043a4925492536280625062a832543260324291329192614031952165215421432151a021305320321053a951a950a983963296a176a2958294a893a693a2934283a063824395a2659250629832a132603242919261429071902130a697a397839632967693a293829361936093906398329031
private theorem box5620_12_gram42_checked : box5620_12_gram42.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram42_run (by decide +kernel)

def box5620_12_gram40 : Tree 12 := .split 7 0xa873806282918194983243918291 3 9 (-139421408314881) box5620_12_gram41 box5620_12_gram42
private theorem box5620_12_gram40_checked : box5620_12_gram40.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram40_run box5620_12_gram40_left_eq box5620_12_gram40_right_eq box5620_12_gram41_checked box5620_12_gram42_checked

private def box5620_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram39_right.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031))).map Grid.toRows)
private def box5620_12_gram43_run0 : Option (Grid 12) := box5620_12_gram43_run0Rows.map Grid.ofRows
private theorem box5620_12_gram43_run0_eq : (box5620_12_gram39_right.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031)) = box5620_12_gram43_run0 := by decide +kernel

private def box5620_12_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram43_run0.bind (run row5620Orientation.signs 8 0x9281984181302130321083963296928681942194428380629832829142919841803142308130213083963296928681948043))).map Grid.toRows)
private def box5620_12_gram43_run8 : Option (Grid 12) := box5620_12_gram43_run8Rows.map Grid.ofRows
private theorem box5620_12_gram43_run8_eq : (box5620_12_gram43_run0.bind (run row5620Orientation.signs 8 0x9281984181302130321083963296928681942194428380629832829142919841803142308130213083963296928681948043)) = box5620_12_gram43_run8 := by decide +kernel

private def box5620_12_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram43_run8.bind (run row5620Orientation.signs 8 0x92819841813021303210839632969286819421944283806298328291429198418031))).map Grid.toRows)
private def box5620_12_gram43_run16 : Option (Grid 12) := box5620_12_gram43_run16Rows.map Grid.ofRows
private theorem box5620_12_gram43_run16_eq : (box5620_12_gram43_run8.bind (run row5620Orientation.signs 8 0x92819841813021303210839632969286819421944283806298328291429198418031)) = box5620_12_gram43_run16 := by decide +kernel

private def box5620_12_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram43_run16.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194))).map Grid.toRows)
private def box5620_12_gram43_run24 : Option (Grid 12) := box5620_12_gram43_run24Rows.map Grid.ofRows
private theorem box5620_12_gram43_run24_eq : (box5620_12_gram43_run16.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194)) = box5620_12_gram43_run24 := by decide +kernel

private def box5620_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram43_run24.bind (run row5620Orientation.signs 1 0x9281))).map Grid.toRows)
private def box5620_12_gram43_run32 : Option (Grid 12) := box5620_12_gram43_run32Rows.map Grid.ofRows
private theorem box5620_12_gram43_run32_eq : (box5620_12_gram43_run24.bind (run row5620Orientation.signs 1 0x9281)) = box5620_12_gram43_run32 := by decide +kernel

private theorem box5620_12_gram43_run : box5620_12_gram39_right.bind (run row5620Orientation.signs 33 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031) = box5620_12_gram43_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031 box5620_12_gram43_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x9281984181302130321083963296928681942194428380629832829142919841803142308130213083963296928681948043 box5620_12_gram43_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x92819841813021303210839632969286819421944283806298328291429198418031 box5620_12_gram43_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x928198418130213032108396329692868194 box5620_12_gram43_run24_eq (box5620_12_gram43_run32_eq))))

def box5620_12_gram43 : Tree 12 := .close 33 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031
private theorem box5620_12_gram43_checked : box5620_12_gram43.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram43_run (by decide +kernel)

def box5620_12_gram39 : Tree 12 := .split 5 0xa29595a2a295a293a397 1 9 (57322585633585) box5620_12_gram40 box5620_12_gram43
private theorem box5620_12_gram39_checked : box5620_12_gram39.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram33_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram39_run box5620_12_gram39_left_eq box5620_12_gram39_right_eq box5620_12_gram40_checked box5620_12_gram43_checked

def box5620_12_gram33 : Tree 12 := .split 14 0x816250626032321021303210829321303210429021303296a1939063 7 9 (-174465102095357) box5620_12_gram34 box5620_12_gram39
private theorem box5620_12_gram33_checked : box5620_12_gram33.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram33_run box5620_12_gram33_left_eq box5620_12_gram33_right_eq box5620_12_gram34_checked box5620_12_gram39_checked

def box5620_12_gram31 : Tree 12 := .split 4 0x8031403181944391 3 9 (-149302714259704) box5620_12_gram32 box5620_12_gram33
private theorem box5620_12_gram31_checked : box5620_12_gram31.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram31_run box5620_12_gram31_left_eq box5620_12_gram31_right_eq box5620_12_gram32_checked box5620_12_gram33_checked

def box5620_12_gram21 : Tree 12 := .split 1 0xa397 1 9 (47077777583876) box5620_12_gram22 box5620_12_gram31
theorem box5620_12_gram21_checked : box5620_12_gram21.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram21_run box5620_12_gram21_left_eq box5620_12_gram21_right_eq box5620_12_gram22_checked box5620_12_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
