module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_9_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram558_right.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
private def box36647_9_gram590_run0 : Option (Grid 11) := box36647_9_gram590_run0Rows.map Grid.ofRows
private theorem box36647_9_gram590_run0_eq : (box36647_9_gram558_right.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_9_gram590_run0 := by decide +kernel

private theorem box36647_9_gram590_run : box36647_9_gram558_right.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_9_gram590_run0 :=
  box36647_9_gram590_run0_eq

private def box36647_9_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram590_run0 0 0 5 6 (72774703502950) false).map Grid.toRows)
private def box36647_9_gram590_left : Option (Grid 11) := box36647_9_gram590_leftRows.map Grid.ofRows
private theorem box36647_9_gram590_left_eq : splitChild? row36647Orientation.signs box36647_9_gram590_run0 0 0 5 6 (72774703502950) false = box36647_9_gram590_left := by decide +kernel

private def box36647_9_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram590_run0 0 0 5 6 (72774703502950) true).map Grid.toRows)
private def box36647_9_gram590_right : Option (Grid 11) := box36647_9_gram590_rightRows.map Grid.ofRows
private theorem box36647_9_gram590_right_eq : splitChild? row36647Orientation.signs box36647_9_gram590_run0 0 0 5 6 (72774703502950) true = box36647_9_gram590_right := by decide +kernel

private def box36647_9_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram590_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_9_gram591_run0 : Option (Grid 11) := box36647_9_gram591_run0Rows.map Grid.ofRows
private theorem box36647_9_gram591_run0_eq : (box36647_9_gram590_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_9_gram591_run0 := by decide +kernel

private theorem box36647_9_gram591_run : box36647_9_gram590_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_9_gram591_run0 :=
  box36647_9_gram591_run0_eq

private def box36647_9_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram591_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram591_left : Option (Grid 11) := box36647_9_gram591_leftRows.map Grid.ofRows
private theorem box36647_9_gram591_left_eq : splitChild? row36647Orientation.signs box36647_9_gram591_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram591_left := by decide +kernel

private def box36647_9_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram591_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram591_right : Option (Grid 11) := box36647_9_gram591_rightRows.map Grid.ofRows
private theorem box36647_9_gram591_right_eq : splitChild? row36647Orientation.signs box36647_9_gram591_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram591_right := by decide +kernel

private def box36647_9_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram591_left.bind (run row36647Orientation.signs 8 0x21a6615221a6618481a9a964a49698648654))).map Grid.toRows)
private def box36647_9_gram592_run0 : Option (Grid 11) := box36647_9_gram592_run0Rows.map Grid.ofRows
private theorem box36647_9_gram592_run0_eq : (box36647_9_gram591_left.bind (run row36647Orientation.signs 8 0x21a6615221a6618481a9a964a49698648654)) = box36647_9_gram592_run0 := by decide +kernel

private def box36647_9_gram592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram592_run0.bind (run row36647Orientation.signs 1 0x21a6))).map Grid.toRows)
private def box36647_9_gram592_run8 : Option (Grid 11) := box36647_9_gram592_run8Rows.map Grid.ofRows
private theorem box36647_9_gram592_run8_eq : (box36647_9_gram592_run0.bind (run row36647Orientation.signs 1 0x21a6)) = box36647_9_gram592_run8 := by decide +kernel

private theorem box36647_9_gram592_run : box36647_9_gram591_left.bind (run row36647Orientation.signs 9 0x21a6615221a6618481a9a964a49698648654) = box36647_9_gram592_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x21a6615221a6618481a9a964a49698648654 box36647_9_gram592_run0_eq (box36647_9_gram592_run8_eq)

private def box36647_9_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram592_run8 0 0 4 5 (135645544046627) false).map Grid.toRows)
private def box36647_9_gram592_left : Option (Grid 11) := box36647_9_gram592_leftRows.map Grid.ofRows
private theorem box36647_9_gram592_left_eq : splitChild? row36647Orientation.signs box36647_9_gram592_run8 0 0 4 5 (135645544046627) false = box36647_9_gram592_left := by decide +kernel

private def box36647_9_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram592_run8 0 0 4 5 (135645544046627) true).map Grid.toRows)
private def box36647_9_gram592_right : Option (Grid 11) := box36647_9_gram592_rightRows.map Grid.ofRows
private theorem box36647_9_gram592_right_eq : splitChild? row36647Orientation.signs box36647_9_gram592_run8 0 0 4 5 (135645544046627) true = box36647_9_gram592_right := by decide +kernel

private def box36647_9_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram592_left.bind (run row36647Orientation.signs 8 0x95a6a9618254615242512154904121a6618481a9a9614251405121a66184615281a921a6a961615221a66184615281a982a642a621a66184986486549154))).map Grid.toRows)
private def box36647_9_gram593_run0 : Option (Grid 11) := box36647_9_gram593_run0Rows.map Grid.ofRows
private theorem box36647_9_gram593_run0_eq : (box36647_9_gram592_left.bind (run row36647Orientation.signs 8 0x95a6a9618254615242512154904121a6618481a9a9614251405121a66184615281a921a6a961615221a66184615281a982a642a621a66184986486549154)) = box36647_9_gram593_run0 := by decide +kernel

private def box36647_9_gram593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram593_run0.bind (run row36647Orientation.signs 8 0x95a6a9618254615242512154904121a6618481a9a9614251405121a66184615281a921a6a961615221a661846152))).map Grid.toRows)
private def box36647_9_gram593_run8 : Option (Grid 11) := box36647_9_gram593_run8Rows.map Grid.ofRows
private theorem box36647_9_gram593_run8_eq : (box36647_9_gram593_run0.bind (run row36647Orientation.signs 8 0x95a6a9618254615242512154904121a6618481a9a9614251405121a66184615281a921a6a961615221a661846152)) = box36647_9_gram593_run8 := by decide +kernel

private def box36647_9_gram593_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram593_run8.bind (run row36647Orientation.signs 8 0x95a6a9618254615242512154904121a6618481a9a9614251405121a66184))).map Grid.toRows)
private def box36647_9_gram593_run16 : Option (Grid 11) := box36647_9_gram593_run16Rows.map Grid.ofRows
private theorem box36647_9_gram593_run16_eq : (box36647_9_gram593_run8.bind (run row36647Orientation.signs 8 0x95a6a9618254615242512154904121a6618481a9a9614251405121a66184)) = box36647_9_gram593_run16 := by decide +kernel

private def box36647_9_gram593_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram593_run16.bind (run row36647Orientation.signs 7 0x95a6a96182546152425121549041))).map Grid.toRows)
private def box36647_9_gram593_run24 : Option (Grid 11) := box36647_9_gram593_run24Rows.map Grid.ofRows
private theorem box36647_9_gram593_run24_eq : (box36647_9_gram593_run16.bind (run row36647Orientation.signs 7 0x95a6a96182546152425121549041)) = box36647_9_gram593_run24 := by decide +kernel

private theorem box36647_9_gram593_run : box36647_9_gram592_left.bind (run row36647Orientation.signs 31 0x95a6a9618254615242512154904121a6618481a9a9614251405121a66184615281a921a6a961615221a66184615281a982a642a621a66184986486549154) = box36647_9_gram593_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x95a6a9618254615242512154904121a6618481a9a9614251405121a66184615281a921a6a961615221a66184615281a982a642a621a66184986486549154 box36647_9_gram593_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x95a6a9618254615242512154904121a6618481a9a9614251405121a66184615281a921a6a961615221a661846152 box36647_9_gram593_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x95a6a9618254615242512154904121a6618481a9a9614251405121a66184 box36647_9_gram593_run16_eq (box36647_9_gram593_run24_eq)))

private def box36647_9_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram593_run24 0 0 5 6 (60200535394214) false).map Grid.toRows)
private def box36647_9_gram593_left : Option (Grid 11) := box36647_9_gram593_leftRows.map Grid.ofRows
private theorem box36647_9_gram593_left_eq : splitChild? row36647Orientation.signs box36647_9_gram593_run24 0 0 5 6 (60200535394214) false = box36647_9_gram593_left := by decide +kernel

private def box36647_9_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram593_run24 0 0 5 6 (60200535394214) true).map Grid.toRows)
private def box36647_9_gram593_right : Option (Grid 11) := box36647_9_gram593_rightRows.map Grid.ofRows
private theorem box36647_9_gram593_right_eq : splitChild? row36647Orientation.signs box36647_9_gram593_run24 0 0 5 6 (60200535394214) true = box36647_9_gram593_right := by decide +kernel

private def box36647_9_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram593_left.bind (run row36647Orientation.signs 8 0x20848073874280427042749282a992a69842a96182a992a691549842a961956182a99154956180a991549842a04290a1a9619561405182a992a691545042a9619561426592a49154a0626052956142515021a465a265a1652165956461546152))).map Grid.toRows)
private def box36647_9_gram594_run0 : Option (Grid 11) := box36647_9_gram594_run0Rows.map Grid.ofRows
private theorem box36647_9_gram594_run0_eq : (box36647_9_gram593_left.bind (run row36647Orientation.signs 8 0x20848073874280427042749282a992a69842a96182a992a691549842a961956182a99154956180a991549842a04290a1a9619561405182a992a691545042a9619561426592a49154a0626052956142515021a465a265a1652165956461546152)) = box36647_9_gram594_run0 := by decide +kernel

private def box36647_9_gram594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram594_run0.bind (run row36647Orientation.signs 8 0x20848073874280427042749282a992a69842a96182a992a691549842a961956182a99154956180a991549842a04290a1a9619561405182a992a691545042a9619561426592a49154a062605295614251))).map Grid.toRows)
private def box36647_9_gram594_run8 : Option (Grid 11) := box36647_9_gram594_run8Rows.map Grid.ofRows
private theorem box36647_9_gram594_run8_eq : (box36647_9_gram594_run0.bind (run row36647Orientation.signs 8 0x20848073874280427042749282a992a69842a96182a992a691549842a961956182a99154956180a991549842a04290a1a9619561405182a992a691545042a9619561426592a49154a062605295614251)) = box36647_9_gram594_run8 := by decide +kernel

private def box36647_9_gram594_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram594_run8.bind (run row36647Orientation.signs 8 0x20848073874280427042749282a992a69842a96182a992a691549842a961956182a99154956180a991549842a04290a1a9619561405182a992a691545042a961))).map Grid.toRows)
private def box36647_9_gram594_run16 : Option (Grid 11) := box36647_9_gram594_run16Rows.map Grid.ofRows
private theorem box36647_9_gram594_run16_eq : (box36647_9_gram594_run8.bind (run row36647Orientation.signs 8 0x20848073874280427042749282a992a69842a96182a992a691549842a961956182a99154956180a991549842a04290a1a9619561405182a992a691545042a961)) = box36647_9_gram594_run16 := by decide +kernel

private def box36647_9_gram594_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram594_run16.bind (run row36647Orientation.signs 8 0x20848073874280427042749282a992a69842a96182a992a691549842a961956182a99154956180a991549842a04290a1))).map Grid.toRows)
private def box36647_9_gram594_run24 : Option (Grid 11) := box36647_9_gram594_run24Rows.map Grid.ofRows
private theorem box36647_9_gram594_run24_eq : (box36647_9_gram594_run16.bind (run row36647Orientation.signs 8 0x20848073874280427042749282a992a69842a96182a992a691549842a961956182a99154956180a991549842a04290a1)) = box36647_9_gram594_run24 := by decide +kernel

private def box36647_9_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram594_run24.bind (run row36647Orientation.signs 8 0x20848073874280427042749282a992a69842a96182a992a691549842a9619561))).map Grid.toRows)
private def box36647_9_gram594_run32 : Option (Grid 11) := box36647_9_gram594_run32Rows.map Grid.ofRows
private theorem box36647_9_gram594_run32_eq : (box36647_9_gram594_run24.bind (run row36647Orientation.signs 8 0x20848073874280427042749282a992a69842a96182a992a691549842a9619561)) = box36647_9_gram594_run32 := by decide +kernel

private def box36647_9_gram594_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram594_run32.bind (run row36647Orientation.signs 8 0x20848073874280427042749282a992a6))).map Grid.toRows)
private def box36647_9_gram594_run40 : Option (Grid 11) := box36647_9_gram594_run40Rows.map Grid.ofRows
private theorem box36647_9_gram594_run40_eq : (box36647_9_gram594_run32.bind (run row36647Orientation.signs 8 0x20848073874280427042749282a992a6)) = box36647_9_gram594_run40 := by decide +kernel

private theorem box36647_9_gram594_run : box36647_9_gram593_left.bind (run row36647Orientation.signs 48 0x20848073874280427042749282a992a69842a96182a992a691549842a961956182a99154956180a991549842a04290a1a9619561405182a992a691545042a9619561426592a49154a0626052956142515021a465a265a1652165956461546152) = box36647_9_gram594_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x20848073874280427042749282a992a69842a96182a992a691549842a961956182a99154956180a991549842a04290a1a9619561405182a992a691545042a9619561426592a49154a0626052956142515021a465a265a1652165956461546152 box36647_9_gram594_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x20848073874280427042749282a992a69842a96182a992a691549842a961956182a99154956180a991549842a04290a1a9619561405182a992a691545042a9619561426592a49154a062605295614251 box36647_9_gram594_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x20848073874280427042749282a992a69842a96182a992a691549842a961956182a99154956180a991549842a04290a1a9619561405182a992a691545042a961 box36647_9_gram594_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x20848073874280427042749282a992a69842a96182a992a691549842a961956182a99154956180a991549842a04290a1 box36647_9_gram594_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x20848073874280427042749282a992a69842a96182a992a691549842a9619561 box36647_9_gram594_run32_eq (box36647_9_gram594_run40_eq)))))

def box36647_9_gram594 : Tree 11 := .close 48 0x20848073874280427042749282a992a69842a96182a992a691549842a961956182a99154956180a991549842a04290a1a9619561405182a992a691545042a9619561426592a49154a0626052956142515021a465a265a1652165956461546152
private theorem box36647_9_gram594_checked : box36647_9_gram594.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram593_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram594_run (by decide +kernel)

private def box36647_9_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram593_right.bind (run row36647Orientation.signs 8 0x915495619154956191549561915495616184915481a995a6a0525042a96142a6a465a2656184956486546152))).map Grid.toRows)
private def box36647_9_gram595_run0 : Option (Grid 11) := box36647_9_gram595_run0Rows.map Grid.ofRows
private theorem box36647_9_gram595_run0_eq : (box36647_9_gram593_right.bind (run row36647Orientation.signs 8 0x915495619154956191549561915495616184915481a995a6a0525042a96142a6a465a2656184956486546152)) = box36647_9_gram595_run0 := by decide +kernel

private def box36647_9_gram595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram595_run0.bind (run row36647Orientation.signs 8 0x915495619154956191549561915495616184915481a995a6a0525042))).map Grid.toRows)
private def box36647_9_gram595_run8 : Option (Grid 11) := box36647_9_gram595_run8Rows.map Grid.ofRows
private theorem box36647_9_gram595_run8_eq : (box36647_9_gram595_run0.bind (run row36647Orientation.signs 8 0x915495619154956191549561915495616184915481a995a6a0525042)) = box36647_9_gram595_run8 := by decide +kernel

private def box36647_9_gram595_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram595_run8.bind (run row36647Orientation.signs 6 0x915495619154956191549561))).map Grid.toRows)
private def box36647_9_gram595_run16 : Option (Grid 11) := box36647_9_gram595_run16Rows.map Grid.ofRows
private theorem box36647_9_gram595_run16_eq : (box36647_9_gram595_run8.bind (run row36647Orientation.signs 6 0x915495619154956191549561)) = box36647_9_gram595_run16 := by decide +kernel

private theorem box36647_9_gram595_run : box36647_9_gram593_right.bind (run row36647Orientation.signs 22 0x915495619154956191549561915495616184915481a995a6a0525042a96142a6a465a2656184956486546152) = box36647_9_gram595_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x915495619154956191549561915495616184915481a995a6a0525042a96142a6a465a2656184956486546152 box36647_9_gram595_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x915495619154956191549561915495616184915481a995a6a0525042 box36647_9_gram595_run8_eq (box36647_9_gram595_run16_eq))

private def box36647_9_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram595_run16 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram595_left : Option (Grid 11) := box36647_9_gram595_leftRows.map Grid.ofRows
private theorem box36647_9_gram595_left_eq : splitChild? row36647Orientation.signs box36647_9_gram595_run16 0 0 4 6 (-185942216481570) false = box36647_9_gram595_left := by decide +kernel

private def box36647_9_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram595_run16 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram595_right : Option (Grid 11) := box36647_9_gram595_rightRows.map Grid.ofRows
private theorem box36647_9_gram595_right_eq : splitChild? row36647Orientation.signs box36647_9_gram595_run16 0 0 4 6 (-185942216481570) true = box36647_9_gram595_right := by decide +kernel

private def box36647_9_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram595_left.bind (run row36647Orientation.signs 8 0x20848073874280427042405182a972a5986474925042a79186a992a6749672a57165a7917691a96180a976949864915471549054a042a9614051502186a942a6a496a4657465216598649564865491546154a9619561))).map Grid.toRows)
private def box36647_9_gram596_run0 : Option (Grid 11) := box36647_9_gram596_run0Rows.map Grid.ofRows
private theorem box36647_9_gram596_run0_eq : (box36647_9_gram595_left.bind (run row36647Orientation.signs 8 0x20848073874280427042405182a972a5986474925042a79186a992a6749672a57165a7917691a96180a976949864915471549054a042a9614051502186a942a6a496a4657465216598649564865491546154a9619561)) = box36647_9_gram596_run0 := by decide +kernel

private def box36647_9_gram596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram596_run0.bind (run row36647Orientation.signs 8 0x20848073874280427042405182a972a5986474925042a79186a992a6749672a57165a7917691a96180a976949864915471549054a042a9614051502186a942a6a496a4657465))).map Grid.toRows)
private def box36647_9_gram596_run8 : Option (Grid 11) := box36647_9_gram596_run8Rows.map Grid.ofRows
private theorem box36647_9_gram596_run8_eq : (box36647_9_gram596_run0.bind (run row36647Orientation.signs 8 0x20848073874280427042405182a972a5986474925042a79186a992a6749672a57165a7917691a96180a976949864915471549054a042a9614051502186a942a6a496a4657465)) = box36647_9_gram596_run8 := by decide +kernel

private def box36647_9_gram596_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram596_run8.bind (run row36647Orientation.signs 8 0x20848073874280427042405182a972a5986474925042a79186a992a6749672a57165a7917691a96180a976949864915471549054a042))).map Grid.toRows)
private def box36647_9_gram596_run16 : Option (Grid 11) := box36647_9_gram596_run16Rows.map Grid.ofRows
private theorem box36647_9_gram596_run16_eq : (box36647_9_gram596_run8.bind (run row36647Orientation.signs 8 0x20848073874280427042405182a972a5986474925042a79186a992a6749672a57165a7917691a96180a976949864915471549054a042)) = box36647_9_gram596_run16 := by decide +kernel

private def box36647_9_gram596_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram596_run16.bind (run row36647Orientation.signs 8 0x20848073874280427042405182a972a5986474925042a79186a992a6749672a57165a7917691))).map Grid.toRows)
private def box36647_9_gram596_run24 : Option (Grid 11) := box36647_9_gram596_run24Rows.map Grid.ofRows
private theorem box36647_9_gram596_run24_eq : (box36647_9_gram596_run16.bind (run row36647Orientation.signs 8 0x20848073874280427042405182a972a5986474925042a79186a992a6749672a57165a7917691)) = box36647_9_gram596_run24 := by decide +kernel

private def box36647_9_gram596_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram596_run24.bind (run row36647Orientation.signs 8 0x20848073874280427042405182a972a5986474925042))).map Grid.toRows)
private def box36647_9_gram596_run32 : Option (Grid 11) := box36647_9_gram596_run32Rows.map Grid.ofRows
private theorem box36647_9_gram596_run32_eq : (box36647_9_gram596_run24.bind (run row36647Orientation.signs 8 0x20848073874280427042405182a972a5986474925042)) = box36647_9_gram596_run32 := by decide +kernel

private def box36647_9_gram596_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram596_run32.bind (run row36647Orientation.signs 3 0x208480738742))).map Grid.toRows)
private def box36647_9_gram596_run40 : Option (Grid 11) := box36647_9_gram596_run40Rows.map Grid.ofRows
private theorem box36647_9_gram596_run40_eq : (box36647_9_gram596_run32.bind (run row36647Orientation.signs 3 0x208480738742)) = box36647_9_gram596_run40 := by decide +kernel

private theorem box36647_9_gram596_run : box36647_9_gram595_left.bind (run row36647Orientation.signs 43 0x20848073874280427042405182a972a5986474925042a79186a992a6749672a57165a7917691a96180a976949864915471549054a042a9614051502186a942a6a496a4657465216598649564865491546154a9619561) = box36647_9_gram596_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x20848073874280427042405182a972a5986474925042a79186a992a6749672a57165a7917691a96180a976949864915471549054a042a9614051502186a942a6a496a4657465216598649564865491546154a9619561 box36647_9_gram596_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x20848073874280427042405182a972a5986474925042a79186a992a6749672a57165a7917691a96180a976949864915471549054a042a9614051502186a942a6a496a4657465 box36647_9_gram596_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x20848073874280427042405182a972a5986474925042a79186a992a6749672a57165a7917691a96180a976949864915471549054a042 box36647_9_gram596_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x20848073874280427042405182a972a5986474925042a79186a992a6749672a57165a7917691 box36647_9_gram596_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x20848073874280427042405182a972a5986474925042 box36647_9_gram596_run32_eq (box36647_9_gram596_run40_eq)))))

def box36647_9_gram596 : Tree 11 := .close 43 0x20848073874280427042405182a972a5986474925042a79186a992a6749672a57165a7917691a96180a976949864915471549054a042a9614051502186a942a6a496a4657465216598649564865491546154a9619561
private theorem box36647_9_gram596_checked : box36647_9_gram596.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram595_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram596_run (by decide +kernel)

private def box36647_9_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram595_right.bind (run row36647Orientation.signs 5 0x51646154615265424265))).map Grid.toRows)
private def box36647_9_gram597_run0 : Option (Grid 11) := box36647_9_gram597_run0Rows.map Grid.ofRows
private theorem box36647_9_gram597_run0_eq : (box36647_9_gram595_right.bind (run row36647Orientation.signs 5 0x51646154615265424265)) = box36647_9_gram597_run0 := by decide +kernel

private theorem box36647_9_gram597_run : box36647_9_gram595_right.bind (run row36647Orientation.signs 5 0x51646154615265424265) = box36647_9_gram597_run0 :=
  box36647_9_gram597_run0_eq

def box36647_9_gram597 : Tree 11 := .close 5 0x51646154615265424265
private theorem box36647_9_gram597_checked : box36647_9_gram597.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram595_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram597_run (by decide +kernel)

def box36647_9_gram595 : Tree 11 := .split 22 0x915495619154956191549561915495616184915481a995a6a0525042a96142a6a465a2656184956486546152 4 6 (-185942216481570) box36647_9_gram596 box36647_9_gram597
private theorem box36647_9_gram595_checked : box36647_9_gram595.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram593_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram595_run box36647_9_gram595_left_eq box36647_9_gram595_right_eq box36647_9_gram596_checked box36647_9_gram597_checked

def box36647_9_gram593 : Tree 11 := .split 31 0x95a6a9618254615242512154904121a6618481a9a9614251405121a66184615281a921a6a961615221a66184615281a982a642a621a66184986486549154 5 6 (60200535394214) box36647_9_gram594 box36647_9_gram595
private theorem box36647_9_gram593_checked : box36647_9_gram593.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram592_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram593_run box36647_9_gram593_left_eq box36647_9_gram593_right_eq box36647_9_gram594_checked box36647_9_gram595_checked

private def box36647_9_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram592_right.bind (run row36647Orientation.signs 8 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a17691a9619154715495a17496915495a176919154715495a1749682549154a0527691425195a62165618491546152504295a1a96191542154615295a14251904181a995a682a642a621a691a476946184a9649864865471546152a45174514051))).map Grid.toRows)
private def box36647_9_gram598_run0 : Option (Grid 11) := box36647_9_gram598_run0Rows.map Grid.ofRows
private theorem box36647_9_gram598_run0_eq : (box36647_9_gram592_right.bind (run row36647Orientation.signs 8 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a17691a9619154715495a17496915495a176919154715495a1749682549154a0527691425195a62165618491546152504295a1a96191542154615295a14251904181a995a682a642a621a691a476946184a9649864865471546152a45174514051)) = box36647_9_gram598_run0 := by decide +kernel

private def box36647_9_gram598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram598_run0.bind (run row36647Orientation.signs 8 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a17691a9619154715495a17496915495a176919154715495a1749682549154a0527691425195a62165618491546152504295a1a96191542154615295a14251904181a995a682a642a621a691a476946184))).map Grid.toRows)
private def box36647_9_gram598_run8 : Option (Grid 11) := box36647_9_gram598_run8Rows.map Grid.ofRows
private theorem box36647_9_gram598_run8_eq : (box36647_9_gram598_run0.bind (run row36647Orientation.signs 8 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a17691a9619154715495a17496915495a176919154715495a1749682549154a0527691425195a62165618491546152504295a1a96191542154615295a14251904181a995a682a642a621a691a476946184)) = box36647_9_gram598_run8 := by decide +kernel

private def box36647_9_gram598_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram598_run8.bind (run row36647Orientation.signs 8 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a17691a9619154715495a17496915495a176919154715495a1749682549154a0527691425195a62165618491546152504295a1a96191542154615295a142519041))).map Grid.toRows)
private def box36647_9_gram598_run16 : Option (Grid 11) := box36647_9_gram598_run16Rows.map Grid.ofRows
private theorem box36647_9_gram598_run16_eq : (box36647_9_gram598_run8.bind (run row36647Orientation.signs 8 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a17691a9619154715495a17496915495a176919154715495a1749682549154a0527691425195a62165618491546152504295a1a96191542154615295a142519041)) = box36647_9_gram598_run16 := by decide +kernel

private def box36647_9_gram598_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram598_run16.bind (run row36647Orientation.signs 8 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a17691a9619154715495a17496915495a176919154715495a1749682549154a0527691425195a621656184915461525042))).map Grid.toRows)
private def box36647_9_gram598_run24 : Option (Grid 11) := box36647_9_gram598_run24Rows.map Grid.ofRows
private theorem box36647_9_gram598_run24_eq : (box36647_9_gram598_run16.bind (run row36647Orientation.signs 8 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a17691a9619154715495a17496915495a176919154715495a1749682549154a0527691425195a621656184915461525042)) = box36647_9_gram598_run24 := by decide +kernel

private def box36647_9_gram598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram598_run24.bind (run row36647Orientation.signs 8 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a17691a9619154715495a17496915495a176919154715495a1749682549154a052))).map Grid.toRows)
private def box36647_9_gram598_run32 : Option (Grid 11) := box36647_9_gram598_run32Rows.map Grid.ofRows
private theorem box36647_9_gram598_run32_eq : (box36647_9_gram598_run24.bind (run row36647Orientation.signs 8 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a17691a9619154715495a17496915495a176919154715495a1749682549154a052)) = box36647_9_gram598_run32 := by decide +kernel

private def box36647_9_gram598_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram598_run32.bind (run row36647Orientation.signs 8 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a17691a9619154715495a17496915495a1))).map Grid.toRows)
private def box36647_9_gram598_run40 : Option (Grid 11) := box36647_9_gram598_run40Rows.map Grid.ofRows
private theorem box36647_9_gram598_run40_eq : (box36647_9_gram598_run32.bind (run row36647Orientation.signs 8 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a17691a9619154715495a17496915495a1)) = box36647_9_gram598_run40 := by decide +kernel

private def box36647_9_gram598_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram598_run40.bind (run row36647Orientation.signs 8 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a1))).map Grid.toRows)
private def box36647_9_gram598_run48 : Option (Grid 11) := box36647_9_gram598_run48Rows.map Grid.ofRows
private theorem box36647_9_gram598_run48_eq : (box36647_9_gram598_run40.bind (run row36647Orientation.signs 8 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a1)) = box36647_9_gram598_run48 := by decide +kernel

private def box36647_9_gram598_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram598_run48.bind (run row36647Orientation.signs 8 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1))).map Grid.toRows)
private def box36647_9_gram598_run56 : Option (Grid 11) := box36647_9_gram598_run56Rows.map Grid.ofRows
private theorem box36647_9_gram598_run56_eq : (box36647_9_gram598_run48.bind (run row36647Orientation.signs 8 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1)) = box36647_9_gram598_run56 := by decide +kernel

private def box36647_9_gram598_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram598_run56.bind (run row36647Orientation.signs 8 0x7496915495a17691405192a491547154504295a1))).map Grid.toRows)
private def box36647_9_gram598_run64 : Option (Grid 11) := box36647_9_gram598_run64Rows.map Grid.ofRows
private theorem box36647_9_gram598_run64_eq : (box36647_9_gram598_run56.bind (run row36647Orientation.signs 8 0x7496915495a17691405192a491547154504295a1)) = box36647_9_gram598_run64 := by decide +kernel

private def box36647_9_gram598_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram598_run64.bind (run row36647Orientation.signs 2 0x74969154))).map Grid.toRows)
private def box36647_9_gram598_run72 : Option (Grid 11) := box36647_9_gram598_run72Rows.map Grid.ofRows
private theorem box36647_9_gram598_run72_eq : (box36647_9_gram598_run64.bind (run row36647Orientation.signs 2 0x74969154)) = box36647_9_gram598_run72 := by decide +kernel

private theorem box36647_9_gram598_run : box36647_9_gram592_right.bind (run row36647Orientation.signs 74 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a17691a9619154715495a17496915495a176919154715495a1749682549154a0527691425195a62165618491546152504295a1a96191542154615295a14251904181a995a682a642a621a691a476946184a9649864865471546152a45174514051) = box36647_9_gram598_run72 :=
  run_from_eq row36647Orientation.signs 8 66 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a17691a9619154715495a17496915495a176919154715495a1749682549154a0527691425195a62165618491546152504295a1a96191542154615295a14251904181a995a682a642a621a691a476946184a9649864865471546152a45174514051 box36647_9_gram598_run0_eq (run_from_eq row36647Orientation.signs 8 58 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a17691a9619154715495a17496915495a176919154715495a1749682549154a0527691425195a62165618491546152504295a1a96191542154615295a14251904181a995a682a642a621a691a476946184 box36647_9_gram598_run8_eq (run_from_eq row36647Orientation.signs 8 50 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a17691a9619154715495a17496915495a176919154715495a1749682549154a0527691425195a62165618491546152504295a1a96191542154615295a142519041 box36647_9_gram598_run16_eq (run_from_eq row36647Orientation.signs 8 42 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a17691a9619154715495a17496915495a176919154715495a1749682549154a0527691425195a621656184915461525042 box36647_9_gram598_run24_eq (run_from_eq row36647Orientation.signs 8 34 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a17691a9619154715495a17496915495a176919154715495a1749682549154a052 box36647_9_gram598_run32_eq (run_from_eq row36647Orientation.signs 8 26 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a17691a9619154715495a17496915495a1 box36647_9_gram598_run40_eq (run_from_eq row36647Orientation.signs 8 18 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a1 box36647_9_gram598_run48_eq (run_from_eq row36647Orientation.signs 8 10 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1 box36647_9_gram598_run56_eq (run_from_eq row36647Orientation.signs 8 2 0x7496915495a17691405192a491547154504295a1 box36647_9_gram598_run64_eq (box36647_9_gram598_run72_eq)))))))))

private def box36647_9_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram598_run72 0 0 5 6 (60200535394214) false).map Grid.toRows)
private def box36647_9_gram598_left : Option (Grid 11) := box36647_9_gram598_leftRows.map Grid.ofRows
private theorem box36647_9_gram598_left_eq : splitChild? row36647Orientation.signs box36647_9_gram598_run72 0 0 5 6 (60200535394214) false = box36647_9_gram598_left := by decide +kernel

private def box36647_9_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram598_run72 0 0 5 6 (60200535394214) true).map Grid.toRows)
private def box36647_9_gram598_right : Option (Grid 11) := box36647_9_gram598_rightRows.map Grid.ofRows
private theorem box36647_9_gram598_right_eq : splitChild? row36647Orientation.signs box36647_9_gram598_run72 0 0 5 6 (60200535394214) true = box36647_9_gram598_right := by decide +kernel

private def box36647_9_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram598_left.bind (run row36647Orientation.signs 8 0x7420421040a8708380738742a0428042704240a1a48080a990a4a084807374928742a0427042405192a6825474925042a961425192a642a6a265216561546152a961))).map Grid.toRows)
private def box36647_9_gram599_run0 : Option (Grid 11) := box36647_9_gram599_run0Rows.map Grid.ofRows
private theorem box36647_9_gram599_run0_eq : (box36647_9_gram598_left.bind (run row36647Orientation.signs 8 0x7420421040a8708380738742a0428042704240a1a48080a990a4a084807374928742a0427042405192a6825474925042a961425192a642a6a265216561546152a961)) = box36647_9_gram599_run0 := by decide +kernel

private def box36647_9_gram599_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram599_run0.bind (run row36647Orientation.signs 8 0x7420421040a8708380738742a0428042704240a1a48080a990a4a084807374928742a0427042405192a6825474925042a961))).map Grid.toRows)
private def box36647_9_gram599_run8 : Option (Grid 11) := box36647_9_gram599_run8Rows.map Grid.ofRows
private theorem box36647_9_gram599_run8_eq : (box36647_9_gram599_run0.bind (run row36647Orientation.signs 8 0x7420421040a8708380738742a0428042704240a1a48080a990a4a084807374928742a0427042405192a6825474925042a961)) = box36647_9_gram599_run8 := by decide +kernel

private def box36647_9_gram599_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram599_run8.bind (run row36647Orientation.signs 8 0x7420421040a8708380738742a0428042704240a1a48080a990a4a084807374928742))).map Grid.toRows)
private def box36647_9_gram599_run16 : Option (Grid 11) := box36647_9_gram599_run16Rows.map Grid.ofRows
private theorem box36647_9_gram599_run16_eq : (box36647_9_gram599_run8.bind (run row36647Orientation.signs 8 0x7420421040a8708380738742a0428042704240a1a48080a990a4a084807374928742)) = box36647_9_gram599_run16 := by decide +kernel

private def box36647_9_gram599_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram599_run16.bind (run row36647Orientation.signs 8 0x7420421040a8708380738742a04280427042))).map Grid.toRows)
private def box36647_9_gram599_run24 : Option (Grid 11) := box36647_9_gram599_run24Rows.map Grid.ofRows
private theorem box36647_9_gram599_run24_eq : (box36647_9_gram599_run16.bind (run row36647Orientation.signs 8 0x7420421040a8708380738742a04280427042)) = box36647_9_gram599_run24 := by decide +kernel

private def box36647_9_gram599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram599_run24.bind (run row36647Orientation.signs 1 0x7420))).map Grid.toRows)
private def box36647_9_gram599_run32 : Option (Grid 11) := box36647_9_gram599_run32Rows.map Grid.ofRows
private theorem box36647_9_gram599_run32_eq : (box36647_9_gram599_run24.bind (run row36647Orientation.signs 1 0x7420)) = box36647_9_gram599_run32 := by decide +kernel

private theorem box36647_9_gram599_run : box36647_9_gram598_left.bind (run row36647Orientation.signs 33 0x7420421040a8708380738742a0428042704240a1a48080a990a4a084807374928742a0427042405192a6825474925042a961425192a642a6a265216561546152a961) = box36647_9_gram599_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x7420421040a8708380738742a0428042704240a1a48080a990a4a084807374928742a0427042405192a6825474925042a961425192a642a6a265216561546152a961 box36647_9_gram599_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x7420421040a8708380738742a0428042704240a1a48080a990a4a084807374928742a0427042405192a6825474925042a961 box36647_9_gram599_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x7420421040a8708380738742a0428042704240a1a48080a990a4a084807374928742 box36647_9_gram599_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x7420421040a8708380738742a04280427042 box36647_9_gram599_run24_eq (box36647_9_gram599_run32_eq))))

def box36647_9_gram599 : Tree 11 := .close 33 0x7420421040a8708380738742a0428042704240a1a48080a990a4a084807374928742a0427042405192a6825474925042a961425192a642a6a265216561546152a961
private theorem box36647_9_gram599_checked : box36647_9_gram599.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram598_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram599_run (by decide +kernel)

private def box36647_9_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram598_right.bind (run row36647Orientation.signs 8 0x742040a87083807387428042704280a990a4a084807374928742a042704292a682a642a672a5a2657492))).map Grid.toRows)
private def box36647_9_gram600_run0 : Option (Grid 11) := box36647_9_gram600_run0Rows.map Grid.ofRows
private theorem box36647_9_gram600_run0_eq : (box36647_9_gram598_right.bind (run row36647Orientation.signs 8 0x742040a87083807387428042704280a990a4a084807374928742a042704292a682a642a672a5a2657492)) = box36647_9_gram600_run0 := by decide +kernel

private def box36647_9_gram600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram600_run0.bind (run row36647Orientation.signs 8 0x742040a87083807387428042704280a990a4a084807374928742))).map Grid.toRows)
private def box36647_9_gram600_run8 : Option (Grid 11) := box36647_9_gram600_run8Rows.map Grid.ofRows
private theorem box36647_9_gram600_run8_eq : (box36647_9_gram600_run0.bind (run row36647Orientation.signs 8 0x742040a87083807387428042704280a990a4a084807374928742)) = box36647_9_gram600_run8 := by decide +kernel

private def box36647_9_gram600_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram600_run8.bind (run row36647Orientation.signs 5 0x742040a8708380738742))).map Grid.toRows)
private def box36647_9_gram600_run16 : Option (Grid 11) := box36647_9_gram600_run16Rows.map Grid.ofRows
private theorem box36647_9_gram600_run16_eq : (box36647_9_gram600_run8.bind (run row36647Orientation.signs 5 0x742040a8708380738742)) = box36647_9_gram600_run16 := by decide +kernel

private theorem box36647_9_gram600_run : box36647_9_gram598_right.bind (run row36647Orientation.signs 21 0x742040a87083807387428042704280a990a4a084807374928742a042704292a682a642a672a5a2657492) = box36647_9_gram600_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x742040a87083807387428042704280a990a4a084807374928742a042704292a682a642a672a5a2657492 box36647_9_gram600_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x742040a87083807387428042704280a990a4a084807374928742 box36647_9_gram600_run8_eq (box36647_9_gram600_run16_eq))

def box36647_9_gram600 : Tree 11 := .close 21 0x742040a87083807387428042704280a990a4a084807374928742a042704292a682a642a672a5a2657492
private theorem box36647_9_gram600_checked : box36647_9_gram600.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram598_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram600_run (by decide +kernel)

def box36647_9_gram598 : Tree 11 := .split 74 0x7496915495a17691405192a491547154504295a195a692a642a67496a475a765915495a1a79176919154715495a17496915495a17691a9619154715495a17496915495a176919154715495a1749682549154a0527691425195a62165618491546152504295a1a96191542154615295a14251904181a995a682a642a621a691a476946184a9649864865471546152a45174514051 5 6 (60200535394214) box36647_9_gram599 box36647_9_gram600
private theorem box36647_9_gram598_checked : box36647_9_gram598.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram592_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram598_run box36647_9_gram598_left_eq box36647_9_gram598_right_eq box36647_9_gram599_checked box36647_9_gram600_checked

def box36647_9_gram592 : Tree 11 := .split 9 0x21a6615221a6618481a9a964a49698648654 4 5 (135645544046627) box36647_9_gram593 box36647_9_gram598
private theorem box36647_9_gram592_checked : box36647_9_gram592.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram591_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram592_run box36647_9_gram592_left_eq box36647_9_gram592_right_eq box36647_9_gram593_checked box36647_9_gram598_checked

private def box36647_9_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram591_right.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_9_gram601_run0 : Option (Grid 11) := box36647_9_gram601_run0Rows.map Grid.ofRows
private theorem box36647_9_gram601_run0_eq : (box36647_9_gram591_right.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_9_gram601_run0 := by decide +kernel

private theorem box36647_9_gram601_run : box36647_9_gram591_right.bind (run row36647Orientation.signs 1 0x42a6) = box36647_9_gram601_run0 :=
  box36647_9_gram601_run0_eq

private def box36647_9_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram601_run0 0 0 4 5 (135645544046627) false).map Grid.toRows)
private def box36647_9_gram601_left : Option (Grid 11) := box36647_9_gram601_leftRows.map Grid.ofRows
private theorem box36647_9_gram601_left_eq : splitChild? row36647Orientation.signs box36647_9_gram601_run0 0 0 4 5 (135645544046627) false = box36647_9_gram601_left := by decide +kernel

private def box36647_9_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram601_run0 0 0 4 5 (135645544046627) true).map Grid.toRows)
private def box36647_9_gram601_right : Option (Grid 11) := box36647_9_gram601_rightRows.map Grid.ofRows
private theorem box36647_9_gram601_right_eq : splitChild? row36647Orientation.signs box36647_9_gram601_run0 0 0 4 5 (135645544046627) true = box36647_9_gram601_right := by decide +kernel

private def box36647_9_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram601_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564))).map Grid.toRows)
private def box36647_9_gram602_run0 : Option (Grid 11) := box36647_9_gram602_run0Rows.map Grid.ofRows
private theorem box36647_9_gram602_run0_eq : (box36647_9_gram601_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564)) = box36647_9_gram602_run0 := by decide +kernel

private theorem box36647_9_gram602_run : box36647_9_gram601_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564) = box36647_9_gram602_run0 :=
  box36647_9_gram602_run0_eq

def box36647_9_gram602 : Tree 11 := .close 7 0x6542425121a66194915442659564
private theorem box36647_9_gram602_checked : box36647_9_gram602.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram601_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram602_run (by decide +kernel)

private def box36647_9_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram601_right.bind (run row36647Orientation.signs 8 0x5164615461526542425121a642656184615281a921a992a642a6a465a964986486549154a451))).map Grid.toRows)
private def box36647_9_gram603_run0 : Option (Grid 11) := box36647_9_gram603_run0Rows.map Grid.ofRows
private theorem box36647_9_gram603_run0_eq : (box36647_9_gram601_right.bind (run row36647Orientation.signs 8 0x5164615461526542425121a642656184615281a921a992a642a6a465a964986486549154a451)) = box36647_9_gram603_run0 := by decide +kernel

private def box36647_9_gram603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram603_run0.bind (run row36647Orientation.signs 8 0x5164615461526542425121a642656184615281a921a9))).map Grid.toRows)
private def box36647_9_gram603_run8 : Option (Grid 11) := box36647_9_gram603_run8Rows.map Grid.ofRows
private theorem box36647_9_gram603_run8_eq : (box36647_9_gram603_run0.bind (run row36647Orientation.signs 8 0x5164615461526542425121a642656184615281a921a9)) = box36647_9_gram603_run8 := by decide +kernel

private def box36647_9_gram603_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram603_run8.bind (run row36647Orientation.signs 3 0x516461546152))).map Grid.toRows)
private def box36647_9_gram603_run16 : Option (Grid 11) := box36647_9_gram603_run16Rows.map Grid.ofRows
private theorem box36647_9_gram603_run16_eq : (box36647_9_gram603_run8.bind (run row36647Orientation.signs 3 0x516461546152)) = box36647_9_gram603_run16 := by decide +kernel

private theorem box36647_9_gram603_run : box36647_9_gram601_right.bind (run row36647Orientation.signs 19 0x5164615461526542425121a642656184615281a921a992a642a6a465a964986486549154a451) = box36647_9_gram603_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x5164615461526542425121a642656184615281a921a992a642a6a465a964986486549154a451 box36647_9_gram603_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x5164615461526542425121a642656184615281a921a9 box36647_9_gram603_run8_eq (box36647_9_gram603_run16_eq))

def box36647_9_gram603 : Tree 11 := .close 19 0x5164615461526542425121a642656184615281a921a992a642a6a465a964986486549154a451
private theorem box36647_9_gram603_checked : box36647_9_gram603.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram601_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram603_run (by decide +kernel)

def box36647_9_gram601 : Tree 11 := .split 1 0x42a6 4 5 (135645544046627) box36647_9_gram602 box36647_9_gram603
private theorem box36647_9_gram601_checked : box36647_9_gram601.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram591_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram601_run box36647_9_gram601_left_eq box36647_9_gram601_right_eq box36647_9_gram602_checked box36647_9_gram603_checked

def box36647_9_gram591 : Tree 11 := .split 1 0xa265 4 6 (-173368048372835) box36647_9_gram592 box36647_9_gram601
private theorem box36647_9_gram591_checked : box36647_9_gram591.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram590_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram591_run box36647_9_gram591_left_eq box36647_9_gram591_right_eq box36647_9_gram592_checked box36647_9_gram601_checked

private def box36647_9_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram590_right.bind (run row36647Orientation.signs 2 0xa2658654))).map Grid.toRows)
private def box36647_9_gram604_run0 : Option (Grid 11) := box36647_9_gram604_run0Rows.map Grid.ofRows
private theorem box36647_9_gram604_run0_eq : (box36647_9_gram590_right.bind (run row36647Orientation.signs 2 0xa2658654)) = box36647_9_gram604_run0 := by decide +kernel

private theorem box36647_9_gram604_run : box36647_9_gram590_right.bind (run row36647Orientation.signs 2 0xa2658654) = box36647_9_gram604_run0 :=
  box36647_9_gram604_run0_eq

private def box36647_9_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram604_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram604_left : Option (Grid 11) := box36647_9_gram604_leftRows.map Grid.ofRows
private theorem box36647_9_gram604_left_eq : splitChild? row36647Orientation.signs box36647_9_gram604_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram604_left := by decide +kernel

private def box36647_9_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram604_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram604_right : Option (Grid 11) := box36647_9_gram604_rightRows.map Grid.ofRows
private theorem box36647_9_gram604_right_eq : splitChild? row36647Orientation.signs box36647_9_gram604_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram604_right := by decide +kernel

private def box36647_9_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram604_left.bind (run row36647Orientation.signs 8 0x95a69154a9619561915495a6a96121656184405181a971656152a96121a66184615281a921a992767694a9649154a4967465986495648654))).map Grid.toRows)
private def box36647_9_gram605_run0 : Option (Grid 11) := box36647_9_gram605_run0Rows.map Grid.ofRows
private theorem box36647_9_gram605_run0_eq : (box36647_9_gram604_left.bind (run row36647Orientation.signs 8 0x95a69154a9619561915495a6a96121656184405181a971656152a96121a66184615281a921a992767694a9649154a4967465986495648654)) = box36647_9_gram605_run0 := by decide +kernel

private def box36647_9_gram605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram605_run0.bind (run row36647Orientation.signs 8 0x95a69154a9619561915495a6a96121656184405181a971656152a96121a66184615281a921a99276))).map Grid.toRows)
private def box36647_9_gram605_run8 : Option (Grid 11) := box36647_9_gram605_run8Rows.map Grid.ofRows
private theorem box36647_9_gram605_run8_eq : (box36647_9_gram605_run0.bind (run row36647Orientation.signs 8 0x95a69154a9619561915495a6a96121656184405181a971656152a96121a66184615281a921a99276)) = box36647_9_gram605_run8 := by decide +kernel

private def box36647_9_gram605_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram605_run8.bind (run row36647Orientation.signs 8 0x95a69154a9619561915495a6a96121656184405181a97165))).map Grid.toRows)
private def box36647_9_gram605_run16 : Option (Grid 11) := box36647_9_gram605_run16Rows.map Grid.ofRows
private theorem box36647_9_gram605_run16_eq : (box36647_9_gram605_run8.bind (run row36647Orientation.signs 8 0x95a69154a9619561915495a6a96121656184405181a97165)) = box36647_9_gram605_run16 := by decide +kernel

private def box36647_9_gram605_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram605_run16.bind (run row36647Orientation.signs 4 0x95a69154a9619561))).map Grid.toRows)
private def box36647_9_gram605_run24 : Option (Grid 11) := box36647_9_gram605_run24Rows.map Grid.ofRows
private theorem box36647_9_gram605_run24_eq : (box36647_9_gram605_run16.bind (run row36647Orientation.signs 4 0x95a69154a9619561)) = box36647_9_gram605_run24 := by decide +kernel

private theorem box36647_9_gram605_run : box36647_9_gram604_left.bind (run row36647Orientation.signs 28 0x95a69154a9619561915495a6a96121656184405181a971656152a96121a66184615281a921a992767694a9649154a4967465986495648654) = box36647_9_gram605_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x95a69154a9619561915495a6a96121656184405181a971656152a96121a66184615281a921a992767694a9649154a4967465986495648654 box36647_9_gram605_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x95a69154a9619561915495a6a96121656184405181a971656152a96121a66184615281a921a99276 box36647_9_gram605_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x95a69154a9619561915495a6a96121656184405181a97165 box36647_9_gram605_run16_eq (box36647_9_gram605_run24_eq)))

private def box36647_9_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram605_run24 0 0 4 5 (135645544046627) false).map Grid.toRows)
private def box36647_9_gram605_left : Option (Grid 11) := box36647_9_gram605_leftRows.map Grid.ofRows
private theorem box36647_9_gram605_left_eq : splitChild? row36647Orientation.signs box36647_9_gram605_run24 0 0 4 5 (135645544046627) false = box36647_9_gram605_left := by decide +kernel

private def box36647_9_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram605_run24 0 0 4 5 (135645544046627) true).map Grid.toRows)
private def box36647_9_gram605_right : Option (Grid 11) := box36647_9_gram605_rightRows.map Grid.ofRows
private theorem box36647_9_gram605_right_eq : splitChild? row36647Orientation.signs box36647_9_gram605_run24 0 0 4 5 (135645544046627) true = box36647_9_gram605_right := by decide +kernel

private def box36647_9_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram605_left.bind (run row36647Orientation.signs 8 0x715474967691715474967691915495619154956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a9619561405182549154715450424251))).map Grid.toRows)
private def box36647_9_gram606_run0 : Option (Grid 11) := box36647_9_gram606_run0Rows.map Grid.ofRows
private theorem box36647_9_gram606_run0_eq : (box36647_9_gram605_left.bind (run row36647Orientation.signs 8 0x715474967691715474967691915495619154956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a9619561405182549154715450424251)) = box36647_9_gram606_run0 := by decide +kernel

private def box36647_9_gram606_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram606_run0.bind (run row36647Orientation.signs 8 0x715474967691715474967691915495619154956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154))).map Grid.toRows)
private def box36647_9_gram606_run8 : Option (Grid 11) := box36647_9_gram606_run8Rows.map Grid.ofRows
private theorem box36647_9_gram606_run8_eq : (box36647_9_gram606_run0.bind (run row36647Orientation.signs 8 0x715474967691715474967691915495619154956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154)) = box36647_9_gram606_run8 := by decide +kernel

private def box36647_9_gram606_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram606_run8.bind (run row36647Orientation.signs 8 0x715474967691715474967691915495619154956195a69154a961956195a69154a961956195a69154))).map Grid.toRows)
private def box36647_9_gram606_run16 : Option (Grid 11) := box36647_9_gram606_run16Rows.map Grid.ofRows
private theorem box36647_9_gram606_run16_eq : (box36647_9_gram606_run8.bind (run row36647Orientation.signs 8 0x715474967691715474967691915495619154956195a69154a961956195a69154a961956195a69154)) = box36647_9_gram606_run16 := by decide +kernel

private def box36647_9_gram606_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram606_run16.bind (run row36647Orientation.signs 8 0x715474967691715474967691915495619154956195a69154))).map Grid.toRows)
private def box36647_9_gram606_run24 : Option (Grid 11) := box36647_9_gram606_run24Rows.map Grid.ofRows
private theorem box36647_9_gram606_run24_eq : (box36647_9_gram606_run16.bind (run row36647Orientation.signs 8 0x715474967691715474967691915495619154956195a69154)) = box36647_9_gram606_run24 := by decide +kernel

private def box36647_9_gram606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram606_run24.bind (run row36647Orientation.signs 4 0x7154749676917154))).map Grid.toRows)
private def box36647_9_gram606_run32 : Option (Grid 11) := box36647_9_gram606_run32Rows.map Grid.ofRows
private theorem box36647_9_gram606_run32_eq : (box36647_9_gram606_run24.bind (run row36647Orientation.signs 4 0x7154749676917154)) = box36647_9_gram606_run32 := by decide +kernel

private theorem box36647_9_gram606_run : box36647_9_gram605_left.bind (run row36647Orientation.signs 36 0x715474967691715474967691915495619154956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a9619561405182549154715450424251) = box36647_9_gram606_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x715474967691715474967691915495619154956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a9619561405182549154715450424251 box36647_9_gram606_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x715474967691715474967691915495619154956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154 box36647_9_gram606_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x715474967691715474967691915495619154956195a69154a961956195a69154a961956195a69154 box36647_9_gram606_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x715474967691715474967691915495619154956195a69154 box36647_9_gram606_run24_eq (box36647_9_gram606_run32_eq))))

private def box36647_9_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram606_run32 0 0 5 6 (85348871611685) false).map Grid.toRows)
private def box36647_9_gram606_left : Option (Grid 11) := box36647_9_gram606_leftRows.map Grid.ofRows
private theorem box36647_9_gram606_left_eq : splitChild? row36647Orientation.signs box36647_9_gram606_run32 0 0 5 6 (85348871611685) false = box36647_9_gram606_left := by decide +kernel

private def box36647_9_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram606_run32 0 0 5 6 (85348871611685) true).map Grid.toRows)
private def box36647_9_gram606_right : Option (Grid 11) := box36647_9_gram606_rightRows.map Grid.ofRows
private theorem box36647_9_gram606_right_eq : splitChild? row36647Orientation.signs box36647_9_gram606_run32 0 0 5 6 (85348871611685) true = box36647_9_gram606_right := by decide +kernel

private def box36647_9_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram606_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240517492a052504292a682a642a6749672a5a765a465a265a7917691))).map Grid.toRows)
private def box36647_9_gram607_run0 : Option (Grid 11) := box36647_9_gram607_run0Rows.map Grid.ofRows
private theorem box36647_9_gram607_run0_eq : (box36647_9_gram606_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240517492a052504292a682a642a6749672a5a765a465a265a7917691)) = box36647_9_gram607_run0 := by decide +kernel

private def box36647_9_gram607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram607_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240517492a052504292a682a6))).map Grid.toRows)
private def box36647_9_gram607_run8 : Option (Grid 11) := box36647_9_gram607_run8Rows.map Grid.ofRows
private theorem box36647_9_gram607_run8_eq : (box36647_9_gram607_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240517492a052504292a682a6)) = box36647_9_gram607_run8 := by decide +kernel

private def box36647_9_gram607_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram607_run8.bind (run row36647Orientation.signs 4 0x40a8a08480738742))).map Grid.toRows)
private def box36647_9_gram607_run16 : Option (Grid 11) := box36647_9_gram607_run16Rows.map Grid.ofRows
private theorem box36647_9_gram607_run16_eq : (box36647_9_gram607_run8.bind (run row36647Orientation.signs 4 0x40a8a08480738742)) = box36647_9_gram607_run16 := by decide +kernel

private theorem box36647_9_gram607_run : box36647_9_gram606_left.bind (run row36647Orientation.signs 20 0x40a8a08480738742a042704240517492a052504292a682a642a6749672a5a765a465a265a7917691) = box36647_9_gram607_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x40a8a08480738742a042704240517492a052504292a682a642a6749672a5a765a465a265a7917691 box36647_9_gram607_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a08480738742a042704240517492a052504292a682a6 box36647_9_gram607_run8_eq (box36647_9_gram607_run16_eq))

def box36647_9_gram607 : Tree 11 := .close 20 0x40a8a08480738742a042704240517492a052504292a682a642a6749672a5a765a465a265a7917691
private theorem box36647_9_gram607_checked : box36647_9_gram607.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram606_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram607_run (by decide +kernel)

private def box36647_9_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram606_right.bind (run row36647Orientation.signs 8 0x874287323240429692a4749243824372745182a642a67496927672a5a765a465a26571656152a7917691))).map Grid.toRows)
private def box36647_9_gram608_run0 : Option (Grid 11) := box36647_9_gram608_run0Rows.map Grid.ofRows
private theorem box36647_9_gram608_run0_eq : (box36647_9_gram606_right.bind (run row36647Orientation.signs 8 0x874287323240429692a4749243824372745182a642a67496927672a5a765a465a26571656152a7917691)) = box36647_9_gram608_run0 := by decide +kernel

private def box36647_9_gram608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram608_run0.bind (run row36647Orientation.signs 8 0x874287323240429692a4749243824372745182a642a674969276))).map Grid.toRows)
private def box36647_9_gram608_run8 : Option (Grid 11) := box36647_9_gram608_run8Rows.map Grid.ofRows
private theorem box36647_9_gram608_run8_eq : (box36647_9_gram608_run0.bind (run row36647Orientation.signs 8 0x874287323240429692a4749243824372745182a642a674969276)) = box36647_9_gram608_run8 := by decide +kernel

private def box36647_9_gram608_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram608_run8.bind (run row36647Orientation.signs 5 0x874287323240429692a4))).map Grid.toRows)
private def box36647_9_gram608_run16 : Option (Grid 11) := box36647_9_gram608_run16Rows.map Grid.ofRows
private theorem box36647_9_gram608_run16_eq : (box36647_9_gram608_run8.bind (run row36647Orientation.signs 5 0x874287323240429692a4)) = box36647_9_gram608_run16 := by decide +kernel

private theorem box36647_9_gram608_run : box36647_9_gram606_right.bind (run row36647Orientation.signs 21 0x874287323240429692a4749243824372745182a642a67496927672a5a765a465a26571656152a7917691) = box36647_9_gram608_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x874287323240429692a4749243824372745182a642a67496927672a5a765a465a26571656152a7917691 box36647_9_gram608_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x874287323240429692a4749243824372745182a642a674969276 box36647_9_gram608_run8_eq (box36647_9_gram608_run16_eq))

def box36647_9_gram608 : Tree 11 := .close 21 0x874287323240429692a4749243824372745182a642a67496927672a5a765a465a26571656152a7917691
private theorem box36647_9_gram608_checked : box36647_9_gram608.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram606_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram608_run (by decide +kernel)

def box36647_9_gram606 : Tree 11 := .split 36 0x715474967691715474967691915495619154956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a9619561405182549154715450424251 5 6 (85348871611685) box36647_9_gram607 box36647_9_gram608
private theorem box36647_9_gram606_checked : box36647_9_gram606.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram605_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram606_run box36647_9_gram606_left_eq box36647_9_gram606_right_eq box36647_9_gram607_checked box36647_9_gram608_checked

private def box36647_9_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram605_right.bind (run row36647Orientation.signs 8 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276a47592a4915471547691956195a6749672a5a475a76591547154a7917691a961956195a674969154715495627691a961956174969276915471549562769182a69276746592a4769495648654825491547154a0529561a4517451425190415041))).map Grid.toRows)
private def box36647_9_gram609_run0 : Option (Grid 11) := box36647_9_gram609_run0Rows.map Grid.ofRows
private theorem box36647_9_gram609_run0_eq : (box36647_9_gram605_right.bind (run row36647Orientation.signs 8 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276a47592a4915471547691956195a6749672a5a475a76591547154a7917691a961956195a674969154715495627691a961956174969276915471549562769182a69276746592a4769495648654825491547154a0529561a4517451425190415041)) = box36647_9_gram609_run0 := by decide +kernel

private def box36647_9_gram609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram609_run0.bind (run row36647Orientation.signs 8 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276a47592a4915471547691956195a6749672a5a475a76591547154a7917691a961956195a674969154715495627691a961956174969276915471549562769182a69276746592a476949564865482549154))).map Grid.toRows)
private def box36647_9_gram609_run8 : Option (Grid 11) := box36647_9_gram609_run8Rows.map Grid.ofRows
private theorem box36647_9_gram609_run8_eq : (box36647_9_gram609_run0.bind (run row36647Orientation.signs 8 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276a47592a4915471547691956195a6749672a5a475a76591547154a7917691a961956195a674969154715495627691a961956174969276915471549562769182a69276746592a476949564865482549154)) = box36647_9_gram609_run8 := by decide +kernel

private def box36647_9_gram609_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram609_run8.bind (run row36647Orientation.signs 8 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276a47592a4915471547691956195a6749672a5a475a76591547154a7917691a961956195a674969154715495627691a961956174969276915471549562769182a6))).map Grid.toRows)
private def box36647_9_gram609_run16 : Option (Grid 11) := box36647_9_gram609_run16Rows.map Grid.ofRows
private theorem box36647_9_gram609_run16_eq : (box36647_9_gram609_run8.bind (run row36647Orientation.signs 8 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276a47592a4915471547691956195a6749672a5a475a76591547154a7917691a961956195a674969154715495627691a961956174969276915471549562769182a6)) = box36647_9_gram609_run16 := by decide +kernel

private def box36647_9_gram609_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram609_run16.bind (run row36647Orientation.signs 8 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276a47592a4915471547691956195a6749672a5a475a76591547154a7917691a961956195a674969154715495627691a961))).map Grid.toRows)
private def box36647_9_gram609_run24 : Option (Grid 11) := box36647_9_gram609_run24Rows.map Grid.ofRows
private theorem box36647_9_gram609_run24_eq : (box36647_9_gram609_run16.bind (run row36647Orientation.signs 8 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276a47592a4915471547691956195a6749672a5a475a76591547154a7917691a961956195a674969154715495627691a961)) = box36647_9_gram609_run24 := by decide +kernel

private def box36647_9_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram609_run24.bind (run row36647Orientation.signs 8 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276a47592a4915471547691956195a6749672a5a475a76591547154a7917691a961))).map Grid.toRows)
private def box36647_9_gram609_run32 : Option (Grid 11) := box36647_9_gram609_run32Rows.map Grid.ofRows
private theorem box36647_9_gram609_run32_eq : (box36647_9_gram609_run24.bind (run row36647Orientation.signs 8 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276a47592a4915471547691956195a6749672a5a475a76591547154a7917691a961)) = box36647_9_gram609_run32 := by decide +kernel

private def box36647_9_gram609_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram609_run32.bind (run row36647Orientation.signs 8 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276a47592a4915471547691956195a67496))).map Grid.toRows)
private def box36647_9_gram609_run40 : Option (Grid 11) := box36647_9_gram609_run40Rows.map Grid.ofRows
private theorem box36647_9_gram609_run40_eq : (box36647_9_gram609_run32.bind (run row36647Orientation.signs 8 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276a47592a4915471547691956195a67496)) = box36647_9_gram609_run40 := by decide +kernel

private def box36647_9_gram609_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram609_run40.bind (run row36647Orientation.signs 8 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276))).map Grid.toRows)
private def box36647_9_gram609_run48 : Option (Grid 11) := box36647_9_gram609_run48Rows.map Grid.ofRows
private theorem box36647_9_gram609_run48_eq : (box36647_9_gram609_run40.bind (run row36647Orientation.signs 8 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276)) = box36647_9_gram609_run48 := by decide +kernel

private def box36647_9_gram609_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram609_run48.bind (run row36647Orientation.signs 8 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a4))).map Grid.toRows)
private def box36647_9_gram609_run56 : Option (Grid 11) := box36647_9_gram609_run56Rows.map Grid.ofRows
private theorem box36647_9_gram609_run56_eq : (box36647_9_gram609_run48.bind (run row36647Orientation.signs 8 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a4)) = box36647_9_gram609_run56 := by decide +kernel

private def box36647_9_gram609_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram609_run56.bind (run row36647Orientation.signs 8 0x807370828072874287328270327087307083804280a990a4a0848073))).map Grid.toRows)
private def box36647_9_gram609_run64 : Option (Grid 11) := box36647_9_gram609_run64Rows.map Grid.ofRows
private theorem box36647_9_gram609_run64_eq : (box36647_9_gram609_run56.bind (run row36647Orientation.signs 8 0x807370828072874287328270327087307083804280a990a4a0848073)) = box36647_9_gram609_run64 := by decide +kernel

private def box36647_9_gram609_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram609_run64.bind (run row36647Orientation.signs 6 0x807370828072874287328270))).map Grid.toRows)
private def box36647_9_gram609_run72 : Option (Grid 11) := box36647_9_gram609_run72Rows.map Grid.ofRows
private theorem box36647_9_gram609_run72_eq : (box36647_9_gram609_run64.bind (run row36647Orientation.signs 6 0x807370828072874287328270)) = box36647_9_gram609_run72 := by decide +kernel

private theorem box36647_9_gram609_run : box36647_9_gram605_right.bind (run row36647Orientation.signs 78 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276a47592a4915471547691956195a6749672a5a475a76591547154a7917691a961956195a674969154715495627691a961956174969276915471549562769182a69276746592a4769495648654825491547154a0529561a4517451425190415041) = box36647_9_gram609_run72 :=
  run_from_eq row36647Orientation.signs 8 70 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276a47592a4915471547691956195a6749672a5a475a76591547154a7917691a961956195a674969154715495627691a961956174969276915471549562769182a69276746592a4769495648654825491547154a0529561a4517451425190415041 box36647_9_gram609_run0_eq (run_from_eq row36647Orientation.signs 8 62 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276a47592a4915471547691956195a6749672a5a475a76591547154a7917691a961956195a674969154715495627691a961956174969276915471549562769182a69276746592a476949564865482549154 box36647_9_gram609_run8_eq (run_from_eq row36647Orientation.signs 8 54 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276a47592a4915471547691956195a6749672a5a475a76591547154a7917691a961956195a674969154715495627691a961956174969276915471549562769182a6 box36647_9_gram609_run16_eq (run_from_eq row36647Orientation.signs 8 46 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276a47592a4915471547691956195a6749672a5a475a76591547154a7917691a961956195a674969154715495627691a961 box36647_9_gram609_run24_eq (run_from_eq row36647Orientation.signs 8 38 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276a47592a4915471547691956195a6749672a5a475a76591547154a7917691a961 box36647_9_gram609_run32_eq (run_from_eq row36647Orientation.signs 8 30 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276a47592a4915471547691956195a67496 box36647_9_gram609_run40_eq (run_from_eq row36647Orientation.signs 8 22 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276 box36647_9_gram609_run48_eq (run_from_eq row36647Orientation.signs 8 14 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a4 box36647_9_gram609_run56_eq (run_from_eq row36647Orientation.signs 8 6 0x807370828072874287328270327087307083804280a990a4a0848073 box36647_9_gram609_run64_eq (box36647_9_gram609_run72_eq)))))))))

def box36647_9_gram609 : Tree 11 := .close 78 0x807370828072874287328270327087307083804280a990a4a08480738742a0427042a96140514296927692a491547492956250427691956142969276a47592a4915471547691956195a6749672a5a475a76591547154a7917691a961956195a674969154715495627691a961956174969276915471549562769182a69276746592a4769495648654825491547154a0529561a4517451425190415041
private theorem box36647_9_gram609_checked : box36647_9_gram609.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram605_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram609_run (by decide +kernel)

def box36647_9_gram605 : Tree 11 := .split 28 0x95a69154a9619561915495a6a96121656184405181a971656152a96121a66184615281a921a992767694a9649154a4967465986495648654 4 5 (135645544046627) box36647_9_gram606 box36647_9_gram609
private theorem box36647_9_gram605_checked : box36647_9_gram605.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram604_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram605_run box36647_9_gram605_left_eq box36647_9_gram605_right_eq box36647_9_gram606_checked box36647_9_gram609_checked

private def box36647_9_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram604_right.bind (run row36647Orientation.signs 8 0x81a982a6927621657694618491648691a961745161849164615281a921a661849164615281a921a66184a96181a96152a96121a66184615281a921a66184915481a942a6a96498649564))).map Grid.toRows)
private def box36647_9_gram610_run0 : Option (Grid 11) := box36647_9_gram610_run0Rows.map Grid.ofRows
private theorem box36647_9_gram610_run0_eq : (box36647_9_gram604_right.bind (run row36647Orientation.signs 8 0x81a982a6927621657694618491648691a961745161849164615281a921a661849164615281a921a66184a96181a96152a96121a66184615281a921a66184915481a942a6a96498649564)) = box36647_9_gram610_run0 := by decide +kernel

private def box36647_9_gram610_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram610_run0.bind (run row36647Orientation.signs 8 0x81a982a6927621657694618491648691a961745161849164615281a921a661849164615281a921a66184a96181a96152a96121a66184615281a9))).map Grid.toRows)
private def box36647_9_gram610_run8 : Option (Grid 11) := box36647_9_gram610_run8Rows.map Grid.ofRows
private theorem box36647_9_gram610_run8_eq : (box36647_9_gram610_run0.bind (run row36647Orientation.signs 8 0x81a982a6927621657694618491648691a961745161849164615281a921a661849164615281a921a66184a96181a96152a96121a66184615281a9)) = box36647_9_gram610_run8 := by decide +kernel

private def box36647_9_gram610_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram610_run8.bind (run row36647Orientation.signs 8 0x81a982a6927621657694618491648691a961745161849164615281a921a661849164615281a921a66184))).map Grid.toRows)
private def box36647_9_gram610_run16 : Option (Grid 11) := box36647_9_gram610_run16Rows.map Grid.ofRows
private theorem box36647_9_gram610_run16_eq : (box36647_9_gram610_run8.bind (run row36647Orientation.signs 8 0x81a982a6927621657694618491648691a961745161849164615281a921a661849164615281a921a66184)) = box36647_9_gram610_run16 := by decide +kernel

private def box36647_9_gram610_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram610_run16.bind (run row36647Orientation.signs 8 0x81a982a6927621657694618491648691a9617451618491646152))).map Grid.toRows)
private def box36647_9_gram610_run24 : Option (Grid 11) := box36647_9_gram610_run24Rows.map Grid.ofRows
private theorem box36647_9_gram610_run24_eq : (box36647_9_gram610_run16.bind (run row36647Orientation.signs 8 0x81a982a6927621657694618491648691a9617451618491646152)) = box36647_9_gram610_run24 := by decide +kernel

private def box36647_9_gram610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram610_run24.bind (run row36647Orientation.signs 5 0x81a982a6927621657694))).map Grid.toRows)
private def box36647_9_gram610_run32 : Option (Grid 11) := box36647_9_gram610_run32Rows.map Grid.ofRows
private theorem box36647_9_gram610_run32_eq : (box36647_9_gram610_run24.bind (run row36647Orientation.signs 5 0x81a982a6927621657694)) = box36647_9_gram610_run32 := by decide +kernel

private theorem box36647_9_gram610_run : box36647_9_gram604_right.bind (run row36647Orientation.signs 37 0x81a982a6927621657694618491648691a961745161849164615281a921a661849164615281a921a66184a96181a96152a96121a66184615281a921a66184915481a942a6a96498649564) = box36647_9_gram610_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x81a982a6927621657694618491648691a961745161849164615281a921a661849164615281a921a66184a96181a96152a96121a66184615281a921a66184915481a942a6a96498649564 box36647_9_gram610_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x81a982a6927621657694618491648691a961745161849164615281a921a661849164615281a921a66184a96181a96152a96121a66184615281a9 box36647_9_gram610_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x81a982a6927621657694618491648691a961745161849164615281a921a661849164615281a921a66184 box36647_9_gram610_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x81a982a6927621657694618491648691a9617451618491646152 box36647_9_gram610_run24_eq (box36647_9_gram610_run32_eq))))

private def box36647_9_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram610_run32 0 0 4 5 (135645544046627) false).map Grid.toRows)
private def box36647_9_gram610_left : Option (Grid 11) := box36647_9_gram610_leftRows.map Grid.ofRows
private theorem box36647_9_gram610_left_eq : splitChild? row36647Orientation.signs box36647_9_gram610_run32 0 0 4 5 (135645544046627) false = box36647_9_gram610_left := by decide +kernel

private def box36647_9_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram610_run32 0 0 4 5 (135645544046627) true).map Grid.toRows)
private def box36647_9_gram610_right : Option (Grid 11) := box36647_9_gram610_rightRows.map Grid.ofRows
private theorem box36647_9_gram610_right_eq : splitChild? row36647Orientation.signs box36647_9_gram610_run32 0 0 4 5 (135645544046627) true = box36647_9_gram610_right := by decide +kernel

private def box36647_9_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram610_left.bind (run row36647Orientation.signs 5 0x9642429692a4a4624251))).map Grid.toRows)
private def box36647_9_gram611_run0 : Option (Grid 11) := box36647_9_gram611_run0Rows.map Grid.ofRows
private theorem box36647_9_gram611_run0_eq : (box36647_9_gram610_left.bind (run row36647Orientation.signs 5 0x9642429692a4a4624251)) = box36647_9_gram611_run0 := by decide +kernel

private theorem box36647_9_gram611_run : box36647_9_gram610_left.bind (run row36647Orientation.signs 5 0x9642429692a4a4624251) = box36647_9_gram611_run0 :=
  box36647_9_gram611_run0_eq

def box36647_9_gram611 : Tree 11 := .close 5 0x9642429692a4a4624251
private theorem box36647_9_gram611_checked : box36647_9_gram611.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram610_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram611_run (by decide +kernel)

private def box36647_9_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram610_right.bind (run row36647Orientation.signs 8 0x8742873232404296926474924382437274524251327082a674964296927672a5a76592a42154a46286527042a79176914051429692a482547154a462a4525042745142518541))).map Grid.toRows)
private def box36647_9_gram612_run0 : Option (Grid 11) := box36647_9_gram612_run0Rows.map Grid.ofRows
private theorem box36647_9_gram612_run0_eq : (box36647_9_gram610_right.bind (run row36647Orientation.signs 8 0x8742873232404296926474924382437274524251327082a674964296927672a5a76592a42154a46286527042a79176914051429692a482547154a462a4525042745142518541)) = box36647_9_gram612_run0 := by decide +kernel

private def box36647_9_gram612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram612_run0.bind (run row36647Orientation.signs 8 0x8742873232404296926474924382437274524251327082a674964296927672a5a76592a42154a46286527042a79176914051429692a4))).map Grid.toRows)
private def box36647_9_gram612_run8 : Option (Grid 11) := box36647_9_gram612_run8Rows.map Grid.ofRows
private theorem box36647_9_gram612_run8_eq : (box36647_9_gram612_run0.bind (run row36647Orientation.signs 8 0x8742873232404296926474924382437274524251327082a674964296927672a5a76592a42154a46286527042a79176914051429692a4)) = box36647_9_gram612_run8 := by decide +kernel

private def box36647_9_gram612_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram612_run8.bind (run row36647Orientation.signs 8 0x8742873232404296926474924382437274524251327082a674964296927672a5a76592a42154))).map Grid.toRows)
private def box36647_9_gram612_run16 : Option (Grid 11) := box36647_9_gram612_run16Rows.map Grid.ofRows
private theorem box36647_9_gram612_run16_eq : (box36647_9_gram612_run8.bind (run row36647Orientation.signs 8 0x8742873232404296926474924382437274524251327082a674964296927672a5a76592a42154)) = box36647_9_gram612_run16 := by decide +kernel

private def box36647_9_gram612_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram612_run16.bind (run row36647Orientation.signs 8 0x87428732324042969264749243824372745242513270))).map Grid.toRows)
private def box36647_9_gram612_run24 : Option (Grid 11) := box36647_9_gram612_run24Rows.map Grid.ofRows
private theorem box36647_9_gram612_run24_eq : (box36647_9_gram612_run16.bind (run row36647Orientation.signs 8 0x87428732324042969264749243824372745242513270)) = box36647_9_gram612_run24 := by decide +kernel

private def box36647_9_gram612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram612_run24.bind (run row36647Orientation.signs 3 0x874287323240))).map Grid.toRows)
private def box36647_9_gram612_run32 : Option (Grid 11) := box36647_9_gram612_run32Rows.map Grid.ofRows
private theorem box36647_9_gram612_run32_eq : (box36647_9_gram612_run24.bind (run row36647Orientation.signs 3 0x874287323240)) = box36647_9_gram612_run32 := by decide +kernel

private theorem box36647_9_gram612_run : box36647_9_gram610_right.bind (run row36647Orientation.signs 35 0x8742873232404296926474924382437274524251327082a674964296927672a5a76592a42154a46286527042a79176914051429692a482547154a462a4525042745142518541) = box36647_9_gram612_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x8742873232404296926474924382437274524251327082a674964296927672a5a76592a42154a46286527042a79176914051429692a482547154a462a4525042745142518541 box36647_9_gram612_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x8742873232404296926474924382437274524251327082a674964296927672a5a76592a42154a46286527042a79176914051429692a4 box36647_9_gram612_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x8742873232404296926474924382437274524251327082a674964296927672a5a76592a42154 box36647_9_gram612_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x87428732324042969264749243824372745242513270 box36647_9_gram612_run24_eq (box36647_9_gram612_run32_eq))))

def box36647_9_gram612 : Tree 11 := .close 35 0x8742873232404296926474924382437274524251327082a674964296927672a5a76592a42154a46286527042a79176914051429692a482547154a462a4525042745142518541
private theorem box36647_9_gram612_checked : box36647_9_gram612.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram610_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram612_run (by decide +kernel)

def box36647_9_gram610 : Tree 11 := .split 37 0x81a982a6927621657694618491648691a961745161849164615281a921a661849164615281a921a66184a96181a96152a96121a66184615281a921a66184915481a942a6a96498649564 4 5 (135645544046627) box36647_9_gram611 box36647_9_gram612
private theorem box36647_9_gram610_checked : box36647_9_gram610.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram604_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram610_run box36647_9_gram610_left_eq box36647_9_gram610_right_eq box36647_9_gram611_checked box36647_9_gram612_checked

def box36647_9_gram604 : Tree 11 := .split 2 0xa2658654 4 6 (-173368048372835) box36647_9_gram605 box36647_9_gram610
private theorem box36647_9_gram604_checked : box36647_9_gram604.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram590_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram604_run box36647_9_gram604_left_eq box36647_9_gram604_right_eq box36647_9_gram605_checked box36647_9_gram610_checked

def box36647_9_gram590 : Tree 11 := .split 2 0x9154a451 5 6 (72774703502950) box36647_9_gram591 box36647_9_gram604
theorem box36647_9_gram590_checked : box36647_9_gram590.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram558_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram590_run box36647_9_gram590_left_eq box36647_9_gram590_right_eq box36647_9_gram591_checked box36647_9_gram604_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
