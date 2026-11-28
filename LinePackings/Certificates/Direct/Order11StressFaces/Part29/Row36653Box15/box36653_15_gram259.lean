module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_15_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram258_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_15_gram259_run0 : Option (Grid 11) := box36653_15_gram259_run0Rows.map Grid.ofRows
private theorem box36653_15_gram259_run0_eq : (box36653_15_gram258_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_15_gram259_run0 := by decide +kernel

private theorem box36653_15_gram259_run : box36653_15_gram258_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_15_gram259_run0 :=
  box36653_15_gram259_run0_eq

private def box36653_15_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram259_run0 0 0 5 8 (-151981013213558) false).map Grid.toRows)
private def box36653_15_gram259_left : Option (Grid 11) := box36653_15_gram259_leftRows.map Grid.ofRows
private theorem box36653_15_gram259_left_eq : splitChild? row36653Orientation.signs box36653_15_gram259_run0 0 0 5 8 (-151981013213558) false = box36653_15_gram259_left := by decide +kernel

private def box36653_15_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram259_run0 0 0 5 8 (-151981013213558) true).map Grid.toRows)
private def box36653_15_gram259_right : Option (Grid 11) := box36653_15_gram259_rightRows.map Grid.ofRows
private theorem box36653_15_gram259_right_eq : splitChild? row36653Orientation.signs box36653_15_gram259_run0 0 0 5 8 (-151981013213558) true = box36653_15_gram259_right := by decide +kernel

private def box36653_15_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram259_left.bind (run row36653Orientation.signs 8 0x6052652061846052405165a854a881a5))).map Grid.toRows)
private def box36653_15_gram260_run0 : Option (Grid 11) := box36653_15_gram260_run0Rows.map Grid.ofRows
private theorem box36653_15_gram260_run0_eq : (box36653_15_gram259_left.bind (run row36653Orientation.signs 8 0x6052652061846052405165a854a881a5)) = box36653_15_gram260_run0 := by decide +kernel

private theorem box36653_15_gram260_run : box36653_15_gram259_left.bind (run row36653Orientation.signs 8 0x6052652061846052405165a854a881a5) = box36653_15_gram260_run0 :=
  box36653_15_gram260_run0_eq

private def box36653_15_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram260_run0 0 0 0 5 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram260_left : Option (Grid 11) := box36653_15_gram260_leftRows.map Grid.ofRows
private theorem box36653_15_gram260_left_eq : splitChild? row36653Orientation.signs box36653_15_gram260_run0 0 0 0 5 (176538294099918) false = box36653_15_gram260_left := by decide +kernel

private def box36653_15_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram260_run0 0 0 0 5 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram260_right : Option (Grid 11) := box36653_15_gram260_rightRows.map Grid.ofRows
private theorem box36653_15_gram260_right_eq : splitChild? row36653Orientation.signs box36653_15_gram260_run0 0 0 0 5 (176538294099918) true = box36653_15_gram260_right := by decide +kernel

private def box36653_15_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram260_left.bind (run row36653Orientation.signs 8 0x61406120408661949184608498648164405164806180645054104086605264a06520a6856052652060526520a05260526520a2856052652061208210605221506520))).map Grid.toRows)
private def box36653_15_gram261_run0 : Option (Grid 11) := box36653_15_gram261_run0Rows.map Grid.ofRows
private theorem box36653_15_gram261_run0_eq : (box36653_15_gram260_left.bind (run row36653Orientation.signs 8 0x61406120408661949184608498648164405164806180645054104086605264a06520a6856052652060526520a05260526520a2856052652061208210605221506520)) = box36653_15_gram261_run0 := by decide +kernel

private def box36653_15_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram261_run0.bind (run row36653Orientation.signs 8 0x61406120408661949184608498648164405164806180645054104086605264a06520a6856052652060526520a05260526520))).map Grid.toRows)
private def box36653_15_gram261_run8 : Option (Grid 11) := box36653_15_gram261_run8Rows.map Grid.ofRows
private theorem box36653_15_gram261_run8_eq : (box36653_15_gram261_run0.bind (run row36653Orientation.signs 8 0x61406120408661949184608498648164405164806180645054104086605264a06520a6856052652060526520a05260526520)) = box36653_15_gram261_run8 := by decide +kernel

private def box36653_15_gram261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram261_run8.bind (run row36653Orientation.signs 8 0x61406120408661949184608498648164405164806180645054104086605264a06520))).map Grid.toRows)
private def box36653_15_gram261_run16 : Option (Grid 11) := box36653_15_gram261_run16Rows.map Grid.ofRows
private theorem box36653_15_gram261_run16_eq : (box36653_15_gram261_run8.bind (run row36653Orientation.signs 8 0x61406120408661949184608498648164405164806180645054104086605264a06520)) = box36653_15_gram261_run16 := by decide +kernel

private def box36653_15_gram261_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram261_run16.bind (run row36653Orientation.signs 8 0x614061204086619491846084986481644051))).map Grid.toRows)
private def box36653_15_gram261_run24 : Option (Grid 11) := box36653_15_gram261_run24Rows.map Grid.ofRows
private theorem box36653_15_gram261_run24_eq : (box36653_15_gram261_run16.bind (run row36653Orientation.signs 8 0x614061204086619491846084986481644051)) = box36653_15_gram261_run24 := by decide +kernel

private def box36653_15_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram261_run24.bind (run row36653Orientation.signs 1 0x6140))).map Grid.toRows)
private def box36653_15_gram261_run32 : Option (Grid 11) := box36653_15_gram261_run32Rows.map Grid.ofRows
private theorem box36653_15_gram261_run32_eq : (box36653_15_gram261_run24.bind (run row36653Orientation.signs 1 0x6140)) = box36653_15_gram261_run32 := by decide +kernel

private theorem box36653_15_gram261_run : box36653_15_gram260_left.bind (run row36653Orientation.signs 33 0x61406120408661949184608498648164405164806180645054104086605264a06520a6856052652060526520a05260526520a2856052652061208210605221506520) = box36653_15_gram261_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x61406120408661949184608498648164405164806180645054104086605264a06520a6856052652060526520a05260526520a2856052652061208210605221506520 box36653_15_gram261_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x61406120408661949184608498648164405164806180645054104086605264a06520a6856052652060526520a05260526520 box36653_15_gram261_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x61406120408661949184608498648164405164806180645054104086605264a06520 box36653_15_gram261_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x614061204086619491846084986481644051 box36653_15_gram261_run24_eq (box36653_15_gram261_run32_eq))))

def box36653_15_gram261 : Tree 11 := .close 33 0x61406120408661949184608498648164405164806180645054104086605264a06520a6856052652060526520a05260526520a2856052652061208210605221506520
private theorem box36653_15_gram261_checked : box36653_15_gram261.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram260_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram261_run (by decide +kernel)

private def box36653_15_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram260_right.bind (run row36653Orientation.signs 8 0x64a8a68560526520612040856052405121506520))).map Grid.toRows)
private def box36653_15_gram262_run0 : Option (Grid 11) := box36653_15_gram262_run0Rows.map Grid.ofRows
private theorem box36653_15_gram262_run0_eq : (box36653_15_gram260_right.bind (run row36653Orientation.signs 8 0x64a8a68560526520612040856052405121506520)) = box36653_15_gram262_run0 := by decide +kernel

private def box36653_15_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram262_run0.bind (run row36653Orientation.signs 2 0x64a8a685))).map Grid.toRows)
private def box36653_15_gram262_run8 : Option (Grid 11) := box36653_15_gram262_run8Rows.map Grid.ofRows
private theorem box36653_15_gram262_run8_eq : (box36653_15_gram262_run0.bind (run row36653Orientation.signs 2 0x64a8a685)) = box36653_15_gram262_run8 := by decide +kernel

private theorem box36653_15_gram262_run : box36653_15_gram260_right.bind (run row36653Orientation.signs 10 0x64a8a68560526520612040856052405121506520) = box36653_15_gram262_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x64a8a68560526520612040856052405121506520 box36653_15_gram262_run0_eq (box36653_15_gram262_run8_eq)

private def box36653_15_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram262_run8 0 0 0 8 (29194608781758) false).map Grid.toRows)
private def box36653_15_gram262_left : Option (Grid 11) := box36653_15_gram262_leftRows.map Grid.ofRows
private theorem box36653_15_gram262_left_eq : splitChild? row36653Orientation.signs box36653_15_gram262_run8 0 0 0 8 (29194608781758) false = box36653_15_gram262_left := by decide +kernel

private def box36653_15_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram262_run8 0 0 0 8 (29194608781758) true).map Grid.toRows)
private def box36653_15_gram262_right : Option (Grid 11) := box36653_15_gram262_rightRows.map Grid.ofRows
private theorem box36653_15_gram262_right_eq : splitChild? row36653Orientation.signs box36653_15_gram262_run8 0 0 0 8 (29194608781758) true = box36653_15_gram262_right := by decide +kernel

private def box36653_15_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram262_left.bind (run row36653Orientation.signs 7 0x6493436164806380438061803180))).map Grid.toRows)
private def box36653_15_gram263_run0 : Option (Grid 11) := box36653_15_gram263_run0Rows.map Grid.ofRows
private theorem box36653_15_gram263_run0_eq : (box36653_15_gram262_left.bind (run row36653Orientation.signs 7 0x6493436164806380438061803180)) = box36653_15_gram263_run0 := by decide +kernel

private theorem box36653_15_gram263_run : box36653_15_gram262_left.bind (run row36653Orientation.signs 7 0x6493436164806380438061803180) = box36653_15_gram263_run0 :=
  box36653_15_gram263_run0_eq

def box36653_15_gram263 : Tree 11 := .close 7 0x6493436164806380438061803180
private theorem box36653_15_gram263_checked : box36653_15_gram263.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram262_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram263_run (by decide +kernel)

private def box36653_15_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram262_right.bind (run row36653Orientation.signs 6 0x806464806430408640854380))).map Grid.toRows)
private def box36653_15_gram264_run0 : Option (Grid 11) := box36653_15_gram264_run0Rows.map Grid.ofRows
private theorem box36653_15_gram264_run0_eq : (box36653_15_gram262_right.bind (run row36653Orientation.signs 6 0x806464806430408640854380)) = box36653_15_gram264_run0 := by decide +kernel

private theorem box36653_15_gram264_run : box36653_15_gram262_right.bind (run row36653Orientation.signs 6 0x806464806430408640854380) = box36653_15_gram264_run0 :=
  box36653_15_gram264_run0_eq

def box36653_15_gram264 : Tree 11 := .close 6 0x806464806430408640854380
private theorem box36653_15_gram264_checked : box36653_15_gram264.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram262_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram264_run (by decide +kernel)

def box36653_15_gram262 : Tree 11 := .split 10 0x64a8a68560526520612040856052405121506520 0 8 (29194608781758) box36653_15_gram263 box36653_15_gram264
private theorem box36653_15_gram262_checked : box36653_15_gram262.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram260_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram262_run box36653_15_gram262_left_eq box36653_15_gram262_right_eq box36653_15_gram263_checked box36653_15_gram264_checked

def box36653_15_gram260 : Tree 11 := .split 8 0x6052652061846052405165a854a881a5 0 5 (176538294099918) box36653_15_gram261 box36653_15_gram262
private theorem box36653_15_gram260_checked : box36653_15_gram260.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram259_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram260_run box36653_15_gram260_left_eq box36653_15_gram260_right_eq box36653_15_gram261_checked box36653_15_gram262_checked

private theorem box36653_15_gram265_run : box36653_15_gram259_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram259_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram259_right

private def box36653_15_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram259_right 0 0 0 5 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram265_left : Option (Grid 11) := box36653_15_gram265_leftRows.map Grid.ofRows
private theorem box36653_15_gram265_left_eq : splitChild? row36653Orientation.signs box36653_15_gram259_right 0 0 0 5 (176538294099918) false = box36653_15_gram265_left := by decide +kernel

private def box36653_15_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram259_right 0 0 0 5 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram265_right : Option (Grid 11) := box36653_15_gram265_rightRows.map Grid.ofRows
private theorem box36653_15_gram265_right_eq : splitChild? row36653Orientation.signs box36653_15_gram259_right 0 0 0 5 (176538294099918) true = box36653_15_gram265_right := by decide +kernel

private def box36653_15_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram265_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_15_gram266_run0 : Option (Grid 11) := box36653_15_gram266_run0Rows.map Grid.ofRows
private theorem box36653_15_gram266_run0_eq : (box36653_15_gram265_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_15_gram266_run0 := by decide +kernel

private theorem box36653_15_gram266_run : box36653_15_gram265_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_15_gram266_run0 :=
  box36653_15_gram266_run0_eq

private def box36653_15_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram266_run0 0 0 0 8 (29194608781758) false).map Grid.toRows)
private def box36653_15_gram266_left : Option (Grid 11) := box36653_15_gram266_leftRows.map Grid.ofRows
private theorem box36653_15_gram266_left_eq : splitChild? row36653Orientation.signs box36653_15_gram266_run0 0 0 0 8 (29194608781758) false = box36653_15_gram266_left := by decide +kernel

private def box36653_15_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram266_run0 0 0 0 8 (29194608781758) true).map Grid.toRows)
private def box36653_15_gram266_right : Option (Grid 11) := box36653_15_gram266_rightRows.map Grid.ofRows
private theorem box36653_15_gram266_right_eq : splitChild? row36653Orientation.signs box36653_15_gram266_run0 0 0 0 8 (29194608781758) true = box36653_15_gram266_right := by decide +kernel

private def box36653_15_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram266_left.bind (run row36653Orientation.signs 3 0x652061206083))).map Grid.toRows)
private def box36653_15_gram267_run0 : Option (Grid 11) := box36653_15_gram267_run0Rows.map Grid.ofRows
private theorem box36653_15_gram267_run0_eq : (box36653_15_gram266_left.bind (run row36653Orientation.signs 3 0x652061206083)) = box36653_15_gram267_run0 := by decide +kernel

private theorem box36653_15_gram267_run : box36653_15_gram266_left.bind (run row36653Orientation.signs 3 0x652061206083) = box36653_15_gram267_run0 :=
  box36653_15_gram267_run0_eq

private def box36653_15_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram267_run0 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram267_left : Option (Grid 11) := box36653_15_gram267_leftRows.map Grid.ofRows
private theorem box36653_15_gram267_left_eq : splitChild? row36653Orientation.signs box36653_15_gram267_run0 0 0 5 8 (-127423732327198) false = box36653_15_gram267_left := by decide +kernel

private def box36653_15_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram267_run0 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram267_right : Option (Grid 11) := box36653_15_gram267_rightRows.map Grid.ofRows
private theorem box36653_15_gram267_right_eq : splitChild? row36653Orientation.signs box36653_15_gram267_run0 0 0 5 8 (-127423732327198) true = box36653_15_gram267_right := by decide +kernel

private def box36653_15_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram267_left.bind (run row36653Orientation.signs 8 0x504154a64086a6806480645065204086a085a0626052405165a864a8a685a285))).map Grid.toRows)
private def box36653_15_gram268_run0 : Option (Grid 11) := box36653_15_gram268_run0Rows.map Grid.ofRows
private theorem box36653_15_gram268_run0_eq : (box36653_15_gram267_left.bind (run row36653Orientation.signs 8 0x504154a64086a6806480645065204086a085a0626052405165a864a8a685a285)) = box36653_15_gram268_run0 := by decide +kernel

private def box36653_15_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram268_run0.bind (run row36653Orientation.signs 8 0x504154a64086a6806480645065204086))).map Grid.toRows)
private def box36653_15_gram268_run8 : Option (Grid 11) := box36653_15_gram268_run8Rows.map Grid.ofRows
private theorem box36653_15_gram268_run8_eq : (box36653_15_gram268_run0.bind (run row36653Orientation.signs 8 0x504154a64086a6806480645065204086)) = box36653_15_gram268_run8 := by decide +kernel

private theorem box36653_15_gram268_run : box36653_15_gram267_left.bind (run row36653Orientation.signs 16 0x504154a64086a6806480645065204086a085a0626052405165a864a8a685a285) = box36653_15_gram268_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x504154a64086a6806480645065204086a085a0626052405165a864a8a685a285 box36653_15_gram268_run0_eq (box36653_15_gram268_run8_eq)

def box36653_15_gram268 : Tree 11 := .close 16 0x504154a64086a6806480645065204086a085a0626052405165a864a8a685a285
private theorem box36653_15_gram268_checked : box36653_15_gram268.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram267_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram268_run (by decide +kernel)

private def box36653_15_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram267_right.bind (run row36653Orientation.signs 8 0xa165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a1656184653264a853a8a3656532a680a18053a8a085a365a0526132603253103210a685a285318082508150))).map Grid.toRows)
private def box36653_15_gram269_run0 : Option (Grid 11) := box36653_15_gram269_run0Rows.map Grid.ofRows
private theorem box36653_15_gram269_run0_eq : (box36653_15_gram267_right.bind (run row36653Orientation.signs 8 0xa165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a1656184653264a853a8a3656532a680a18053a8a085a365a0526132603253103210a685a285318082508150)) = box36653_15_gram269_run0 := by decide +kernel

private def box36653_15_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram269_run0.bind (run row36653Orientation.signs 8 0xa165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a1656184653264a853a8a3656532a680a18053a8a085a365a0526132))).map Grid.toRows)
private def box36653_15_gram269_run8 : Option (Grid 11) := box36653_15_gram269_run8Rows.map Grid.ofRows
private theorem box36653_15_gram269_run8_eq : (box36653_15_gram269_run0.bind (run row36653Orientation.signs 8 0xa165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a1656184653264a853a8a3656532a680a18053a8a085a365a0526132)) = box36653_15_gram269_run8 := by decide +kernel

private def box36653_15_gram269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram269_run8.bind (run row36653Orientation.signs 8 0xa165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a1656184653264a853a8a365))).map Grid.toRows)
private def box36653_15_gram269_run16 : Option (Grid 11) := box36653_15_gram269_run16Rows.map Grid.ofRows
private theorem box36653_15_gram269_run16_eq : (box36653_15_gram269_run8.bind (run row36653Orientation.signs 8 0xa165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a1656184653264a853a8a365)) = box36653_15_gram269_run16 := by decide +kernel

private def box36653_15_gram269_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram269_run16.bind (run row36653Orientation.signs 8 0xa165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a165))).map Grid.toRows)
private def box36653_15_gram269_run24 : Option (Grid 11) := box36653_15_gram269_run24Rows.map Grid.ofRows
private theorem box36653_15_gram269_run24_eq : (box36653_15_gram269_run16.bind (run row36653Orientation.signs 8 0xa165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a165)) = box36653_15_gram269_run24 := by decide +kernel

private def box36653_15_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram269_run24.bind (run row36653Orientation.signs 8 0xa165618464a1a165618464a1a1656184))).map Grid.toRows)
private def box36653_15_gram269_run32 : Option (Grid 11) := box36653_15_gram269_run32Rows.map Grid.ofRows
private theorem box36653_15_gram269_run32_eq : (box36653_15_gram269_run24.bind (run row36653Orientation.signs 8 0xa165618464a1a165618464a1a1656184)) = box36653_15_gram269_run32 := by decide +kernel

private theorem box36653_15_gram269_run : box36653_15_gram267_right.bind (run row36653Orientation.signs 40 0xa165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a1656184653264a853a8a3656532a680a18053a8a085a365a0526132603253103210a685a285318082508150) = box36653_15_gram269_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0xa165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a1656184653264a853a8a3656532a680a18053a8a085a365a0526132603253103210a685a285318082508150 box36653_15_gram269_run0_eq (run_from_eq row36653Orientation.signs 8 24 0xa165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a1656184653264a853a8a3656532a680a18053a8a085a365a0526132 box36653_15_gram269_run8_eq (run_from_eq row36653Orientation.signs 8 16 0xa165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a1656184653264a853a8a365 box36653_15_gram269_run16_eq (run_from_eq row36653Orientation.signs 8 8 0xa165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a165 box36653_15_gram269_run24_eq (box36653_15_gram269_run32_eq))))

private def box36653_15_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram269_run32 0 0 0 5 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram269_left : Option (Grid 11) := box36653_15_gram269_leftRows.map Grid.ofRows
private theorem box36653_15_gram269_left_eq : splitChild? row36653Orientation.signs box36653_15_gram269_run32 0 0 0 5 (164259653656738) false = box36653_15_gram269_left := by decide +kernel

private def box36653_15_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram269_run32 0 0 0 5 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram269_right : Option (Grid 11) := box36653_15_gram269_rightRows.map Grid.ofRows
private theorem box36653_15_gram269_right_eq : splitChild? row36653Orientation.signs box36653_15_gram269_run32 0 0 0 5 (164259653656738) true = box36653_15_gram269_right := by decide +kernel

private def box36653_15_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram269_left.bind (run row36653Orientation.signs 8 0x10535362316261526532326163216184613264a13250815021505310))).map Grid.toRows)
private def box36653_15_gram270_run0 : Option (Grid 11) := box36653_15_gram270_run0Rows.map Grid.ofRows
private theorem box36653_15_gram270_run0_eq : (box36653_15_gram269_left.bind (run row36653Orientation.signs 8 0x10535362316261526532326163216184613264a13250815021505310)) = box36653_15_gram270_run0 := by decide +kernel

private def box36653_15_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram270_run0.bind (run row36653Orientation.signs 6 0x105353623162615265323261))).map Grid.toRows)
private def box36653_15_gram270_run8 : Option (Grid 11) := box36653_15_gram270_run8Rows.map Grid.ofRows
private theorem box36653_15_gram270_run8_eq : (box36653_15_gram270_run0.bind (run row36653Orientation.signs 6 0x105353623162615265323261)) = box36653_15_gram270_run8 := by decide +kernel

private theorem box36653_15_gram270_run : box36653_15_gram269_left.bind (run row36653Orientation.signs 14 0x10535362316261526532326163216184613264a13250815021505310) = box36653_15_gram270_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x10535362316261526532326163216184613264a13250815021505310 box36653_15_gram270_run0_eq (box36653_15_gram270_run8_eq)

def box36653_15_gram270 : Tree 11 := .close 14 0x10535362316261526532326163216184613264a13250815021505310
private theorem box36653_15_gram270_checked : box36653_15_gram270.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram269_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram270_run (by decide +kernel)

private def box36653_15_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram269_right.bind (run row36653Orientation.signs 6 0x632132106184316281502150))).map Grid.toRows)
private def box36653_15_gram271_run0 : Option (Grid 11) := box36653_15_gram271_run0Rows.map Grid.ofRows
private theorem box36653_15_gram271_run0_eq : (box36653_15_gram269_right.bind (run row36653Orientation.signs 6 0x632132106184316281502150)) = box36653_15_gram271_run0 := by decide +kernel

private theorem box36653_15_gram271_run : box36653_15_gram269_right.bind (run row36653Orientation.signs 6 0x632132106184316281502150) = box36653_15_gram271_run0 :=
  box36653_15_gram271_run0_eq

def box36653_15_gram271 : Tree 11 := .close 6 0x632132106184316281502150
private theorem box36653_15_gram271_checked : box36653_15_gram271.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram269_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram271_run (by decide +kernel)

def box36653_15_gram269 : Tree 11 := .split 40 0xa165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a165618464a1a1656184653264a853a8a3656532a680a18053a8a085a365a0526132603253103210a685a285318082508150 0 5 (164259653656738) box36653_15_gram270 box36653_15_gram271
private theorem box36653_15_gram269_checked : box36653_15_gram269.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram267_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram269_run box36653_15_gram269_left_eq box36653_15_gram269_right_eq box36653_15_gram270_checked box36653_15_gram271_checked

def box36653_15_gram267 : Tree 11 := .split 3 0x652061206083 5 8 (-127423732327198) box36653_15_gram268 box36653_15_gram269
private theorem box36653_15_gram267_checked : box36653_15_gram267.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram266_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram267_run box36653_15_gram267_left_eq box36653_15_gram267_right_eq box36653_15_gram268_checked box36653_15_gram269_checked

private theorem box36653_15_gram272_run : box36653_15_gram266_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram266_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram266_right

private def box36653_15_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram266_right 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram272_left : Option (Grid 11) := box36653_15_gram272_leftRows.map Grid.ofRows
private theorem box36653_15_gram272_left_eq : splitChild? row36653Orientation.signs box36653_15_gram266_right 0 0 5 8 (-127423732327198) false = box36653_15_gram272_left := by decide +kernel

private def box36653_15_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram266_right 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram272_right : Option (Grid 11) := box36653_15_gram272_rightRows.map Grid.ofRows
private theorem box36653_15_gram272_right_eq : splitChild? row36653Orientation.signs box36653_15_gram266_right 0 0 5 8 (-127423732327198) true = box36653_15_gram272_right := by decide +kernel

private def box36653_15_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram272_left.bind (run row36653Orientation.signs 3 0x405165a854a8))).map Grid.toRows)
private def box36653_15_gram273_run0 : Option (Grid 11) := box36653_15_gram273_run0Rows.map Grid.ofRows
private theorem box36653_15_gram273_run0_eq : (box36653_15_gram272_left.bind (run row36653Orientation.signs 3 0x405165a854a8)) = box36653_15_gram273_run0 := by decide +kernel

private theorem box36653_15_gram273_run : box36653_15_gram272_left.bind (run row36653Orientation.signs 3 0x405165a854a8) = box36653_15_gram273_run0 :=
  box36653_15_gram273_run0_eq

private def box36653_15_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram273_run0 0 0 0 5 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram273_left : Option (Grid 11) := box36653_15_gram273_leftRows.map Grid.ofRows
private theorem box36653_15_gram273_left_eq : splitChild? row36653Orientation.signs box36653_15_gram273_run0 0 0 0 5 (164259653656738) false = box36653_15_gram273_left := by decide +kernel

private def box36653_15_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram273_run0 0 0 0 5 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram273_right : Option (Grid 11) := box36653_15_gram273_rightRows.map Grid.ofRows
private theorem box36653_15_gram273_right_eq : splitChild? row36653Orientation.signs box36653_15_gram273_run0 0 0 0 5 (164259653656738) true = box36653_15_gram273_right := by decide +kernel

private def box36653_15_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram273_left.bind (run row36653Orientation.signs 8 0x60212160612060a46184a083605264a0a6806580a360a685a085a083a05260526580a386a685a28565826052825081502150))).map Grid.toRows)
private def box36653_15_gram274_run0 : Option (Grid 11) := box36653_15_gram274_run0Rows.map Grid.ofRows
private theorem box36653_15_gram274_run0_eq : (box36653_15_gram273_left.bind (run row36653Orientation.signs 8 0x60212160612060a46184a083605264a0a6806580a360a685a085a083a05260526580a386a685a28565826052825081502150)) = box36653_15_gram274_run0 := by decide +kernel

private def box36653_15_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram274_run0.bind (run row36653Orientation.signs 8 0x60212160612060a46184a083605264a0a6806580a360a685a085a083a05260526580))).map Grid.toRows)
private def box36653_15_gram274_run8 : Option (Grid 11) := box36653_15_gram274_run8Rows.map Grid.ofRows
private theorem box36653_15_gram274_run8_eq : (box36653_15_gram274_run0.bind (run row36653Orientation.signs 8 0x60212160612060a46184a083605264a0a6806580a360a685a085a083a05260526580)) = box36653_15_gram274_run8 := by decide +kernel

private def box36653_15_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram274_run8.bind (run row36653Orientation.signs 8 0x60212160612060a46184a083605264a0a680))).map Grid.toRows)
private def box36653_15_gram274_run16 : Option (Grid 11) := box36653_15_gram274_run16Rows.map Grid.ofRows
private theorem box36653_15_gram274_run16_eq : (box36653_15_gram274_run8.bind (run row36653Orientation.signs 8 0x60212160612060a46184a083605264a0a680)) = box36653_15_gram274_run16 := by decide +kernel

private def box36653_15_gram274_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram274_run16.bind (run row36653Orientation.signs 1 0x6021))).map Grid.toRows)
private def box36653_15_gram274_run24 : Option (Grid 11) := box36653_15_gram274_run24Rows.map Grid.ofRows
private theorem box36653_15_gram274_run24_eq : (box36653_15_gram274_run16.bind (run row36653Orientation.signs 1 0x6021)) = box36653_15_gram274_run24 := by decide +kernel

private theorem box36653_15_gram274_run : box36653_15_gram273_left.bind (run row36653Orientation.signs 25 0x60212160612060a46184a083605264a0a6806580a360a685a085a083a05260526580a386a685a28565826052825081502150) = box36653_15_gram274_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x60212160612060a46184a083605264a0a6806580a360a685a085a083a05260526580a386a685a28565826052825081502150 box36653_15_gram274_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x60212160612060a46184a083605264a0a6806580a360a685a085a083a05260526580 box36653_15_gram274_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x60212160612060a46184a083605264a0a680 box36653_15_gram274_run16_eq (box36653_15_gram274_run24_eq)))

def box36653_15_gram274 : Tree 11 := .close 25 0x60212160612060a46184a083605264a0a6806580a360a685a085a083a05260526580a386a685a28565826052825081502150
private theorem box36653_15_gram274_checked : box36653_15_gram274.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram273_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram274_run (by decide +kernel)

private def box36653_15_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram273_right.bind (run row36653Orientation.signs 8 0x6184612064a8a68560524051652060526520605281502150))).map Grid.toRows)
private def box36653_15_gram275_run0 : Option (Grid 11) := box36653_15_gram275_run0Rows.map Grid.ofRows
private theorem box36653_15_gram275_run0_eq : (box36653_15_gram273_right.bind (run row36653Orientation.signs 8 0x6184612064a8a68560524051652060526520605281502150)) = box36653_15_gram275_run0 := by decide +kernel

private def box36653_15_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram275_run0.bind (run row36653Orientation.signs 4 0x6184612064a8a685))).map Grid.toRows)
private def box36653_15_gram275_run8 : Option (Grid 11) := box36653_15_gram275_run8Rows.map Grid.ofRows
private theorem box36653_15_gram275_run8_eq : (box36653_15_gram275_run0.bind (run row36653Orientation.signs 4 0x6184612064a8a685)) = box36653_15_gram275_run8 := by decide +kernel

private theorem box36653_15_gram275_run : box36653_15_gram273_right.bind (run row36653Orientation.signs 12 0x6184612064a8a68560524051652060526520605281502150) = box36653_15_gram275_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x6184612064a8a68560524051652060526520605281502150 box36653_15_gram275_run0_eq (box36653_15_gram275_run8_eq)

private def box36653_15_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram275_run8 0 0 0 8 (41473249224938) false).map Grid.toRows)
private def box36653_15_gram275_left : Option (Grid 11) := box36653_15_gram275_leftRows.map Grid.ofRows
private theorem box36653_15_gram275_left_eq : splitChild? row36653Orientation.signs box36653_15_gram275_run8 0 0 0 8 (41473249224938) false = box36653_15_gram275_left := by decide +kernel

private def box36653_15_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram275_run8 0 0 0 8 (41473249224938) true).map Grid.toRows)
private def box36653_15_gram275_right : Option (Grid 11) := box36653_15_gram275_rightRows.map Grid.ofRows
private theorem box36653_15_gram275_right_eq : splitChild? row36653Orientation.signs box36653_15_gram275_run8 0 0 0 8 (41473249224938) true = box36653_15_gram275_right := by decide +kernel

private def box36653_15_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram275_left.bind (run row36653Orientation.signs 8 0x50616021618081606520218661846052613260816431658043803210618465826132405154803280318082508150))).map Grid.toRows)
private def box36653_15_gram276_run0 : Option (Grid 11) := box36653_15_gram276_run0Rows.map Grid.ofRows
private theorem box36653_15_gram276_run0_eq : (box36653_15_gram275_left.bind (run row36653Orientation.signs 8 0x50616021618081606520218661846052613260816431658043803210618465826132405154803280318082508150)) = box36653_15_gram276_run0 := by decide +kernel

private def box36653_15_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram276_run0.bind (run row36653Orientation.signs 8 0x506160216180816065202186618460526132608164316580438032106184))).map Grid.toRows)
private def box36653_15_gram276_run8 : Option (Grid 11) := box36653_15_gram276_run8Rows.map Grid.ofRows
private theorem box36653_15_gram276_run8_eq : (box36653_15_gram276_run0.bind (run row36653Orientation.signs 8 0x506160216180816065202186618460526132608164316580438032106184)) = box36653_15_gram276_run8 := by decide +kernel

private def box36653_15_gram276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram276_run8.bind (run row36653Orientation.signs 7 0x5061602161808160652021866184))).map Grid.toRows)
private def box36653_15_gram276_run16 : Option (Grid 11) := box36653_15_gram276_run16Rows.map Grid.ofRows
private theorem box36653_15_gram276_run16_eq : (box36653_15_gram276_run8.bind (run row36653Orientation.signs 7 0x5061602161808160652021866184)) = box36653_15_gram276_run16 := by decide +kernel

private theorem box36653_15_gram276_run : box36653_15_gram275_left.bind (run row36653Orientation.signs 23 0x50616021618081606520218661846052613260816431658043803210618465826132405154803280318082508150) = box36653_15_gram276_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x50616021618081606520218661846052613260816431658043803210618465826132405154803280318082508150 box36653_15_gram276_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x506160216180816065202186618460526132608164316580438032106184 box36653_15_gram276_run8_eq (box36653_15_gram276_run16_eq))

def box36653_15_gram276 : Tree 11 := .close 23 0x50616021618081606520218661846052613260816431658043803210618465826132405154803280318082508150
private theorem box36653_15_gram276_checked : box36653_15_gram276.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram275_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram276_run (by decide +kernel)

private def box36653_15_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram275_right.bind (run row36653Orientation.signs 8 0x8032826181606184613260326081326164313210618461326431438032806180318082508150))).map Grid.toRows)
private def box36653_15_gram277_run0 : Option (Grid 11) := box36653_15_gram277_run0Rows.map Grid.ofRows
private theorem box36653_15_gram277_run0_eq : (box36653_15_gram275_right.bind (run row36653Orientation.signs 8 0x8032826181606184613260326081326164313210618461326431438032806180318082508150)) = box36653_15_gram277_run0 := by decide +kernel

private def box36653_15_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram277_run0.bind (run row36653Orientation.signs 8 0x80328261816061846132603260813261643132106184))).map Grid.toRows)
private def box36653_15_gram277_run8 : Option (Grid 11) := box36653_15_gram277_run8Rows.map Grid.ofRows
private theorem box36653_15_gram277_run8_eq : (box36653_15_gram277_run0.bind (run row36653Orientation.signs 8 0x80328261816061846132603260813261643132106184)) = box36653_15_gram277_run8 := by decide +kernel

private def box36653_15_gram277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram277_run8.bind (run row36653Orientation.signs 3 0x803282618160))).map Grid.toRows)
private def box36653_15_gram277_run16 : Option (Grid 11) := box36653_15_gram277_run16Rows.map Grid.ofRows
private theorem box36653_15_gram277_run16_eq : (box36653_15_gram277_run8.bind (run row36653Orientation.signs 3 0x803282618160)) = box36653_15_gram277_run16 := by decide +kernel

private theorem box36653_15_gram277_run : box36653_15_gram275_right.bind (run row36653Orientation.signs 19 0x8032826181606184613260326081326164313210618461326431438032806180318082508150) = box36653_15_gram277_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x8032826181606184613260326081326164313210618461326431438032806180318082508150 box36653_15_gram277_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x80328261816061846132603260813261643132106184 box36653_15_gram277_run8_eq (box36653_15_gram277_run16_eq))

def box36653_15_gram277 : Tree 11 := .close 19 0x8032826181606184613260326081326164313210618461326431438032806180318082508150
private theorem box36653_15_gram277_checked : box36653_15_gram277.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram275_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram277_run (by decide +kernel)

def box36653_15_gram275 : Tree 11 := .split 12 0x6184612064a8a68560524051652060526520605281502150 0 8 (41473249224938) box36653_15_gram276 box36653_15_gram277
private theorem box36653_15_gram275_checked : box36653_15_gram275.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram273_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram275_run box36653_15_gram275_left_eq box36653_15_gram275_right_eq box36653_15_gram276_checked box36653_15_gram277_checked

def box36653_15_gram273 : Tree 11 := .split 3 0x405165a854a8 0 5 (164259653656738) box36653_15_gram274 box36653_15_gram275
private theorem box36653_15_gram273_checked : box36653_15_gram273.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram272_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram273_run box36653_15_gram273_left_eq box36653_15_gram273_right_eq box36653_15_gram274_checked box36653_15_gram275_checked

private def box36653_15_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram272_right.bind (run row36653Orientation.signs 3 0xa052a2858250))).map Grid.toRows)
private def box36653_15_gram278_run0 : Option (Grid 11) := box36653_15_gram278_run0Rows.map Grid.ofRows
private theorem box36653_15_gram278_run0_eq : (box36653_15_gram272_right.bind (run row36653Orientation.signs 3 0xa052a2858250)) = box36653_15_gram278_run0 := by decide +kernel

private theorem box36653_15_gram278_run : box36653_15_gram272_right.bind (run row36653Orientation.signs 3 0xa052a2858250) = box36653_15_gram278_run0 :=
  box36653_15_gram278_run0_eq

private def box36653_15_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram278_run0 0 0 0 5 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram278_left : Option (Grid 11) := box36653_15_gram278_leftRows.map Grid.ofRows
private theorem box36653_15_gram278_left_eq : splitChild? row36653Orientation.signs box36653_15_gram278_run0 0 0 0 5 (164259653656738) false = box36653_15_gram278_left := by decide +kernel

private def box36653_15_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram278_run0 0 0 0 5 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram278_right : Option (Grid 11) := box36653_15_gram278_rightRows.map Grid.ofRows
private theorem box36653_15_gram278_right_eq : splitChild? row36653Orientation.signs box36653_15_gram278_run0 0 0 0 5 (164259653656738) true = box36653_15_gram278_right := by decide +kernel

private def box36653_15_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram278_left.bind (run row36653Orientation.signs 8 0x618464538162653261323250315053a8a3656184a6805380438061205310321064a853a8a386a685a08565826032408132803180825081502150))).map Grid.toRows)
private def box36653_15_gram279_run0 : Option (Grid 11) := box36653_15_gram279_run0Rows.map Grid.ofRows
private theorem box36653_15_gram279_run0_eq : (box36653_15_gram278_left.bind (run row36653Orientation.signs 8 0x618464538162653261323250315053a8a3656184a6805380438061205310321064a853a8a386a685a08565826032408132803180825081502150)) = box36653_15_gram279_run0 := by decide +kernel

private def box36653_15_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram279_run0.bind (run row36653Orientation.signs 8 0x618464538162653261323250315053a8a3656184a6805380438061205310321064a853a8a386a685a085))).map Grid.toRows)
private def box36653_15_gram279_run8 : Option (Grid 11) := box36653_15_gram279_run8Rows.map Grid.ofRows
private theorem box36653_15_gram279_run8_eq : (box36653_15_gram279_run0.bind (run row36653Orientation.signs 8 0x618464538162653261323250315053a8a3656184a6805380438061205310321064a853a8a386a685a085)) = box36653_15_gram279_run8 := by decide +kernel

private def box36653_15_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram279_run8.bind (run row36653Orientation.signs 8 0x618464538162653261323250315053a8a3656184a68053804380))).map Grid.toRows)
private def box36653_15_gram279_run16 : Option (Grid 11) := box36653_15_gram279_run16Rows.map Grid.ofRows
private theorem box36653_15_gram279_run16_eq : (box36653_15_gram279_run8.bind (run row36653Orientation.signs 8 0x618464538162653261323250315053a8a3656184a68053804380)) = box36653_15_gram279_run16 := by decide +kernel

private def box36653_15_gram279_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram279_run16.bind (run row36653Orientation.signs 5 0x61846453816265326132))).map Grid.toRows)
private def box36653_15_gram279_run24 : Option (Grid 11) := box36653_15_gram279_run24Rows.map Grid.ofRows
private theorem box36653_15_gram279_run24_eq : (box36653_15_gram279_run16.bind (run row36653Orientation.signs 5 0x61846453816265326132)) = box36653_15_gram279_run24 := by decide +kernel

private theorem box36653_15_gram279_run : box36653_15_gram278_left.bind (run row36653Orientation.signs 29 0x618464538162653261323250315053a8a3656184a6805380438061205310321064a853a8a386a685a08565826032408132803180825081502150) = box36653_15_gram279_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x618464538162653261323250315053a8a3656184a6805380438061205310321064a853a8a386a685a08565826032408132803180825081502150 box36653_15_gram279_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x618464538162653261323250315053a8a3656184a6805380438061205310321064a853a8a386a685a085 box36653_15_gram279_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x618464538162653261323250315053a8a3656184a68053804380 box36653_15_gram279_run16_eq (box36653_15_gram279_run24_eq)))

def box36653_15_gram279 : Tree 11 := .close 29 0x618464538162653261323250315053a8a3656184a6805380438061205310321064a853a8a386a685a08565826032408132803180825081502150
private theorem box36653_15_gram279_checked : box36653_15_gram279.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram278_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram279_run (by decide +kernel)

private def box36653_15_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram278_right.bind (run row36653Orientation.signs 8 0x4321438031804210321043a642a640a642862186a685608581656184a0838162316265326132408164a08130321053a8a685a385a365a08331626532405153a8a365618461a2615260325380a1805310321064a8a685a285a08565823180825081502150))).map Grid.toRows)
private def box36653_15_gram280_run0 : Option (Grid 11) := box36653_15_gram280_run0Rows.map Grid.ofRows
private theorem box36653_15_gram280_run0_eq : (box36653_15_gram278_right.bind (run row36653Orientation.signs 8 0x4321438031804210321043a642a640a642862186a685608581656184a0838162316265326132408164a08130321053a8a685a385a365a08331626532405153a8a365618461a2615260325380a1805310321064a8a685a285a08565823180825081502150)) = box36653_15_gram280_run0 := by decide +kernel

private def box36653_15_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram280_run0.bind (run row36653Orientation.signs 8 0x4321438031804210321043a642a640a642862186a685608581656184a0838162316265326132408164a08130321053a8a685a385a365a08331626532405153a8a365618461a2615260325380a1805310321064a8))).map Grid.toRows)
private def box36653_15_gram280_run8 : Option (Grid 11) := box36653_15_gram280_run8Rows.map Grid.ofRows
private theorem box36653_15_gram280_run8_eq : (box36653_15_gram280_run0.bind (run row36653Orientation.signs 8 0x4321438031804210321043a642a640a642862186a685608581656184a0838162316265326132408164a08130321053a8a685a385a365a08331626532405153a8a365618461a2615260325380a1805310321064a8)) = box36653_15_gram280_run8 := by decide +kernel

private def box36653_15_gram280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram280_run8.bind (run row36653Orientation.signs 8 0x4321438031804210321043a642a640a642862186a685608581656184a0838162316265326132408164a08130321053a8a685a385a365a08331626532405153a8a3656184))).map Grid.toRows)
private def box36653_15_gram280_run16 : Option (Grid 11) := box36653_15_gram280_run16Rows.map Grid.ofRows
private theorem box36653_15_gram280_run16_eq : (box36653_15_gram280_run8.bind (run row36653Orientation.signs 8 0x4321438031804210321043a642a640a642862186a685608581656184a0838162316265326132408164a08130321053a8a685a385a365a08331626532405153a8a3656184)) = box36653_15_gram280_run16 := by decide +kernel

private def box36653_15_gram280_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram280_run16.bind (run row36653Orientation.signs 8 0x4321438031804210321043a642a640a642862186a685608581656184a0838162316265326132408164a08130321053a8a685a385))).map Grid.toRows)
private def box36653_15_gram280_run24 : Option (Grid 11) := box36653_15_gram280_run24Rows.map Grid.ofRows
private theorem box36653_15_gram280_run24_eq : (box36653_15_gram280_run16.bind (run row36653Orientation.signs 8 0x4321438031804210321043a642a640a642862186a685608581656184a0838162316265326132408164a08130321053a8a685a385)) = box36653_15_gram280_run24 := by decide +kernel

private def box36653_15_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram280_run24.bind (run row36653Orientation.signs 8 0x4321438031804210321043a642a640a642862186a685608581656184a083816231626532))).map Grid.toRows)
private def box36653_15_gram280_run32 : Option (Grid 11) := box36653_15_gram280_run32Rows.map Grid.ofRows
private theorem box36653_15_gram280_run32_eq : (box36653_15_gram280_run24.bind (run row36653Orientation.signs 8 0x4321438031804210321043a642a640a642862186a685608581656184a083816231626532)) = box36653_15_gram280_run32 := by decide +kernel

private def box36653_15_gram280_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram280_run32.bind (run row36653Orientation.signs 8 0x4321438031804210321043a642a640a642862186))).map Grid.toRows)
private def box36653_15_gram280_run40 : Option (Grid 11) := box36653_15_gram280_run40Rows.map Grid.ofRows
private theorem box36653_15_gram280_run40_eq : (box36653_15_gram280_run32.bind (run row36653Orientation.signs 8 0x4321438031804210321043a642a640a642862186)) = box36653_15_gram280_run40 := by decide +kernel

private def box36653_15_gram280_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram280_run40.bind (run row36653Orientation.signs 2 0x43214380))).map Grid.toRows)
private def box36653_15_gram280_run48 : Option (Grid 11) := box36653_15_gram280_run48Rows.map Grid.ofRows
private theorem box36653_15_gram280_run48_eq : (box36653_15_gram280_run40.bind (run row36653Orientation.signs 2 0x43214380)) = box36653_15_gram280_run48 := by decide +kernel

private theorem box36653_15_gram280_run : box36653_15_gram278_right.bind (run row36653Orientation.signs 50 0x4321438031804210321043a642a640a642862186a685608581656184a0838162316265326132408164a08130321053a8a685a385a365a08331626532405153a8a365618461a2615260325380a1805310321064a8a685a285a08565823180825081502150) = box36653_15_gram280_run48 :=
  run_from_eq row36653Orientation.signs 8 42 0x4321438031804210321043a642a640a642862186a685608581656184a0838162316265326132408164a08130321053a8a685a385a365a08331626532405153a8a365618461a2615260325380a1805310321064a8a685a285a08565823180825081502150 box36653_15_gram280_run0_eq (run_from_eq row36653Orientation.signs 8 34 0x4321438031804210321043a642a640a642862186a685608581656184a0838162316265326132408164a08130321053a8a685a385a365a08331626532405153a8a365618461a2615260325380a1805310321064a8 box36653_15_gram280_run8_eq (run_from_eq row36653Orientation.signs 8 26 0x4321438031804210321043a642a640a642862186a685608581656184a0838162316265326132408164a08130321053a8a685a385a365a08331626532405153a8a3656184 box36653_15_gram280_run16_eq (run_from_eq row36653Orientation.signs 8 18 0x4321438031804210321043a642a640a642862186a685608581656184a0838162316265326132408164a08130321053a8a685a385 box36653_15_gram280_run24_eq (run_from_eq row36653Orientation.signs 8 10 0x4321438031804210321043a642a640a642862186a685608581656184a083816231626532 box36653_15_gram280_run32_eq (run_from_eq row36653Orientation.signs 8 2 0x4321438031804210321043a642a640a642862186 box36653_15_gram280_run40_eq (box36653_15_gram280_run48_eq))))))

def box36653_15_gram280 : Tree 11 := .close 50 0x4321438031804210321043a642a640a642862186a685608581656184a0838162316265326132408164a08130321053a8a685a385a365a08331626532405153a8a365618461a2615260325380a1805310321064a8a685a285a08565823180825081502150
private theorem box36653_15_gram280_checked : box36653_15_gram280.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram278_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram280_run (by decide +kernel)

def box36653_15_gram278 : Tree 11 := .split 3 0xa052a2858250 0 5 (164259653656738) box36653_15_gram279 box36653_15_gram280
private theorem box36653_15_gram278_checked : box36653_15_gram278.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram272_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram278_run box36653_15_gram278_left_eq box36653_15_gram278_right_eq box36653_15_gram279_checked box36653_15_gram280_checked

def box36653_15_gram272 : Tree 11 := .split 0 0x0 5 8 (-127423732327198) box36653_15_gram273 box36653_15_gram278
private theorem box36653_15_gram272_checked : box36653_15_gram272.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram266_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram272_run box36653_15_gram272_left_eq box36653_15_gram272_right_eq box36653_15_gram273_checked box36653_15_gram278_checked

def box36653_15_gram266 : Tree 11 := .split 1 0x2150 0 8 (29194608781758) box36653_15_gram267 box36653_15_gram272
private theorem box36653_15_gram266_checked : box36653_15_gram266.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram265_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram266_run box36653_15_gram266_left_eq box36653_15_gram266_right_eq box36653_15_gram267_checked box36653_15_gram272_checked

private theorem box36653_15_gram281_run : box36653_15_gram265_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram265_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram265_right

private def box36653_15_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram265_right 0 0 0 8 (29194608781758) false).map Grid.toRows)
private def box36653_15_gram281_left : Option (Grid 11) := box36653_15_gram281_leftRows.map Grid.ofRows
private theorem box36653_15_gram281_left_eq : splitChild? row36653Orientation.signs box36653_15_gram265_right 0 0 0 8 (29194608781758) false = box36653_15_gram281_left := by decide +kernel

private def box36653_15_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram265_right 0 0 0 8 (29194608781758) true).map Grid.toRows)
private def box36653_15_gram281_right : Option (Grid 11) := box36653_15_gram281_rightRows.map Grid.ofRows
private theorem box36653_15_gram281_right_eq : splitChild? row36653Orientation.signs box36653_15_gram265_right 0 0 0 8 (29194608781758) true = box36653_15_gram281_right := by decide +kernel

private def box36653_15_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram281_left.bind (run row36653Orientation.signs 7 0x6052652060526520605265206083))).map Grid.toRows)
private def box36653_15_gram282_run0 : Option (Grid 11) := box36653_15_gram282_run0Rows.map Grid.ofRows
private theorem box36653_15_gram282_run0_eq : (box36653_15_gram281_left.bind (run row36653Orientation.signs 7 0x6052652060526520605265206083)) = box36653_15_gram282_run0 := by decide +kernel

private theorem box36653_15_gram282_run : box36653_15_gram281_left.bind (run row36653Orientation.signs 7 0x6052652060526520605265206083) = box36653_15_gram282_run0 :=
  box36653_15_gram282_run0_eq

private def box36653_15_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram282_run0 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram282_left : Option (Grid 11) := box36653_15_gram282_leftRows.map Grid.ofRows
private theorem box36653_15_gram282_left_eq : splitChild? row36653Orientation.signs box36653_15_gram282_run0 0 0 5 8 (-127423732327198) false = box36653_15_gram282_left := by decide +kernel

private def box36653_15_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram282_run0 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram282_right : Option (Grid 11) := box36653_15_gram282_rightRows.map Grid.ofRows
private theorem box36653_15_gram282_right_eq : splitChild? row36653Orientation.signs box36653_15_gram282_run0 0 0 5 8 (-127423732327198) true = box36653_15_gram282_right := by decide +kernel

private def box36653_15_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram282_left.bind (run row36653Orientation.signs 8 0x5420541054a642a64286408660524051a68064806450652054104086a085a0626052405165a864a8a685a285))).map Grid.toRows)
private def box36653_15_gram283_run0 : Option (Grid 11) := box36653_15_gram283_run0Rows.map Grid.ofRows
private theorem box36653_15_gram283_run0_eq : (box36653_15_gram282_left.bind (run row36653Orientation.signs 8 0x5420541054a642a64286408660524051a68064806450652054104086a085a0626052405165a864a8a685a285)) = box36653_15_gram283_run0 := by decide +kernel

private def box36653_15_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram283_run0.bind (run row36653Orientation.signs 8 0x5420541054a642a64286408660524051a68064806450652054104086))).map Grid.toRows)
private def box36653_15_gram283_run8 : Option (Grid 11) := box36653_15_gram283_run8Rows.map Grid.ofRows
private theorem box36653_15_gram283_run8_eq : (box36653_15_gram283_run0.bind (run row36653Orientation.signs 8 0x5420541054a642a64286408660524051a68064806450652054104086)) = box36653_15_gram283_run8 := by decide +kernel

private def box36653_15_gram283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram283_run8.bind (run row36653Orientation.signs 6 0x5420541054a642a642864086))).map Grid.toRows)
private def box36653_15_gram283_run16 : Option (Grid 11) := box36653_15_gram283_run16Rows.map Grid.ofRows
private theorem box36653_15_gram283_run16_eq : (box36653_15_gram283_run8.bind (run row36653Orientation.signs 6 0x5420541054a642a642864086)) = box36653_15_gram283_run16 := by decide +kernel

private theorem box36653_15_gram283_run : box36653_15_gram282_left.bind (run row36653Orientation.signs 22 0x5420541054a642a64286408660524051a68064806450652054104086a085a0626052405165a864a8a685a285) = box36653_15_gram283_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x5420541054a642a64286408660524051a68064806450652054104086a085a0626052405165a864a8a685a285 box36653_15_gram283_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x5420541054a642a64286408660524051a68064806450652054104086 box36653_15_gram283_run8_eq (box36653_15_gram283_run16_eq))

def box36653_15_gram283 : Tree 11 := .close 22 0x5420541054a642a64286408660524051a68064806450652054104086a085a0626052405165a864a8a685a285
private theorem box36653_15_gram283_checked : box36653_15_gram283.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram282_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram283_run (by decide +kernel)

private def box36653_15_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram282_right.bind (run row36653Orientation.signs 8 0x64a0405154a1a680a180a085a062a685a28531808150))).map Grid.toRows)
private def box36653_15_gram284_run0 : Option (Grid 11) := box36653_15_gram284_run0Rows.map Grid.ofRows
private theorem box36653_15_gram284_run0_eq : (box36653_15_gram282_right.bind (run row36653Orientation.signs 8 0x64a0405154a1a680a180a085a062a685a28531808150)) = box36653_15_gram284_run0 := by decide +kernel

private def box36653_15_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram284_run0.bind (run row36653Orientation.signs 3 0x64a0405154a1))).map Grid.toRows)
private def box36653_15_gram284_run8 : Option (Grid 11) := box36653_15_gram284_run8Rows.map Grid.ofRows
private theorem box36653_15_gram284_run8_eq : (box36653_15_gram284_run0.bind (run row36653Orientation.signs 3 0x64a0405154a1)) = box36653_15_gram284_run8 := by decide +kernel

private theorem box36653_15_gram284_run : box36653_15_gram282_right.bind (run row36653Orientation.signs 11 0x64a0405154a1a680a180a085a062a685a28531808150) = box36653_15_gram284_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x64a0405154a1a680a180a085a062a685a28531808150 box36653_15_gram284_run0_eq (box36653_15_gram284_run8_eq)

private def box36653_15_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram284_run8 0 0 0 5 (188816934543098) false).map Grid.toRows)
private def box36653_15_gram284_left : Option (Grid 11) := box36653_15_gram284_leftRows.map Grid.ofRows
private theorem box36653_15_gram284_left_eq : splitChild? row36653Orientation.signs box36653_15_gram284_run8 0 0 0 5 (188816934543098) false = box36653_15_gram284_left := by decide +kernel

private def box36653_15_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram284_run8 0 0 0 5 (188816934543098) true).map Grid.toRows)
private def box36653_15_gram284_right : Option (Grid 11) := box36653_15_gram284_rightRows.map Grid.ofRows
private theorem box36653_15_gram284_right_eq : splitChild? row36653Orientation.signs box36653_15_gram284_run8 0 0 0 5 (188816934543098) true = box36653_15_gram284_right := by decide +kernel

private def box36653_15_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram284_left.bind (run row36653Orientation.signs 8 0x612021a6a285a165618481626052653261328261605164a0a68065206120321053a8a085a365618460524081318082508150215065205310))).map Grid.toRows)
private def box36653_15_gram285_run0 : Option (Grid 11) := box36653_15_gram285_run0Rows.map Grid.ofRows
private theorem box36653_15_gram285_run0_eq : (box36653_15_gram284_left.bind (run row36653Orientation.signs 8 0x612021a6a285a165618481626052653261328261605164a0a68065206120321053a8a085a365618460524081318082508150215065205310)) = box36653_15_gram285_run0 := by decide +kernel

private def box36653_15_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram285_run0.bind (run row36653Orientation.signs 8 0x612021a6a285a165618481626052653261328261605164a0a68065206120321053a8a085a3656184))).map Grid.toRows)
private def box36653_15_gram285_run8 : Option (Grid 11) := box36653_15_gram285_run8Rows.map Grid.ofRows
private theorem box36653_15_gram285_run8_eq : (box36653_15_gram285_run0.bind (run row36653Orientation.signs 8 0x612021a6a285a165618481626052653261328261605164a0a68065206120321053a8a085a3656184)) = box36653_15_gram285_run8 := by decide +kernel

private def box36653_15_gram285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram285_run8.bind (run row36653Orientation.signs 8 0x612021a6a285a165618481626052653261328261605164a0))).map Grid.toRows)
private def box36653_15_gram285_run16 : Option (Grid 11) := box36653_15_gram285_run16Rows.map Grid.ofRows
private theorem box36653_15_gram285_run16_eq : (box36653_15_gram285_run8.bind (run row36653Orientation.signs 8 0x612021a6a285a165618481626052653261328261605164a0)) = box36653_15_gram285_run16 := by decide +kernel

private def box36653_15_gram285_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram285_run16.bind (run row36653Orientation.signs 4 0x612021a6a285a165))).map Grid.toRows)
private def box36653_15_gram285_run24 : Option (Grid 11) := box36653_15_gram285_run24Rows.map Grid.ofRows
private theorem box36653_15_gram285_run24_eq : (box36653_15_gram285_run16.bind (run row36653Orientation.signs 4 0x612021a6a285a165)) = box36653_15_gram285_run24 := by decide +kernel

private theorem box36653_15_gram285_run : box36653_15_gram284_left.bind (run row36653Orientation.signs 28 0x612021a6a285a165618481626052653261328261605164a0a68065206120321053a8a085a365618460524081318082508150215065205310) = box36653_15_gram285_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x612021a6a285a165618481626052653261328261605164a0a68065206120321053a8a085a365618460524081318082508150215065205310 box36653_15_gram285_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x612021a6a285a165618481626052653261328261605164a0a68065206120321053a8a085a3656184 box36653_15_gram285_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x612021a6a285a165618481626052653261328261605164a0 box36653_15_gram285_run16_eq (box36653_15_gram285_run24_eq)))

def box36653_15_gram285 : Tree 11 := .close 28 0x612021a6a285a165618481626052653261328261605164a0a68065206120321053a8a085a365618460524081318082508150215065205310
private theorem box36653_15_gram285_checked : box36653_15_gram285.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram284_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram285_run (by decide +kernel)

private def box36653_15_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram284_right.bind (run row36653Orientation.signs 8 0x63213180321021a6a285a1656184816231626132826164a065206120618460523280a1808250815021506520))).map Grid.toRows)
private def box36653_15_gram286_run0 : Option (Grid 11) := box36653_15_gram286_run0Rows.map Grid.ofRows
private theorem box36653_15_gram286_run0_eq : (box36653_15_gram284_right.bind (run row36653Orientation.signs 8 0x63213180321021a6a285a1656184816231626132826164a065206120618460523280a1808250815021506520)) = box36653_15_gram286_run0 := by decide +kernel

private def box36653_15_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram286_run0.bind (run row36653Orientation.signs 8 0x63213180321021a6a285a1656184816231626132826164a065206120))).map Grid.toRows)
private def box36653_15_gram286_run8 : Option (Grid 11) := box36653_15_gram286_run8Rows.map Grid.ofRows
private theorem box36653_15_gram286_run8_eq : (box36653_15_gram286_run0.bind (run row36653Orientation.signs 8 0x63213180321021a6a285a1656184816231626132826164a065206120)) = box36653_15_gram286_run8 := by decide +kernel

private def box36653_15_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram286_run8.bind (run row36653Orientation.signs 6 0x63213180321021a6a285a165))).map Grid.toRows)
private def box36653_15_gram286_run16 : Option (Grid 11) := box36653_15_gram286_run16Rows.map Grid.ofRows
private theorem box36653_15_gram286_run16_eq : (box36653_15_gram286_run8.bind (run row36653Orientation.signs 6 0x63213180321021a6a285a165)) = box36653_15_gram286_run16 := by decide +kernel

private theorem box36653_15_gram286_run : box36653_15_gram284_right.bind (run row36653Orientation.signs 22 0x63213180321021a6a285a1656184816231626132826164a065206120618460523280a1808250815021506520) = box36653_15_gram286_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x63213180321021a6a285a1656184816231626132826164a065206120618460523280a1808250815021506520 box36653_15_gram286_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x63213180321021a6a285a1656184816231626132826164a065206120 box36653_15_gram286_run8_eq (box36653_15_gram286_run16_eq))

def box36653_15_gram286 : Tree 11 := .close 22 0x63213180321021a6a285a1656184816231626132826164a065206120618460523280a1808250815021506520
private theorem box36653_15_gram286_checked : box36653_15_gram286.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram284_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram286_run (by decide +kernel)

def box36653_15_gram284 : Tree 11 := .split 11 0x64a0405154a1a680a180a085a062a685a28531808150 0 5 (188816934543098) box36653_15_gram285 box36653_15_gram286
private theorem box36653_15_gram284_checked : box36653_15_gram284.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram282_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram284_run box36653_15_gram284_left_eq box36653_15_gram284_right_eq box36653_15_gram285_checked box36653_15_gram286_checked

def box36653_15_gram282 : Tree 11 := .split 7 0x6052652060526520605265206083 5 8 (-127423732327198) box36653_15_gram283 box36653_15_gram284
private theorem box36653_15_gram282_checked : box36653_15_gram282.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram281_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram282_run box36653_15_gram282_left_eq box36653_15_gram282_right_eq box36653_15_gram283_checked box36653_15_gram284_checked

private theorem box36653_15_gram287_run : box36653_15_gram281_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram281_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram281_right

private def box36653_15_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram281_right 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram287_left : Option (Grid 11) := box36653_15_gram287_leftRows.map Grid.ofRows
private theorem box36653_15_gram287_left_eq : splitChild? row36653Orientation.signs box36653_15_gram281_right 0 0 5 8 (-127423732327198) false = box36653_15_gram287_left := by decide +kernel

private def box36653_15_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram281_right 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram287_right : Option (Grid 11) := box36653_15_gram287_rightRows.map Grid.ofRows
private theorem box36653_15_gram287_right_eq : splitChild? row36653Orientation.signs box36653_15_gram281_right 0 0 5 8 (-127423732327198) true = box36653_15_gram287_right := by decide +kernel

private def box36653_15_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram287_left.bind (run row36653Orientation.signs 1 0x65a8))).map Grid.toRows)
private def box36653_15_gram288_run0 : Option (Grid 11) := box36653_15_gram288_run0Rows.map Grid.ofRows
private theorem box36653_15_gram288_run0_eq : (box36653_15_gram287_left.bind (run row36653Orientation.signs 1 0x65a8)) = box36653_15_gram288_run0 := by decide +kernel

private theorem box36653_15_gram288_run : box36653_15_gram287_left.bind (run row36653Orientation.signs 1 0x65a8) = box36653_15_gram288_run0 :=
  box36653_15_gram288_run0_eq

private def box36653_15_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram288_run0 0 0 0 5 (188816934543098) false).map Grid.toRows)
private def box36653_15_gram288_left : Option (Grid 11) := box36653_15_gram288_leftRows.map Grid.ofRows
private theorem box36653_15_gram288_left_eq : splitChild? row36653Orientation.signs box36653_15_gram288_run0 0 0 0 5 (188816934543098) false = box36653_15_gram288_left := by decide +kernel

private def box36653_15_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram288_run0 0 0 0 5 (188816934543098) true).map Grid.toRows)
private def box36653_15_gram288_right : Option (Grid 11) := box36653_15_gram288_rightRows.map Grid.ofRows
private theorem box36653_15_gram288_right_eq : splitChild? row36653Orientation.signs box36653_15_gram288_run0 0 0 0 5 (188816934543098) true = box36653_15_gram288_right := by decide +kernel

private def box36653_15_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram288_left.bind (run row36653Orientation.signs 8 0x6052405154806520612060524051548040512150))).map Grid.toRows)
private def box36653_15_gram289_run0 : Option (Grid 11) := box36653_15_gram289_run0Rows.map Grid.ofRows
private theorem box36653_15_gram289_run0_eq : (box36653_15_gram288_left.bind (run row36653Orientation.signs 8 0x6052405154806520612060524051548040512150)) = box36653_15_gram289_run0 := by decide +kernel

private def box36653_15_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram289_run0.bind (run row36653Orientation.signs 2 0x60524051))).map Grid.toRows)
private def box36653_15_gram289_run8 : Option (Grid 11) := box36653_15_gram289_run8Rows.map Grid.ofRows
private theorem box36653_15_gram289_run8_eq : (box36653_15_gram289_run0.bind (run row36653Orientation.signs 2 0x60524051)) = box36653_15_gram289_run8 := by decide +kernel

private theorem box36653_15_gram289_run : box36653_15_gram288_left.bind (run row36653Orientation.signs 10 0x6052405154806520612060524051548040512150) = box36653_15_gram289_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6052405154806520612060524051548040512150 box36653_15_gram289_run0_eq (box36653_15_gram289_run8_eq)

private def box36653_15_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram289_run8 0 0 0 8 (41473249224938) false).map Grid.toRows)
private def box36653_15_gram289_left : Option (Grid 11) := box36653_15_gram289_leftRows.map Grid.ofRows
private theorem box36653_15_gram289_left_eq : splitChild? row36653Orientation.signs box36653_15_gram289_run8 0 0 0 8 (41473249224938) false = box36653_15_gram289_left := by decide +kernel

private def box36653_15_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram289_run8 0 0 0 8 (41473249224938) true).map Grid.toRows)
private def box36653_15_gram289_right : Option (Grid 11) := box36653_15_gram289_rightRows.map Grid.ofRows
private theorem box36653_15_gram289_right_eq : splitChild? row36653Orientation.signs box36653_15_gram289_run8 0 0 0 8 (41473249224938) true = box36653_15_gram289_right := by decide +kernel

private def box36653_15_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram289_left.bind (run row36653Orientation.signs 8 0x6321326031606320612060a46184326164a0a6806180a085a06561846052643143806520a68561846453a05260526132405154804380652053103210a285608340515480538031808150))).map Grid.toRows)
private def box36653_15_gram290_run0 : Option (Grid 11) := box36653_15_gram290_run0Rows.map Grid.ofRows
private theorem box36653_15_gram290_run0_eq : (box36653_15_gram289_left.bind (run row36653Orientation.signs 8 0x6321326031606320612060a46184326164a0a6806180a085a06561846052643143806520a68561846453a05260526132405154804380652053103210a285608340515480538031808150)) = box36653_15_gram290_run0 := by decide +kernel

private def box36653_15_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram290_run0.bind (run row36653Orientation.signs 8 0x6321326031606320612060a46184326164a0a6806180a085a06561846052643143806520a68561846453a0526052613240515480438065205310))).map Grid.toRows)
private def box36653_15_gram290_run8 : Option (Grid 11) := box36653_15_gram290_run8Rows.map Grid.ofRows
private theorem box36653_15_gram290_run8_eq : (box36653_15_gram290_run0.bind (run row36653Orientation.signs 8 0x6321326031606320612060a46184326164a0a6806180a085a06561846052643143806520a68561846453a0526052613240515480438065205310)) = box36653_15_gram290_run8 := by decide +kernel

private def box36653_15_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram290_run8.bind (run row36653Orientation.signs 8 0x6321326031606320612060a46184326164a0a6806180a085a06561846052643143806520a68561846453))).map Grid.toRows)
private def box36653_15_gram290_run16 : Option (Grid 11) := box36653_15_gram290_run16Rows.map Grid.ofRows
private theorem box36653_15_gram290_run16_eq : (box36653_15_gram290_run8.bind (run row36653Orientation.signs 8 0x6321326031606320612060a46184326164a0a6806180a085a06561846052643143806520a68561846453)) = box36653_15_gram290_run16 := by decide +kernel

private def box36653_15_gram290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram290_run16.bind (run row36653Orientation.signs 8 0x6321326031606320612060a46184326164a0a6806180a085a065))).map Grid.toRows)
private def box36653_15_gram290_run24 : Option (Grid 11) := box36653_15_gram290_run24Rows.map Grid.ofRows
private theorem box36653_15_gram290_run24_eq : (box36653_15_gram290_run16.bind (run row36653Orientation.signs 8 0x6321326031606320612060a46184326164a0a6806180a085a065)) = box36653_15_gram290_run24 := by decide +kernel

private def box36653_15_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram290_run24.bind (run row36653Orientation.signs 5 0x63213260316063206120))).map Grid.toRows)
private def box36653_15_gram290_run32 : Option (Grid 11) := box36653_15_gram290_run32Rows.map Grid.ofRows
private theorem box36653_15_gram290_run32_eq : (box36653_15_gram290_run24.bind (run row36653Orientation.signs 5 0x63213260316063206120)) = box36653_15_gram290_run32 := by decide +kernel

private theorem box36653_15_gram290_run : box36653_15_gram289_left.bind (run row36653Orientation.signs 37 0x6321326031606320612060a46184326164a0a6806180a085a06561846052643143806520a68561846453a05260526132405154804380652053103210a285608340515480538031808150) = box36653_15_gram290_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x6321326031606320612060a46184326164a0a6806180a085a06561846052643143806520a68561846453a05260526132405154804380652053103210a285608340515480538031808150 box36653_15_gram290_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x6321326031606320612060a46184326164a0a6806180a085a06561846052643143806520a68561846453a0526052613240515480438065205310 box36653_15_gram290_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x6321326031606320612060a46184326164a0a6806180a085a06561846052643143806520a68561846453 box36653_15_gram290_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x6321326031606320612060a46184326164a0a6806180a085a065 box36653_15_gram290_run24_eq (box36653_15_gram290_run32_eq))))

def box36653_15_gram290 : Tree 11 := .close 37 0x6321326031606320612060a46184326164a0a6806180a085a06561846052643143806520a68561846453a05260526132405154804380652053103210a285608340515480538031808150
private theorem box36653_15_gram290_checked : box36653_15_gram290.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram289_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram290_run (by decide +kernel)

private def box36653_15_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram289_right.bind (run row36653Orientation.signs 8 0x43805480405154805310321040854051548031808150))).map Grid.toRows)
private def box36653_15_gram291_run0 : Option (Grid 11) := box36653_15_gram291_run0Rows.map Grid.ofRows
private theorem box36653_15_gram291_run0_eq : (box36653_15_gram289_right.bind (run row36653Orientation.signs 8 0x43805480405154805310321040854051548031808150)) = box36653_15_gram291_run0 := by decide +kernel

private def box36653_15_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram291_run0.bind (run row36653Orientation.signs 3 0x438054804051))).map Grid.toRows)
private def box36653_15_gram291_run8 : Option (Grid 11) := box36653_15_gram291_run8Rows.map Grid.ofRows
private theorem box36653_15_gram291_run8_eq : (box36653_15_gram291_run0.bind (run row36653Orientation.signs 3 0x438054804051)) = box36653_15_gram291_run8 := by decide +kernel

private theorem box36653_15_gram291_run : box36653_15_gram289_right.bind (run row36653Orientation.signs 11 0x43805480405154805310321040854051548031808150) = box36653_15_gram291_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x43805480405154805310321040854051548031808150 box36653_15_gram291_run0_eq (box36653_15_gram291_run8_eq)

private def box36653_15_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram291_run8 0 0 5 8 (-139702372770378) false).map Grid.toRows)
private def box36653_15_gram291_left : Option (Grid 11) := box36653_15_gram291_leftRows.map Grid.ofRows
private theorem box36653_15_gram291_left_eq : splitChild? row36653Orientation.signs box36653_15_gram291_run8 0 0 5 8 (-139702372770378) false = box36653_15_gram291_left := by decide +kernel

private def box36653_15_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram291_run8 0 0 5 8 (-139702372770378) true).map Grid.toRows)
private def box36653_15_gram291_right : Option (Grid 11) := box36653_15_gram291_rightRows.map Grid.ofRows
private theorem box36653_15_gram291_right_eq : splitChild? row36653Orientation.signs box36653_15_gram291_run8 0 0 5 8 (-139702372770378) true = box36653_15_gram291_right := by decide +kernel

private def box36653_15_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram291_left.bind (run row36653Orientation.signs 8 0x4086608460524051648064506520541065a840864085645360524051658054805380))).map Grid.toRows)
private def box36653_15_gram292_run0 : Option (Grid 11) := box36653_15_gram292_run0Rows.map Grid.ofRows
private theorem box36653_15_gram292_run0_eq : (box36653_15_gram291_left.bind (run row36653Orientation.signs 8 0x4086608460524051648064506520541065a840864085645360524051658054805380)) = box36653_15_gram292_run0 := by decide +kernel

private def box36653_15_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram292_run0.bind (run row36653Orientation.signs 8 0x4086608460524051648064506520541065a8))).map Grid.toRows)
private def box36653_15_gram292_run8 : Option (Grid 11) := box36653_15_gram292_run8Rows.map Grid.ofRows
private theorem box36653_15_gram292_run8_eq : (box36653_15_gram292_run0.bind (run row36653Orientation.signs 8 0x4086608460524051648064506520541065a8)) = box36653_15_gram292_run8 := by decide +kernel

private def box36653_15_gram292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram292_run8.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_15_gram292_run16 : Option (Grid 11) := box36653_15_gram292_run16Rows.map Grid.ofRows
private theorem box36653_15_gram292_run16_eq : (box36653_15_gram292_run8.bind (run row36653Orientation.signs 1 0x4086)) = box36653_15_gram292_run16 := by decide +kernel

private theorem box36653_15_gram292_run : box36653_15_gram291_left.bind (run row36653Orientation.signs 17 0x4086608460524051648064506520541065a840864085645360524051658054805380) = box36653_15_gram292_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x4086608460524051648064506520541065a840864085645360524051658054805380 box36653_15_gram292_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x4086608460524051648064506520541065a8 box36653_15_gram292_run8_eq (box36653_15_gram292_run16_eq))

def box36653_15_gram292 : Tree 11 := .close 17 0x4086608460524051648064506520541065a840864085645360524051658054805380
private theorem box36653_15_gram292_checked : box36653_15_gram292.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram291_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram292_run (by decide +kernel)

private def box36653_15_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram291_right.bind (run row36653Orientation.signs 8 0x632132102186618464536582613253803280318082508150))).map Grid.toRows)
private def box36653_15_gram293_run0 : Option (Grid 11) := box36653_15_gram293_run0Rows.map Grid.ofRows
private theorem box36653_15_gram293_run0_eq : (box36653_15_gram291_right.bind (run row36653Orientation.signs 8 0x632132102186618464536582613253803280318082508150)) = box36653_15_gram293_run0 := by decide +kernel

private def box36653_15_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram293_run0.bind (run row36653Orientation.signs 4 0x6321321021866184))).map Grid.toRows)
private def box36653_15_gram293_run8 : Option (Grid 11) := box36653_15_gram293_run8Rows.map Grid.ofRows
private theorem box36653_15_gram293_run8_eq : (box36653_15_gram293_run0.bind (run row36653Orientation.signs 4 0x6321321021866184)) = box36653_15_gram293_run8 := by decide +kernel

private theorem box36653_15_gram293_run : box36653_15_gram291_right.bind (run row36653Orientation.signs 12 0x632132102186618464536582613253803280318082508150) = box36653_15_gram293_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x632132102186618464536582613253803280318082508150 box36653_15_gram293_run0_eq (box36653_15_gram293_run8_eq)

def box36653_15_gram293 : Tree 11 := .close 12 0x632132102186618464536582613253803280318082508150
private theorem box36653_15_gram293_checked : box36653_15_gram293.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram291_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram293_run (by decide +kernel)

def box36653_15_gram291 : Tree 11 := .split 11 0x43805480405154805310321040854051548031808150 5 8 (-139702372770378) box36653_15_gram292 box36653_15_gram293
private theorem box36653_15_gram291_checked : box36653_15_gram291.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram289_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram291_run box36653_15_gram291_left_eq box36653_15_gram291_right_eq box36653_15_gram292_checked box36653_15_gram293_checked

def box36653_15_gram289 : Tree 11 := .split 10 0x6052405154806520612060524051548040512150 0 8 (41473249224938) box36653_15_gram290 box36653_15_gram291
private theorem box36653_15_gram289_checked : box36653_15_gram289.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram288_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram289_run box36653_15_gram289_left_eq box36653_15_gram289_right_eq box36653_15_gram290_checked box36653_15_gram291_checked

private def box36653_15_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram288_right.bind (run row36653Orientation.signs 8 0x60524051548065206052405181502150))).map Grid.toRows)
private def box36653_15_gram294_run0 : Option (Grid 11) := box36653_15_gram294_run0Rows.map Grid.ofRows
private theorem box36653_15_gram294_run0_eq : (box36653_15_gram288_right.bind (run row36653Orientation.signs 8 0x60524051548065206052405181502150)) = box36653_15_gram294_run0 := by decide +kernel

private theorem box36653_15_gram294_run : box36653_15_gram288_right.bind (run row36653Orientation.signs 8 0x60524051548065206052405181502150) = box36653_15_gram294_run0 :=
  box36653_15_gram294_run0_eq

private def box36653_15_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram294_run0 0 0 0 8 (41473249224938) false).map Grid.toRows)
private def box36653_15_gram294_left : Option (Grid 11) := box36653_15_gram294_leftRows.map Grid.ofRows
private theorem box36653_15_gram294_left_eq : splitChild? row36653Orientation.signs box36653_15_gram294_run0 0 0 0 8 (41473249224938) false = box36653_15_gram294_left := by decide +kernel

private def box36653_15_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram294_run0 0 0 0 8 (41473249224938) true).map Grid.toRows)
private def box36653_15_gram294_right : Option (Grid 11) := box36653_15_gram294_rightRows.map Grid.ofRows
private theorem box36653_15_gram294_right_eq : splitChild? row36653Orientation.signs box36653_15_gram294_run0 0 0 0 8 (41473249224938) true = box36653_15_gram294_right := by decide +kernel

private def box36653_15_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram294_left.bind (run row36653Orientation.signs 8 0x421042862186408661949184608498646052405164808140652061205410408664536052405154804380652053106083605240515480538031808250815065208210))).map Grid.toRows)
private def box36653_15_gram295_run0 : Option (Grid 11) := box36653_15_gram295_run0Rows.map Grid.ofRows
private theorem box36653_15_gram295_run0_eq : (box36653_15_gram294_left.bind (run row36653Orientation.signs 8 0x421042862186408661949184608498646052405164808140652061205410408664536052405154804380652053106083605240515480538031808250815065208210)) = box36653_15_gram295_run0 := by decide +kernel

private def box36653_15_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram295_run0.bind (run row36653Orientation.signs 8 0x4210428621864086619491846084986460524051648081406520612054104086645360524051548043806520531060836052))).map Grid.toRows)
private def box36653_15_gram295_run8 : Option (Grid 11) := box36653_15_gram295_run8Rows.map Grid.ofRows
private theorem box36653_15_gram295_run8_eq : (box36653_15_gram295_run0.bind (run row36653Orientation.signs 8 0x4210428621864086619491846084986460524051648081406520612054104086645360524051548043806520531060836052)) = box36653_15_gram295_run8 := by decide +kernel

private def box36653_15_gram295_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram295_run8.bind (run row36653Orientation.signs 8 0x42104286218640866194918460849864605240516480814065206120541040866453))).map Grid.toRows)
private def box36653_15_gram295_run16 : Option (Grid 11) := box36653_15_gram295_run16Rows.map Grid.ofRows
private theorem box36653_15_gram295_run16_eq : (box36653_15_gram295_run8.bind (run row36653Orientation.signs 8 0x42104286218640866194918460849864605240516480814065206120541040866453)) = box36653_15_gram295_run16 := by decide +kernel

private def box36653_15_gram295_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram295_run16.bind (run row36653Orientation.signs 8 0x421042862186408661949184608498646052))).map Grid.toRows)
private def box36653_15_gram295_run24 : Option (Grid 11) := box36653_15_gram295_run24Rows.map Grid.ofRows
private theorem box36653_15_gram295_run24_eq : (box36653_15_gram295_run16.bind (run row36653Orientation.signs 8 0x421042862186408661949184608498646052)) = box36653_15_gram295_run24 := by decide +kernel

private def box36653_15_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram295_run24.bind (run row36653Orientation.signs 1 0x4210))).map Grid.toRows)
private def box36653_15_gram295_run32 : Option (Grid 11) := box36653_15_gram295_run32Rows.map Grid.ofRows
private theorem box36653_15_gram295_run32_eq : (box36653_15_gram295_run24.bind (run row36653Orientation.signs 1 0x4210)) = box36653_15_gram295_run32 := by decide +kernel

private theorem box36653_15_gram295_run : box36653_15_gram294_left.bind (run row36653Orientation.signs 33 0x421042862186408661949184608498646052405164808140652061205410408664536052405154804380652053106083605240515480538031808250815065208210) = box36653_15_gram295_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x421042862186408661949184608498646052405164808140652061205410408664536052405154804380652053106083605240515480538031808250815065208210 box36653_15_gram295_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x4210428621864086619491846084986460524051648081406520612054104086645360524051548043806520531060836052 box36653_15_gram295_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x42104286218640866194918460849864605240516480814065206120541040866453 box36653_15_gram295_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x421042862186408661949184608498646052 box36653_15_gram295_run24_eq (box36653_15_gram295_run32_eq))))

def box36653_15_gram295 : Tree 11 := .close 33 0x421042862186408661949184608498646052405164808140652061205410408664536052405154804380652053106083605240515480538031808250815065208210
private theorem box36653_15_gram295_checked : box36653_15_gram295.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram294_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram295_run (by decide +kernel)

private def box36653_15_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram294_right.bind (run row36653Orientation.signs 8 0x80646052405165806480652054104086608464536052405154804380652053104085605240516580548053803180))).map Grid.toRows)
private def box36653_15_gram296_run0 : Option (Grid 11) := box36653_15_gram296_run0Rows.map Grid.ofRows
private theorem box36653_15_gram296_run0_eq : (box36653_15_gram294_right.bind (run row36653Orientation.signs 8 0x80646052405165806480652054104086608464536052405154804380652053104085605240516580548053803180)) = box36653_15_gram296_run0 := by decide +kernel

private def box36653_15_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram296_run0.bind (run row36653Orientation.signs 8 0x806460524051658064806520541040866084645360524051548043806520))).map Grid.toRows)
private def box36653_15_gram296_run8 : Option (Grid 11) := box36653_15_gram296_run8Rows.map Grid.ofRows
private theorem box36653_15_gram296_run8_eq : (box36653_15_gram296_run0.bind (run row36653Orientation.signs 8 0x806460524051658064806520541040866084645360524051548043806520)) = box36653_15_gram296_run8 := by decide +kernel

private def box36653_15_gram296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram296_run8.bind (run row36653Orientation.signs 7 0x8064605240516580648065205410))).map Grid.toRows)
private def box36653_15_gram296_run16 : Option (Grid 11) := box36653_15_gram296_run16Rows.map Grid.ofRows
private theorem box36653_15_gram296_run16_eq : (box36653_15_gram296_run8.bind (run row36653Orientation.signs 7 0x8064605240516580648065205410)) = box36653_15_gram296_run16 := by decide +kernel

private theorem box36653_15_gram296_run : box36653_15_gram294_right.bind (run row36653Orientation.signs 23 0x80646052405165806480652054104086608464536052405154804380652053104085605240516580548053803180) = box36653_15_gram296_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x80646052405165806480652054104086608464536052405154804380652053104085605240516580548053803180 box36653_15_gram296_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x806460524051658064806520541040866084645360524051548043806520 box36653_15_gram296_run8_eq (box36653_15_gram296_run16_eq))

def box36653_15_gram296 : Tree 11 := .close 23 0x80646052405165806480652054104086608464536052405154804380652053104085605240516580548053803180
private theorem box36653_15_gram296_checked : box36653_15_gram296.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram294_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram296_run (by decide +kernel)

def box36653_15_gram294 : Tree 11 := .split 8 0x60524051548065206052405181502150 0 8 (41473249224938) box36653_15_gram295 box36653_15_gram296
private theorem box36653_15_gram294_checked : box36653_15_gram294.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram288_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram294_run box36653_15_gram294_left_eq box36653_15_gram294_right_eq box36653_15_gram295_checked box36653_15_gram296_checked

def box36653_15_gram288 : Tree 11 := .split 1 0x65a8 0 5 (188816934543098) box36653_15_gram289 box36653_15_gram294
private theorem box36653_15_gram288_checked : box36653_15_gram288.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram287_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram288_run box36653_15_gram288_left_eq box36653_15_gram288_right_eq box36653_15_gram289_checked box36653_15_gram294_checked

private theorem box36653_15_gram297_run : box36653_15_gram287_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram287_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram287_right

private def box36653_15_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram287_right 0 0 0 5 (188816934543098) false).map Grid.toRows)
private def box36653_15_gram297_left : Option (Grid 11) := box36653_15_gram297_leftRows.map Grid.ofRows
private theorem box36653_15_gram297_left_eq : splitChild? row36653Orientation.signs box36653_15_gram287_right 0 0 0 5 (188816934543098) false = box36653_15_gram297_left := by decide +kernel

private def box36653_15_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram287_right 0 0 0 5 (188816934543098) true).map Grid.toRows)
private def box36653_15_gram297_right : Option (Grid 11) := box36653_15_gram297_rightRows.map Grid.ofRows
private theorem box36653_15_gram297_right_eq : splitChild? row36653Orientation.signs box36653_15_gram287_right 0 0 0 5 (188816934543098) true = box36653_15_gram297_right := by decide +kernel

private def box36653_15_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram297_left.bind (run row36653Orientation.signs 8 0x40516120a085a05264a8a685a285658282502150))).map Grid.toRows)
private def box36653_15_gram298_run0 : Option (Grid 11) := box36653_15_gram298_run0Rows.map Grid.ofRows
private theorem box36653_15_gram298_run0_eq : (box36653_15_gram297_left.bind (run row36653Orientation.signs 8 0x40516120a085a05264a8a685a285658282502150)) = box36653_15_gram298_run0 := by decide +kernel

private def box36653_15_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram298_run0.bind (run row36653Orientation.signs 2 0x40516120))).map Grid.toRows)
private def box36653_15_gram298_run8 : Option (Grid 11) := box36653_15_gram298_run8Rows.map Grid.ofRows
private theorem box36653_15_gram298_run8_eq : (box36653_15_gram298_run0.bind (run row36653Orientation.signs 2 0x40516120)) = box36653_15_gram298_run8 := by decide +kernel

private theorem box36653_15_gram298_run : box36653_15_gram297_left.bind (run row36653Orientation.signs 10 0x40516120a085a05264a8a685a285658282502150) = box36653_15_gram298_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x40516120a085a05264a8a685a285658282502150 box36653_15_gram298_run0_eq (box36653_15_gram298_run8_eq)

private def box36653_15_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram298_run8 0 0 0 8 (41473249224938) false).map Grid.toRows)
private def box36653_15_gram298_left : Option (Grid 11) := box36653_15_gram298_leftRows.map Grid.ofRows
private theorem box36653_15_gram298_left_eq : splitChild? row36653Orientation.signs box36653_15_gram298_run8 0 0 0 8 (41473249224938) false = box36653_15_gram298_left := by decide +kernel

private def box36653_15_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram298_run8 0 0 0 8 (41473249224938) true).map Grid.toRows)
private def box36653_15_gram298_right : Option (Grid 11) := box36653_15_gram298_rightRows.map Grid.ofRows
private theorem box36653_15_gram298_right_eq : splitChild? row36653Orientation.signs box36653_15_gram298_run8 0 0 0 8 (41473249224938) true = box36653_15_gram298_right := by decide +kernel

private def box36653_15_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram298_left.bind (run row36653Orientation.signs 8 0x31626132326163216120321060a46184a083408164a0a680a38031808150))).map Grid.toRows)
private def box36653_15_gram299_run0 : Option (Grid 11) := box36653_15_gram299_run0Rows.map Grid.ofRows
private theorem box36653_15_gram299_run0_eq : (box36653_15_gram298_left.bind (run row36653Orientation.signs 8 0x31626132326163216120321060a46184a083408164a0a680a38031808150)) = box36653_15_gram299_run0 := by decide +kernel

private def box36653_15_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram299_run0.bind (run row36653Orientation.signs 7 0x31626132326163216120321060a4))).map Grid.toRows)
private def box36653_15_gram299_run8 : Option (Grid 11) := box36653_15_gram299_run8Rows.map Grid.ofRows
private theorem box36653_15_gram299_run8_eq : (box36653_15_gram299_run0.bind (run row36653Orientation.signs 7 0x31626132326163216120321060a4)) = box36653_15_gram299_run8 := by decide +kernel

private theorem box36653_15_gram299_run : box36653_15_gram298_left.bind (run row36653Orientation.signs 15 0x31626132326163216120321060a46184a083408164a0a680a38031808150) = box36653_15_gram299_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x31626132326163216120321060a46184a083408164a0a680a38031808150 box36653_15_gram299_run0_eq (box36653_15_gram299_run8_eq)

def box36653_15_gram299 : Tree 11 := .close 15 0x31626132326163216120321060a46184a083408164a0a680a38031808150
private theorem box36653_15_gram299_checked : box36653_15_gram299.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram298_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram299_run (by decide +kernel)

private def box36653_15_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram298_right.bind (run row36653Orientation.signs 8 0x31626132326161203210618431626032326164a0a6803210a0856184408131808150))).map Grid.toRows)
private def box36653_15_gram300_run0 : Option (Grid 11) := box36653_15_gram300_run0Rows.map Grid.ofRows
private theorem box36653_15_gram300_run0_eq : (box36653_15_gram298_right.bind (run row36653Orientation.signs 8 0x31626132326161203210618431626032326164a0a6803210a0856184408131808150)) = box36653_15_gram300_run0 := by decide +kernel

private def box36653_15_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram300_run0.bind (run row36653Orientation.signs 8 0x316261323261612032106184316260323261))).map Grid.toRows)
private def box36653_15_gram300_run8 : Option (Grid 11) := box36653_15_gram300_run8Rows.map Grid.ofRows
private theorem box36653_15_gram300_run8_eq : (box36653_15_gram300_run0.bind (run row36653Orientation.signs 8 0x316261323261612032106184316260323261)) = box36653_15_gram300_run8 := by decide +kernel

private def box36653_15_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram300_run8.bind (run row36653Orientation.signs 1 0x3162))).map Grid.toRows)
private def box36653_15_gram300_run16 : Option (Grid 11) := box36653_15_gram300_run16Rows.map Grid.ofRows
private theorem box36653_15_gram300_run16_eq : (box36653_15_gram300_run8.bind (run row36653Orientation.signs 1 0x3162)) = box36653_15_gram300_run16 := by decide +kernel

private theorem box36653_15_gram300_run : box36653_15_gram298_right.bind (run row36653Orientation.signs 17 0x31626132326161203210618431626032326164a0a6803210a0856184408131808150) = box36653_15_gram300_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x31626132326161203210618431626032326164a0a6803210a0856184408131808150 box36653_15_gram300_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x316261323261612032106184316260323261 box36653_15_gram300_run8_eq (box36653_15_gram300_run16_eq))

def box36653_15_gram300 : Tree 11 := .close 17 0x31626132326161203210618431626032326164a0a6803210a0856184408131808150
private theorem box36653_15_gram300_checked : box36653_15_gram300.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram298_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram300_run (by decide +kernel)

def box36653_15_gram298 : Tree 11 := .split 10 0x40516120a085a05264a8a685a285658282502150 0 8 (41473249224938) box36653_15_gram299 box36653_15_gram300
private theorem box36653_15_gram298_checked : box36653_15_gram298.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram297_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram298_run box36653_15_gram298_left_eq box36653_15_gram298_right_eq box36653_15_gram299_checked box36653_15_gram300_checked

private def box36653_15_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram297_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_15_gram301_run0 : Option (Grid 11) := box36653_15_gram301_run0Rows.map Grid.ofRows
private theorem box36653_15_gram301_run0_eq : (box36653_15_gram297_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_15_gram301_run0 := by decide +kernel

private theorem box36653_15_gram301_run : box36653_15_gram297_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_15_gram301_run0 :=
  box36653_15_gram301_run0_eq

private def box36653_15_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram301_run0 0 0 0 8 (41473249224938) false).map Grid.toRows)
private def box36653_15_gram301_left : Option (Grid 11) := box36653_15_gram301_leftRows.map Grid.ofRows
private theorem box36653_15_gram301_left_eq : splitChild? row36653Orientation.signs box36653_15_gram301_run0 0 0 0 8 (41473249224938) false = box36653_15_gram301_left := by decide +kernel

private def box36653_15_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram301_run0 0 0 0 8 (41473249224938) true).map Grid.toRows)
private def box36653_15_gram301_right : Option (Grid 11) := box36653_15_gram301_rightRows.map Grid.ofRows
private theorem box36653_15_gram301_right_eq : splitChild? row36653Orientation.signs box36653_15_gram301_run0 0 0 0 8 (41473249224938) true = box36653_15_gram301_right := by decide +kernel

private def box36653_15_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram301_left.bind (run row36653Orientation.signs 8 0x60323261603163213160613032106184816231626032326164a06120a0856184a052321064a8a685a285608365826032318082508150))).map Grid.toRows)
private def box36653_15_gram302_run0 : Option (Grid 11) := box36653_15_gram302_run0Rows.map Grid.ofRows
private theorem box36653_15_gram302_run0_eq : (box36653_15_gram301_left.bind (run row36653Orientation.signs 8 0x60323261603163213160613032106184816231626032326164a06120a0856184a052321064a8a685a285608365826032318082508150)) = box36653_15_gram302_run0 := by decide +kernel

private def box36653_15_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram302_run0.bind (run row36653Orientation.signs 8 0x60323261603163213160613032106184816231626032326164a06120a0856184a052321064a8))).map Grid.toRows)
private def box36653_15_gram302_run8 : Option (Grid 11) := box36653_15_gram302_run8Rows.map Grid.ofRows
private theorem box36653_15_gram302_run8_eq : (box36653_15_gram302_run0.bind (run row36653Orientation.signs 8 0x60323261603163213160613032106184816231626032326164a06120a0856184a052321064a8)) = box36653_15_gram302_run8 := by decide +kernel

private def box36653_15_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram302_run8.bind (run row36653Orientation.signs 8 0x60323261603163213160613032106184816231626032))).map Grid.toRows)
private def box36653_15_gram302_run16 : Option (Grid 11) := box36653_15_gram302_run16Rows.map Grid.ofRows
private theorem box36653_15_gram302_run16_eq : (box36653_15_gram302_run8.bind (run row36653Orientation.signs 8 0x60323261603163213160613032106184816231626032)) = box36653_15_gram302_run16 := by decide +kernel

private def box36653_15_gram302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram302_run16.bind (run row36653Orientation.signs 3 0x603232616031))).map Grid.toRows)
private def box36653_15_gram302_run24 : Option (Grid 11) := box36653_15_gram302_run24Rows.map Grid.ofRows
private theorem box36653_15_gram302_run24_eq : (box36653_15_gram302_run16.bind (run row36653Orientation.signs 3 0x603232616031)) = box36653_15_gram302_run24 := by decide +kernel

private theorem box36653_15_gram302_run : box36653_15_gram301_left.bind (run row36653Orientation.signs 27 0x60323261603163213160613032106184816231626032326164a06120a0856184a052321064a8a685a285608365826032318082508150) = box36653_15_gram302_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x60323261603163213160613032106184816231626032326164a06120a0856184a052321064a8a685a285608365826032318082508150 box36653_15_gram302_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x60323261603163213160613032106184816231626032326164a06120a0856184a052321064a8 box36653_15_gram302_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x60323261603163213160613032106184816231626032 box36653_15_gram302_run16_eq (box36653_15_gram302_run24_eq)))

def box36653_15_gram302 : Tree 11 := .close 27 0x60323261603163213160613032106184816231626032326164a06120a0856184a052321064a8a685a285608365826032318082508150
private theorem box36653_15_gram302_checked : box36653_15_gram302.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram301_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram302_run (by decide +kernel)

private def box36653_15_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram301_right.bind (run row36653Orientation.signs 8 0x40515480438053104051548031808150))).map Grid.toRows)
private def box36653_15_gram303_run0 : Option (Grid 11) := box36653_15_gram303_run0Rows.map Grid.ofRows
private theorem box36653_15_gram303_run0_eq : (box36653_15_gram301_right.bind (run row36653Orientation.signs 8 0x40515480438053104051548031808150)) = box36653_15_gram303_run0 := by decide +kernel

private theorem box36653_15_gram303_run : box36653_15_gram301_right.bind (run row36653Orientation.signs 8 0x40515480438053104051548031808150) = box36653_15_gram303_run0 :=
  box36653_15_gram303_run0_eq

private def box36653_15_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram303_run0 0 0 5 8 (-115145091884018) false).map Grid.toRows)
private def box36653_15_gram303_left : Option (Grid 11) := box36653_15_gram303_leftRows.map Grid.ofRows
private theorem box36653_15_gram303_left_eq : splitChild? row36653Orientation.signs box36653_15_gram303_run0 0 0 5 8 (-115145091884018) false = box36653_15_gram303_left := by decide +kernel

private def box36653_15_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram303_run0 0 0 5 8 (-115145091884018) true).map Grid.toRows)
private def box36653_15_gram303_right : Option (Grid 11) := box36653_15_gram303_rightRows.map Grid.ofRows
private theorem box36653_15_gram303_right_eq : splitChild? row36653Orientation.signs box36653_15_gram303_run0 0 0 5 8 (-115145091884018) true = box36653_15_gram303_right := by decide +kernel

private def box36653_15_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram303_left.bind (run row36653Orientation.signs 8 0x8032826132616120618464a28162603232614251548061204286a685a28561846453658260324051548053803280318082508150))).map Grid.toRows)
private def box36653_15_gram304_run0 : Option (Grid 11) := box36653_15_gram304_run0Rows.map Grid.ofRows
private theorem box36653_15_gram304_run0_eq : (box36653_15_gram303_left.bind (run row36653Orientation.signs 8 0x8032826132616120618464a28162603232614251548061204286a685a28561846453658260324051548053803280318082508150)) = box36653_15_gram304_run0 := by decide +kernel

private def box36653_15_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram304_run0.bind (run row36653Orientation.signs 8 0x8032826132616120618464a28162603232614251548061204286a685a285618464536582))).map Grid.toRows)
private def box36653_15_gram304_run8 : Option (Grid 11) := box36653_15_gram304_run8Rows.map Grid.ofRows
private theorem box36653_15_gram304_run8_eq : (box36653_15_gram304_run0.bind (run row36653Orientation.signs 8 0x8032826132616120618464a28162603232614251548061204286a685a285618464536582)) = box36653_15_gram304_run8 := by decide +kernel

private def box36653_15_gram304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram304_run8.bind (run row36653Orientation.signs 8 0x8032826132616120618464a28162603232614251))).map Grid.toRows)
private def box36653_15_gram304_run16 : Option (Grid 11) := box36653_15_gram304_run16Rows.map Grid.ofRows
private theorem box36653_15_gram304_run16_eq : (box36653_15_gram304_run8.bind (run row36653Orientation.signs 8 0x8032826132616120618464a28162603232614251)) = box36653_15_gram304_run16 := by decide +kernel

private def box36653_15_gram304_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram304_run16.bind (run row36653Orientation.signs 2 0x80328261))).map Grid.toRows)
private def box36653_15_gram304_run24 : Option (Grid 11) := box36653_15_gram304_run24Rows.map Grid.ofRows
private theorem box36653_15_gram304_run24_eq : (box36653_15_gram304_run16.bind (run row36653Orientation.signs 2 0x80328261)) = box36653_15_gram304_run24 := by decide +kernel

private theorem box36653_15_gram304_run : box36653_15_gram303_left.bind (run row36653Orientation.signs 26 0x8032826132616120618464a28162603232614251548061204286a685a28561846453658260324051548053803280318082508150) = box36653_15_gram304_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x8032826132616120618464a28162603232614251548061204286a685a28561846453658260324051548053803280318082508150 box36653_15_gram304_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x8032826132616120618464a28162603232614251548061204286a685a285618464536582 box36653_15_gram304_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x8032826132616120618464a28162603232614251 box36653_15_gram304_run16_eq (box36653_15_gram304_run24_eq)))

def box36653_15_gram304 : Tree 11 := .close 26 0x8032826132616120618464a28162603232614251548061204286a685a28561846453658260324051548053803280318082508150
private theorem box36653_15_gram304_checked : box36653_15_gram304.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram303_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram304_run (by decide +kernel)

private def box36653_15_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram303_right.bind (run row36653Orientation.signs 8 0x54205410421042864086608464538253603232615480438061206184645365826032408153803280318082508150))).map Grid.toRows)
private def box36653_15_gram305_run0 : Option (Grid 11) := box36653_15_gram305_run0Rows.map Grid.ofRows
private theorem box36653_15_gram305_run0_eq : (box36653_15_gram303_right.bind (run row36653Orientation.signs 8 0x54205410421042864086608464538253603232615480438061206184645365826032408153803280318082508150)) = box36653_15_gram305_run0 := by decide +kernel

private def box36653_15_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram305_run0.bind (run row36653Orientation.signs 8 0x542054104210428640866084645382536032326154804380612061846453))).map Grid.toRows)
private def box36653_15_gram305_run8 : Option (Grid 11) := box36653_15_gram305_run8Rows.map Grid.ofRows
private theorem box36653_15_gram305_run8_eq : (box36653_15_gram305_run0.bind (run row36653Orientation.signs 8 0x542054104210428640866084645382536032326154804380612061846453)) = box36653_15_gram305_run8 := by decide +kernel

private def box36653_15_gram305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram305_run8.bind (run row36653Orientation.signs 7 0x5420541042104286408660846453))).map Grid.toRows)
private def box36653_15_gram305_run16 : Option (Grid 11) := box36653_15_gram305_run16Rows.map Grid.ofRows
private theorem box36653_15_gram305_run16_eq : (box36653_15_gram305_run8.bind (run row36653Orientation.signs 7 0x5420541042104286408660846453)) = box36653_15_gram305_run16 := by decide +kernel

private theorem box36653_15_gram305_run : box36653_15_gram303_right.bind (run row36653Orientation.signs 23 0x54205410421042864086608464538253603232615480438061206184645365826032408153803280318082508150) = box36653_15_gram305_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x54205410421042864086608464538253603232615480438061206184645365826032408153803280318082508150 box36653_15_gram305_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x542054104210428640866084645382536032326154804380612061846453 box36653_15_gram305_run8_eq (box36653_15_gram305_run16_eq))

def box36653_15_gram305 : Tree 11 := .close 23 0x54205410421042864086608464538253603232615480438061206184645365826032408153803280318082508150
private theorem box36653_15_gram305_checked : box36653_15_gram305.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram303_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram305_run (by decide +kernel)

def box36653_15_gram303 : Tree 11 := .split 8 0x40515480438053104051548031808150 5 8 (-115145091884018) box36653_15_gram304 box36653_15_gram305
private theorem box36653_15_gram303_checked : box36653_15_gram303.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram301_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram303_run box36653_15_gram303_left_eq box36653_15_gram303_right_eq box36653_15_gram304_checked box36653_15_gram305_checked

def box36653_15_gram301 : Tree 11 := .split 2 0x40512150 0 8 (41473249224938) box36653_15_gram302 box36653_15_gram303
private theorem box36653_15_gram301_checked : box36653_15_gram301.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram297_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram301_run box36653_15_gram301_left_eq box36653_15_gram301_right_eq box36653_15_gram302_checked box36653_15_gram303_checked

def box36653_15_gram297 : Tree 11 := .split 0 0x0 0 5 (188816934543098) box36653_15_gram298 box36653_15_gram301
private theorem box36653_15_gram297_checked : box36653_15_gram297.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram287_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram297_run box36653_15_gram297_left_eq box36653_15_gram297_right_eq box36653_15_gram298_checked box36653_15_gram301_checked

def box36653_15_gram287 : Tree 11 := .split 0 0x0 5 8 (-127423732327198) box36653_15_gram288 box36653_15_gram297
private theorem box36653_15_gram287_checked : box36653_15_gram287.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram281_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram287_run box36653_15_gram287_left_eq box36653_15_gram287_right_eq box36653_15_gram288_checked box36653_15_gram297_checked

def box36653_15_gram281 : Tree 11 := .split 0 0x0 0 8 (29194608781758) box36653_15_gram282 box36653_15_gram287
private theorem box36653_15_gram281_checked : box36653_15_gram281.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram265_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram281_run box36653_15_gram281_left_eq box36653_15_gram281_right_eq box36653_15_gram282_checked box36653_15_gram287_checked

def box36653_15_gram265 : Tree 11 := .split 0 0x0 0 5 (176538294099918) box36653_15_gram266 box36653_15_gram281
private theorem box36653_15_gram265_checked : box36653_15_gram265.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram259_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram265_run box36653_15_gram265_left_eq box36653_15_gram265_right_eq box36653_15_gram266_checked box36653_15_gram281_checked

def box36653_15_gram259 : Tree 11 := .split 1 0xa083 5 8 (-151981013213558) box36653_15_gram260 box36653_15_gram265
theorem box36653_15_gram259_checked : box36653_15_gram259.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram258_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram259_run box36653_15_gram259_left_eq box36653_15_gram259_right_eq box36653_15_gram260_checked box36653_15_gram265_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
