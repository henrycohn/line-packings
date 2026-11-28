module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

/-! # Gram checks for row 36653 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_8_gram179_run : box36653_8_gram178_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram178_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram178_left

private def box36653_8_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram178_left 0 0 5 8 (-147595126341609) false).map Grid.toRows)
private def box36653_8_gram179_left : Option (Grid 11) := box36653_8_gram179_leftRows.map Grid.ofRows
private theorem box36653_8_gram179_left_eq : splitChild? row36653Orientation.signs box36653_8_gram178_left 0 0 5 8 (-147595126341609) false = box36653_8_gram179_left := by decide +kernel

private def box36653_8_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram178_left 0 0 5 8 (-147595126341609) true).map Grid.toRows)
private def box36653_8_gram179_right : Option (Grid 11) := box36653_8_gram179_rightRows.map Grid.ofRows
private theorem box36653_8_gram179_right_eq : splitChild? row36653Orientation.signs box36653_8_gram178_left 0 0 5 8 (-147595126341609) true = box36653_8_gram179_right := by decide +kernel

private def box36653_8_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram179_left.bind (run row36653Orientation.signs 6 0xa2856052405165a854a882a5))).map Grid.toRows)
private def box36653_8_gram180_run0 : Option (Grid 11) := box36653_8_gram180_run0Rows.map Grid.ofRows
private theorem box36653_8_gram180_run0_eq : (box36653_8_gram179_left.bind (run row36653Orientation.signs 6 0xa2856052405165a854a882a5)) = box36653_8_gram180_run0 := by decide +kernel

private theorem box36653_8_gram180_run : box36653_8_gram179_left.bind (run row36653Orientation.signs 6 0xa2856052405165a854a882a5) = box36653_8_gram180_run0 :=
  box36653_8_gram180_run0_eq

private def box36653_8_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram180_run0 0 0 0 5 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram180_left : Option (Grid 11) := box36653_8_gram180_leftRows.map Grid.ofRows
private theorem box36653_8_gram180_left_eq : splitChild? row36653Orientation.signs box36653_8_gram180_run0 0 0 0 5 (172840822932959) false = box36653_8_gram180_left := by decide +kernel

private def box36653_8_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram180_run0 0 0 0 5 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram180_right : Option (Grid 11) := box36653_8_gram180_rightRows.map Grid.ofRows
private theorem box36653_8_gram180_right_eq : splitChild? row36653Orientation.signs box36653_8_gram180_run0 0 0 0 5 (172840822932959) true = box36653_8_gram180_right := by decide +kernel

private def box36653_8_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram180_left.bind (run row36653Orientation.signs 8 0x60526041648061806540814064305410408661848063605264a0815065206120a685a0838063a052605221506520))).map Grid.toRows)
private def box36653_8_gram181_run0 : Option (Grid 11) := box36653_8_gram181_run0Rows.map Grid.ofRows
private theorem box36653_8_gram181_run0_eq : (box36653_8_gram180_left.bind (run row36653Orientation.signs 8 0x60526041648061806540814064305410408661848063605264a0815065206120a685a0838063a052605221506520)) = box36653_8_gram181_run0 := by decide +kernel

private def box36653_8_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram181_run0.bind (run row36653Orientation.signs 8 0x60526041648061806540814064305410408661848063605264a081506520))).map Grid.toRows)
private def box36653_8_gram181_run8 : Option (Grid 11) := box36653_8_gram181_run8Rows.map Grid.ofRows
private theorem box36653_8_gram181_run8_eq : (box36653_8_gram181_run0.bind (run row36653Orientation.signs 8 0x60526041648061806540814064305410408661848063605264a081506520)) = box36653_8_gram181_run8 := by decide +kernel

private def box36653_8_gram181_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram181_run8.bind (run row36653Orientation.signs 7 0x6052604164806180654081406430))).map Grid.toRows)
private def box36653_8_gram181_run16 : Option (Grid 11) := box36653_8_gram181_run16Rows.map Grid.ofRows
private theorem box36653_8_gram181_run16_eq : (box36653_8_gram181_run8.bind (run row36653Orientation.signs 7 0x6052604164806180654081406430)) = box36653_8_gram181_run16 := by decide +kernel

private theorem box36653_8_gram181_run : box36653_8_gram180_left.bind (run row36653Orientation.signs 23 0x60526041648061806540814064305410408661848063605264a0815065206120a685a0838063a052605221506520) = box36653_8_gram181_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x60526041648061806540814064305410408661848063605264a0815065206120a685a0838063a052605221506520 box36653_8_gram181_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x60526041648061806540814064305410408661848063605264a081506520 box36653_8_gram181_run8_eq (box36653_8_gram181_run16_eq))

def box36653_8_gram181 : Tree 11 := .close 23 0x60526041648061806540814064305410408661848063605264a0815065206120a685a0838063a052605221506520
private theorem box36653_8_gram181_checked : box36653_8_gram181.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram180_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram181_run (by decide +kernel)

private def box36653_8_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram180_right.bind (run row36653Orientation.signs 8 0x64806430408680636052652064a8a685605240516520))).map Grid.toRows)
private def box36653_8_gram182_run0 : Option (Grid 11) := box36653_8_gram182_run0Rows.map Grid.ofRows
private theorem box36653_8_gram182_run0_eq : (box36653_8_gram180_right.bind (run row36653Orientation.signs 8 0x64806430408680636052652064a8a685605240516520)) = box36653_8_gram182_run0 := by decide +kernel

private def box36653_8_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram182_run0.bind (run row36653Orientation.signs 3 0x648064304086))).map Grid.toRows)
private def box36653_8_gram182_run8 : Option (Grid 11) := box36653_8_gram182_run8Rows.map Grid.ofRows
private theorem box36653_8_gram182_run8_eq : (box36653_8_gram182_run0.bind (run row36653Orientation.signs 3 0x648064304086)) = box36653_8_gram182_run8 := by decide +kernel

private theorem box36653_8_gram182_run : box36653_8_gram180_right.bind (run row36653Orientation.signs 11 0x64806430408680636052652064a8a685605240516520) = box36653_8_gram182_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x64806430408680636052652064a8a685605240516520 box36653_8_gram182_run0_eq (box36653_8_gram182_run8_eq)

def box36653_8_gram182 : Tree 11 := .close 11 0x64806430408680636052652064a8a685605240516520
private theorem box36653_8_gram182_checked : box36653_8_gram182.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram180_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram182_run (by decide +kernel)

def box36653_8_gram180 : Tree 11 := .split 6 0xa2856052405165a854a882a5 0 5 (172840822932959) box36653_8_gram181 box36653_8_gram182
private theorem box36653_8_gram180_checked : box36653_8_gram180.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram179_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram180_run box36653_8_gram180_left_eq box36653_8_gram180_right_eq box36653_8_gram181_checked box36653_8_gram182_checked

private def box36653_8_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram179_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_8_gram183_run0 : Option (Grid 11) := box36653_8_gram183_run0Rows.map Grid.ofRows
private theorem box36653_8_gram183_run0_eq : (box36653_8_gram179_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_8_gram183_run0 := by decide +kernel

private theorem box36653_8_gram183_run : box36653_8_gram179_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_8_gram183_run0 :=
  box36653_8_gram183_run0_eq

private def box36653_8_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram183_run0 0 0 0 5 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram183_left : Option (Grid 11) := box36653_8_gram183_leftRows.map Grid.ofRows
private theorem box36653_8_gram183_left_eq : splitChild? row36653Orientation.signs box36653_8_gram183_run0 0 0 0 5 (172840822932959) false = box36653_8_gram183_left := by decide +kernel

private def box36653_8_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram183_run0 0 0 0 5 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram183_right : Option (Grid 11) := box36653_8_gram183_rightRows.map Grid.ofRows
private theorem box36653_8_gram183_right_eq : splitChild? row36653Orientation.signs box36653_8_gram183_run0 0 0 0 5 (172840822932959) true = box36653_8_gram183_right := by decide +kernel

private def box36653_8_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram183_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram184_run0 : Option (Grid 11) := box36653_8_gram184_run0Rows.map Grid.ofRows
private theorem box36653_8_gram184_run0_eq : (box36653_8_gram183_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram184_run0 := by decide +kernel

private theorem box36653_8_gram184_run : box36653_8_gram183_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram184_run0 :=
  box36653_8_gram184_run0_eq

private def box36653_8_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram184_run0 0 0 0 8 (21366643384856) false).map Grid.toRows)
private def box36653_8_gram184_left : Option (Grid 11) := box36653_8_gram184_leftRows.map Grid.ofRows
private theorem box36653_8_gram184_left_eq : splitChild? row36653Orientation.signs box36653_8_gram184_run0 0 0 0 8 (21366643384856) false = box36653_8_gram184_left := by decide +kernel

private def box36653_8_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram184_run0 0 0 0 8 (21366643384856) true).map Grid.toRows)
private def box36653_8_gram184_right : Option (Grid 11) := box36653_8_gram184_rightRows.map Grid.ofRows
private theorem box36653_8_gram184_right_eq : splitChild? row36653Orientation.signs box36653_8_gram184_run0 0 0 0 8 (21366643384856) true = box36653_8_gram184_right := by decide +kernel

private def box36653_8_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram184_left.bind (run row36653Orientation.signs 8 0x50415420428640866084405164a854a66532a68053a8a085a365a065a06260526520a6856032652053103210a0836083318082508150))).map Grid.toRows)
private def box36653_8_gram185_run0 : Option (Grid 11) := box36653_8_gram185_run0Rows.map Grid.ofRows
private theorem box36653_8_gram185_run0_eq : (box36653_8_gram184_left.bind (run row36653Orientation.signs 8 0x50415420428640866084405164a854a66532a68053a8a085a365a065a06260526520a6856032652053103210a0836083318082508150)) = box36653_8_gram185_run0 := by decide +kernel

private def box36653_8_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram185_run0.bind (run row36653Orientation.signs 8 0x50415420428640866084405164a854a66532a68053a8a085a365a065a06260526520a6856032))).map Grid.toRows)
private def box36653_8_gram185_run8 : Option (Grid 11) := box36653_8_gram185_run8Rows.map Grid.ofRows
private theorem box36653_8_gram185_run8_eq : (box36653_8_gram185_run0.bind (run row36653Orientation.signs 8 0x50415420428640866084405164a854a66532a68053a8a085a365a065a06260526520a6856032)) = box36653_8_gram185_run8 := by decide +kernel

private def box36653_8_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram185_run8.bind (run row36653Orientation.signs 8 0x50415420428640866084405164a854a66532a68053a8))).map Grid.toRows)
private def box36653_8_gram185_run16 : Option (Grid 11) := box36653_8_gram185_run16Rows.map Grid.ofRows
private theorem box36653_8_gram185_run16_eq : (box36653_8_gram185_run8.bind (run row36653Orientation.signs 8 0x50415420428640866084405164a854a66532a68053a8)) = box36653_8_gram185_run16 := by decide +kernel

private def box36653_8_gram185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram185_run16.bind (run row36653Orientation.signs 3 0x504154204286))).map Grid.toRows)
private def box36653_8_gram185_run24 : Option (Grid 11) := box36653_8_gram185_run24Rows.map Grid.ofRows
private theorem box36653_8_gram185_run24_eq : (box36653_8_gram185_run16.bind (run row36653Orientation.signs 3 0x504154204286)) = box36653_8_gram185_run24 := by decide +kernel

private theorem box36653_8_gram185_run : box36653_8_gram184_left.bind (run row36653Orientation.signs 27 0x50415420428640866084405164a854a66532a68053a8a085a365a065a06260526520a6856032652053103210a0836083318082508150) = box36653_8_gram185_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x50415420428640866084405164a854a66532a68053a8a085a365a065a06260526520a6856032652053103210a0836083318082508150 box36653_8_gram185_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x50415420428640866084405164a854a66532a68053a8a085a365a065a06260526520a6856032 box36653_8_gram185_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x50415420428640866084405164a854a66532a68053a8 box36653_8_gram185_run16_eq (box36653_8_gram185_run24_eq)))

def box36653_8_gram185 : Tree 11 := .close 27 0x50415420428640866084405164a854a66532a68053a8a085a365a065a06260526520a6856032652053103210a0836083318082508150
private theorem box36653_8_gram185_checked : box36653_8_gram185.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram184_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram185_run (by decide +kernel)

private theorem box36653_8_gram186_run : box36653_8_gram184_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram184_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram184_right

private def box36653_8_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram184_right 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram186_left : Option (Grid 11) := box36653_8_gram186_leftRows.map Grid.ofRows
private theorem box36653_8_gram186_left_eq : splitChild? row36653Orientation.signs box36653_8_gram184_right 0 0 5 8 (-122349429750259) false = box36653_8_gram186_left := by decide +kernel

private def box36653_8_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram184_right 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram186_right : Option (Grid 11) := box36653_8_gram186_rightRows.map Grid.ofRows
private theorem box36653_8_gram186_right_eq : splitChild? row36653Orientation.signs box36653_8_gram184_right 0 0 5 8 (-122349429750259) true = box36653_8_gram186_right := by decide +kernel

private def box36653_8_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram186_left.bind (run row36653Orientation.signs 8 0x504154804086605264a0a6806580a083a052605265a8a685a285658240518250))).map Grid.toRows)
private def box36653_8_gram187_run0 : Option (Grid 11) := box36653_8_gram187_run0Rows.map Grid.ofRows
private theorem box36653_8_gram187_run0_eq : (box36653_8_gram186_left.bind (run row36653Orientation.signs 8 0x504154804086605264a0a6806580a083a052605265a8a685a285658240518250)) = box36653_8_gram187_run0 := by decide +kernel

private def box36653_8_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram187_run0.bind (run row36653Orientation.signs 8 0x504154804086605264a0a6806580a083))).map Grid.toRows)
private def box36653_8_gram187_run8 : Option (Grid 11) := box36653_8_gram187_run8Rows.map Grid.ofRows
private theorem box36653_8_gram187_run8_eq : (box36653_8_gram187_run0.bind (run row36653Orientation.signs 8 0x504154804086605264a0a6806580a083)) = box36653_8_gram187_run8 := by decide +kernel

private theorem box36653_8_gram187_run : box36653_8_gram186_left.bind (run row36653Orientation.signs 16 0x504154804086605264a0a6806580a083a052605265a8a685a285658240518250) = box36653_8_gram187_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x504154804086605264a0a6806580a083a052605265a8a685a285658240518250 box36653_8_gram187_run0_eq (box36653_8_gram187_run8_eq)

def box36653_8_gram187 : Tree 11 := .close 16 0x504154804086605264a0a6806580a083a052605265a8a685a285658240518250
private theorem box36653_8_gram187_checked : box36653_8_gram187.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram186_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram187_run (by decide +kernel)

private def box36653_8_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram186_right.bind (run row36653Orientation.signs 8 0xa41040a6a685a1656184a0836453605265326132a1803250612053a8a085a365a052538053103210a685a28560856582318082508150))).map Grid.toRows)
private def box36653_8_gram188_run0 : Option (Grid 11) := box36653_8_gram188_run0Rows.map Grid.ofRows
private theorem box36653_8_gram188_run0_eq : (box36653_8_gram186_right.bind (run row36653Orientation.signs 8 0xa41040a6a685a1656184a0836453605265326132a1803250612053a8a085a365a052538053103210a685a28560856582318082508150)) = box36653_8_gram188_run0 := by decide +kernel

private def box36653_8_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram188_run0.bind (run row36653Orientation.signs 8 0xa41040a6a685a1656184a0836453605265326132a1803250612053a8a085a365a05253805310))).map Grid.toRows)
private def box36653_8_gram188_run8 : Option (Grid 11) := box36653_8_gram188_run8Rows.map Grid.ofRows
private theorem box36653_8_gram188_run8_eq : (box36653_8_gram188_run0.bind (run row36653Orientation.signs 8 0xa41040a6a685a1656184a0836453605265326132a1803250612053a8a085a365a05253805310)) = box36653_8_gram188_run8 := by decide +kernel

private def box36653_8_gram188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram188_run8.bind (run row36653Orientation.signs 8 0xa41040a6a685a1656184a0836453605265326132a180))).map Grid.toRows)
private def box36653_8_gram188_run16 : Option (Grid 11) := box36653_8_gram188_run16Rows.map Grid.ofRows
private theorem box36653_8_gram188_run16_eq : (box36653_8_gram188_run8.bind (run row36653Orientation.signs 8 0xa41040a6a685a1656184a0836453605265326132a180)) = box36653_8_gram188_run16 := by decide +kernel

private def box36653_8_gram188_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram188_run16.bind (run row36653Orientation.signs 3 0xa41040a6a685))).map Grid.toRows)
private def box36653_8_gram188_run24 : Option (Grid 11) := box36653_8_gram188_run24Rows.map Grid.ofRows
private theorem box36653_8_gram188_run24_eq : (box36653_8_gram188_run16.bind (run row36653Orientation.signs 3 0xa41040a6a685)) = box36653_8_gram188_run24 := by decide +kernel

private theorem box36653_8_gram188_run : box36653_8_gram186_right.bind (run row36653Orientation.signs 27 0xa41040a6a685a1656184a0836453605265326132a1803250612053a8a085a365a052538053103210a685a28560856582318082508150) = box36653_8_gram188_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0xa41040a6a685a1656184a0836453605265326132a1803250612053a8a085a365a052538053103210a685a28560856582318082508150 box36653_8_gram188_run0_eq (run_from_eq row36653Orientation.signs 8 11 0xa41040a6a685a1656184a0836453605265326132a1803250612053a8a085a365a05253805310 box36653_8_gram188_run8_eq (run_from_eq row36653Orientation.signs 8 3 0xa41040a6a685a1656184a0836453605265326132a180 box36653_8_gram188_run16_eq (box36653_8_gram188_run24_eq)))

def box36653_8_gram188 : Tree 11 := .close 27 0xa41040a6a685a1656184a0836453605265326132a1803250612053a8a085a365a052538053103210a685a28560856582318082508150
private theorem box36653_8_gram188_checked : box36653_8_gram188.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram186_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram188_run (by decide +kernel)

def box36653_8_gram186 : Tree 11 := .split 0 0x0 5 8 (-122349429750259) box36653_8_gram187 box36653_8_gram188
private theorem box36653_8_gram186_checked : box36653_8_gram186.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram184_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram186_run box36653_8_gram186_left_eq box36653_8_gram186_right_eq box36653_8_gram187_checked box36653_8_gram188_checked

def box36653_8_gram184 : Tree 11 := .split 1 0x2150 0 8 (21366643384856) box36653_8_gram185 box36653_8_gram186
private theorem box36653_8_gram184_checked : box36653_8_gram184.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram183_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram184_run box36653_8_gram184_left_eq box36653_8_gram184_right_eq box36653_8_gram185_checked box36653_8_gram186_checked

private def box36653_8_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram183_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram189_run0 : Option (Grid 11) := box36653_8_gram189_run0Rows.map Grid.ofRows
private theorem box36653_8_gram189_run0_eq : (box36653_8_gram183_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram189_run0 := by decide +kernel

private theorem box36653_8_gram189_run : box36653_8_gram183_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram189_run0 :=
  box36653_8_gram189_run0_eq

private def box36653_8_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram189_run0 0 0 0 8 (21366643384856) false).map Grid.toRows)
private def box36653_8_gram189_left : Option (Grid 11) := box36653_8_gram189_leftRows.map Grid.ofRows
private theorem box36653_8_gram189_left_eq : splitChild? row36653Orientation.signs box36653_8_gram189_run0 0 0 0 8 (21366643384856) false = box36653_8_gram189_left := by decide +kernel

private def box36653_8_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram189_run0 0 0 0 8 (21366643384856) true).map Grid.toRows)
private def box36653_8_gram189_right : Option (Grid 11) := box36653_8_gram189_rightRows.map Grid.ofRows
private theorem box36653_8_gram189_right_eq : splitChild? row36653Orientation.signs box36653_8_gram189_run0 0 0 0 8 (21366643384856) true = box36653_8_gram189_right := by decide +kernel

private def box36653_8_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram189_left.bind (run row36653Orientation.signs 8 0x54a6a685a062652064a8a6856052652060526520605265206120605265206083))).map Grid.toRows)
private def box36653_8_gram190_run0 : Option (Grid 11) := box36653_8_gram190_run0Rows.map Grid.ofRows
private theorem box36653_8_gram190_run0_eq : (box36653_8_gram189_left.bind (run row36653Orientation.signs 8 0x54a6a685a062652064a8a6856052652060526520605265206120605265206083)) = box36653_8_gram190_run0 := by decide +kernel

private def box36653_8_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram190_run0.bind (run row36653Orientation.signs 8 0x54a6a685a062652064a8a68560526520))).map Grid.toRows)
private def box36653_8_gram190_run8 : Option (Grid 11) := box36653_8_gram190_run8Rows.map Grid.ofRows
private theorem box36653_8_gram190_run8_eq : (box36653_8_gram190_run0.bind (run row36653Orientation.signs 8 0x54a6a685a062652064a8a68560526520)) = box36653_8_gram190_run8 := by decide +kernel

private theorem box36653_8_gram190_run : box36653_8_gram189_left.bind (run row36653Orientation.signs 16 0x54a6a685a062652064a8a6856052652060526520605265206120605265206083) = box36653_8_gram190_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x54a6a685a062652064a8a6856052652060526520605265206120605265206083 box36653_8_gram190_run0_eq (box36653_8_gram190_run8_eq)

private def box36653_8_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram190_run8 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram190_left : Option (Grid 11) := box36653_8_gram190_leftRows.map Grid.ofRows
private theorem box36653_8_gram190_left_eq : splitChild? row36653Orientation.signs box36653_8_gram190_run8 0 0 5 8 (-122349429750259) false = box36653_8_gram190_left := by decide +kernel

private def box36653_8_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram190_run8 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram190_right : Option (Grid 11) := box36653_8_gram190_rightRows.map Grid.ofRows
private theorem box36653_8_gram190_right_eq : splitChild? row36653Orientation.signs box36653_8_gram190_run8 0 0 5 8 (-122349429750259) true = box36653_8_gram190_right := by decide +kernel

private def box36653_8_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram190_left.bind (run row36653Orientation.signs 8 0x806460524051648065a864a854a640a6a685a0854051))).map Grid.toRows)
private def box36653_8_gram191_run0 : Option (Grid 11) := box36653_8_gram191_run0Rows.map Grid.ofRows
private theorem box36653_8_gram191_run0_eq : (box36653_8_gram190_left.bind (run row36653Orientation.signs 8 0x806460524051648065a864a854a640a6a685a0854051)) = box36653_8_gram191_run0 := by decide +kernel

private def box36653_8_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram191_run0.bind (run row36653Orientation.signs 3 0x806460524051))).map Grid.toRows)
private def box36653_8_gram191_run8 : Option (Grid 11) := box36653_8_gram191_run8Rows.map Grid.ofRows
private theorem box36653_8_gram191_run8_eq : (box36653_8_gram191_run0.bind (run row36653Orientation.signs 3 0x806460524051)) = box36653_8_gram191_run8 := by decide +kernel

private theorem box36653_8_gram191_run : box36653_8_gram190_left.bind (run row36653Orientation.signs 11 0x806460524051648065a864a854a640a6a685a0854051) = box36653_8_gram191_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x806460524051648065a864a854a640a6a685a0854051 box36653_8_gram191_run0_eq (box36653_8_gram191_run8_eq)

def box36653_8_gram191 : Tree 11 := .close 11 0x806460524051648065a864a854a640a6a685a0854051
private theorem box36653_8_gram191_checked : box36653_8_gram191.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram190_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram191_run (by decide +kernel)

private def box36653_8_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram190_right.bind (run row36653Orientation.signs 8 0x421021a642864086a1656184608440516480a18064a854a640a6a685a285a085405182508150))).map Grid.toRows)
private def box36653_8_gram192_run0 : Option (Grid 11) := box36653_8_gram192_run0Rows.map Grid.ofRows
private theorem box36653_8_gram192_run0_eq : (box36653_8_gram190_right.bind (run row36653Orientation.signs 8 0x421021a642864086a1656184608440516480a18064a854a640a6a685a285a085405182508150)) = box36653_8_gram192_run0 := by decide +kernel

private def box36653_8_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram192_run0.bind (run row36653Orientation.signs 8 0x421021a642864086a1656184608440516480a18064a8))).map Grid.toRows)
private def box36653_8_gram192_run8 : Option (Grid 11) := box36653_8_gram192_run8Rows.map Grid.ofRows
private theorem box36653_8_gram192_run8_eq : (box36653_8_gram192_run0.bind (run row36653Orientation.signs 8 0x421021a642864086a1656184608440516480a18064a8)) = box36653_8_gram192_run8 := by decide +kernel

private def box36653_8_gram192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram192_run8.bind (run row36653Orientation.signs 3 0x421021a64286))).map Grid.toRows)
private def box36653_8_gram192_run16 : Option (Grid 11) := box36653_8_gram192_run16Rows.map Grid.ofRows
private theorem box36653_8_gram192_run16_eq : (box36653_8_gram192_run8.bind (run row36653Orientation.signs 3 0x421021a64286)) = box36653_8_gram192_run16 := by decide +kernel

private theorem box36653_8_gram192_run : box36653_8_gram190_right.bind (run row36653Orientation.signs 19 0x421021a642864086a1656184608440516480a18064a854a640a6a685a285a085405182508150) = box36653_8_gram192_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x421021a642864086a1656184608440516480a18064a854a640a6a685a285a085405182508150 box36653_8_gram192_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x421021a642864086a1656184608440516480a18064a8 box36653_8_gram192_run8_eq (box36653_8_gram192_run16_eq))

def box36653_8_gram192 : Tree 11 := .close 19 0x421021a642864086a1656184608440516480a18064a854a640a6a685a285a085405182508150
private theorem box36653_8_gram192_checked : box36653_8_gram192.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram190_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram192_run (by decide +kernel)

def box36653_8_gram190 : Tree 11 := .split 16 0x54a6a685a062652064a8a6856052652060526520605265206120605265206083 5 8 (-122349429750259) box36653_8_gram191 box36653_8_gram192
private theorem box36653_8_gram190_checked : box36653_8_gram190.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram189_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram190_run box36653_8_gram190_left_eq box36653_8_gram190_right_eq box36653_8_gram191_checked box36653_8_gram192_checked

private theorem box36653_8_gram193_run : box36653_8_gram189_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram189_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram189_right

private def box36653_8_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram189_right 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram193_left : Option (Grid 11) := box36653_8_gram193_leftRows.map Grid.ofRows
private theorem box36653_8_gram193_left_eq : splitChild? row36653Orientation.signs box36653_8_gram189_right 0 0 5 8 (-122349429750259) false = box36653_8_gram193_left := by decide +kernel

private def box36653_8_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram189_right 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram193_right : Option (Grid 11) := box36653_8_gram193_rightRows.map Grid.ofRows
private theorem box36653_8_gram193_right_eq : splitChild? row36653Orientation.signs box36653_8_gram189_right 0 0 5 8 (-122349429750259) true = box36653_8_gram193_right := by decide +kernel

private def box36653_8_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram193_left.bind (run row36653Orientation.signs 8 0x64a8a6856052652060526520605265206052652060526520a052605265a8a285))).map Grid.toRows)
private def box36653_8_gram194_run0 : Option (Grid 11) := box36653_8_gram194_run0Rows.map Grid.ofRows
private theorem box36653_8_gram194_run0_eq : (box36653_8_gram193_left.bind (run row36653Orientation.signs 8 0x64a8a6856052652060526520605265206052652060526520a052605265a8a285)) = box36653_8_gram194_run0 := by decide +kernel

private def box36653_8_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram194_run0.bind (run row36653Orientation.signs 8 0x64a8a685605265206052652060526520))).map Grid.toRows)
private def box36653_8_gram194_run8 : Option (Grid 11) := box36653_8_gram194_run8Rows.map Grid.ofRows
private theorem box36653_8_gram194_run8_eq : (box36653_8_gram194_run0.bind (run row36653Orientation.signs 8 0x64a8a685605265206052652060526520)) = box36653_8_gram194_run8 := by decide +kernel

private theorem box36653_8_gram194_run : box36653_8_gram193_left.bind (run row36653Orientation.signs 16 0x64a8a6856052652060526520605265206052652060526520a052605265a8a285) = box36653_8_gram194_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x64a8a6856052652060526520605265206052652060526520a052605265a8a285 box36653_8_gram194_run0_eq (box36653_8_gram194_run8_eq)

private def box36653_8_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram194_run8 0 0 0 5 (185463671228634) false).map Grid.toRows)
private def box36653_8_gram194_left : Option (Grid 11) := box36653_8_gram194_leftRows.map Grid.ofRows
private theorem box36653_8_gram194_left_eq : splitChild? row36653Orientation.signs box36653_8_gram194_run8 0 0 0 5 (185463671228634) false = box36653_8_gram194_left := by decide +kernel

private def box36653_8_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram194_run8 0 0 0 5 (185463671228634) true).map Grid.toRows)
private def box36653_8_gram194_right : Option (Grid 11) := box36653_8_gram194_rightRows.map Grid.ofRows
private theorem box36653_8_gram194_right_eq : splitChild? row36653Orientation.signs box36653_8_gram194_run8 0 0 0 5 (185463671228634) true = box36653_8_gram194_right := by decide +kernel

private def box36653_8_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram194_left.bind (run row36653Orientation.signs 8 0x108381623162613232613160612032106184605231808250815021506520))).map Grid.toRows)
private def box36653_8_gram195_run0 : Option (Grid 11) := box36653_8_gram195_run0Rows.map Grid.ofRows
private theorem box36653_8_gram195_run0_eq : (box36653_8_gram194_left.bind (run row36653Orientation.signs 8 0x108381623162613232613160612032106184605231808250815021506520)) = box36653_8_gram195_run0 := by decide +kernel

private def box36653_8_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram195_run0.bind (run row36653Orientation.signs 7 0x1083816231626132326131606120))).map Grid.toRows)
private def box36653_8_gram195_run8 : Option (Grid 11) := box36653_8_gram195_run8Rows.map Grid.ofRows
private theorem box36653_8_gram195_run8_eq : (box36653_8_gram195_run0.bind (run row36653Orientation.signs 7 0x1083816231626132326131606120)) = box36653_8_gram195_run8 := by decide +kernel

private theorem box36653_8_gram195_run : box36653_8_gram194_left.bind (run row36653Orientation.signs 15 0x108381623162613232613160612032106184605231808250815021506520) = box36653_8_gram195_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x108381623162613232613160612032106184605231808250815021506520 box36653_8_gram195_run0_eq (box36653_8_gram195_run8_eq)

def box36653_8_gram195 : Tree 11 := .close 15 0x108381623162613232613160612032106184605231808250815021506520
private theorem box36653_8_gram195_checked : box36653_8_gram195.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram194_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram195_run (by decide +kernel)

private def box36653_8_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram194_right.bind (run row36653Orientation.signs 8 0x4086608464a2425140515410408664a2421040a64286a685a08360524051548065206052405182506520821064a8a386a6856052815021506520))).map Grid.toRows)
private def box36653_8_gram196_run0 : Option (Grid 11) := box36653_8_gram196_run0Rows.map Grid.ofRows
private theorem box36653_8_gram196_run0_eq : (box36653_8_gram194_right.bind (run row36653Orientation.signs 8 0x4086608464a2425140515410408664a2421040a64286a685a08360524051548065206052405182506520821064a8a386a6856052815021506520)) = box36653_8_gram196_run0 := by decide +kernel

private def box36653_8_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram196_run0.bind (run row36653Orientation.signs 8 0x4086608464a2425140515410408664a2421040a64286a685a08360524051548065206052405182506520))).map Grid.toRows)
private def box36653_8_gram196_run8 : Option (Grid 11) := box36653_8_gram196_run8Rows.map Grid.ofRows
private theorem box36653_8_gram196_run8_eq : (box36653_8_gram196_run0.bind (run row36653Orientation.signs 8 0x4086608464a2425140515410408664a2421040a64286a685a08360524051548065206052405182506520)) = box36653_8_gram196_run8 := by decide +kernel

private def box36653_8_gram196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram196_run8.bind (run row36653Orientation.signs 8 0x4086608464a2425140515410408664a2421040a64286a685a083))).map Grid.toRows)
private def box36653_8_gram196_run16 : Option (Grid 11) := box36653_8_gram196_run16Rows.map Grid.ofRows
private theorem box36653_8_gram196_run16_eq : (box36653_8_gram196_run8.bind (run row36653Orientation.signs 8 0x4086608464a2425140515410408664a2421040a64286a685a083)) = box36653_8_gram196_run16 := by decide +kernel

private def box36653_8_gram196_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram196_run16.bind (run row36653Orientation.signs 5 0x4086608464a242514051))).map Grid.toRows)
private def box36653_8_gram196_run24 : Option (Grid 11) := box36653_8_gram196_run24Rows.map Grid.ofRows
private theorem box36653_8_gram196_run24_eq : (box36653_8_gram196_run16.bind (run row36653Orientation.signs 5 0x4086608464a242514051)) = box36653_8_gram196_run24 := by decide +kernel

private theorem box36653_8_gram196_run : box36653_8_gram194_right.bind (run row36653Orientation.signs 29 0x4086608464a2425140515410408664a2421040a64286a685a08360524051548065206052405182506520821064a8a386a6856052815021506520) = box36653_8_gram196_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x4086608464a2425140515410408664a2421040a64286a685a08360524051548065206052405182506520821064a8a386a6856052815021506520 box36653_8_gram196_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x4086608464a2425140515410408664a2421040a64286a685a08360524051548065206052405182506520 box36653_8_gram196_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x4086608464a2425140515410408664a2421040a64286a685a083 box36653_8_gram196_run16_eq (box36653_8_gram196_run24_eq)))

def box36653_8_gram196 : Tree 11 := .close 29 0x4086608464a2425140515410408664a2421040a64286a685a08360524051548065206052405182506520821064a8a386a6856052815021506520
private theorem box36653_8_gram196_checked : box36653_8_gram196.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram194_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram196_run (by decide +kernel)

def box36653_8_gram194 : Tree 11 := .split 16 0x64a8a6856052652060526520605265206052652060526520a052605265a8a285 0 5 (185463671228634) box36653_8_gram195 box36653_8_gram196
private theorem box36653_8_gram194_checked : box36653_8_gram194.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram193_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram194_run box36653_8_gram194_left_eq box36653_8_gram194_right_eq box36653_8_gram195_checked box36653_8_gram196_checked

private def box36653_8_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram193_right.bind (run row36653Orientation.signs 7 0x4051a05264a8a685a28565828250))).map Grid.toRows)
private def box36653_8_gram197_run0 : Option (Grid 11) := box36653_8_gram197_run0Rows.map Grid.ofRows
private theorem box36653_8_gram197_run0_eq : (box36653_8_gram193_right.bind (run row36653Orientation.signs 7 0x4051a05264a8a685a28565828250)) = box36653_8_gram197_run0 := by decide +kernel

private theorem box36653_8_gram197_run : box36653_8_gram193_right.bind (run row36653Orientation.signs 7 0x4051a05264a8a685a28565828250) = box36653_8_gram197_run0 :=
  box36653_8_gram197_run0_eq

private def box36653_8_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram197_run0 0 0 0 5 (185463671228634) false).map Grid.toRows)
private def box36653_8_gram197_left : Option (Grid 11) := box36653_8_gram197_leftRows.map Grid.ofRows
private theorem box36653_8_gram197_left_eq : splitChild? row36653Orientation.signs box36653_8_gram197_run0 0 0 0 5 (185463671228634) false = box36653_8_gram197_left := by decide +kernel

private def box36653_8_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram197_run0 0 0 0 5 (185463671228634) true).map Grid.toRows)
private def box36653_8_gram197_right : Option (Grid 11) := box36653_8_gram197_rightRows.map Grid.ofRows
private theorem box36653_8_gram197_right_eq : splitChild? row36653Orientation.signs box36653_8_gram197_run0 0 0 0 5 (185463671228634) true = box36653_8_gram197_right := by decide +kernel

private def box36653_8_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram197_left.bind (run row36653Orientation.signs 8 0x63216120321060a4618431626152605264a03210a685a085618465826032408132803180825081502150))).map Grid.toRows)
private def box36653_8_gram198_run0 : Option (Grid 11) := box36653_8_gram198_run0Rows.map Grid.ofRows
private theorem box36653_8_gram198_run0_eq : (box36653_8_gram197_left.bind (run row36653Orientation.signs 8 0x63216120321060a4618431626152605264a03210a685a085618465826032408132803180825081502150)) = box36653_8_gram198_run0 := by decide +kernel

private def box36653_8_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram198_run0.bind (run row36653Orientation.signs 8 0x63216120321060a4618431626152605264a03210a685a0856184))).map Grid.toRows)
private def box36653_8_gram198_run8 : Option (Grid 11) := box36653_8_gram198_run8Rows.map Grid.ofRows
private theorem box36653_8_gram198_run8_eq : (box36653_8_gram198_run0.bind (run row36653Orientation.signs 8 0x63216120321060a4618431626152605264a03210a685a0856184)) = box36653_8_gram198_run8 := by decide +kernel

private def box36653_8_gram198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram198_run8.bind (run row36653Orientation.signs 5 0x63216120321060a46184))).map Grid.toRows)
private def box36653_8_gram198_run16 : Option (Grid 11) := box36653_8_gram198_run16Rows.map Grid.ofRows
private theorem box36653_8_gram198_run16_eq : (box36653_8_gram198_run8.bind (run row36653Orientation.signs 5 0x63216120321060a46184)) = box36653_8_gram198_run16 := by decide +kernel

private theorem box36653_8_gram198_run : box36653_8_gram197_left.bind (run row36653Orientation.signs 21 0x63216120321060a4618431626152605264a03210a685a085618465826032408132803180825081502150) = box36653_8_gram198_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x63216120321060a4618431626152605264a03210a685a085618465826032408132803180825081502150 box36653_8_gram198_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x63216120321060a4618431626152605264a03210a685a0856184 box36653_8_gram198_run8_eq (box36653_8_gram198_run16_eq))

def box36653_8_gram198 : Tree 11 := .close 21 0x63216120321060a4618431626152605264a03210a685a085618465826032408132803180825081502150
private theorem box36653_8_gram198_checked : box36653_8_gram198.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram197_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram198_run (by decide +kernel)

private def box36653_8_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram197_right.bind (run row36653Orientation.signs 8 0x6032326160516321321060a461848162316264a06184a08361a261526052a180321064a8a386a685a285a08565823180825081502150))).map Grid.toRows)
private def box36653_8_gram199_run0 : Option (Grid 11) := box36653_8_gram199_run0Rows.map Grid.ofRows
private theorem box36653_8_gram199_run0_eq : (box36653_8_gram197_right.bind (run row36653Orientation.signs 8 0x6032326160516321321060a461848162316264a06184a08361a261526052a180321064a8a386a685a285a08565823180825081502150)) = box36653_8_gram199_run0 := by decide +kernel

private def box36653_8_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram199_run0.bind (run row36653Orientation.signs 8 0x6032326160516321321060a461848162316264a06184a08361a261526052a180321064a8a386))).map Grid.toRows)
private def box36653_8_gram199_run8 : Option (Grid 11) := box36653_8_gram199_run8Rows.map Grid.ofRows
private theorem box36653_8_gram199_run8_eq : (box36653_8_gram199_run0.bind (run row36653Orientation.signs 8 0x6032326160516321321060a461848162316264a06184a08361a261526052a180321064a8a386)) = box36653_8_gram199_run8 := by decide +kernel

private def box36653_8_gram199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram199_run8.bind (run row36653Orientation.signs 8 0x6032326160516321321060a461848162316264a06184))).map Grid.toRows)
private def box36653_8_gram199_run16 : Option (Grid 11) := box36653_8_gram199_run16Rows.map Grid.ofRows
private theorem box36653_8_gram199_run16_eq : (box36653_8_gram199_run8.bind (run row36653Orientation.signs 8 0x6032326160516321321060a461848162316264a06184)) = box36653_8_gram199_run16 := by decide +kernel

private def box36653_8_gram199_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram199_run16.bind (run row36653Orientation.signs 3 0x603232616051))).map Grid.toRows)
private def box36653_8_gram199_run24 : Option (Grid 11) := box36653_8_gram199_run24Rows.map Grid.ofRows
private theorem box36653_8_gram199_run24_eq : (box36653_8_gram199_run16.bind (run row36653Orientation.signs 3 0x603232616051)) = box36653_8_gram199_run24 := by decide +kernel

private theorem box36653_8_gram199_run : box36653_8_gram197_right.bind (run row36653Orientation.signs 27 0x6032326160516321321060a461848162316264a06184a08361a261526052a180321064a8a386a685a285a08565823180825081502150) = box36653_8_gram199_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x6032326160516321321060a461848162316264a06184a08361a261526052a180321064a8a386a685a285a08565823180825081502150 box36653_8_gram199_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x6032326160516321321060a461848162316264a06184a08361a261526052a180321064a8a386 box36653_8_gram199_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x6032326160516321321060a461848162316264a06184 box36653_8_gram199_run16_eq (box36653_8_gram199_run24_eq)))

def box36653_8_gram199 : Tree 11 := .close 27 0x6032326160516321321060a461848162316264a06184a08361a261526052a180321064a8a386a685a285a08565823180825081502150
private theorem box36653_8_gram199_checked : box36653_8_gram199.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram197_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram199_run (by decide +kernel)

def box36653_8_gram197 : Tree 11 := .split 7 0x4051a05264a8a685a28565828250 0 5 (185463671228634) box36653_8_gram198 box36653_8_gram199
private theorem box36653_8_gram197_checked : box36653_8_gram197.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram193_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram197_run box36653_8_gram197_left_eq box36653_8_gram197_right_eq box36653_8_gram198_checked box36653_8_gram199_checked

def box36653_8_gram193 : Tree 11 := .split 0 0x0 5 8 (-122349429750259) box36653_8_gram194 box36653_8_gram197
private theorem box36653_8_gram193_checked : box36653_8_gram193.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram189_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram193_run box36653_8_gram193_left_eq box36653_8_gram193_right_eq box36653_8_gram194_checked box36653_8_gram197_checked

def box36653_8_gram189 : Tree 11 := .split 1 0x2150 0 8 (21366643384856) box36653_8_gram190 box36653_8_gram193
private theorem box36653_8_gram189_checked : box36653_8_gram189.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram183_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram189_run box36653_8_gram189_left_eq box36653_8_gram189_right_eq box36653_8_gram190_checked box36653_8_gram193_checked

def box36653_8_gram183 : Tree 11 := .split 1 0xa285 0 5 (172840822932959) box36653_8_gram184 box36653_8_gram189
private theorem box36653_8_gram183_checked : box36653_8_gram183.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram179_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram183_run box36653_8_gram183_left_eq box36653_8_gram183_right_eq box36653_8_gram184_checked box36653_8_gram189_checked

def box36653_8_gram179 : Tree 11 := .split 0 0x0 5 8 (-147595126341609) box36653_8_gram180 box36653_8_gram183
theorem box36653_8_gram179_checked : box36653_8_gram179.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram178_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram179_run box36653_8_gram179_left_eq box36653_8_gram179_right_eq box36653_8_gram180_checked box36653_8_gram183_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
