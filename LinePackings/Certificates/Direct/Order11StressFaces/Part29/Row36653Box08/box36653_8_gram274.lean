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
private theorem box36653_8_gram274_run : box36653_8_gram273_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram273_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram273_left

private def box36653_8_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram273_left 0 0 5 8 (-46612339976207) false).map Grid.toRows)
private def box36653_8_gram274_left : Option (Grid 11) := box36653_8_gram274_leftRows.map Grid.ofRows
private theorem box36653_8_gram274_left_eq : splitChild? row36653Orientation.signs box36653_8_gram273_left 0 0 5 8 (-46612339976207) false = box36653_8_gram274_left := by decide +kernel

private def box36653_8_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram273_left 0 0 5 8 (-46612339976207) true).map Grid.toRows)
private def box36653_8_gram274_right : Option (Grid 11) := box36653_8_gram274_rightRows.map Grid.ofRows
private theorem box36653_8_gram274_right_eq : splitChild? row36653Orientation.signs box36653_8_gram273_left 0 0 5 8 (-46612339976207) true = box36653_8_gram274_right := by decide +kernel

private theorem box36653_8_gram275_run : box36653_8_gram274_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram274_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram274_left

private def box36653_8_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram274_left 0 0 0 5 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram275_left : Option (Grid 11) := box36653_8_gram275_leftRows.map Grid.ofRows
private theorem box36653_8_gram275_left_eq : splitChild? row36653Orientation.signs box36653_8_gram274_left 0 0 0 5 (172840822932959) false = box36653_8_gram275_left := by decide +kernel

private def box36653_8_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram274_left 0 0 0 5 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram275_right : Option (Grid 11) := box36653_8_gram275_rightRows.map Grid.ofRows
private theorem box36653_8_gram275_right_eq : splitChild? row36653Orientation.signs box36653_8_gram274_left 0 0 0 5 (172840822932959) true = box36653_8_gram275_right := by decide +kernel

private def box36653_8_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram275_left.bind (run row36653Orientation.signs 8 0xa6856052652060856052652060856520a0856085a05260526520a2856085658240518250))).map Grid.toRows)
private def box36653_8_gram276_run0 : Option (Grid 11) := box36653_8_gram276_run0Rows.map Grid.ofRows
private theorem box36653_8_gram276_run0_eq : (box36653_8_gram275_left.bind (run row36653Orientation.signs 8 0xa6856052652060856052652060856520a0856085a05260526520a2856085658240518250)) = box36653_8_gram276_run0 := by decide +kernel

private def box36653_8_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram276_run0.bind (run row36653Orientation.signs 8 0xa6856052652060856052652060856520a0856085))).map Grid.toRows)
private def box36653_8_gram276_run8 : Option (Grid 11) := box36653_8_gram276_run8Rows.map Grid.ofRows
private theorem box36653_8_gram276_run8_eq : (box36653_8_gram276_run0.bind (run row36653Orientation.signs 8 0xa6856052652060856052652060856520a0856085)) = box36653_8_gram276_run8 := by decide +kernel

private def box36653_8_gram276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram276_run8.bind (run row36653Orientation.signs 2 0xa6856052))).map Grid.toRows)
private def box36653_8_gram276_run16 : Option (Grid 11) := box36653_8_gram276_run16Rows.map Grid.ofRows
private theorem box36653_8_gram276_run16_eq : (box36653_8_gram276_run8.bind (run row36653Orientation.signs 2 0xa6856052)) = box36653_8_gram276_run16 := by decide +kernel

private theorem box36653_8_gram276_run : box36653_8_gram275_left.bind (run row36653Orientation.signs 18 0xa6856052652060856052652060856520a0856085a05260526520a2856085658240518250) = box36653_8_gram276_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa6856052652060856052652060856520a0856085a05260526520a2856085658240518250 box36653_8_gram276_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa6856052652060856052652060856520a0856085 box36653_8_gram276_run8_eq (box36653_8_gram276_run16_eq))

private def box36653_8_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram276_run16 0 0 0 8 (21366643384856) false).map Grid.toRows)
private def box36653_8_gram276_left : Option (Grid 11) := box36653_8_gram276_leftRows.map Grid.ofRows
private theorem box36653_8_gram276_left_eq : splitChild? row36653Orientation.signs box36653_8_gram276_run16 0 0 0 8 (21366643384856) false = box36653_8_gram276_left := by decide +kernel

private def box36653_8_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram276_run16 0 0 0 8 (21366643384856) true).map Grid.toRows)
private def box36653_8_gram276_right : Option (Grid 11) := box36653_8_gram276_rightRows.map Grid.ofRows
private theorem box36653_8_gram276_right_eq : splitChild? row36653Orientation.signs box36653_8_gram276_run16 0 0 0 8 (21366643384856) true = box36653_8_gram276_right := by decide +kernel

private def box36653_8_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram276_left.bind (run row36653Orientation.signs 8 0x60844051648054806450652060a4a08360524051a68065805480))).map Grid.toRows)
private def box36653_8_gram277_run0 : Option (Grid 11) := box36653_8_gram277_run0Rows.map Grid.ofRows
private theorem box36653_8_gram277_run0_eq : (box36653_8_gram276_left.bind (run row36653Orientation.signs 8 0x60844051648054806450652060a4a08360524051a68065805480)) = box36653_8_gram277_run0 := by decide +kernel

private def box36653_8_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram277_run0.bind (run row36653Orientation.signs 5 0x60844051648054806450))).map Grid.toRows)
private def box36653_8_gram277_run8 : Option (Grid 11) := box36653_8_gram277_run8Rows.map Grid.ofRows
private theorem box36653_8_gram277_run8_eq : (box36653_8_gram277_run0.bind (run row36653Orientation.signs 5 0x60844051648054806450)) = box36653_8_gram277_run8 := by decide +kernel

private theorem box36653_8_gram277_run : box36653_8_gram276_left.bind (run row36653Orientation.signs 13 0x60844051648054806450652060a4a08360524051a68065805480) = box36653_8_gram277_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x60844051648054806450652060a4a08360524051a68065805480 box36653_8_gram277_run0_eq (box36653_8_gram277_run8_eq)

def box36653_8_gram277 : Tree 11 := .close 13 0x60844051648054806450652060a4a08360524051a68065805480
private theorem box36653_8_gram277_checked : box36653_8_gram277.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram276_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram277_run (by decide +kernel)

private def box36653_8_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram276_right.bind (run row36653Orientation.signs 8 0x408660846052405164806450652054204286608454a1405164a0a6805480a180a083405154808150))).map Grid.toRows)
private def box36653_8_gram278_run0 : Option (Grid 11) := box36653_8_gram278_run0Rows.map Grid.ofRows
private theorem box36653_8_gram278_run0_eq : (box36653_8_gram276_right.bind (run row36653Orientation.signs 8 0x408660846052405164806450652054204286608454a1405164a0a6805480a180a083405154808150)) = box36653_8_gram278_run0 := by decide +kernel

private def box36653_8_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram278_run0.bind (run row36653Orientation.signs 8 0x408660846052405164806450652054204286608454a14051))).map Grid.toRows)
private def box36653_8_gram278_run8 : Option (Grid 11) := box36653_8_gram278_run8Rows.map Grid.ofRows
private theorem box36653_8_gram278_run8_eq : (box36653_8_gram278_run0.bind (run row36653Orientation.signs 8 0x408660846052405164806450652054204286608454a14051)) = box36653_8_gram278_run8 := by decide +kernel

private def box36653_8_gram278_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram278_run8.bind (run row36653Orientation.signs 4 0x4086608460524051))).map Grid.toRows)
private def box36653_8_gram278_run16 : Option (Grid 11) := box36653_8_gram278_run16Rows.map Grid.ofRows
private theorem box36653_8_gram278_run16_eq : (box36653_8_gram278_run8.bind (run row36653Orientation.signs 4 0x4086608460524051)) = box36653_8_gram278_run16 := by decide +kernel

private theorem box36653_8_gram278_run : box36653_8_gram276_right.bind (run row36653Orientation.signs 20 0x408660846052405164806450652054204286608454a1405164a0a6805480a180a083405154808150) = box36653_8_gram278_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x408660846052405164806450652054204286608454a1405164a0a6805480a180a083405154808150 box36653_8_gram278_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x408660846052405164806450652054204286608454a14051 box36653_8_gram278_run8_eq (box36653_8_gram278_run16_eq))

def box36653_8_gram278 : Tree 11 := .close 20 0x408660846052405164806450652054204286608454a1405164a0a6805480a180a083405154808150
private theorem box36653_8_gram278_checked : box36653_8_gram278.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram276_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram278_run (by decide +kernel)

def box36653_8_gram276 : Tree 11 := .split 18 0xa6856052652060856052652060856520a0856085a05260526520a2856085658240518250 0 8 (21366643384856) box36653_8_gram277 box36653_8_gram278
private theorem box36653_8_gram276_checked : box36653_8_gram276.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram275_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram276_run box36653_8_gram276_left_eq box36653_8_gram276_right_eq box36653_8_gram277_checked box36653_8_gram278_checked

private def box36653_8_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram275_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram279_run0 : Option (Grid 11) := box36653_8_gram279_run0Rows.map Grid.ofRows
private theorem box36653_8_gram279_run0_eq : (box36653_8_gram275_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram279_run0 := by decide +kernel

private theorem box36653_8_gram279_run : box36653_8_gram275_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram279_run0 :=
  box36653_8_gram279_run0_eq

private def box36653_8_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram279_run0 0 0 0 8 (21366643384856) false).map Grid.toRows)
private def box36653_8_gram279_left : Option (Grid 11) := box36653_8_gram279_leftRows.map Grid.ofRows
private theorem box36653_8_gram279_left_eq : splitChild? row36653Orientation.signs box36653_8_gram279_run0 0 0 0 8 (21366643384856) false = box36653_8_gram279_left := by decide +kernel

private def box36653_8_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram279_run0 0 0 0 8 (21366643384856) true).map Grid.toRows)
private def box36653_8_gram279_right : Option (Grid 11) := box36653_8_gram279_rightRows.map Grid.ofRows
private theorem box36653_8_gram279_right_eq : splitChild? row36653Orientation.signs box36653_8_gram279_run0 0 0 0 8 (21366643384856) true = box36653_8_gram279_right := by decide +kernel

private def box36653_8_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram279_left.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164a0a6805480a685a085a05240515480a2856582408182508150))).map Grid.toRows)
private def box36653_8_gram280_run0 : Option (Grid 11) := box36653_8_gram280_run0Rows.map Grid.ofRows
private theorem box36653_8_gram280_run0_eq : (box36653_8_gram279_left.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164a0a6805480a685a085a05240515480a2856582408182508150)) = box36653_8_gram280_run0 := by decide +kernel

private def box36653_8_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram280_run0.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164a0a6805480a685a085))).map Grid.toRows)
private def box36653_8_gram280_run8 : Option (Grid 11) := box36653_8_gram280_run8Rows.map Grid.ofRows
private theorem box36653_8_gram280_run8_eq : (box36653_8_gram280_run0.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164a0a6805480a685a085)) = box36653_8_gram280_run8 := by decide +kernel

private def box36653_8_gram280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram280_run8.bind (run row36653Orientation.signs 4 0x5420541042864086))).map Grid.toRows)
private def box36653_8_gram280_run16 : Option (Grid 11) := box36653_8_gram280_run16Rows.map Grid.ofRows
private theorem box36653_8_gram280_run16_eq : (box36653_8_gram280_run8.bind (run row36653Orientation.signs 4 0x5420541042864086)) = box36653_8_gram280_run16 := by decide +kernel

private theorem box36653_8_gram280_run : box36653_8_gram279_left.bind (run row36653Orientation.signs 20 0x542054104286408660846052405164a0a6805480a685a085a05240515480a2856582408182508150) = box36653_8_gram280_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x542054104286408660846052405164a0a6805480a685a085a05240515480a2856582408182508150 box36653_8_gram280_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x542054104286408660846052405164a0a6805480a685a085 box36653_8_gram280_run8_eq (box36653_8_gram280_run16_eq))

def box36653_8_gram280 : Tree 11 := .close 20 0x542054104286408660846052405164a0a6805480a685a085a05240515480a2856582408182508150
private theorem box36653_8_gram280_checked : box36653_8_gram280.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram279_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram280_run (by decide +kernel)

private def box36653_8_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram279_right.bind (run row36653Orientation.signs 4 0x4051531031808150))).map Grid.toRows)
private def box36653_8_gram281_run0 : Option (Grid 11) := box36653_8_gram281_run0Rows.map Grid.ofRows
private theorem box36653_8_gram281_run0_eq : (box36653_8_gram279_right.bind (run row36653Orientation.signs 4 0x4051531031808150)) = box36653_8_gram281_run0 := by decide +kernel

private theorem box36653_8_gram281_run : box36653_8_gram279_right.bind (run row36653Orientation.signs 4 0x4051531031808150) = box36653_8_gram281_run0 :=
  box36653_8_gram281_run0_eq

private def box36653_8_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram281_run0 0 0 5 8 (-71858036567558) false).map Grid.toRows)
private def box36653_8_gram281_left : Option (Grid 11) := box36653_8_gram281_leftRows.map Grid.ofRows
private theorem box36653_8_gram281_left_eq : splitChild? row36653Orientation.signs box36653_8_gram281_run0 0 0 5 8 (-71858036567558) false = box36653_8_gram281_left := by decide +kernel

private def box36653_8_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram281_run0 0 0 5 8 (-71858036567558) true).map Grid.toRows)
private def box36653_8_gram281_right : Option (Grid 11) := box36653_8_gram281_rightRows.map Grid.ofRows
private theorem box36653_8_gram281_right_eq : splitChild? row36653Orientation.signs box36653_8_gram281_run0 0 0 5 8 (-71858036567558) true = box36653_8_gram281_right := by decide +kernel

private def box36653_8_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram281_left.bind (run row36653Orientation.signs 8 0x64a0a083a680a085a365a0526052a685a285658253808250))).map Grid.toRows)
private def box36653_8_gram282_run0 : Option (Grid 11) := box36653_8_gram282_run0Rows.map Grid.ofRows
private theorem box36653_8_gram282_run0_eq : (box36653_8_gram281_left.bind (run row36653Orientation.signs 8 0x64a0a083a680a085a365a0526052a685a285658253808250)) = box36653_8_gram282_run0 := by decide +kernel

private def box36653_8_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram282_run0.bind (run row36653Orientation.signs 4 0x64a0a083a680a085))).map Grid.toRows)
private def box36653_8_gram282_run8 : Option (Grid 11) := box36653_8_gram282_run8Rows.map Grid.ofRows
private theorem box36653_8_gram282_run8_eq : (box36653_8_gram282_run0.bind (run row36653Orientation.signs 4 0x64a0a083a680a085)) = box36653_8_gram282_run8 := by decide +kernel

private theorem box36653_8_gram282_run : box36653_8_gram281_left.bind (run row36653Orientation.signs 12 0x64a0a083a680a085a365a0526052a685a285658253808250) = box36653_8_gram282_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x64a0a083a680a085a365a0526052a685a285658253808250 box36653_8_gram282_run0_eq (box36653_8_gram282_run8_eq)

private def box36653_8_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram282_run8 0 0 0 5 (185463671228634) false).map Grid.toRows)
private def box36653_8_gram282_left : Option (Grid 11) := box36653_8_gram282_leftRows.map Grid.ofRows
private theorem box36653_8_gram282_left_eq : splitChild? row36653Orientation.signs box36653_8_gram282_run8 0 0 0 5 (185463671228634) false = box36653_8_gram282_left := by decide +kernel

private def box36653_8_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram282_run8 0 0 0 5 (185463671228634) true).map Grid.toRows)
private def box36653_8_gram282_right : Option (Grid 11) := box36653_8_gram282_rightRows.map Grid.ofRows
private theorem box36653_8_gram282_right_eq : splitChild? row36653Orientation.signs box36653_8_gram282_run8 0 0 0 5 (185463671228634) true = box36653_8_gram282_right := by decide +kernel

private def box36653_8_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram282_left.bind (run row36653Orientation.signs 8 0x63216120321060a461844081318081502150))).map Grid.toRows)
private def box36653_8_gram283_run0 : Option (Grid 11) := box36653_8_gram283_run0Rows.map Grid.ofRows
private theorem box36653_8_gram283_run0_eq : (box36653_8_gram282_left.bind (run row36653Orientation.signs 8 0x63216120321060a461844081318081502150)) = box36653_8_gram283_run0 := by decide +kernel

private def box36653_8_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram283_run0.bind (run row36653Orientation.signs 1 0x6321))).map Grid.toRows)
private def box36653_8_gram283_run8 : Option (Grid 11) := box36653_8_gram283_run8Rows.map Grid.ofRows
private theorem box36653_8_gram283_run8_eq : (box36653_8_gram283_run0.bind (run row36653Orientation.signs 1 0x6321)) = box36653_8_gram283_run8 := by decide +kernel

private theorem box36653_8_gram283_run : box36653_8_gram282_left.bind (run row36653Orientation.signs 9 0x63216120321060a461844081318081502150) = box36653_8_gram283_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x63216120321060a461844081318081502150 box36653_8_gram283_run0_eq (box36653_8_gram283_run8_eq)

def box36653_8_gram283 : Tree 11 := .close 9 0x63216120321060a461844081318081502150
private theorem box36653_8_gram283_checked : box36653_8_gram283.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram282_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram283_run (by decide +kernel)

private def box36653_8_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram282_right.bind (run row36653Orientation.signs 8 0x60323261605165206120321060a461844081318081502150))).map Grid.toRows)
private def box36653_8_gram284_run0 : Option (Grid 11) := box36653_8_gram284_run0Rows.map Grid.ofRows
private theorem box36653_8_gram284_run0_eq : (box36653_8_gram282_right.bind (run row36653Orientation.signs 8 0x60323261605165206120321060a461844081318081502150)) = box36653_8_gram284_run0 := by decide +kernel

private def box36653_8_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram284_run0.bind (run row36653Orientation.signs 4 0x6032326160516520))).map Grid.toRows)
private def box36653_8_gram284_run8 : Option (Grid 11) := box36653_8_gram284_run8Rows.map Grid.ofRows
private theorem box36653_8_gram284_run8_eq : (box36653_8_gram284_run0.bind (run row36653Orientation.signs 4 0x6032326160516520)) = box36653_8_gram284_run8 := by decide +kernel

private theorem box36653_8_gram284_run : box36653_8_gram282_right.bind (run row36653Orientation.signs 12 0x60323261605165206120321060a461844081318081502150) = box36653_8_gram284_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x60323261605165206120321060a461844081318081502150 box36653_8_gram284_run0_eq (box36653_8_gram284_run8_eq)

def box36653_8_gram284 : Tree 11 := .close 12 0x60323261605165206120321060a461844081318081502150
private theorem box36653_8_gram284_checked : box36653_8_gram284.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram282_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram284_run (by decide +kernel)

def box36653_8_gram282 : Tree 11 := .split 12 0x64a0a083a680a085a365a0526052a685a285658253808250 0 5 (185463671228634) box36653_8_gram283 box36653_8_gram284
private theorem box36653_8_gram282_checked : box36653_8_gram282.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram281_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram282_run box36653_8_gram282_left_eq box36653_8_gram282_right_eq box36653_8_gram283_checked box36653_8_gram284_checked

private def box36653_8_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram281_right.bind (run row36653Orientation.signs 8 0x8064406260526051405164806150652064205420612042104286618460846453605254a1405154804380814065205310a18560856582405154805380318082508150))).map Grid.toRows)
private def box36653_8_gram285_run0 : Option (Grid 11) := box36653_8_gram285_run0Rows.map Grid.ofRows
private theorem box36653_8_gram285_run0_eq : (box36653_8_gram281_right.bind (run row36653Orientation.signs 8 0x8064406260526051405164806150652064205420612042104286618460846453605254a1405154804380814065205310a18560856582405154805380318082508150)) = box36653_8_gram285_run0 := by decide +kernel

private def box36653_8_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram285_run0.bind (run row36653Orientation.signs 8 0x8064406260526051405164806150652064205420612042104286618460846453605254a1405154804380814065205310a185))).map Grid.toRows)
private def box36653_8_gram285_run8 : Option (Grid 11) := box36653_8_gram285_run8Rows.map Grid.ofRows
private theorem box36653_8_gram285_run8_eq : (box36653_8_gram285_run0.bind (run row36653Orientation.signs 8 0x8064406260526051405164806150652064205420612042104286618460846453605254a1405154804380814065205310a185)) = box36653_8_gram285_run8 := by decide +kernel

private def box36653_8_gram285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram285_run8.bind (run row36653Orientation.signs 8 0x80644062605260514051648061506520642054206120421042866184608464536052))).map Grid.toRows)
private def box36653_8_gram285_run16 : Option (Grid 11) := box36653_8_gram285_run16Rows.map Grid.ofRows
private theorem box36653_8_gram285_run16_eq : (box36653_8_gram285_run8.bind (run row36653Orientation.signs 8 0x80644062605260514051648061506520642054206120421042866184608464536052)) = box36653_8_gram285_run16 := by decide +kernel

private def box36653_8_gram285_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram285_run16.bind (run row36653Orientation.signs 8 0x806440626052605140516480615065206420))).map Grid.toRows)
private def box36653_8_gram285_run24 : Option (Grid 11) := box36653_8_gram285_run24Rows.map Grid.ofRows
private theorem box36653_8_gram285_run24_eq : (box36653_8_gram285_run16.bind (run row36653Orientation.signs 8 0x806440626052605140516480615065206420)) = box36653_8_gram285_run24 := by decide +kernel

private def box36653_8_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram285_run24.bind (run row36653Orientation.signs 1 0x8064))).map Grid.toRows)
private def box36653_8_gram285_run32 : Option (Grid 11) := box36653_8_gram285_run32Rows.map Grid.ofRows
private theorem box36653_8_gram285_run32_eq : (box36653_8_gram285_run24.bind (run row36653Orientation.signs 1 0x8064)) = box36653_8_gram285_run32 := by decide +kernel

private theorem box36653_8_gram285_run : box36653_8_gram281_right.bind (run row36653Orientation.signs 33 0x8064406260526051405164806150652064205420612042104286618460846453605254a1405154804380814065205310a18560856582405154805380318082508150) = box36653_8_gram285_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x8064406260526051405164806150652064205420612042104286618460846453605254a1405154804380814065205310a18560856582405154805380318082508150 box36653_8_gram285_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x8064406260526051405164806150652064205420612042104286618460846453605254a1405154804380814065205310a185 box36653_8_gram285_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x80644062605260514051648061506520642054206120421042866184608464536052 box36653_8_gram285_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x806440626052605140516480615065206420 box36653_8_gram285_run24_eq (box36653_8_gram285_run32_eq))))

def box36653_8_gram285 : Tree 11 := .close 33 0x8064406260526051405164806150652064205420612042104286618460846453605254a1405154804380814065205310a18560856582405154805380318082508150
private theorem box36653_8_gram285_checked : box36653_8_gram285.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram281_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram285_run (by decide +kernel)

def box36653_8_gram281 : Tree 11 := .split 4 0x4051531031808150 5 8 (-71858036567558) box36653_8_gram282 box36653_8_gram285
private theorem box36653_8_gram281_checked : box36653_8_gram281.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram279_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram281_run box36653_8_gram281_left_eq box36653_8_gram281_right_eq box36653_8_gram282_checked box36653_8_gram285_checked

def box36653_8_gram279 : Tree 11 := .split 1 0x2150 0 8 (21366643384856) box36653_8_gram280 box36653_8_gram281
private theorem box36653_8_gram279_checked : box36653_8_gram279.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram275_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram279_run box36653_8_gram279_left_eq box36653_8_gram279_right_eq box36653_8_gram280_checked box36653_8_gram281_checked

def box36653_8_gram275 : Tree 11 := .split 0 0x0 0 5 (172840822932959) box36653_8_gram276 box36653_8_gram279
private theorem box36653_8_gram275_checked : box36653_8_gram275.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram274_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram275_run box36653_8_gram275_left_eq box36653_8_gram275_right_eq box36653_8_gram276_checked box36653_8_gram279_checked

private def box36653_8_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram274_right.bind (run row36653Orientation.signs 5 0x4051a052a28565828250))).map Grid.toRows)
private def box36653_8_gram286_run0 : Option (Grid 11) := box36653_8_gram286_run0Rows.map Grid.ofRows
private theorem box36653_8_gram286_run0_eq : (box36653_8_gram274_right.bind (run row36653Orientation.signs 5 0x4051a052a28565828250)) = box36653_8_gram286_run0 := by decide +kernel

private theorem box36653_8_gram286_run : box36653_8_gram274_right.bind (run row36653Orientation.signs 5 0x4051a052a28565828250) = box36653_8_gram286_run0 :=
  box36653_8_gram286_run0_eq

private def box36653_8_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram286_run0 0 0 0 5 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram286_left : Option (Grid 11) := box36653_8_gram286_leftRows.map Grid.ofRows
private theorem box36653_8_gram286_left_eq : splitChild? row36653Orientation.signs box36653_8_gram286_run0 0 0 0 5 (172840822932959) false = box36653_8_gram286_left := by decide +kernel

private def box36653_8_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram286_run0 0 0 0 5 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram286_right : Option (Grid 11) := box36653_8_gram286_rightRows.map Grid.ofRows
private theorem box36653_8_gram286_right_eq : splitChild? row36653Orientation.signs box36653_8_gram286_run0 0 0 0 5 (172840822932959) true = box36653_8_gram286_right := by decide +kernel

private def box36653_8_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram286_left.bind (run row36653Orientation.signs 8 0x8640642042104286826560846052653240515480645065205310321060856582605254a1405154805380a1803180825081502150))).map Grid.toRows)
private def box36653_8_gram287_run0 : Option (Grid 11) := box36653_8_gram287_run0Rows.map Grid.ofRows
private theorem box36653_8_gram287_run0_eq : (box36653_8_gram286_left.bind (run row36653Orientation.signs 8 0x8640642042104286826560846052653240515480645065205310321060856582605254a1405154805380a1803180825081502150)) = box36653_8_gram287_run0 := by decide +kernel

private def box36653_8_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram287_run0.bind (run row36653Orientation.signs 8 0x8640642042104286826560846052653240515480645065205310321060856582605254a1))).map Grid.toRows)
private def box36653_8_gram287_run8 : Option (Grid 11) := box36653_8_gram287_run8Rows.map Grid.ofRows
private theorem box36653_8_gram287_run8_eq : (box36653_8_gram287_run0.bind (run row36653Orientation.signs 8 0x8640642042104286826560846052653240515480645065205310321060856582605254a1)) = box36653_8_gram287_run8 := by decide +kernel

private def box36653_8_gram287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram287_run8.bind (run row36653Orientation.signs 8 0x8640642042104286826560846052653240515480))).map Grid.toRows)
private def box36653_8_gram287_run16 : Option (Grid 11) := box36653_8_gram287_run16Rows.map Grid.ofRows
private theorem box36653_8_gram287_run16_eq : (box36653_8_gram287_run8.bind (run row36653Orientation.signs 8 0x8640642042104286826560846052653240515480)) = box36653_8_gram287_run16 := by decide +kernel

private def box36653_8_gram287_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram287_run16.bind (run row36653Orientation.signs 2 0x86406420))).map Grid.toRows)
private def box36653_8_gram287_run24 : Option (Grid 11) := box36653_8_gram287_run24Rows.map Grid.ofRows
private theorem box36653_8_gram287_run24_eq : (box36653_8_gram287_run16.bind (run row36653Orientation.signs 2 0x86406420)) = box36653_8_gram287_run24 := by decide +kernel

private theorem box36653_8_gram287_run : box36653_8_gram286_left.bind (run row36653Orientation.signs 26 0x8640642042104286826560846052653240515480645065205310321060856582605254a1405154805380a1803180825081502150) = box36653_8_gram287_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x8640642042104286826560846052653240515480645065205310321060856582605254a1405154805380a1803180825081502150 box36653_8_gram287_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x8640642042104286826560846052653240515480645065205310321060856582605254a1 box36653_8_gram287_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x8640642042104286826560846052653240515480 box36653_8_gram287_run16_eq (box36653_8_gram287_run24_eq)))

def box36653_8_gram287 : Tree 11 := .close 26 0x8640642042104286826560846052653240515480645065205310321060856582605254a1405154805380a1803180825081502150
private theorem box36653_8_gram287_checked : box36653_8_gram287.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram286_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram287_run (by decide +kernel)

private def box36653_8_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram286_right.bind (run row36653Orientation.signs 8 0xa05260525310a285a08565824081318082508150))).map Grid.toRows)
private def box36653_8_gram288_run0 : Option (Grid 11) := box36653_8_gram288_run0Rows.map Grid.ofRows
private theorem box36653_8_gram288_run0_eq : (box36653_8_gram286_right.bind (run row36653Orientation.signs 8 0xa05260525310a285a08565824081318082508150)) = box36653_8_gram288_run0 := by decide +kernel

private def box36653_8_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram288_run0.bind (run row36653Orientation.signs 2 0xa0526052))).map Grid.toRows)
private def box36653_8_gram288_run8 : Option (Grid 11) := box36653_8_gram288_run8Rows.map Grid.ofRows
private theorem box36653_8_gram288_run8_eq : (box36653_8_gram288_run0.bind (run row36653Orientation.signs 2 0xa0526052)) = box36653_8_gram288_run8 := by decide +kernel

private theorem box36653_8_gram288_run : box36653_8_gram286_right.bind (run row36653Orientation.signs 10 0xa05260525310a285a08565824081318082508150) = box36653_8_gram288_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa05260525310a285a08565824081318082508150 box36653_8_gram288_run0_eq (box36653_8_gram288_run8_eq)

private def box36653_8_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram288_run8 0 0 0 8 (21366643384856) false).map Grid.toRows)
private def box36653_8_gram288_left : Option (Grid 11) := box36653_8_gram288_leftRows.map Grid.ofRows
private theorem box36653_8_gram288_left_eq : splitChild? row36653Orientation.signs box36653_8_gram288_run8 0 0 0 8 (21366643384856) false = box36653_8_gram288_left := by decide +kernel

private def box36653_8_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram288_run8 0 0 0 8 (21366643384856) true).map Grid.toRows)
private def box36653_8_gram288_right : Option (Grid 11) := box36653_8_gram288_rightRows.map Grid.ofRows
private theorem box36653_8_gram288_right_eq : splitChild? row36653Orientation.signs box36653_8_gram288_run8 0 0 0 8 (21366643384856) true = box36653_8_gram288_right := by decide +kernel

private def box36653_8_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram288_left.bind (run row36653Orientation.signs 8 0x541040866085548360526532408164a0a680538043803280825081508130))).map Grid.toRows)
private def box36653_8_gram289_run0 : Option (Grid 11) := box36653_8_gram289_run0Rows.map Grid.ofRows
private theorem box36653_8_gram289_run0_eq : (box36653_8_gram288_left.bind (run row36653Orientation.signs 8 0x541040866085548360526532408164a0a680538043803280825081508130)) = box36653_8_gram289_run0 := by decide +kernel

private def box36653_8_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram289_run0.bind (run row36653Orientation.signs 7 0x5410408660855483605265324081))).map Grid.toRows)
private def box36653_8_gram289_run8 : Option (Grid 11) := box36653_8_gram289_run8Rows.map Grid.ofRows
private theorem box36653_8_gram289_run8_eq : (box36653_8_gram289_run0.bind (run row36653Orientation.signs 7 0x5410408660855483605265324081)) = box36653_8_gram289_run8 := by decide +kernel

private theorem box36653_8_gram289_run : box36653_8_gram288_left.bind (run row36653Orientation.signs 15 0x541040866085548360526532408164a0a680538043803280825081508130) = box36653_8_gram289_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x541040866085548360526532408164a0a680538043803280825081508130 box36653_8_gram289_run0_eq (box36653_8_gram289_run8_eq)

def box36653_8_gram289 : Tree 11 := .close 15 0x541040866085548360526532408164a0a680538043803280825081508130
private theorem box36653_8_gram289_checked : box36653_8_gram289.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram288_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram289_run (by decide +kernel)

private def box36653_8_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram288_right.bind (run row36653Orientation.signs 8 0x408660846453605240515480438065206085405154805380))).map Grid.toRows)
private def box36653_8_gram290_run0 : Option (Grid 11) := box36653_8_gram290_run0Rows.map Grid.ofRows
private theorem box36653_8_gram290_run0_eq : (box36653_8_gram288_right.bind (run row36653Orientation.signs 8 0x408660846453605240515480438065206085405154805380)) = box36653_8_gram290_run0 := by decide +kernel

private def box36653_8_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram290_run0.bind (run row36653Orientation.signs 4 0x4086608464536052))).map Grid.toRows)
private def box36653_8_gram290_run8 : Option (Grid 11) := box36653_8_gram290_run8Rows.map Grid.ofRows
private theorem box36653_8_gram290_run8_eq : (box36653_8_gram290_run0.bind (run row36653Orientation.signs 4 0x4086608464536052)) = box36653_8_gram290_run8 := by decide +kernel

private theorem box36653_8_gram290_run : box36653_8_gram288_right.bind (run row36653Orientation.signs 12 0x408660846453605240515480438065206085405154805380) = box36653_8_gram290_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x408660846453605240515480438065206085405154805380 box36653_8_gram290_run0_eq (box36653_8_gram290_run8_eq)

def box36653_8_gram290 : Tree 11 := .close 12 0x408660846453605240515480438065206085405154805380
private theorem box36653_8_gram290_checked : box36653_8_gram290.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram288_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram290_run (by decide +kernel)

def box36653_8_gram288 : Tree 11 := .split 10 0xa05260525310a285a08565824081318082508150 0 8 (21366643384856) box36653_8_gram289 box36653_8_gram290
private theorem box36653_8_gram288_checked : box36653_8_gram288.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram286_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram288_run box36653_8_gram288_left_eq box36653_8_gram288_right_eq box36653_8_gram289_checked box36653_8_gram290_checked

def box36653_8_gram286 : Tree 11 := .split 5 0x4051a052a28565828250 0 5 (172840822932959) box36653_8_gram287 box36653_8_gram288
private theorem box36653_8_gram286_checked : box36653_8_gram286.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram274_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram286_run box36653_8_gram286_left_eq box36653_8_gram286_right_eq box36653_8_gram287_checked box36653_8_gram288_checked

def box36653_8_gram274 : Tree 11 := .split 0 0x0 5 8 (-46612339976207) box36653_8_gram275 box36653_8_gram286
theorem box36653_8_gram274_checked : box36653_8_gram274.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram273_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram274_run box36653_8_gram274_left_eq box36653_8_gram274_right_eq box36653_8_gram275_checked box36653_8_gram286_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
