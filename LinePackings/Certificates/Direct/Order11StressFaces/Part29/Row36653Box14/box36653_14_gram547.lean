module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_14_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram499_right.bind (run row36653Orientation.signs 4 0x4085605240516580))).map Grid.toRows)
private def box36653_14_gram547_run0 : Option (Grid 11) := box36653_14_gram547_run0Rows.map Grid.ofRows
private theorem box36653_14_gram547_run0_eq : (box36653_14_gram499_right.bind (run row36653Orientation.signs 4 0x4085605240516580)) = box36653_14_gram547_run0 := by decide +kernel

private theorem box36653_14_gram547_run : box36653_14_gram499_right.bind (run row36653Orientation.signs 4 0x4085605240516580) = box36653_14_gram547_run0 :=
  box36653_14_gram547_run0_eq

private def box36653_14_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram547_run0 0 0 5 8 (-151352488492470) false).map Grid.toRows)
private def box36653_14_gram547_left : Option (Grid 11) := box36653_14_gram547_leftRows.map Grid.ofRows
private theorem box36653_14_gram547_left_eq : splitChild? row36653Orientation.signs box36653_14_gram547_run0 0 0 5 8 (-151352488492470) false = box36653_14_gram547_left := by decide +kernel

private def box36653_14_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram547_run0 0 0 5 8 (-151352488492470) true).map Grid.toRows)
private def box36653_14_gram547_right : Option (Grid 11) := box36653_14_gram547_rightRows.map Grid.ofRows
private theorem box36653_14_gram547_right_eq : splitChild? row36653Orientation.signs box36653_14_gram547_run0 0 0 5 8 (-151352488492470) true = box36653_14_gram547_right := by decide +kernel

private def box36653_14_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram547_left.bind (run row36653Orientation.signs 2 0x50414085))).map Grid.toRows)
private def box36653_14_gram548_run0 : Option (Grid 11) := box36653_14_gram548_run0Rows.map Grid.ofRows
private theorem box36653_14_gram548_run0_eq : (box36653_14_gram547_left.bind (run row36653Orientation.signs 2 0x50414085)) = box36653_14_gram548_run0 := by decide +kernel

private theorem box36653_14_gram548_run : box36653_14_gram547_left.bind (run row36653Orientation.signs 2 0x50414085) = box36653_14_gram548_run0 :=
  box36653_14_gram548_run0_eq

def box36653_14_gram548 : Tree 11 := .close 2 0x50414085
private theorem box36653_14_gram548_checked : box36653_14_gram548.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram547_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram548_run (by decide +kernel)

private theorem box36653_14_gram549_run : box36653_14_gram547_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram547_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram547_right

private def box36653_14_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram547_right 0 0 0 8 (150196171015146) false).map Grid.toRows)
private def box36653_14_gram549_left : Option (Grid 11) := box36653_14_gram549_leftRows.map Grid.ofRows
private theorem box36653_14_gram549_left_eq : splitChild? row36653Orientation.signs box36653_14_gram547_right 0 0 0 8 (150196171015146) false = box36653_14_gram549_left := by decide +kernel

private def box36653_14_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram547_right 0 0 0 8 (150196171015146) true).map Grid.toRows)
private def box36653_14_gram549_right : Option (Grid 11) := box36653_14_gram549_rightRows.map Grid.ofRows
private theorem box36653_14_gram549_right_eq : splitChild? row36653Orientation.signs box36653_14_gram547_right 0 0 0 8 (150196171015146) true = box36653_14_gram549_right := by decide +kernel

private theorem box36653_14_gram550_run : box36653_14_gram549_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram549_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram549_left

private def box36653_14_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram549_left 0 0 0 5 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram550_left : Option (Grid 11) := box36653_14_gram550_leftRows.map Grid.ofRows
private theorem box36653_14_gram550_left_eq : splitChild? row36653Orientation.signs box36653_14_gram549_left 0 0 0 5 (176009099206376) false = box36653_14_gram550_left := by decide +kernel

private def box36653_14_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram549_left 0 0 0 5 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram550_right : Option (Grid 11) := box36653_14_gram550_rightRows.map Grid.ofRows
private theorem box36653_14_gram550_right_eq : splitChild? row36653Orientation.signs box36653_14_gram549_left 0 0 0 5 (176009099206376) true = box36653_14_gram550_right := by decide +kernel

private def box36653_14_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram550_left.bind (run row36653Orientation.signs 3 0x312032602150))).map Grid.toRows)
private def box36653_14_gram551_run0 : Option (Grid 11) := box36653_14_gram551_run0Rows.map Grid.ofRows
private theorem box36653_14_gram551_run0_eq : (box36653_14_gram550_left.bind (run row36653Orientation.signs 3 0x312032602150)) = box36653_14_gram551_run0 := by decide +kernel

private theorem box36653_14_gram551_run : box36653_14_gram550_left.bind (run row36653Orientation.signs 3 0x312032602150) = box36653_14_gram551_run0 :=
  box36653_14_gram551_run0_eq

private def box36653_14_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram551_run0 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram551_left : Option (Grid 11) := box36653_14_gram551_leftRows.map Grid.ofRows
private theorem box36653_14_gram551_left_eq : splitChild? row36653Orientation.signs box36653_14_gram551_run0 0 0 5 8 (-126695877778564) false = box36653_14_gram551_left := by decide +kernel

private def box36653_14_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram551_run0 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram551_right : Option (Grid 11) := box36653_14_gram551_rightRows.map Grid.ofRows
private theorem box36653_14_gram551_right_eq : splitChild? row36653Orientation.signs box36653_14_gram551_run0 0 0 5 8 (-126695877778564) true = box36653_14_gram551_right := by decide +kernel

private def box36653_14_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram551_left.bind (run row36653Orientation.signs 8 0x654064306520541043a640a6a68560a4a054a08360524051a360a640643065205410a685a054605240514380652054104085a08460526580))).map Grid.toRows)
private def box36653_14_gram552_run0 : Option (Grid 11) := box36653_14_gram552_run0Rows.map Grid.ofRows
private theorem box36653_14_gram552_run0_eq : (box36653_14_gram551_left.bind (run row36653Orientation.signs 8 0x654064306520541043a640a6a68560a4a054a08360524051a360a640643065205410a685a054605240514380652054104085a08460526580)) = box36653_14_gram552_run0 := by decide +kernel

private def box36653_14_gram552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram552_run0.bind (run row36653Orientation.signs 8 0x654064306520541043a640a6a68560a4a054a08360524051a360a640643065205410a685a0546052))).map Grid.toRows)
private def box36653_14_gram552_run8 : Option (Grid 11) := box36653_14_gram552_run8Rows.map Grid.ofRows
private theorem box36653_14_gram552_run8_eq : (box36653_14_gram552_run0.bind (run row36653Orientation.signs 8 0x654064306520541043a640a6a68560a4a054a08360524051a360a640643065205410a685a0546052)) = box36653_14_gram552_run8 := by decide +kernel

private def box36653_14_gram552_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram552_run8.bind (run row36653Orientation.signs 8 0x654064306520541043a640a6a68560a4a054a08360524051))).map Grid.toRows)
private def box36653_14_gram552_run16 : Option (Grid 11) := box36653_14_gram552_run16Rows.map Grid.ofRows
private theorem box36653_14_gram552_run16_eq : (box36653_14_gram552_run8.bind (run row36653Orientation.signs 8 0x654064306520541043a640a6a68560a4a054a08360524051)) = box36653_14_gram552_run16 := by decide +kernel

private def box36653_14_gram552_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram552_run16.bind (run row36653Orientation.signs 4 0x6540643065205410))).map Grid.toRows)
private def box36653_14_gram552_run24 : Option (Grid 11) := box36653_14_gram552_run24Rows.map Grid.ofRows
private theorem box36653_14_gram552_run24_eq : (box36653_14_gram552_run16.bind (run row36653Orientation.signs 4 0x6540643065205410)) = box36653_14_gram552_run24 := by decide +kernel

private theorem box36653_14_gram552_run : box36653_14_gram551_left.bind (run row36653Orientation.signs 28 0x654064306520541043a640a6a68560a4a054a08360524051a360a640643065205410a685a054605240514380652054104085a08460526580) = box36653_14_gram552_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x654064306520541043a640a6a68560a4a054a08360524051a360a640643065205410a685a054605240514380652054104085a08460526580 box36653_14_gram552_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x654064306520541043a640a6a68560a4a054a08360524051a360a640643065205410a685a0546052 box36653_14_gram552_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x654064306520541043a640a6a68560a4a054a08360524051 box36653_14_gram552_run16_eq (box36653_14_gram552_run24_eq)))

def box36653_14_gram552 : Tree 11 := .close 28 0x654064306520541043a640a6a68560a4a054a08360524051a360a640643065205410a685a054605240514380652054104085a08460526580
private theorem box36653_14_gram552_checked : box36653_14_gram552.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram551_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram552_run (by decide +kernel)

private theorem box36653_14_gram553_run : box36653_14_gram551_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram551_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram551_right

private def box36653_14_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram551_right 0 0 0 8 (126117719039902) false).map Grid.toRows)
private def box36653_14_gram553_left : Option (Grid 11) := box36653_14_gram553_leftRows.map Grid.ofRows
private theorem box36653_14_gram553_left_eq : splitChild? row36653Orientation.signs box36653_14_gram551_right 0 0 0 8 (126117719039902) false = box36653_14_gram553_left := by decide +kernel

private def box36653_14_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram551_right 0 0 0 8 (126117719039902) true).map Grid.toRows)
private def box36653_14_gram553_right : Option (Grid 11) := box36653_14_gram553_rightRows.map Grid.ofRows
private theorem box36653_14_gram553_right_eq : splitChild? row36653Orientation.signs box36653_14_gram551_right 0 0 0 8 (126117719039902) true = box36653_14_gram553_right := by decide +kernel

private def box36653_14_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram553_left.bind (run row36653Orientation.signs 8 0x65a853a8a6856184a64360524380652065a86052405164a054806520a083a643a05260524051652065a8a685a285a384a64360525480438053208210405154808150))).map Grid.toRows)
private def box36653_14_gram554_run0 : Option (Grid 11) := box36653_14_gram554_run0Rows.map Grid.ofRows
private theorem box36653_14_gram554_run0_eq : (box36653_14_gram553_left.bind (run row36653Orientation.signs 8 0x65a853a8a6856184a64360524380652065a86052405164a054806520a083a643a05260524051652065a8a685a285a384a64360525480438053208210405154808150)) = box36653_14_gram554_run0 := by decide +kernel

private def box36653_14_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram554_run0.bind (run row36653Orientation.signs 8 0x65a853a8a6856184a64360524380652065a86052405164a054806520a083a643a05260524051652065a8a685a285a384a643))).map Grid.toRows)
private def box36653_14_gram554_run8 : Option (Grid 11) := box36653_14_gram554_run8Rows.map Grid.ofRows
private theorem box36653_14_gram554_run8_eq : (box36653_14_gram554_run0.bind (run row36653Orientation.signs 8 0x65a853a8a6856184a64360524380652065a86052405164a054806520a083a643a05260524051652065a8a685a285a384a643)) = box36653_14_gram554_run8 := by decide +kernel

private def box36653_14_gram554_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram554_run8.bind (run row36653Orientation.signs 8 0x65a853a8a6856184a64360524380652065a86052405164a054806520a083a643a052))).map Grid.toRows)
private def box36653_14_gram554_run16 : Option (Grid 11) := box36653_14_gram554_run16Rows.map Grid.ofRows
private theorem box36653_14_gram554_run16_eq : (box36653_14_gram554_run8.bind (run row36653Orientation.signs 8 0x65a853a8a6856184a64360524380652065a86052405164a054806520a083a643a052)) = box36653_14_gram554_run16 := by decide +kernel

private def box36653_14_gram554_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram554_run16.bind (run row36653Orientation.signs 8 0x65a853a8a6856184a64360524380652065a8))).map Grid.toRows)
private def box36653_14_gram554_run24 : Option (Grid 11) := box36653_14_gram554_run24Rows.map Grid.ofRows
private theorem box36653_14_gram554_run24_eq : (box36653_14_gram554_run16.bind (run row36653Orientation.signs 8 0x65a853a8a6856184a64360524380652065a8)) = box36653_14_gram554_run24 := by decide +kernel

private def box36653_14_gram554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram554_run24.bind (run row36653Orientation.signs 1 0x65a8))).map Grid.toRows)
private def box36653_14_gram554_run32 : Option (Grid 11) := box36653_14_gram554_run32Rows.map Grid.ofRows
private theorem box36653_14_gram554_run32_eq : (box36653_14_gram554_run24.bind (run row36653Orientation.signs 1 0x65a8)) = box36653_14_gram554_run32 := by decide +kernel

private theorem box36653_14_gram554_run : box36653_14_gram553_left.bind (run row36653Orientation.signs 33 0x65a853a8a6856184a64360524380652065a86052405164a054806520a083a643a05260524051652065a8a685a285a384a64360525480438053208210405154808150) = box36653_14_gram554_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x65a853a8a6856184a64360524380652065a86052405164a054806520a083a643a05260524051652065a8a685a285a384a64360525480438053208210405154808150 box36653_14_gram554_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x65a853a8a6856184a64360524380652065a86052405164a054806520a083a643a05260524051652065a8a685a285a384a643 box36653_14_gram554_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x65a853a8a6856184a64360524380652065a86052405164a054806520a083a643a052 box36653_14_gram554_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x65a853a8a6856184a64360524380652065a8 box36653_14_gram554_run24_eq (box36653_14_gram554_run32_eq))))

private def box36653_14_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram554_run32 0 0 0 5 (163680793849423) false).map Grid.toRows)
private def box36653_14_gram554_left : Option (Grid 11) := box36653_14_gram554_leftRows.map Grid.ofRows
private theorem box36653_14_gram554_left_eq : splitChild? row36653Orientation.signs box36653_14_gram554_run32 0 0 0 5 (163680793849423) false = box36653_14_gram554_left := by decide +kernel

private def box36653_14_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram554_run32 0 0 0 5 (163680793849423) true).map Grid.toRows)
private def box36653_14_gram554_right : Option (Grid 11) := box36653_14_gram554_rightRows.map Grid.ofRows
private theorem box36653_14_gram554_right_eq : splitChild? row36653Orientation.signs box36653_14_gram554_run32 0 0 0 5 (163680793849423) true = box36653_14_gram554_right := by decide +kernel

private def box36653_14_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram554_left.bind (run row36653Orientation.signs 8 0x5062654264a054a042a0a450a250653053a840a5a054a083405154314380a360315065a853a840a6a685a354a054a083a64354804380a3605360652053a8a065a3644063a05260524051643154803180815065206120))).map Grid.toRows)
private def box36653_14_gram555_run0 : Option (Grid 11) := box36653_14_gram555_run0Rows.map Grid.ofRows
private theorem box36653_14_gram555_run0_eq : (box36653_14_gram554_left.bind (run row36653Orientation.signs 8 0x5062654264a054a042a0a450a250653053a840a5a054a083405154314380a360315065a853a840a6a685a354a054a083a64354804380a3605360652053a8a065a3644063a05260524051643154803180815065206120)) = box36653_14_gram555_run0 := by decide +kernel

private def box36653_14_gram555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram555_run0.bind (run row36653Orientation.signs 8 0x5062654264a054a042a0a450a250653053a840a5a054a083405154314380a360315065a853a840a6a685a354a054a083a64354804380a3605360652053a8a065a3644063a052))).map Grid.toRows)
private def box36653_14_gram555_run8 : Option (Grid 11) := box36653_14_gram555_run8Rows.map Grid.ofRows
private theorem box36653_14_gram555_run8_eq : (box36653_14_gram555_run0.bind (run row36653Orientation.signs 8 0x5062654264a054a042a0a450a250653053a840a5a054a083405154314380a360315065a853a840a6a685a354a054a083a64354804380a3605360652053a8a065a3644063a052)) = box36653_14_gram555_run8 := by decide +kernel

private def box36653_14_gram555_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram555_run8.bind (run row36653Orientation.signs 8 0x5062654264a054a042a0a450a250653053a840a5a054a083405154314380a360315065a853a840a6a685a354a054a083a64354804380))).map Grid.toRows)
private def box36653_14_gram555_run16 : Option (Grid 11) := box36653_14_gram555_run16Rows.map Grid.ofRows
private theorem box36653_14_gram555_run16_eq : (box36653_14_gram555_run8.bind (run row36653Orientation.signs 8 0x5062654264a054a042a0a450a250653053a840a5a054a083405154314380a360315065a853a840a6a685a354a054a083a64354804380)) = box36653_14_gram555_run16 := by decide +kernel

private def box36653_14_gram555_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram555_run16.bind (run row36653Orientation.signs 8 0x5062654264a054a042a0a450a250653053a840a5a054a083405154314380a360315065a853a8))).map Grid.toRows)
private def box36653_14_gram555_run24 : Option (Grid 11) := box36653_14_gram555_run24Rows.map Grid.ofRows
private theorem box36653_14_gram555_run24_eq : (box36653_14_gram555_run16.bind (run row36653Orientation.signs 8 0x5062654264a054a042a0a450a250653053a840a5a054a083405154314380a360315065a853a8)) = box36653_14_gram555_run24 := by decide +kernel

private def box36653_14_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram555_run24.bind (run row36653Orientation.signs 8 0x5062654264a054a042a0a450a250653053a840a5a054))).map Grid.toRows)
private def box36653_14_gram555_run32 : Option (Grid 11) := box36653_14_gram555_run32Rows.map Grid.ofRows
private theorem box36653_14_gram555_run32_eq : (box36653_14_gram555_run24.bind (run row36653Orientation.signs 8 0x5062654264a054a042a0a450a250653053a840a5a054)) = box36653_14_gram555_run32 := by decide +kernel

private def box36653_14_gram555_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram555_run32.bind (run row36653Orientation.signs 3 0x5062654264a0))).map Grid.toRows)
private def box36653_14_gram555_run40 : Option (Grid 11) := box36653_14_gram555_run40Rows.map Grid.ofRows
private theorem box36653_14_gram555_run40_eq : (box36653_14_gram555_run32.bind (run row36653Orientation.signs 3 0x5062654264a0)) = box36653_14_gram555_run40 := by decide +kernel

private theorem box36653_14_gram555_run : box36653_14_gram554_left.bind (run row36653Orientation.signs 43 0x5062654264a054a042a0a450a250653053a840a5a054a083405154314380a360315065a853a840a6a685a354a054a083a64354804380a3605360652053a8a065a3644063a05260524051643154803180815065206120) = box36653_14_gram555_run40 :=
  run_from_eq row36653Orientation.signs 8 35 0x5062654264a054a042a0a450a250653053a840a5a054a083405154314380a360315065a853a840a6a685a354a054a083a64354804380a3605360652053a8a065a3644063a05260524051643154803180815065206120 box36653_14_gram555_run0_eq (run_from_eq row36653Orientation.signs 8 27 0x5062654264a054a042a0a450a250653053a840a5a054a083405154314380a360315065a853a840a6a685a354a054a083a64354804380a3605360652053a8a065a3644063a052 box36653_14_gram555_run8_eq (run_from_eq row36653Orientation.signs 8 19 0x5062654264a054a042a0a450a250653053a840a5a054a083405154314380a360315065a853a840a6a685a354a054a083a64354804380 box36653_14_gram555_run16_eq (run_from_eq row36653Orientation.signs 8 11 0x5062654264a054a042a0a450a250653053a840a5a054a083405154314380a360315065a853a8 box36653_14_gram555_run24_eq (run_from_eq row36653Orientation.signs 8 3 0x5062654264a054a042a0a450a250653053a840a5a054 box36653_14_gram555_run32_eq (box36653_14_gram555_run40_eq)))))

def box36653_14_gram555 : Tree 11 := .close 43 0x5062654264a054a042a0a450a250653053a840a5a054a083405154314380a360315065a853a840a6a685a354a054a083a64354804380a3605360652053a8a065a3644063a05260524051643154803180815065206120
private theorem box36653_14_gram555_checked : box36653_14_gram555.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram554_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram555_run (by decide +kernel)

private def box36653_14_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram554_right.bind (run row36653Orientation.signs 8 0x408660a4a054a08360524051653153a8a685a354614364315431438065206120312053a840856184a3546052405165805480318053603260815021506520))).map Grid.toRows)
private def box36653_14_gram556_run0 : Option (Grid 11) := box36653_14_gram556_run0Rows.map Grid.ofRows
private theorem box36653_14_gram556_run0_eq : (box36653_14_gram554_right.bind (run row36653Orientation.signs 8 0x408660a4a054a08360524051653153a8a685a354614364315431438065206120312053a840856184a3546052405165805480318053603260815021506520)) = box36653_14_gram556_run0 := by decide +kernel

private def box36653_14_gram556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram556_run0.bind (run row36653Orientation.signs 8 0x408660a4a054a08360524051653153a8a685a354614364315431438065206120312053a840856184a35460524051))).map Grid.toRows)
private def box36653_14_gram556_run8 : Option (Grid 11) := box36653_14_gram556_run8Rows.map Grid.ofRows
private theorem box36653_14_gram556_run8_eq : (box36653_14_gram556_run0.bind (run row36653Orientation.signs 8 0x408660a4a054a08360524051653153a8a685a354614364315431438065206120312053a840856184a35460524051)) = box36653_14_gram556_run8 := by decide +kernel

private def box36653_14_gram556_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram556_run8.bind (run row36653Orientation.signs 8 0x408660a4a054a08360524051653153a8a685a35461436431543143806520))).map Grid.toRows)
private def box36653_14_gram556_run16 : Option (Grid 11) := box36653_14_gram556_run16Rows.map Grid.ofRows
private theorem box36653_14_gram556_run16_eq : (box36653_14_gram556_run8.bind (run row36653Orientation.signs 8 0x408660a4a054a08360524051653153a8a685a35461436431543143806520)) = box36653_14_gram556_run16 := by decide +kernel

private def box36653_14_gram556_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram556_run16.bind (run row36653Orientation.signs 7 0x408660a4a054a083605240516531))).map Grid.toRows)
private def box36653_14_gram556_run24 : Option (Grid 11) := box36653_14_gram556_run24Rows.map Grid.ofRows
private theorem box36653_14_gram556_run24_eq : (box36653_14_gram556_run16.bind (run row36653Orientation.signs 7 0x408660a4a054a083605240516531)) = box36653_14_gram556_run24 := by decide +kernel

private theorem box36653_14_gram556_run : box36653_14_gram554_right.bind (run row36653Orientation.signs 31 0x408660a4a054a08360524051653153a8a685a354614364315431438065206120312053a840856184a3546052405165805480318053603260815021506520) = box36653_14_gram556_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x408660a4a054a08360524051653153a8a685a354614364315431438065206120312053a840856184a3546052405165805480318053603260815021506520 box36653_14_gram556_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x408660a4a054a08360524051653153a8a685a354614364315431438065206120312053a840856184a35460524051 box36653_14_gram556_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x408660a4a054a08360524051653153a8a685a35461436431543143806520 box36653_14_gram556_run16_eq (box36653_14_gram556_run24_eq)))

def box36653_14_gram556 : Tree 11 := .close 31 0x408660a4a054a08360524051653153a8a685a354614364315431438065206120312053a840856184a3546052405165805480318053603260815021506520
private theorem box36653_14_gram556_checked : box36653_14_gram556.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram554_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram556_run (by decide +kernel)

def box36653_14_gram554 : Tree 11 := .split 33 0x65a853a8a6856184a64360524380652065a86052405164a054806520a083a643a05260524051652065a8a685a285a384a64360525480438053208210405154808150 0 5 (163680793849423) box36653_14_gram555 box36653_14_gram556
private theorem box36653_14_gram554_checked : box36653_14_gram554.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram553_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram554_run box36653_14_gram554_left_eq box36653_14_gram554_right_eq box36653_14_gram555_checked box36653_14_gram556_checked

private def box36653_14_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram553_right.bind (run row36653Orientation.signs 8 0x5062604161406120651040866143605240516431438065206120541040856184648360524051658054804380318081508130))).map Grid.toRows)
private def box36653_14_gram557_run0 : Option (Grid 11) := box36653_14_gram557_run0Rows.map Grid.ofRows
private theorem box36653_14_gram557_run0_eq : (box36653_14_gram553_right.bind (run row36653Orientation.signs 8 0x5062604161406120651040866143605240516431438065206120541040856184648360524051658054804380318081508130)) = box36653_14_gram557_run0 := by decide +kernel

private def box36653_14_gram557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram557_run0.bind (run row36653Orientation.signs 8 0x50626041614061206510408661436052405164314380652061205410408561846483))).map Grid.toRows)
private def box36653_14_gram557_run8 : Option (Grid 11) := box36653_14_gram557_run8Rows.map Grid.ofRows
private theorem box36653_14_gram557_run8_eq : (box36653_14_gram557_run0.bind (run row36653Orientation.signs 8 0x50626041614061206510408661436052405164314380652061205410408561846483)) = box36653_14_gram557_run8 := by decide +kernel

private def box36653_14_gram557_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram557_run8.bind (run row36653Orientation.signs 8 0x506260416140612065104086614360524051))).map Grid.toRows)
private def box36653_14_gram557_run16 : Option (Grid 11) := box36653_14_gram557_run16Rows.map Grid.ofRows
private theorem box36653_14_gram557_run16_eq : (box36653_14_gram557_run8.bind (run row36653Orientation.signs 8 0x506260416140612065104086614360524051)) = box36653_14_gram557_run16 := by decide +kernel

private def box36653_14_gram557_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram557_run16.bind (run row36653Orientation.signs 1 0x5062))).map Grid.toRows)
private def box36653_14_gram557_run24 : Option (Grid 11) := box36653_14_gram557_run24Rows.map Grid.ofRows
private theorem box36653_14_gram557_run24_eq : (box36653_14_gram557_run16.bind (run row36653Orientation.signs 1 0x5062)) = box36653_14_gram557_run24 := by decide +kernel

private theorem box36653_14_gram557_run : box36653_14_gram553_right.bind (run row36653Orientation.signs 25 0x5062604161406120651040866143605240516431438065206120541040856184648360524051658054804380318081508130) = box36653_14_gram557_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x5062604161406120651040866143605240516431438065206120541040856184648360524051658054804380318081508130 box36653_14_gram557_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x50626041614061206510408661436052405164314380652061205410408561846483 box36653_14_gram557_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x506260416140612065104086614360524051 box36653_14_gram557_run16_eq (box36653_14_gram557_run24_eq)))

def box36653_14_gram557 : Tree 11 := .close 25 0x5062604161406120651040866143605240516431438065206120541040856184648360524051658054804380318081508130
private theorem box36653_14_gram557_checked : box36653_14_gram557.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram553_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram557_run (by decide +kernel)

def box36653_14_gram553 : Tree 11 := .split 0 0x0 0 8 (126117719039902) box36653_14_gram554 box36653_14_gram557
private theorem box36653_14_gram553_checked : box36653_14_gram553.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram551_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram553_run box36653_14_gram553_left_eq box36653_14_gram553_right_eq box36653_14_gram554_checked box36653_14_gram557_checked

def box36653_14_gram551 : Tree 11 := .split 3 0x312032602150 5 8 (-126695877778564) box36653_14_gram552 box36653_14_gram553
private theorem box36653_14_gram551_checked : box36653_14_gram551.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram550_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram551_run box36653_14_gram551_left_eq box36653_14_gram551_right_eq box36653_14_gram552_checked box36653_14_gram553_checked

private def box36653_14_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram550_right.bind (run row36653Orientation.signs 8 0x652065a860a4a054a0834051a460a360a6406430541040a6a685a054a08360524051a360a64065205410a685a054a643605240514380652054104085a08460524051658054806520))).map Grid.toRows)
private def box36653_14_gram558_run0 : Option (Grid 11) := box36653_14_gram558_run0Rows.map Grid.ofRows
private theorem box36653_14_gram558_run0_eq : (box36653_14_gram550_right.bind (run row36653Orientation.signs 8 0x652065a860a4a054a0834051a460a360a6406430541040a6a685a054a08360524051a360a64065205410a685a054a643605240514380652054104085a08460524051658054806520)) = box36653_14_gram558_run0 := by decide +kernel

private def box36653_14_gram558_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram558_run0.bind (run row36653Orientation.signs 8 0x652065a860a4a054a0834051a460a360a6406430541040a6a685a054a08360524051a360a64065205410a685a054a6436052405143806520))).map Grid.toRows)
private def box36653_14_gram558_run8 : Option (Grid 11) := box36653_14_gram558_run8Rows.map Grid.ofRows
private theorem box36653_14_gram558_run8_eq : (box36653_14_gram558_run0.bind (run row36653Orientation.signs 8 0x652065a860a4a054a0834051a460a360a6406430541040a6a685a054a08360524051a360a64065205410a685a054a6436052405143806520)) = box36653_14_gram558_run8 := by decide +kernel

private def box36653_14_gram558_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram558_run8.bind (run row36653Orientation.signs 8 0x652065a860a4a054a0834051a460a360a6406430541040a6a685a054a08360524051a360a6406520))).map Grid.toRows)
private def box36653_14_gram558_run16 : Option (Grid 11) := box36653_14_gram558_run16Rows.map Grid.ofRows
private theorem box36653_14_gram558_run16_eq : (box36653_14_gram558_run8.bind (run row36653Orientation.signs 8 0x652065a860a4a054a0834051a460a360a6406430541040a6a685a054a08360524051a360a6406520)) = box36653_14_gram558_run16 := by decide +kernel

private def box36653_14_gram558_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram558_run16.bind (run row36653Orientation.signs 8 0x652065a860a4a054a0834051a460a360a6406430541040a6))).map Grid.toRows)
private def box36653_14_gram558_run24 : Option (Grid 11) := box36653_14_gram558_run24Rows.map Grid.ofRows
private theorem box36653_14_gram558_run24_eq : (box36653_14_gram558_run16.bind (run row36653Orientation.signs 8 0x652065a860a4a054a0834051a460a360a6406430541040a6)) = box36653_14_gram558_run24 := by decide +kernel

private def box36653_14_gram558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram558_run24.bind (run row36653Orientation.signs 4 0x652065a860a4a054))).map Grid.toRows)
private def box36653_14_gram558_run32 : Option (Grid 11) := box36653_14_gram558_run32Rows.map Grid.ofRows
private theorem box36653_14_gram558_run32_eq : (box36653_14_gram558_run24.bind (run row36653Orientation.signs 4 0x652065a860a4a054)) = box36653_14_gram558_run32 := by decide +kernel

private theorem box36653_14_gram558_run : box36653_14_gram550_right.bind (run row36653Orientation.signs 36 0x652065a860a4a054a0834051a460a360a6406430541040a6a685a054a08360524051a360a64065205410a685a054a643605240514380652054104085a08460524051658054806520) = box36653_14_gram558_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x652065a860a4a054a0834051a460a360a6406430541040a6a685a054a08360524051a360a64065205410a685a054a643605240514380652054104085a08460524051658054806520 box36653_14_gram558_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x652065a860a4a054a0834051a460a360a6406430541040a6a685a054a08360524051a360a64065205410a685a054a6436052405143806520 box36653_14_gram558_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x652065a860a4a054a0834051a460a360a6406430541040a6a685a054a08360524051a360a6406520 box36653_14_gram558_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x652065a860a4a054a0834051a460a360a6406430541040a6 box36653_14_gram558_run24_eq (box36653_14_gram558_run32_eq))))

def box36653_14_gram558 : Tree 11 := .close 36 0x652065a860a4a054a0834051a460a360a6406430541040a6a685a054a08360524051a360a64065205410a685a054a643605240514380652054104085a08460524051658054806520
private theorem box36653_14_gram558_checked : box36653_14_gram558.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram550_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram558_run (by decide +kernel)

def box36653_14_gram550 : Tree 11 := .split 0 0x0 0 5 (176009099206376) box36653_14_gram551 box36653_14_gram558
private theorem box36653_14_gram550_checked : box36653_14_gram550.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram549_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram550_run box36653_14_gram550_left_eq box36653_14_gram550_right_eq box36653_14_gram551_checked box36653_14_gram558_checked

private def box36653_14_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram549_right.bind (run row36653Orientation.signs 8 0x605460526450652054104085506260526580))).map Grid.toRows)
private def box36653_14_gram559_run0 : Option (Grid 11) := box36653_14_gram559_run0Rows.map Grid.ofRows
private theorem box36653_14_gram559_run0_eq : (box36653_14_gram549_right.bind (run row36653Orientation.signs 8 0x605460526450652054104085506260526580)) = box36653_14_gram559_run0 := by decide +kernel

private def box36653_14_gram559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram559_run0.bind (run row36653Orientation.signs 1 0x6054))).map Grid.toRows)
private def box36653_14_gram559_run8 : Option (Grid 11) := box36653_14_gram559_run8Rows.map Grid.ofRows
private theorem box36653_14_gram559_run8_eq : (box36653_14_gram559_run0.bind (run row36653Orientation.signs 1 0x6054)) = box36653_14_gram559_run8 := by decide +kernel

private theorem box36653_14_gram559_run : box36653_14_gram549_right.bind (run row36653Orientation.signs 9 0x605460526450652054104085506260526580) = box36653_14_gram559_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x605460526450652054104085506260526580 box36653_14_gram559_run0_eq (box36653_14_gram559_run8_eq)

def box36653_14_gram559 : Tree 11 := .close 9 0x605460526450652054104085506260526580
private theorem box36653_14_gram559_checked : box36653_14_gram559.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram549_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram559_run (by decide +kernel)

def box36653_14_gram549 : Tree 11 := .split 0 0x0 0 8 (150196171015146) box36653_14_gram550 box36653_14_gram559
private theorem box36653_14_gram549_checked : box36653_14_gram549.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram547_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram549_run box36653_14_gram549_left_eq box36653_14_gram549_right_eq box36653_14_gram550_checked box36653_14_gram559_checked

def box36653_14_gram547 : Tree 11 := .split 4 0x4085605240516580 5 8 (-151352488492470) box36653_14_gram548 box36653_14_gram549
theorem box36653_14_gram547_checked : box36653_14_gram547.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram499_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram547_run box36653_14_gram547_left_eq box36653_14_gram547_right_eq box36653_14_gram548_checked box36653_14_gram549_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
