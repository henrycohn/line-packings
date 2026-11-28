module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram2217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2189_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_13_gram2217_run0 : Option (Grid 11) := box17503_13_gram2217_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2217_run0_eq : (box17503_13_gram2189_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_13_gram2217_run0 := by decide +kernel

private theorem box17503_13_gram2217_run : box17503_13_gram2189_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_13_gram2217_run0 :=
  box17503_13_gram2217_run0_eq

private def box17503_13_gram2217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2217_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram2217_left : Option (Grid 11) := box17503_13_gram2217_leftRows.map Grid.ofRows
private theorem box17503_13_gram2217_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2217_run0 0 0 1 8 (128102879811978) false = box17503_13_gram2217_left := by decide +kernel

private def box17503_13_gram2217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2217_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram2217_right : Option (Grid 11) := box17503_13_gram2217_rightRows.map Grid.ofRows
private theorem box17503_13_gram2217_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2217_run0 0 0 1 8 (128102879811978) true = box17503_13_gram2217_right := by decide +kernel

private def box17503_13_gram2218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2217_left.bind (run row17503Orientation.signs 8 0x4031431040314310403143104031431093814031431054a891844381904184a040a1a0818031))).map Grid.toRows)
private def box17503_13_gram2218_run0 : Option (Grid 11) := box17503_13_gram2218_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2218_run0_eq : (box17503_13_gram2217_left.bind (run row17503Orientation.signs 8 0x4031431040314310403143104031431093814031431054a891844381904184a040a1a0818031)) = box17503_13_gram2218_run0 := by decide +kernel

private def box17503_13_gram2218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2218_run0.bind (run row17503Orientation.signs 8 0x40314310403143104031431040314310938140314310))).map Grid.toRows)
private def box17503_13_gram2218_run8 : Option (Grid 11) := box17503_13_gram2218_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2218_run8_eq : (box17503_13_gram2218_run0.bind (run row17503Orientation.signs 8 0x40314310403143104031431040314310938140314310)) = box17503_13_gram2218_run8 := by decide +kernel

private def box17503_13_gram2218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2218_run8.bind (run row17503Orientation.signs 3 0x403143104031))).map Grid.toRows)
private def box17503_13_gram2218_run16 : Option (Grid 11) := box17503_13_gram2218_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2218_run16_eq : (box17503_13_gram2218_run8.bind (run row17503Orientation.signs 3 0x403143104031)) = box17503_13_gram2218_run16 := by decide +kernel

private theorem box17503_13_gram2218_run : box17503_13_gram2217_left.bind (run row17503Orientation.signs 19 0x4031431040314310403143104031431093814031431054a891844381904184a040a1a0818031) = box17503_13_gram2218_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x4031431040314310403143104031431093814031431054a891844381904184a040a1a0818031 box17503_13_gram2218_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x40314310403143104031431040314310938140314310 box17503_13_gram2218_run8_eq (box17503_13_gram2218_run16_eq))

private def box17503_13_gram2218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2218_run16 0 0 1 10 (187858038704699) false).map Grid.toRows)
private def box17503_13_gram2218_left : Option (Grid 11) := box17503_13_gram2218_leftRows.map Grid.ofRows
private theorem box17503_13_gram2218_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2218_run16 0 0 1 10 (187858038704699) false = box17503_13_gram2218_left := by decide +kernel

private def box17503_13_gram2218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2218_run16 0 0 1 10 (187858038704699) true).map Grid.toRows)
private def box17503_13_gram2218_right : Option (Grid 11) := box17503_13_gram2218_rightRows.map Grid.ofRows
private theorem box17503_13_gram2218_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2218_run16 0 0 1 10 (187858038704699) true = box17503_13_gram2218_right := by decide +kernel

private def box17503_13_gram2219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2218_left.bind (run row17503Orientation.signs 8 0x50a4403143104031438184a0a310431050a840a1a981a081))).map Grid.toRows)
private def box17503_13_gram2219_run0 : Option (Grid 11) := box17503_13_gram2219_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2219_run0_eq : (box17503_13_gram2218_left.bind (run row17503Orientation.signs 8 0x50a4403143104031438184a0a310431050a840a1a981a081)) = box17503_13_gram2219_run0 := by decide +kernel

private def box17503_13_gram2219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2219_run0.bind (run row17503Orientation.signs 4 0x50a4403143104031))).map Grid.toRows)
private def box17503_13_gram2219_run8 : Option (Grid 11) := box17503_13_gram2219_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2219_run8_eq : (box17503_13_gram2219_run0.bind (run row17503Orientation.signs 4 0x50a4403143104031)) = box17503_13_gram2219_run8 := by decide +kernel

private theorem box17503_13_gram2219_run : box17503_13_gram2218_left.bind (run row17503Orientation.signs 12 0x50a4403143104031438184a0a310431050a840a1a981a081) = box17503_13_gram2219_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x50a4403143104031438184a0a310431050a840a1a981a081 box17503_13_gram2219_run0_eq (box17503_13_gram2219_run8_eq)

private def box17503_13_gram2219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2219_run8 0 0 8 10 (-14568752610478) false).map Grid.toRows)
private def box17503_13_gram2219_left : Option (Grid 11) := box17503_13_gram2219_leftRows.map Grid.ofRows
private theorem box17503_13_gram2219_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2219_run8 0 0 8 10 (-14568752610478) false = box17503_13_gram2219_left := by decide +kernel

private def box17503_13_gram2219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2219_run8 0 0 8 10 (-14568752610478) true).map Grid.toRows)
private def box17503_13_gram2219_right : Option (Grid 11) := box17503_13_gram2219_rightRows.map Grid.ofRows
private theorem box17503_13_gram2219_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2219_run8 0 0 8 10 (-14568752610478) true = box17503_13_gram2219_right := by decide +kernel

private def box17503_13_gram2220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2219_left.bind (run row17503Orientation.signs 8 0x80949052923132a021a09580a25095a893a890a850a89184a9434310))).map Grid.toRows)
private def box17503_13_gram2220_run0 : Option (Grid 11) := box17503_13_gram2220_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2220_run0_eq : (box17503_13_gram2219_left.bind (run row17503Orientation.signs 8 0x80949052923132a021a09580a25095a893a890a850a89184a9434310)) = box17503_13_gram2220_run0 := by decide +kernel

private def box17503_13_gram2220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2220_run0.bind (run row17503Orientation.signs 6 0x80949052923132a021a09580))).map Grid.toRows)
private def box17503_13_gram2220_run8 : Option (Grid 11) := box17503_13_gram2220_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2220_run8_eq : (box17503_13_gram2220_run0.bind (run row17503Orientation.signs 6 0x80949052923132a021a09580)) = box17503_13_gram2220_run8 := by decide +kernel

private theorem box17503_13_gram2220_run : box17503_13_gram2219_left.bind (run row17503Orientation.signs 14 0x80949052923132a021a09580a25095a893a890a850a89184a9434310) = box17503_13_gram2220_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x80949052923132a021a09580a25095a893a890a850a89184a9434310 box17503_13_gram2220_run0_eq (box17503_13_gram2220_run8_eq)

def box17503_13_gram2220 : Tree 11 := .close 14 0x80949052923132a021a09580a25095a893a890a850a89184a9434310
private theorem box17503_13_gram2220_checked : box17503_13_gram2220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2219_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2220_run (by decide +kernel)

private def box17503_13_gram2221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2219_right.bind (run row17503Orientation.signs 8 0x43104098809490626032438184319231403184a032a0a250a31093a891a850a8a28550a4a9434381a081403184a054a04310))).map Grid.toRows)
private def box17503_13_gram2221_run0 : Option (Grid 11) := box17503_13_gram2221_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2221_run0_eq : (box17503_13_gram2219_right.bind (run row17503Orientation.signs 8 0x43104098809490626032438184319231403184a032a0a250a31093a891a850a8a28550a4a9434381a081403184a054a04310)) = box17503_13_gram2221_run0 := by decide +kernel

private def box17503_13_gram2221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2221_run0.bind (run row17503Orientation.signs 8 0x43104098809490626032438184319231403184a032a0a250a31093a891a850a8a285))).map Grid.toRows)
private def box17503_13_gram2221_run8 : Option (Grid 11) := box17503_13_gram2221_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2221_run8_eq : (box17503_13_gram2221_run0.bind (run row17503Orientation.signs 8 0x43104098809490626032438184319231403184a032a0a250a31093a891a850a8a285)) = box17503_13_gram2221_run8 := by decide +kernel

private def box17503_13_gram2221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2221_run8.bind (run row17503Orientation.signs 8 0x431040988094906260324381843192314031))).map Grid.toRows)
private def box17503_13_gram2221_run16 : Option (Grid 11) := box17503_13_gram2221_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2221_run16_eq : (box17503_13_gram2221_run8.bind (run row17503Orientation.signs 8 0x431040988094906260324381843192314031)) = box17503_13_gram2221_run16 := by decide +kernel

private def box17503_13_gram2221_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2221_run16.bind (run row17503Orientation.signs 1 0x4310))).map Grid.toRows)
private def box17503_13_gram2221_run24 : Option (Grid 11) := box17503_13_gram2221_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2221_run24_eq : (box17503_13_gram2221_run16.bind (run row17503Orientation.signs 1 0x4310)) = box17503_13_gram2221_run24 := by decide +kernel

private theorem box17503_13_gram2221_run : box17503_13_gram2219_right.bind (run row17503Orientation.signs 25 0x43104098809490626032438184319231403184a032a0a250a31093a891a850a8a28550a4a9434381a081403184a054a04310) = box17503_13_gram2221_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x43104098809490626032438184319231403184a032a0a250a31093a891a850a8a28550a4a9434381a081403184a054a04310 box17503_13_gram2221_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x43104098809490626032438184319231403184a032a0a250a31093a891a850a8a285 box17503_13_gram2221_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x431040988094906260324381843192314031 box17503_13_gram2221_run16_eq (box17503_13_gram2221_run24_eq)))

def box17503_13_gram2221 : Tree 11 := .close 25 0x43104098809490626032438184319231403184a032a0a250a31093a891a850a8a28550a4a9434381a081403184a054a04310
private theorem box17503_13_gram2221_checked : box17503_13_gram2221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2219_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2221_run (by decide +kernel)

def box17503_13_gram2219 : Tree 11 := .split 12 0x50a4403143104031438184a0a310431050a840a1a981a081 8 10 (-14568752610478) box17503_13_gram2220 box17503_13_gram2221
private theorem box17503_13_gram2219_checked : box17503_13_gram2219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2218_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2219_run box17503_13_gram2219_left_eq box17503_13_gram2219_right_eq box17503_13_gram2220_checked box17503_13_gram2221_checked

private def box17503_13_gram2222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2218_right.bind (run row17503Orientation.signs 8 0x409880944093906260329231403121304310321021a551a4a293403154a032a0213093a891a890a850a4a293a9434381a27184a054a032a0a310431093a850a850a471a3a94340a1a271a941a341a0414310))).map Grid.toRows)
private def box17503_13_gram2222_run0 : Option (Grid 11) := box17503_13_gram2222_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2222_run0_eq : (box17503_13_gram2218_right.bind (run row17503Orientation.signs 8 0x409880944093906260329231403121304310321021a551a4a293403154a032a0213093a891a890a850a4a293a9434381a27184a054a032a0a310431093a850a850a471a3a94340a1a271a941a341a0414310)) = box17503_13_gram2222_run0 := by decide +kernel

private def box17503_13_gram2222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2222_run0.bind (run row17503Orientation.signs 8 0x409880944093906260329231403121304310321021a551a4a293403154a032a0213093a891a890a850a4a293a9434381a27184a054a032a0a310431093a850a850a4))).map Grid.toRows)
private def box17503_13_gram2222_run8 : Option (Grid 11) := box17503_13_gram2222_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2222_run8_eq : (box17503_13_gram2222_run0.bind (run row17503Orientation.signs 8 0x409880944093906260329231403121304310321021a551a4a293403154a032a0213093a891a890a850a4a293a9434381a27184a054a032a0a310431093a850a850a4)) = box17503_13_gram2222_run8 := by decide +kernel

private def box17503_13_gram2222_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2222_run8.bind (run row17503Orientation.signs 8 0x409880944093906260329231403121304310321021a551a4a293403154a032a0213093a891a890a850a4a293a9434381a271))).map Grid.toRows)
private def box17503_13_gram2222_run16 : Option (Grid 11) := box17503_13_gram2222_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2222_run16_eq : (box17503_13_gram2222_run8.bind (run row17503Orientation.signs 8 0x409880944093906260329231403121304310321021a551a4a293403154a032a0213093a891a890a850a4a293a9434381a271)) = box17503_13_gram2222_run16 := by decide +kernel

private def box17503_13_gram2222_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2222_run16.bind (run row17503Orientation.signs 8 0x409880944093906260329231403121304310321021a551a4a293403154a032a02130))).map Grid.toRows)
private def box17503_13_gram2222_run24 : Option (Grid 11) := box17503_13_gram2222_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2222_run24_eq : (box17503_13_gram2222_run16.bind (run row17503Orientation.signs 8 0x409880944093906260329231403121304310321021a551a4a293403154a032a02130)) = box17503_13_gram2222_run24 := by decide +kernel

private def box17503_13_gram2222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2222_run24.bind (run row17503Orientation.signs 8 0x409880944093906260329231403121304310))).map Grid.toRows)
private def box17503_13_gram2222_run32 : Option (Grid 11) := box17503_13_gram2222_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2222_run32_eq : (box17503_13_gram2222_run24.bind (run row17503Orientation.signs 8 0x409880944093906260329231403121304310)) = box17503_13_gram2222_run32 := by decide +kernel

private def box17503_13_gram2222_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2222_run32.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_13_gram2222_run40 : Option (Grid 11) := box17503_13_gram2222_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2222_run40_eq : (box17503_13_gram2222_run32.bind (run row17503Orientation.signs 1 0x4098)) = box17503_13_gram2222_run40 := by decide +kernel

private theorem box17503_13_gram2222_run : box17503_13_gram2218_right.bind (run row17503Orientation.signs 41 0x409880944093906260329231403121304310321021a551a4a293403154a032a0213093a891a890a850a4a293a9434381a27184a054a032a0a310431093a850a850a471a3a94340a1a271a941a341a0414310) = box17503_13_gram2222_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x409880944093906260329231403121304310321021a551a4a293403154a032a0213093a891a890a850a4a293a9434381a27184a054a032a0a310431093a850a850a471a3a94340a1a271a941a341a0414310 box17503_13_gram2222_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x409880944093906260329231403121304310321021a551a4a293403154a032a0213093a891a890a850a4a293a9434381a27184a054a032a0a310431093a850a850a4 box17503_13_gram2222_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x409880944093906260329231403121304310321021a551a4a293403154a032a0213093a891a890a850a4a293a9434381a271 box17503_13_gram2222_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x409880944093906260329231403121304310321021a551a4a293403154a032a02130 box17503_13_gram2222_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x409880944093906260329231403121304310 box17503_13_gram2222_run32_eq (box17503_13_gram2222_run40_eq)))))

def box17503_13_gram2222 : Tree 11 := .close 41 0x409880944093906260329231403121304310321021a551a4a293403154a032a0213093a891a890a850a4a293a9434381a27184a054a032a0a310431093a850a850a471a3a94340a1a271a941a341a0414310
private theorem box17503_13_gram2222_checked : box17503_13_gram2222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2218_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2222_run (by decide +kernel)

def box17503_13_gram2218 : Tree 11 := .split 19 0x4031431040314310403143104031431093814031431054a891844381904184a040a1a0818031 1 10 (187858038704699) box17503_13_gram2219 box17503_13_gram2222
private theorem box17503_13_gram2218_checked : box17503_13_gram2218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2217_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2218_run box17503_13_gram2218_left_eq box17503_13_gram2218_right_eq box17503_13_gram2219_checked box17503_13_gram2222_checked

private def box17503_13_gram2223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2217_right.bind (run row17503Orientation.signs 2 0x51838031))).map Grid.toRows)
private def box17503_13_gram2223_run0 : Option (Grid 11) := box17503_13_gram2223_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2223_run0_eq : (box17503_13_gram2217_right.bind (run row17503Orientation.signs 2 0x51838031)) = box17503_13_gram2223_run0 := by decide +kernel

private theorem box17503_13_gram2223_run : box17503_13_gram2217_right.bind (run row17503Orientation.signs 2 0x51838031) = box17503_13_gram2223_run0 :=
  box17503_13_gram2223_run0_eq

private def box17503_13_gram2223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2223_run0 0 0 1 10 (187858038704699) false).map Grid.toRows)
private def box17503_13_gram2223_left : Option (Grid 11) := box17503_13_gram2223_leftRows.map Grid.ofRows
private theorem box17503_13_gram2223_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2223_run0 0 0 1 10 (187858038704699) false = box17503_13_gram2223_left := by decide +kernel

private def box17503_13_gram2223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2223_run0 0 0 1 10 (187858038704699) true).map Grid.toRows)
private def box17503_13_gram2223_right : Option (Grid 11) := box17503_13_gram2223_rightRows.map Grid.ofRows
private theorem box17503_13_gram2223_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2223_run0 0 0 1 10 (187858038704699) true = box17503_13_gram2223_right := by decide +kernel

private def box17503_13_gram2224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2223_left.bind (run row17503Orientation.signs 7 0x51a454a1904151a4918484a1a081))).map Grid.toRows)
private def box17503_13_gram2224_run0 : Option (Grid 11) := box17503_13_gram2224_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2224_run0_eq : (box17503_13_gram2223_left.bind (run row17503Orientation.signs 7 0x51a454a1904151a4918484a1a081)) = box17503_13_gram2224_run0 := by decide +kernel

private theorem box17503_13_gram2224_run : box17503_13_gram2223_left.bind (run row17503Orientation.signs 7 0x51a454a1904151a4918484a1a081) = box17503_13_gram2224_run0 :=
  box17503_13_gram2224_run0_eq

private def box17503_13_gram2224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2224_run0 0 0 8 10 (-14568752610478) false).map Grid.toRows)
private def box17503_13_gram2224_left : Option (Grid 11) := box17503_13_gram2224_leftRows.map Grid.ofRows
private theorem box17503_13_gram2224_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2224_run0 0 0 8 10 (-14568752610478) false = box17503_13_gram2224_left := by decide +kernel

private def box17503_13_gram2224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2224_run0 0 0 8 10 (-14568752610478) true).map Grid.toRows)
private def box17503_13_gram2224_right : Option (Grid 11) := box17503_13_gram2224_rightRows.map Grid.ofRows
private theorem box17503_13_gram2224_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2224_run0 0 0 8 10 (-14568752610478) true = box17503_13_gram2224_right := by decide +kernel

private def box17503_13_gram2225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2224_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285a25151a454a151a454a195a851a8))).map Grid.toRows)
private def box17503_13_gram2225_run0 : Option (Grid 11) := box17503_13_gram2225_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2225_run0_eq : (box17503_13_gram2224_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285a25151a454a151a454a195a851a8)) = box17503_13_gram2225_run0 := by decide +kernel

private def box17503_13_gram2225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2225_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram2225_run8 : Option (Grid 11) := box17503_13_gram2225_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2225_run8_eq : (box17503_13_gram2225_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_13_gram2225_run8 := by decide +kernel

private def box17503_13_gram2225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2225_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram2225_run16 : Option (Grid 11) := box17503_13_gram2225_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2225_run16_eq : (box17503_13_gram2225_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0)) = box17503_13_gram2225_run16 := by decide +kernel

private theorem box17503_13_gram2225_run : box17503_13_gram2224_left.bind (run row17503Orientation.signs 24 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285a25151a454a151a454a195a851a8) = box17503_13_gram2225_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285a25151a454a151a454a195a851a8 box17503_13_gram2225_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_13_gram2225_run8_eq (box17503_13_gram2225_run16_eq))

private def box17503_13_gram2225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2225_run16 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2225_left : Option (Grid 11) := box17503_13_gram2225_leftRows.map Grid.ofRows
private theorem box17503_13_gram2225_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2225_run16 0 0 1 8 (140125040652363) false = box17503_13_gram2225_left := by decide +kernel

private def box17503_13_gram2225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2225_run16 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2225_right : Option (Grid 11) := box17503_13_gram2225_rightRows.map Grid.ofRows
private theorem box17503_13_gram2225_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2225_run16 0 0 1 8 (140125040652363) true = box17503_13_gram2225_right := by decide +kernel

private def box17503_13_gram2226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2225_left.bind (run row17503Orientation.signs 8 0x431040989052958092a890a8a28592a3a943a9819381438182a032a050a850a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2226_run0 : Option (Grid 11) := box17503_13_gram2226_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2226_run0_eq : (box17503_13_gram2225_left.bind (run row17503Orientation.signs 8 0x431040989052958092a890a8a28592a3a943a9819381438182a032a050a850a4918484a140a1a381a0818031)) = box17503_13_gram2226_run0 := by decide +kernel

private def box17503_13_gram2226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2226_run0.bind (run row17503Orientation.signs 8 0x431040989052958092a890a8a28592a3a943a9819381438182a032a0))).map Grid.toRows)
private def box17503_13_gram2226_run8 : Option (Grid 11) := box17503_13_gram2226_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2226_run8_eq : (box17503_13_gram2226_run0.bind (run row17503Orientation.signs 8 0x431040989052958092a890a8a28592a3a943a9819381438182a032a0)) = box17503_13_gram2226_run8 := by decide +kernel

private def box17503_13_gram2226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2226_run8.bind (run row17503Orientation.signs 6 0x431040989052958092a890a8))).map Grid.toRows)
private def box17503_13_gram2226_run16 : Option (Grid 11) := box17503_13_gram2226_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2226_run16_eq : (box17503_13_gram2226_run8.bind (run row17503Orientation.signs 6 0x431040989052958092a890a8)) = box17503_13_gram2226_run16 := by decide +kernel

private theorem box17503_13_gram2226_run : box17503_13_gram2225_left.bind (run row17503Orientation.signs 22 0x431040989052958092a890a8a28592a3a943a9819381438182a032a050a850a4918484a140a1a381a0818031) = box17503_13_gram2226_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x431040989052958092a890a8a28592a3a943a9819381438182a032a050a850a4918484a140a1a381a0818031 box17503_13_gram2226_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x431040989052958092a890a8a28592a3a943a9819381438182a032a0 box17503_13_gram2226_run8_eq (box17503_13_gram2226_run16_eq))

def box17503_13_gram2226 : Tree 11 := .close 22 0x431040989052958092a890a8a28592a3a943a9819381438182a032a050a850a4918484a140a1a381a0818031
private theorem box17503_13_gram2226_checked : box17503_13_gram2226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2225_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2226_run (by decide +kernel)

private def box17503_13_gram2227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2225_right.bind (run row17503Orientation.signs 8 0x905250a19541a04195809180409851a45092905254a192a890a8a28595a392a3a94382a093a853a851a850a8a2859184a94384a1a981a38193814381a0815081803182a0))).map Grid.toRows)
private def box17503_13_gram2227_run0 : Option (Grid 11) := box17503_13_gram2227_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2227_run0_eq : (box17503_13_gram2225_right.bind (run row17503Orientation.signs 8 0x905250a19541a04195809180409851a45092905254a192a890a8a28595a392a3a94382a093a853a851a850a8a2859184a94384a1a981a38193814381a0815081803182a0)) = box17503_13_gram2227_run0 := by decide +kernel

private def box17503_13_gram2227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2227_run0.bind (run row17503Orientation.signs 8 0x905250a19541a04195809180409851a45092905254a192a890a8a28595a392a3a94382a093a853a851a850a8a2859184a94384a1))).map Grid.toRows)
private def box17503_13_gram2227_run8 : Option (Grid 11) := box17503_13_gram2227_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2227_run8_eq : (box17503_13_gram2227_run0.bind (run row17503Orientation.signs 8 0x905250a19541a04195809180409851a45092905254a192a890a8a28595a392a3a94382a093a853a851a850a8a2859184a94384a1)) = box17503_13_gram2227_run8 := by decide +kernel

private def box17503_13_gram2227_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2227_run8.bind (run row17503Orientation.signs 8 0x905250a19541a04195809180409851a45092905254a192a890a8a28595a392a3a94382a0))).map Grid.toRows)
private def box17503_13_gram2227_run16 : Option (Grid 11) := box17503_13_gram2227_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2227_run16_eq : (box17503_13_gram2227_run8.bind (run row17503Orientation.signs 8 0x905250a19541a04195809180409851a45092905254a192a890a8a28595a392a3a94382a0)) = box17503_13_gram2227_run16 := by decide +kernel

private def box17503_13_gram2227_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2227_run16.bind (run row17503Orientation.signs 8 0x905250a19541a04195809180409851a450929052))).map Grid.toRows)
private def box17503_13_gram2227_run24 : Option (Grid 11) := box17503_13_gram2227_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2227_run24_eq : (box17503_13_gram2227_run16.bind (run row17503Orientation.signs 8 0x905250a19541a04195809180409851a450929052)) = box17503_13_gram2227_run24 := by decide +kernel

private def box17503_13_gram2227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2227_run24.bind (run row17503Orientation.signs 2 0x905250a1))).map Grid.toRows)
private def box17503_13_gram2227_run32 : Option (Grid 11) := box17503_13_gram2227_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2227_run32_eq : (box17503_13_gram2227_run24.bind (run row17503Orientation.signs 2 0x905250a1)) = box17503_13_gram2227_run32 := by decide +kernel

private theorem box17503_13_gram2227_run : box17503_13_gram2225_right.bind (run row17503Orientation.signs 34 0x905250a19541a04195809180409851a45092905254a192a890a8a28595a392a3a94382a093a853a851a850a8a2859184a94384a1a981a38193814381a0815081803182a0) = box17503_13_gram2227_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x905250a19541a04195809180409851a45092905254a192a890a8a28595a392a3a94382a093a853a851a850a8a2859184a94384a1a981a38193814381a0815081803182a0 box17503_13_gram2227_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x905250a19541a04195809180409851a45092905254a192a890a8a28595a392a3a94382a093a853a851a850a8a2859184a94384a1 box17503_13_gram2227_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x905250a19541a04195809180409851a45092905254a192a890a8a28595a392a3a94382a0 box17503_13_gram2227_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x905250a19541a04195809180409851a450929052 box17503_13_gram2227_run24_eq (box17503_13_gram2227_run32_eq))))

def box17503_13_gram2227 : Tree 11 := .close 34 0x905250a19541a04195809180409851a45092905254a192a890a8a28595a392a3a94382a093a853a851a850a8a2859184a94384a1a981a38193814381a0815081803182a0
private theorem box17503_13_gram2227_checked : box17503_13_gram2227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2225_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2227_run (by decide +kernel)

def box17503_13_gram2225 : Tree 11 := .split 24 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285a25151a454a151a454a195a851a8 1 8 (140125040652363) box17503_13_gram2226 box17503_13_gram2227
private theorem box17503_13_gram2225_checked : box17503_13_gram2225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2224_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2225_run box17503_13_gram2225_left_eq box17503_13_gram2225_right_eq box17503_13_gram2226_checked box17503_13_gram2227_checked

private def box17503_13_gram2228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2224_right.bind (run row17503Orientation.signs 8 0x328582a0a25151a454a151a454a195a853a851a887a5a285918484a1a081))).map Grid.toRows)
private def box17503_13_gram2228_run0 : Option (Grid 11) := box17503_13_gram2228_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2228_run0_eq : (box17503_13_gram2224_right.bind (run row17503Orientation.signs 8 0x328582a0a25151a454a151a454a195a853a851a887a5a285918484a1a081)) = box17503_13_gram2228_run0 := by decide +kernel

private def box17503_13_gram2228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2228_run0.bind (run row17503Orientation.signs 7 0x328582a0a25151a454a151a454a1))).map Grid.toRows)
private def box17503_13_gram2228_run8 : Option (Grid 11) := box17503_13_gram2228_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2228_run8_eq : (box17503_13_gram2228_run0.bind (run row17503Orientation.signs 7 0x328582a0a25151a454a151a454a1)) = box17503_13_gram2228_run8 := by decide +kernel

private theorem box17503_13_gram2228_run : box17503_13_gram2224_right.bind (run row17503Orientation.signs 15 0x328582a0a25151a454a151a454a195a853a851a887a5a285918484a1a081) = box17503_13_gram2228_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x328582a0a25151a454a151a454a195a853a851a887a5a285918484a1a081 box17503_13_gram2228_run0_eq (box17503_13_gram2228_run8_eq)

private def box17503_13_gram2228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2228_run8 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2228_left : Option (Grid 11) := box17503_13_gram2228_leftRows.map Grid.ofRows
private theorem box17503_13_gram2228_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2228_run8 0 0 1 8 (140125040652363) false = box17503_13_gram2228_left := by decide +kernel

private def box17503_13_gram2228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2228_run8 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2228_right : Option (Grid 11) := box17503_13_gram2228_rightRows.map Grid.ofRows
private theorem box17503_13_gram2228_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2228_run8 0 0 1 8 (140125040652363) true = box17503_13_gram2228_right := by decide +kernel

private def box17503_13_gram2229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2228_left.bind (run row17503Orientation.signs 8 0x97619721213061207210321072a861982154605497a3a2934293a9438692659242519231403154a082a032a095802130431093a890a870a8429851a4918487a3a94343814081a251a941923184a054a082a032a0a380431051a850a850a49184708340a19381a081a25180312130))).map Grid.toRows)
private def box17503_13_gram2229_run0 : Option (Grid 11) := box17503_13_gram2229_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2229_run0_eq : (box17503_13_gram2228_left.bind (run row17503Orientation.signs 8 0x97619721213061207210321072a861982154605497a3a2934293a9438692659242519231403154a082a032a095802130431093a890a870a8429851a4918487a3a94343814081a251a941923184a054a082a032a0a380431051a850a850a49184708340a19381a081a25180312130)) = box17503_13_gram2229_run0 := by decide +kernel

private def box17503_13_gram2229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2229_run0.bind (run row17503Orientation.signs 8 0x97619721213061207210321072a861982154605497a3a2934293a9438692659242519231403154a082a032a095802130431093a890a870a8429851a4918487a3a94343814081a251a941923184a054a082a032a0a380431051a850a850a4))).map Grid.toRows)
private def box17503_13_gram2229_run8 : Option (Grid 11) := box17503_13_gram2229_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2229_run8_eq : (box17503_13_gram2229_run0.bind (run row17503Orientation.signs 8 0x97619721213061207210321072a861982154605497a3a2934293a9438692659242519231403154a082a032a095802130431093a890a870a8429851a4918487a3a94343814081a251a941923184a054a082a032a0a380431051a850a850a4)) = box17503_13_gram2229_run8 := by decide +kernel

private def box17503_13_gram2229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2229_run8.bind (run row17503Orientation.signs 8 0x97619721213061207210321072a861982154605497a3a2934293a9438692659242519231403154a082a032a095802130431093a890a870a8429851a4918487a3a94343814081a251a941923184a0))).map Grid.toRows)
private def box17503_13_gram2229_run16 : Option (Grid 11) := box17503_13_gram2229_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2229_run16_eq : (box17503_13_gram2229_run8.bind (run row17503Orientation.signs 8 0x97619721213061207210321072a861982154605497a3a2934293a9438692659242519231403154a082a032a095802130431093a890a870a8429851a4918487a3a94343814081a251a941923184a0)) = box17503_13_gram2229_run16 := by decide +kernel

private def box17503_13_gram2229_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2229_run16.bind (run row17503Orientation.signs 8 0x97619721213061207210321072a861982154605497a3a2934293a9438692659242519231403154a082a032a095802130431093a890a870a8429851a49184))).map Grid.toRows)
private def box17503_13_gram2229_run24 : Option (Grid 11) := box17503_13_gram2229_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2229_run24_eq : (box17503_13_gram2229_run16.bind (run row17503Orientation.signs 8 0x97619721213061207210321072a861982154605497a3a2934293a9438692659242519231403154a082a032a095802130431093a890a870a8429851a49184)) = box17503_13_gram2229_run24 := by decide +kernel

private def box17503_13_gram2229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2229_run24.bind (run row17503Orientation.signs 8 0x97619721213061207210321072a861982154605497a3a2934293a9438692659242519231403154a082a032a09580))).map Grid.toRows)
private def box17503_13_gram2229_run32 : Option (Grid 11) := box17503_13_gram2229_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2229_run32_eq : (box17503_13_gram2229_run24.bind (run row17503Orientation.signs 8 0x97619721213061207210321072a861982154605497a3a2934293a9438692659242519231403154a082a032a09580)) = box17503_13_gram2229_run32 := by decide +kernel

private def box17503_13_gram2229_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2229_run32.bind (run row17503Orientation.signs 8 0x97619721213061207210321072a861982154605497a3a2934293a9438692))).map Grid.toRows)
private def box17503_13_gram2229_run40 : Option (Grid 11) := box17503_13_gram2229_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2229_run40_eq : (box17503_13_gram2229_run32.bind (run row17503Orientation.signs 8 0x97619721213061207210321072a861982154605497a3a2934293a9438692)) = box17503_13_gram2229_run40 := by decide +kernel

private def box17503_13_gram2229_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2229_run40.bind (run row17503Orientation.signs 7 0x97619721213061207210321072a8))).map Grid.toRows)
private def box17503_13_gram2229_run48 : Option (Grid 11) := box17503_13_gram2229_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2229_run48_eq : (box17503_13_gram2229_run40.bind (run row17503Orientation.signs 7 0x97619721213061207210321072a8)) = box17503_13_gram2229_run48 := by decide +kernel

private theorem box17503_13_gram2229_run : box17503_13_gram2228_left.bind (run row17503Orientation.signs 55 0x97619721213061207210321072a861982154605497a3a2934293a9438692659242519231403154a082a032a095802130431093a890a870a8429851a4918487a3a94343814081a251a941923184a054a082a032a0a380431051a850a850a49184708340a19381a081a25180312130) = box17503_13_gram2229_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x97619721213061207210321072a861982154605497a3a2934293a9438692659242519231403154a082a032a095802130431093a890a870a8429851a4918487a3a94343814081a251a941923184a054a082a032a0a380431051a850a850a49184708340a19381a081a25180312130 box17503_13_gram2229_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x97619721213061207210321072a861982154605497a3a2934293a9438692659242519231403154a082a032a095802130431093a890a870a8429851a4918487a3a94343814081a251a941923184a054a082a032a0a380431051a850a850a4 box17503_13_gram2229_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x97619721213061207210321072a861982154605497a3a2934293a9438692659242519231403154a082a032a095802130431093a890a870a8429851a4918487a3a94343814081a251a941923184a0 box17503_13_gram2229_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x97619721213061207210321072a861982154605497a3a2934293a9438692659242519231403154a082a032a095802130431093a890a870a8429851a49184 box17503_13_gram2229_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x97619721213061207210321072a861982154605497a3a2934293a9438692659242519231403154a082a032a09580 box17503_13_gram2229_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x97619721213061207210321072a861982154605497a3a2934293a9438692 box17503_13_gram2229_run40_eq (box17503_13_gram2229_run48_eq))))))

def box17503_13_gram2229 : Tree 11 := .close 55 0x97619721213061207210321072a861982154605497a3a2934293a9438692659242519231403154a082a032a095802130431093a890a870a8429851a4918487a3a94343814081a251a941923184a054a082a032a0a380431051a850a850a49184708340a19381a081a25180312130
private theorem box17503_13_gram2229_checked : box17503_13_gram2229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2228_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2229_run (by decide +kernel)

private def box17503_13_gram2230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2228_right.bind (run row17503Orientation.signs 8 0x312021544293321042a5a293219354a1321051a492a3219354a1a25132a02130a293a251425132a093a851a89184a94384a1a981a38193814381a081a25180312130))).map Grid.toRows)
private def box17503_13_gram2230_run0 : Option (Grid 11) := box17503_13_gram2230_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2230_run0_eq : (box17503_13_gram2228_right.bind (run row17503Orientation.signs 8 0x312021544293321042a5a293219354a1321051a492a3219354a1a25132a02130a293a251425132a093a851a89184a94384a1a981a38193814381a081a25180312130)) = box17503_13_gram2230_run0 := by decide +kernel

private def box17503_13_gram2230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2230_run0.bind (run row17503Orientation.signs 8 0x312021544293321042a5a293219354a1321051a492a3219354a1a25132a02130a293a251425132a093a851a89184a94384a1))).map Grid.toRows)
private def box17503_13_gram2230_run8 : Option (Grid 11) := box17503_13_gram2230_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2230_run8_eq : (box17503_13_gram2230_run0.bind (run row17503Orientation.signs 8 0x312021544293321042a5a293219354a1321051a492a3219354a1a25132a02130a293a251425132a093a851a89184a94384a1)) = box17503_13_gram2230_run8 := by decide +kernel

private def box17503_13_gram2230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2230_run8.bind (run row17503Orientation.signs 8 0x312021544293321042a5a293219354a1321051a492a3219354a1a25132a02130a293))).map Grid.toRows)
private def box17503_13_gram2230_run16 : Option (Grid 11) := box17503_13_gram2230_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2230_run16_eq : (box17503_13_gram2230_run8.bind (run row17503Orientation.signs 8 0x312021544293321042a5a293219354a1321051a492a3219354a1a25132a02130a293)) = box17503_13_gram2230_run16 := by decide +kernel

private def box17503_13_gram2230_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2230_run16.bind (run row17503Orientation.signs 8 0x312021544293321042a5a293219354a13210))).map Grid.toRows)
private def box17503_13_gram2230_run24 : Option (Grid 11) := box17503_13_gram2230_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2230_run24_eq : (box17503_13_gram2230_run16.bind (run row17503Orientation.signs 8 0x312021544293321042a5a293219354a13210)) = box17503_13_gram2230_run24 := by decide +kernel

private def box17503_13_gram2230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2230_run24.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_13_gram2230_run32 : Option (Grid 11) := box17503_13_gram2230_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2230_run32_eq : (box17503_13_gram2230_run24.bind (run row17503Orientation.signs 1 0x3120)) = box17503_13_gram2230_run32 := by decide +kernel

private theorem box17503_13_gram2230_run : box17503_13_gram2228_right.bind (run row17503Orientation.signs 33 0x312021544293321042a5a293219354a1321051a492a3219354a1a25132a02130a293a251425132a093a851a89184a94384a1a981a38193814381a081a25180312130) = box17503_13_gram2230_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x312021544293321042a5a293219354a1321051a492a3219354a1a25132a02130a293a251425132a093a851a89184a94384a1a981a38193814381a081a25180312130 box17503_13_gram2230_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x312021544293321042a5a293219354a1321051a492a3219354a1a25132a02130a293a251425132a093a851a89184a94384a1 box17503_13_gram2230_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x312021544293321042a5a293219354a1321051a492a3219354a1a25132a02130a293 box17503_13_gram2230_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x312021544293321042a5a293219354a13210 box17503_13_gram2230_run24_eq (box17503_13_gram2230_run32_eq))))

def box17503_13_gram2230 : Tree 11 := .close 33 0x312021544293321042a5a293219354a1321051a492a3219354a1a25132a02130a293a251425132a093a851a89184a94384a1a981a38193814381a081a25180312130
private theorem box17503_13_gram2230_checked : box17503_13_gram2230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2228_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2230_run (by decide +kernel)

def box17503_13_gram2228 : Tree 11 := .split 15 0x328582a0a25151a454a151a454a195a853a851a887a5a285918484a1a081 1 8 (140125040652363) box17503_13_gram2229 box17503_13_gram2230
private theorem box17503_13_gram2228_checked : box17503_13_gram2228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2224_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2228_run box17503_13_gram2228_left_eq box17503_13_gram2228_right_eq box17503_13_gram2229_checked box17503_13_gram2230_checked

def box17503_13_gram2224 : Tree 11 := .split 7 0x51a454a1904151a4918484a1a081 8 10 (-14568752610478) box17503_13_gram2225 box17503_13_gram2228
private theorem box17503_13_gram2224_checked : box17503_13_gram2224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2223_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2224_run box17503_13_gram2224_left_eq box17503_13_gram2224_right_eq box17503_13_gram2225_checked box17503_13_gram2228_checked

private def box17503_13_gram2231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2223_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a454a151a454a151a49041a310718387a140a1a041a031))).map Grid.toRows)
private def box17503_13_gram2231_run0 : Option (Grid 11) := box17503_13_gram2231_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2231_run0_eq : (box17503_13_gram2223_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a454a151a454a151a49041a310718387a140a1a041a031)) = box17503_13_gram2231_run0 := by decide +kernel

private def box17503_13_gram2231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2231_run0.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a454a151a454a1))).map Grid.toRows)
private def box17503_13_gram2231_run8 : Option (Grid 11) := box17503_13_gram2231_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2231_run8_eq : (box17503_13_gram2231_run0.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a454a151a454a1)) = box17503_13_gram2231_run8 := by decide +kernel

private theorem box17503_13_gram2231_run : box17503_13_gram2223_right.bind (run row17503Orientation.signs 16 0x51a454a151a454a151a454a151a454a151a49041a310718387a140a1a041a031) = box17503_13_gram2231_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x51a454a151a454a151a454a151a454a151a49041a310718387a140a1a041a031 box17503_13_gram2231_run0_eq (box17503_13_gram2231_run8_eq)

private def box17503_13_gram2231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2231_run8 0 0 8 10 (-14568752610478) false).map Grid.toRows)
private def box17503_13_gram2231_left : Option (Grid 11) := box17503_13_gram2231_leftRows.map Grid.ofRows
private theorem box17503_13_gram2231_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2231_run8 0 0 8 10 (-14568752610478) false = box17503_13_gram2231_left := by decide +kernel

private def box17503_13_gram2231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2231_run8 0 0 8 10 (-14568752610478) true).map Grid.toRows)
private def box17503_13_gram2231_right : Option (Grid 11) := box17503_13_gram2231_rightRows.map Grid.ofRows
private theorem box17503_13_gram2231_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2231_run8 0 0 8 10 (-14568752610478) true = box17503_13_gram2231_right := by decide +kernel

private def box17503_13_gram2232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2231_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a087a3a27195a8a285a183718387a1))).map Grid.toRows)
private def box17503_13_gram2232_run0 : Option (Grid 11) := box17503_13_gram2232_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2232_run0_eq : (box17503_13_gram2231_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a087a3a27195a8a285a183718387a1)) = box17503_13_gram2232_run0 := by decide +kernel

private def box17503_13_gram2232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2232_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram2232_run8 : Option (Grid 11) := box17503_13_gram2232_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2232_run8_eq : (box17503_13_gram2232_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285)) = box17503_13_gram2232_run8 := by decide +kernel

private def box17503_13_gram2232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2232_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_13_gram2232_run16 : Option (Grid 11) := box17503_13_gram2232_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2232_run16_eq : (box17503_13_gram2232_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_13_gram2232_run16 := by decide +kernel

private theorem box17503_13_gram2232_run : box17503_13_gram2231_left.bind (run row17503Orientation.signs 17 0xa28582a0a28582a0a28582a0a28582a0a28582a087a3a27195a8a285a183718387a1) = box17503_13_gram2232_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a28582a087a3a27195a8a285a183718387a1 box17503_13_gram2232_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a285 box17503_13_gram2232_run8_eq (box17503_13_gram2232_run16_eq))

private def box17503_13_gram2232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2232_run16 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2232_left : Option (Grid 11) := box17503_13_gram2232_leftRows.map Grid.ofRows
private theorem box17503_13_gram2232_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2232_run16 0 0 1 8 (140125040652363) false = box17503_13_gram2232_left := by decide +kernel

private def box17503_13_gram2232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2232_run16 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2232_right : Option (Grid 11) := box17503_13_gram2232_rightRows.map Grid.ofRows
private theorem box17503_13_gram2232_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2232_run16 0 0 1 8 (140125040652363) true = box17503_13_gram2232_right := by decide +kernel

private def box17503_13_gram2233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2232_left.bind (run row17503Orientation.signs 8 0x8094905292a850a8a285928595a3a943a9819381438182a053a850a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2233_run0 : Option (Grid 11) := box17503_13_gram2233_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2233_run0_eq : (box17503_13_gram2232_left.bind (run row17503Orientation.signs 8 0x8094905292a850a8a285928595a3a943a9819381438182a053a850a4918484a140a1a381a0818031)) = box17503_13_gram2233_run0 := by decide +kernel

private def box17503_13_gram2233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2233_run0.bind (run row17503Orientation.signs 8 0x8094905292a850a8a285928595a3a943a9819381438182a0))).map Grid.toRows)
private def box17503_13_gram2233_run8 : Option (Grid 11) := box17503_13_gram2233_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2233_run8_eq : (box17503_13_gram2233_run0.bind (run row17503Orientation.signs 8 0x8094905292a850a8a285928595a3a943a9819381438182a0)) = box17503_13_gram2233_run8 := by decide +kernel

private def box17503_13_gram2233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2233_run8.bind (run row17503Orientation.signs 4 0x8094905292a850a8))).map Grid.toRows)
private def box17503_13_gram2233_run16 : Option (Grid 11) := box17503_13_gram2233_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2233_run16_eq : (box17503_13_gram2233_run8.bind (run row17503Orientation.signs 4 0x8094905292a850a8)) = box17503_13_gram2233_run16 := by decide +kernel

private theorem box17503_13_gram2233_run : box17503_13_gram2232_left.bind (run row17503Orientation.signs 20 0x8094905292a850a8a285928595a3a943a9819381438182a053a850a4918484a140a1a381a0818031) = box17503_13_gram2233_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292a850a8a285928595a3a943a9819381438182a053a850a4918484a140a1a381a0818031 box17503_13_gram2233_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a850a8a285928595a3a943a9819381438182a0 box17503_13_gram2233_run8_eq (box17503_13_gram2233_run16_eq))

def box17503_13_gram2233 : Tree 11 := .close 20 0x8094905292a850a8a285928595a3a943a9819381438182a053a850a4918484a140a1a381a0818031
private theorem box17503_13_gram2233_checked : box17503_13_gram2233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2232_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2233_run (by decide +kernel)

private def box17503_13_gram2234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2232_right.bind (run row17503Orientation.signs 8 0x80944093905284a140a1438193a892a890a8a28595a392a3a183a94384a1a98193814381a37182a053a891a850a89184a1837183a08387a184a1a38150818031))).map Grid.toRows)
private def box17503_13_gram2234_run0 : Option (Grid 11) := box17503_13_gram2234_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2234_run0_eq : (box17503_13_gram2232_right.bind (run row17503Orientation.signs 8 0x80944093905284a140a1438193a892a890a8a28595a392a3a183a94384a1a98193814381a37182a053a891a850a89184a1837183a08387a184a1a38150818031)) = box17503_13_gram2234_run0 := by decide +kernel

private def box17503_13_gram2234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2234_run0.bind (run row17503Orientation.signs 8 0x80944093905284a140a1438193a892a890a8a28595a392a3a183a94384a1a98193814381a37182a053a891a850a89184))).map Grid.toRows)
private def box17503_13_gram2234_run8 : Option (Grid 11) := box17503_13_gram2234_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2234_run8_eq : (box17503_13_gram2234_run0.bind (run row17503Orientation.signs 8 0x80944093905284a140a1438193a892a890a8a28595a392a3a183a94384a1a98193814381a37182a053a891a850a89184)) = box17503_13_gram2234_run8 := by decide +kernel

private def box17503_13_gram2234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2234_run8.bind (run row17503Orientation.signs 8 0x80944093905284a140a1438193a892a890a8a28595a392a3a183a94384a1a981))).map Grid.toRows)
private def box17503_13_gram2234_run16 : Option (Grid 11) := box17503_13_gram2234_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2234_run16_eq : (box17503_13_gram2234_run8.bind (run row17503Orientation.signs 8 0x80944093905284a140a1438193a892a890a8a28595a392a3a183a94384a1a981)) = box17503_13_gram2234_run16 := by decide +kernel

private def box17503_13_gram2234_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2234_run16.bind (run row17503Orientation.signs 8 0x80944093905284a140a1438193a892a8))).map Grid.toRows)
private def box17503_13_gram2234_run24 : Option (Grid 11) := box17503_13_gram2234_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2234_run24_eq : (box17503_13_gram2234_run16.bind (run row17503Orientation.signs 8 0x80944093905284a140a1438193a892a8)) = box17503_13_gram2234_run24 := by decide +kernel

private theorem box17503_13_gram2234_run : box17503_13_gram2232_right.bind (run row17503Orientation.signs 32 0x80944093905284a140a1438193a892a890a8a28595a392a3a183a94384a1a98193814381a37182a053a891a850a89184a1837183a08387a184a1a38150818031) = box17503_13_gram2234_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x80944093905284a140a1438193a892a890a8a28595a392a3a183a94384a1a98193814381a37182a053a891a850a89184a1837183a08387a184a1a38150818031 box17503_13_gram2234_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x80944093905284a140a1438193a892a890a8a28595a392a3a183a94384a1a98193814381a37182a053a891a850a89184 box17503_13_gram2234_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x80944093905284a140a1438193a892a890a8a28595a392a3a183a94384a1a981 box17503_13_gram2234_run16_eq (box17503_13_gram2234_run24_eq)))

def box17503_13_gram2234 : Tree 11 := .close 32 0x80944093905284a140a1438193a892a890a8a28595a392a3a183a94384a1a98193814381a37182a053a891a850a89184a1837183a08387a184a1a38150818031
private theorem box17503_13_gram2234_checked : box17503_13_gram2234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2232_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2234_run (by decide +kernel)

def box17503_13_gram2232 : Tree 11 := .split 17 0xa28582a0a28582a0a28582a0a28582a0a28582a087a3a27195a8a285a183718387a1 1 8 (140125040652363) box17503_13_gram2233 box17503_13_gram2234
private theorem box17503_13_gram2232_checked : box17503_13_gram2232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2231_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2232_run box17503_13_gram2232_left_eq box17503_13_gram2232_right_eq box17503_13_gram2233_checked box17503_13_gram2234_checked

private def box17503_13_gram2235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2231_right.bind (run row17503Orientation.signs 8 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130431093a8328551a450a46054615254a1a98165714351a2514051503182a06450213051a450a49184615284a154a16571a2513251405150312170728551a4a1835183708354a150a19381a31075a853a851a870a887a5a2859184a183a08384a1))).map Grid.toRows)
private def box17503_13_gram2235_run0 : Option (Grid 11) := box17503_13_gram2235_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2235_run0_eq : (box17503_13_gram2231_right.bind (run row17503Orientation.signs 8 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130431093a8328551a450a46054615254a1a98165714351a2514051503182a06450213051a450a49184615284a154a16571a2513251405150312170728551a4a1835183708354a150a19381a31075a853a851a870a887a5a2859184a183a08384a1)) = box17503_13_gram2235_run0 := by decide +kernel

private def box17503_13_gram2235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2235_run0.bind (run row17503Orientation.signs 8 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130431093a8328551a450a46054615254a1a98165714351a2514051503182a06450213051a450a49184615284a154a16571a2513251405150312170728551a4a1835183708354a150a19381a31075a853a8))).map Grid.toRows)
private def box17503_13_gram2235_run8 : Option (Grid 11) := box17503_13_gram2235_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2235_run8_eq : (box17503_13_gram2235_run0.bind (run row17503Orientation.signs 8 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130431093a8328551a450a46054615254a1a98165714351a2514051503182a06450213051a450a49184615284a154a16571a2513251405150312170728551a4a1835183708354a150a19381a31075a853a8)) = box17503_13_gram2235_run8 := by decide +kernel

private def box17503_13_gram2235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2235_run8.bind (run row17503Orientation.signs 8 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130431093a8328551a450a46054615254a1a98165714351a2514051503182a06450213051a450a49184615284a154a16571a2513251405150312170728551a4a183))).map Grid.toRows)
private def box17503_13_gram2235_run16 : Option (Grid 11) := box17503_13_gram2235_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2235_run16_eq : (box17503_13_gram2235_run8.bind (run row17503Orientation.signs 8 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130431093a8328551a450a46054615254a1a98165714351a2514051503182a06450213051a450a49184615284a154a16571a2513251405150312170728551a4a183)) = box17503_13_gram2235_run16 := by decide +kernel

private def box17503_13_gram2235_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2235_run16.bind (run row17503Orientation.signs 8 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130431093a8328551a450a46054615254a1a98165714351a2514051503182a06450213051a450a49184615284a154a16571))).map Grid.toRows)
private def box17503_13_gram2235_run24 : Option (Grid 11) := box17503_13_gram2235_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2235_run24_eq : (box17503_13_gram2235_run16.bind (run row17503Orientation.signs 8 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130431093a8328551a450a46054615254a1a98165714351a2514051503182a06450213051a450a49184615284a154a16571)) = box17503_13_gram2235_run24 := by decide +kernel

private def box17503_13_gram2235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2235_run24.bind (run row17503Orientation.signs 8 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130431093a8328551a450a46054615254a1a98165714351a2514051503182a06450))).map Grid.toRows)
private def box17503_13_gram2235_run32 : Option (Grid 11) := box17503_13_gram2235_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2235_run32_eq : (box17503_13_gram2235_run24.bind (run row17503Orientation.signs 8 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130431093a8328551a450a46054615254a1a98165714351a2514051503182a06450)) = box17503_13_gram2235_run32 := by decide +kernel

private def box17503_13_gram2235_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2235_run32.bind (run row17503Orientation.signs 8 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130431093a8328551a450a46054615254a1))).map Grid.toRows)
private def box17503_13_gram2235_run40 : Option (Grid 11) := box17503_13_gram2235_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2235_run40_eq : (box17503_13_gram2235_run32.bind (run row17503Orientation.signs 8 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130431093a8328551a450a46054615254a1)) = box17503_13_gram2235_run40 := by decide +kernel

private def box17503_13_gram2235_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2235_run40.bind (run row17503Orientation.signs 8 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130))).map Grid.toRows)
private def box17503_13_gram2235_run48 : Option (Grid 11) := box17503_13_gram2235_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2235_run48_eq : (box17503_13_gram2235_run40.bind (run row17503Orientation.signs 8 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130)) = box17503_13_gram2235_run48 := by decide +kernel

private def box17503_13_gram2235_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2235_run48.bind (run row17503Orientation.signs 8 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351))).map Grid.toRows)
private def box17503_13_gram2235_run56 : Option (Grid 11) := box17503_13_gram2235_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2235_run56_eq : (box17503_13_gram2235_run48.bind (run row17503Orientation.signs 8 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351)) = box17503_13_gram2235_run56 := by decide +kernel

private def box17503_13_gram2235_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2235_run56.bind (run row17503Orientation.signs 8 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a0645032402130))).map Grid.toRows)
private def box17503_13_gram2235_run64 : Option (Grid 11) := box17503_13_gram2235_run64Rows.map Grid.ofRows
private theorem box17503_13_gram2235_run64_eq : (box17503_13_gram2235_run56.bind (run row17503Orientation.signs 8 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a0645032402130)) = box17503_13_gram2235_run64 := by decide +kernel

private def box17503_13_gram2235_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2235_run64.bind (run row17503Orientation.signs 8 0x809490626054924354a16571435142514051324021304296928551a4))).map Grid.toRows)
private def box17503_13_gram2235_run72 : Option (Grid 11) := box17503_13_gram2235_run72Rows.map Grid.ofRows
private theorem box17503_13_gram2235_run72_eq : (box17503_13_gram2235_run64.bind (run row17503Orientation.signs 8 0x809490626054924354a16571435142514051324021304296928551a4)) = box17503_13_gram2235_run72 := by decide +kernel

private def box17503_13_gram2235_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2235_run72.bind (run row17503Orientation.signs 6 0x809490626054924354a16571))).map Grid.toRows)
private def box17503_13_gram2235_run80 : Option (Grid 11) := box17503_13_gram2235_run80Rows.map Grid.ofRows
private theorem box17503_13_gram2235_run80_eq : (box17503_13_gram2235_run72.bind (run row17503Orientation.signs 6 0x809490626054924354a16571)) = box17503_13_gram2235_run80 := by decide +kernel

private theorem box17503_13_gram2235_run : box17503_13_gram2231_right.bind (run row17503Orientation.signs 86 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130431093a8328551a450a46054615254a1a98165714351a2514051503182a06450213051a450a49184615284a154a16571a2513251405150312170728551a4a1835183708354a150a19381a31075a853a851a870a887a5a2859184a183a08384a1) = box17503_13_gram2235_run80 :=
  run_from_eq row17503Orientation.signs 8 78 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130431093a8328551a450a46054615254a1a98165714351a2514051503182a06450213051a450a49184615284a154a16571a2513251405150312170728551a4a1835183708354a150a19381a31075a853a851a870a887a5a2859184a183a08384a1 box17503_13_gram2235_run0_eq (run_from_eq row17503Orientation.signs 8 70 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130431093a8328551a450a46054615254a1a98165714351a2514051503182a06450213051a450a49184615284a154a16571a2513251405150312170728551a4a1835183708354a150a19381a31075a853a8 box17503_13_gram2235_run8_eq (run_from_eq row17503Orientation.signs 8 62 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130431093a8328551a450a46054615254a1a98165714351a2514051503182a06450213051a450a49184615284a154a16571a2513251405150312170728551a4a183 box17503_13_gram2235_run16_eq (run_from_eq row17503Orientation.signs 8 54 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130431093a8328551a450a46054615254a1a98165714351a2514051503182a06450213051a450a49184615284a154a16571 box17503_13_gram2235_run24_eq (run_from_eq row17503Orientation.signs 8 46 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130431093a8328551a450a46054615254a1a98165714351a2514051503182a06450 box17503_13_gram2235_run32_eq (run_from_eq row17503Orientation.signs 8 38 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130431093a8328551a450a46054615254a1 box17503_13_gram2235_run40_eq (run_from_eq row17503Orientation.signs 8 30 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130 box17503_13_gram2235_run48_eq (run_from_eq row17503Orientation.signs 8 22 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351 box17503_13_gram2235_run56_eq (run_from_eq row17503Orientation.signs 8 14 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a0645032402130 box17503_13_gram2235_run64_eq (run_from_eq row17503Orientation.signs 8 6 0x809490626054924354a16571435142514051324021304296928551a4 box17503_13_gram2235_run72_eq (box17503_13_gram2235_run80_eq))))))))))

def box17503_13_gram2235 : Tree 11 := .close 86 0x809490626054924354a16571435142514051324021304296928551a450a495436152534182a06450324021304310429692853285954354a165714351a251425140515341503182a064502130431093a8328551a450a46054615254a1a98165714351a2514051503182a06450213051a450a49184615284a154a16571a2513251405150312170728551a4a1835183708354a150a19381a31075a853a851a870a887a5a2859184a183a08384a1
private theorem box17503_13_gram2235_checked : box17503_13_gram2235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2231_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2235_run (by decide +kernel)

def box17503_13_gram2231 : Tree 11 := .split 16 0x51a454a151a454a151a454a151a454a151a49041a310718387a140a1a041a031 8 10 (-14568752610478) box17503_13_gram2232 box17503_13_gram2235
private theorem box17503_13_gram2231_checked : box17503_13_gram2231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2223_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2231_run box17503_13_gram2231_left_eq box17503_13_gram2231_right_eq box17503_13_gram2232_checked box17503_13_gram2235_checked

def box17503_13_gram2223 : Tree 11 := .split 2 0x51838031 1 10 (187858038704699) box17503_13_gram2224 box17503_13_gram2231
private theorem box17503_13_gram2223_checked : box17503_13_gram2223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2217_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2223_run box17503_13_gram2223_left_eq box17503_13_gram2223_right_eq box17503_13_gram2224_checked box17503_13_gram2231_checked

def box17503_13_gram2217 : Tree 11 := .split 1 0x53a8 1 8 (128102879811978) box17503_13_gram2218 box17503_13_gram2223
theorem box17503_13_gram2217_checked : box17503_13_gram2217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2189_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2217_run box17503_13_gram2217_left_eq box17503_13_gram2217_right_eq box17503_13_gram2218_checked box17503_13_gram2223_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
