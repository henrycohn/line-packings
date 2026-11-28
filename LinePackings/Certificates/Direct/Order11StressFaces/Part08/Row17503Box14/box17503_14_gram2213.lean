module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_14_gram2213_run : box17503_14_gram2175_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2175_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2175_right

private def box17503_14_gram2213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2175_right 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram2213_left : Option (Grid 11) := box17503_14_gram2213_leftRows.map Grid.ofRows
private theorem box17503_14_gram2213_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2175_right 0 0 1 8 (128795131357800) false = box17503_14_gram2213_left := by decide +kernel

private def box17503_14_gram2213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2175_right 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram2213_right : Option (Grid 11) := box17503_14_gram2213_rightRows.map Grid.ofRows
private theorem box17503_14_gram2213_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2175_right 0 0 1 8 (128795131357800) true = box17503_14_gram2213_right := by decide +kernel

private def box17503_14_gram2214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2213_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_14_gram2214_run0 : Option (Grid 11) := box17503_14_gram2214_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2214_run0_eq : (box17503_14_gram2213_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_14_gram2214_run0 := by decide +kernel

private theorem box17503_14_gram2214_run : box17503_14_gram2213_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_14_gram2214_run0 :=
  box17503_14_gram2214_run0_eq

private def box17503_14_gram2214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2214_run0 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram2214_left : Option (Grid 11) := box17503_14_gram2214_leftRows.map Grid.ofRows
private theorem box17503_14_gram2214_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2214_run0 0 0 1 10 (163680793849423) false = box17503_14_gram2214_left := by decide +kernel

private def box17503_14_gram2214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2214_run0 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram2214_right : Option (Grid 11) := box17503_14_gram2214_rightRows.map Grid.ofRows
private theorem box17503_14_gram2214_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2214_run0 0 0 1 10 (163680793849423) true = box17503_14_gram2214_right := by decide +kernel

private def box17503_14_gram2215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2214_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a0a251904151a891a451a440a1a081))).map Grid.toRows)
private def box17503_14_gram2215_run0 : Option (Grid 11) := box17503_14_gram2215_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2215_run0_eq : (box17503_14_gram2214_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a0a251904151a891a451a440a1a081)) = box17503_14_gram2215_run0 := by decide +kernel

private def box17503_14_gram2215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2215_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_14_gram2215_run8 : Option (Grid 11) := box17503_14_gram2215_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2215_run8_eq : (box17503_14_gram2215_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a285)) = box17503_14_gram2215_run8 := by decide +kernel

private theorem box17503_14_gram2215_run : box17503_14_gram2214_left.bind (run row17503Orientation.signs 16 0x82a0a28582a0a28582a0a28582a0a28582a0a251904151a891a451a440a1a081) = box17503_14_gram2215_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x82a0a28582a0a28582a0a28582a0a28582a0a251904151a891a451a440a1a081 box17503_14_gram2215_run0_eq (box17503_14_gram2215_run8_eq)

private def box17503_14_gram2215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2215_run8 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram2215_left : Option (Grid 11) := box17503_14_gram2215_leftRows.map Grid.ofRows
private theorem box17503_14_gram2215_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2215_run8 0 0 8 10 (-65054350993799) false = box17503_14_gram2215_left := by decide +kernel

private def box17503_14_gram2215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2215_run8 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram2215_right : Option (Grid 11) := box17503_14_gram2215_rightRows.map Grid.ofRows
private theorem box17503_14_gram2215_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2215_run8 0 0 8 10 (-65054350993799) true = box17503_14_gram2215_right := by decide +kernel

private def box17503_14_gram2216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2215_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98191a4a920905292a1a9809580908121a050a8a2859184908484a0))).map Grid.toRows)
private def box17503_14_gram2216_run0 : Option (Grid 11) := box17503_14_gram2216_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2216_run0_eq : (box17503_14_gram2215_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98191a4a920905292a1a9809580908121a050a8a2859184908484a0)) = box17503_14_gram2216_run0 := by decide +kernel

private def box17503_14_gram2216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2216_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98191a4a920905292a1a980))).map Grid.toRows)
private def box17503_14_gram2216_run8 : Option (Grid 11) := box17503_14_gram2216_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2216_run8_eq : (box17503_14_gram2216_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98191a4a920905292a1a980)) = box17503_14_gram2216_run8 := by decide +kernel

private def box17503_14_gram2216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2216_run8.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_14_gram2216_run16 : Option (Grid 11) := box17503_14_gram2216_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2216_run16_eq : (box17503_14_gram2216_run8.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_14_gram2216_run16 := by decide +kernel

private theorem box17503_14_gram2216_run : box17503_14_gram2215_left.bind (run row17503Orientation.signs 18 0x809490a2905292a1a98191a4a920905292a1a9809580908121a050a8a2859184908484a0) = box17503_14_gram2216_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x809490a2905292a1a98191a4a920905292a1a9809580908121a050a8a2859184908484a0 box17503_14_gram2216_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2905292a1a98191a4a920905292a1a980 box17503_14_gram2216_run8_eq (box17503_14_gram2216_run16_eq))

def box17503_14_gram2216 : Tree 11 := .close 18 0x809490a2905292a1a98191a4a920905292a1a9809580908121a050a8a2859184908484a0
private theorem box17503_14_gram2216_checked : box17503_14_gram2216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2215_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2216_run (by decide +kernel)

private def box17503_14_gram2217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2215_right.bind (run row17503Orientation.signs 8 0x4210409821a4905292a1a98121a095804298a28591849084958292a1a98184a082a042a021a050a8a285918440a1a08184a082a0))).map Grid.toRows)
private def box17503_14_gram2217_run0 : Option (Grid 11) := box17503_14_gram2217_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2217_run0_eq : (box17503_14_gram2215_right.bind (run row17503Orientation.signs 8 0x4210409821a4905292a1a98121a095804298a28591849084958292a1a98184a082a042a021a050a8a285918440a1a08184a082a0)) = box17503_14_gram2217_run0 := by decide +kernel

private def box17503_14_gram2217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2217_run0.bind (run row17503Orientation.signs 8 0x4210409821a4905292a1a98121a095804298a28591849084958292a1a98184a082a042a0))).map Grid.toRows)
private def box17503_14_gram2217_run8 : Option (Grid 11) := box17503_14_gram2217_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2217_run8_eq : (box17503_14_gram2217_run0.bind (run row17503Orientation.signs 8 0x4210409821a4905292a1a98121a095804298a28591849084958292a1a98184a082a042a0)) = box17503_14_gram2217_run8 := by decide +kernel

private def box17503_14_gram2217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2217_run8.bind (run row17503Orientation.signs 8 0x4210409821a4905292a1a98121a095804298a285))).map Grid.toRows)
private def box17503_14_gram2217_run16 : Option (Grid 11) := box17503_14_gram2217_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2217_run16_eq : (box17503_14_gram2217_run8.bind (run row17503Orientation.signs 8 0x4210409821a4905292a1a98121a095804298a285)) = box17503_14_gram2217_run16 := by decide +kernel

private def box17503_14_gram2217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2217_run16.bind (run row17503Orientation.signs 2 0x42104098))).map Grid.toRows)
private def box17503_14_gram2217_run24 : Option (Grid 11) := box17503_14_gram2217_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2217_run24_eq : (box17503_14_gram2217_run16.bind (run row17503Orientation.signs 2 0x42104098)) = box17503_14_gram2217_run24 := by decide +kernel

private theorem box17503_14_gram2217_run : box17503_14_gram2215_right.bind (run row17503Orientation.signs 26 0x4210409821a4905292a1a98121a095804298a28591849084958292a1a98184a082a042a021a050a8a285918440a1a08184a082a0) = box17503_14_gram2217_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x4210409821a4905292a1a98121a095804298a28591849084958292a1a98184a082a042a021a050a8a285918440a1a08184a082a0 box17503_14_gram2217_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x4210409821a4905292a1a98121a095804298a28591849084958292a1a98184a082a042a0 box17503_14_gram2217_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x4210409821a4905292a1a98121a095804298a285 box17503_14_gram2217_run16_eq (box17503_14_gram2217_run24_eq)))

def box17503_14_gram2217 : Tree 11 := .close 26 0x4210409821a4905292a1a98121a095804298a28591849084958292a1a98184a082a042a021a050a8a285918440a1a08184a082a0
private theorem box17503_14_gram2217_checked : box17503_14_gram2217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2215_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2217_run (by decide +kernel)

def box17503_14_gram2215 : Tree 11 := .split 16 0x82a0a28582a0a28582a0a28582a0a28582a0a251904151a891a451a440a1a081 8 10 (-65054350993799) box17503_14_gram2216 box17503_14_gram2217
private theorem box17503_14_gram2215_checked : box17503_14_gram2215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2214_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2215_run box17503_14_gram2215_left_eq box17503_14_gram2215_right_eq box17503_14_gram2216_checked box17503_14_gram2217_checked

private def box17503_14_gram2218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2214_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_14_gram2218_run0 : Option (Grid 11) := box17503_14_gram2218_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2218_run0_eq : (box17503_14_gram2214_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_14_gram2218_run0 := by decide +kernel

private theorem box17503_14_gram2218_run : box17503_14_gram2214_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_14_gram2218_run0 :=
  box17503_14_gram2218_run0_eq

private def box17503_14_gram2218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2218_run0 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram2218_left : Option (Grid 11) := box17503_14_gram2218_leftRows.map Grid.ofRows
private theorem box17503_14_gram2218_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2218_run0 0 0 8 10 (-65054350993799) false = box17503_14_gram2218_left := by decide +kernel

private def box17503_14_gram2218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2218_run0 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram2218_right : Option (Grid 11) := box17503_14_gram2218_rightRows.map Grid.ofRows
private theorem box17503_14_gram2218_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2218_run0 0 0 8 10 (-65054350993799) true = box17503_14_gram2218_right := by decide +kernel

private def box17503_14_gram2219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2218_left.bind (run row17503Orientation.signs 8 0xa28582a0a28591a482a0a25151a884a1))).map Grid.toRows)
private def box17503_14_gram2219_run0 : Option (Grid 11) := box17503_14_gram2219_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2219_run0_eq : (box17503_14_gram2218_left.bind (run row17503Orientation.signs 8 0xa28582a0a28591a482a0a25151a884a1)) = box17503_14_gram2219_run0 := by decide +kernel

private theorem box17503_14_gram2219_run : box17503_14_gram2218_left.bind (run row17503Orientation.signs 8 0xa28582a0a28591a482a0a25151a884a1) = box17503_14_gram2219_run0 :=
  box17503_14_gram2219_run0_eq

private def box17503_14_gram2219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2219_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram2219_left : Option (Grid 11) := box17503_14_gram2219_leftRows.map Grid.ofRows
private theorem box17503_14_gram2219_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2219_run0 0 0 1 8 (116816701597386) false = box17503_14_gram2219_left := by decide +kernel

private def box17503_14_gram2219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2219_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram2219_right : Option (Grid 11) := box17503_14_gram2219_rightRows.map Grid.ofRows
private theorem box17503_14_gram2219_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2219_run0 0 0 1 8 (116816701597386) true = box17503_14_gram2219_right := by decide +kernel

private def box17503_14_gram2220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2219_left.bind (run row17503Orientation.signs 8 0x905250429081429892859184954354a193814381408184a082a053a851a850a891849084908384a1a3819381a08140818031))).map Grid.toRows)
private def box17503_14_gram2220_run0 : Option (Grid 11) := box17503_14_gram2220_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2220_run0_eq : (box17503_14_gram2219_left.bind (run row17503Orientation.signs 8 0x905250429081429892859184954354a193814381408184a082a053a851a850a891849084908384a1a3819381a08140818031)) = box17503_14_gram2220_run0 := by decide +kernel

private def box17503_14_gram2220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2220_run0.bind (run row17503Orientation.signs 8 0x905250429081429892859184954354a193814381408184a082a053a851a850a89184))).map Grid.toRows)
private def box17503_14_gram2220_run8 : Option (Grid 11) := box17503_14_gram2220_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2220_run8_eq : (box17503_14_gram2220_run0.bind (run row17503Orientation.signs 8 0x905250429081429892859184954354a193814381408184a082a053a851a850a89184)) = box17503_14_gram2220_run8 := by decide +kernel

private def box17503_14_gram2220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2220_run8.bind (run row17503Orientation.signs 8 0x905250429081429892859184954354a19381))).map Grid.toRows)
private def box17503_14_gram2220_run16 : Option (Grid 11) := box17503_14_gram2220_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2220_run16_eq : (box17503_14_gram2220_run8.bind (run row17503Orientation.signs 8 0x905250429081429892859184954354a19381)) = box17503_14_gram2220_run16 := by decide +kernel

private def box17503_14_gram2220_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2220_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_14_gram2220_run24 : Option (Grid 11) := box17503_14_gram2220_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2220_run24_eq : (box17503_14_gram2220_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_14_gram2220_run24 := by decide +kernel

private theorem box17503_14_gram2220_run : box17503_14_gram2219_left.bind (run row17503Orientation.signs 25 0x905250429081429892859184954354a193814381408184a082a053a851a850a891849084908384a1a3819381a08140818031) = box17503_14_gram2220_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x905250429081429892859184954354a193814381408184a082a053a851a850a891849084908384a1a3819381a08140818031 box17503_14_gram2220_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x905250429081429892859184954354a193814381408184a082a053a851a850a89184 box17503_14_gram2220_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x905250429081429892859184954354a19381 box17503_14_gram2220_run16_eq (box17503_14_gram2220_run24_eq)))

def box17503_14_gram2220 : Tree 11 := .close 25 0x905250429081429892859184954354a193814381408184a082a053a851a850a891849084908384a1a3819381a08140818031
private theorem box17503_14_gram2220_checked : box17503_14_gram2220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2219_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2220_run (by decide +kernel)

private def box17503_14_gram2221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2219_right.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a943954354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2221_run0 : Option (Grid 11) := box17503_14_gram2221_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2221_run0_eq : (box17503_14_gram2219_right.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a943954354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031)) = box17503_14_gram2221_run0 := by decide +kernel

private def box17503_14_gram2221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2221_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a943954354a1a98193814381408182a053a8))).map Grid.toRows)
private def box17503_14_gram2221_run8 : Option (Grid 11) := box17503_14_gram2221_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2221_run8_eq : (box17503_14_gram2221_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a943954354a1a98193814381408182a053a8)) = box17503_14_gram2221_run8 := by decide +kernel

private def box17503_14_gram2221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2221_run8.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a943))).map Grid.toRows)
private def box17503_14_gram2221_run16 : Option (Grid 11) := box17503_14_gram2221_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2221_run16_eq : (box17503_14_gram2221_run8.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a943)) = box17503_14_gram2221_run16 := by decide +kernel

private theorem box17503_14_gram2221_run : box17503_14_gram2219_right.bind (run row17503Orientation.signs 24 0xa84084104098905292a8a2859285a943954354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031) = box17503_14_gram2221_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa84084104098905292a8a2859285a943954354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031 box17503_14_gram2221_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa84084104098905292a8a2859285a943954354a1a98193814381408182a053a8 box17503_14_gram2221_run8_eq (box17503_14_gram2221_run16_eq))

def box17503_14_gram2221 : Tree 11 := .close 24 0xa84084104098905292a8a2859285a943954354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031
private theorem box17503_14_gram2221_checked : box17503_14_gram2221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2219_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2221_run (by decide +kernel)

def box17503_14_gram2219 : Tree 11 := .split 8 0xa28582a0a28591a482a0a25151a884a1 1 8 (116816701597386) box17503_14_gram2220 box17503_14_gram2221
private theorem box17503_14_gram2219_checked : box17503_14_gram2219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2218_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2219_run box17503_14_gram2219_left_eq box17503_14_gram2219_right_eq box17503_14_gram2220_checked box17503_14_gram2221_checked

private def box17503_14_gram2222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2218_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859184904184a082a0a25050a8918484a140a1a081))).map Grid.toRows)
private def box17503_14_gram2222_run0 : Option (Grid 11) := box17503_14_gram2222_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2222_run0_eq : (box17503_14_gram2218_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859184904184a082a0a25050a8918484a140a1a081)) = box17503_14_gram2222_run0 := by decide +kernel

private def box17503_14_gram2222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2222_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28591849041))).map Grid.toRows)
private def box17503_14_gram2222_run8 : Option (Grid 11) := box17503_14_gram2222_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2222_run8_eq : (box17503_14_gram2222_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28591849041)) = box17503_14_gram2222_run8 := by decide +kernel

private theorem box17503_14_gram2222_run : box17503_14_gram2218_right.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a2859184904184a082a0a25050a8918484a140a1a081) = box17503_14_gram2222_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a2859184904184a082a0a25050a8918484a140a1a081 box17503_14_gram2222_run0_eq (box17503_14_gram2222_run8_eq)

private def box17503_14_gram2222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2222_run8 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram2222_left : Option (Grid 11) := box17503_14_gram2222_leftRows.map Grid.ofRows
private theorem box17503_14_gram2222_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2222_run8 0 0 1 8 (116816701597386) false = box17503_14_gram2222_left := by decide +kernel

private def box17503_14_gram2222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2222_run8 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram2222_right : Option (Grid 11) := box17503_14_gram2222_rightRows.map Grid.ofRows
private theorem box17503_14_gram2222_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2222_run8 0 0 1 8 (116816701597386) true = box17503_14_gram2222_right := by decide +kernel

private def box17503_14_gram2223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2222_left.bind (run row17503Orientation.signs 8 0x809490524081923184a032a021a0958050a8918484a1a3819381a08190818031))).map Grid.toRows)
private def box17503_14_gram2223_run0 : Option (Grid 11) := box17503_14_gram2223_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2223_run0_eq : (box17503_14_gram2222_left.bind (run row17503Orientation.signs 8 0x809490524081923184a032a021a0958050a8918484a1a3819381a08190818031)) = box17503_14_gram2223_run0 := by decide +kernel

private def box17503_14_gram2223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2223_run0.bind (run row17503Orientation.signs 8 0x809490524081923184a032a021a09580))).map Grid.toRows)
private def box17503_14_gram2223_run8 : Option (Grid 11) := box17503_14_gram2223_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2223_run8_eq : (box17503_14_gram2223_run0.bind (run row17503Orientation.signs 8 0x809490524081923184a032a021a09580)) = box17503_14_gram2223_run8 := by decide +kernel

private theorem box17503_14_gram2223_run : box17503_14_gram2222_left.bind (run row17503Orientation.signs 16 0x809490524081923184a032a021a0958050a8918484a1a3819381a08190818031) = box17503_14_gram2223_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490524081923184a032a021a0958050a8918484a1a3819381a08190818031 box17503_14_gram2223_run0_eq (box17503_14_gram2223_run8_eq)

def box17503_14_gram2223 : Tree 11 := .close 16 0x809490524081923184a032a021a0958050a8918484a1a3819381a08190818031
private theorem box17503_14_gram2223_checked : box17503_14_gram2223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2222_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2223_run (by decide +kernel)

private def box17503_14_gram2224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2222_right.bind (run row17503Orientation.signs 8 0x80949052408192a89285a943954354a19381438153a851a884a1a981a381))).map Grid.toRows)
private def box17503_14_gram2224_run0 : Option (Grid 11) := box17503_14_gram2224_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2224_run0_eq : (box17503_14_gram2222_right.bind (run row17503Orientation.signs 8 0x80949052408192a89285a943954354a19381438153a851a884a1a981a381)) = box17503_14_gram2224_run0 := by decide +kernel

private def box17503_14_gram2224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2224_run0.bind (run row17503Orientation.signs 7 0x80949052408192a89285a9439543))).map Grid.toRows)
private def box17503_14_gram2224_run8 : Option (Grid 11) := box17503_14_gram2224_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2224_run8_eq : (box17503_14_gram2224_run0.bind (run row17503Orientation.signs 7 0x80949052408192a89285a9439543)) = box17503_14_gram2224_run8 := by decide +kernel

private theorem box17503_14_gram2224_run : box17503_14_gram2222_right.bind (run row17503Orientation.signs 15 0x80949052408192a89285a943954354a19381438153a851a884a1a981a381) = box17503_14_gram2224_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x80949052408192a89285a943954354a19381438153a851a884a1a981a381 box17503_14_gram2224_run0_eq (box17503_14_gram2224_run8_eq)

def box17503_14_gram2224 : Tree 11 := .close 15 0x80949052408192a89285a943954354a19381438153a851a884a1a981a381
private theorem box17503_14_gram2224_checked : box17503_14_gram2224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2222_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2224_run (by decide +kernel)

def box17503_14_gram2222 : Tree 11 := .split 15 0xa28582a0a28582a0a2859184904184a082a0a25050a8918484a140a1a081 1 8 (116816701597386) box17503_14_gram2223 box17503_14_gram2224
private theorem box17503_14_gram2222_checked : box17503_14_gram2222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2218_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2222_run box17503_14_gram2222_left_eq box17503_14_gram2222_right_eq box17503_14_gram2223_checked box17503_14_gram2224_checked

def box17503_14_gram2218 : Tree 11 := .split 2 0x51a4a041 8 10 (-65054350993799) box17503_14_gram2219 box17503_14_gram2222
private theorem box17503_14_gram2218_checked : box17503_14_gram2218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2214_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2218_run box17503_14_gram2218_left_eq box17503_14_gram2218_right_eq box17503_14_gram2219_checked box17503_14_gram2222_checked

def box17503_14_gram2214 : Tree 11 := .split 2 0xa0818031 1 10 (163680793849423) box17503_14_gram2215 box17503_14_gram2218
private theorem box17503_14_gram2214_checked : box17503_14_gram2214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2213_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2214_run box17503_14_gram2214_left_eq box17503_14_gram2214_right_eq box17503_14_gram2215_checked box17503_14_gram2218_checked

private theorem box17503_14_gram2225_run : box17503_14_gram2213_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2213_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2213_right

private def box17503_14_gram2225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2213_right 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram2225_left : Option (Grid 11) := box17503_14_gram2225_leftRows.map Grid.ofRows
private theorem box17503_14_gram2225_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2213_right 0 0 1 10 (163680793849423) false = box17503_14_gram2225_left := by decide +kernel

private def box17503_14_gram2225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2213_right 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram2225_right : Option (Grid 11) := box17503_14_gram2225_rightRows.map Grid.ofRows
private theorem box17503_14_gram2225_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2213_right 0 0 1 10 (163680793849423) true = box17503_14_gram2225_right := by decide +kernel

private def box17503_14_gram2226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2225_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_14_gram2226_run0 : Option (Grid 11) := box17503_14_gram2226_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2226_run0_eq : (box17503_14_gram2225_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_14_gram2226_run0 := by decide +kernel

private theorem box17503_14_gram2226_run : box17503_14_gram2225_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_14_gram2226_run0 :=
  box17503_14_gram2226_run0_eq

private def box17503_14_gram2226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2226_run0 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram2226_left : Option (Grid 11) := box17503_14_gram2226_leftRows.map Grid.ofRows
private theorem box17503_14_gram2226_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2226_run0 0 0 8 10 (-65054350993799) false = box17503_14_gram2226_left := by decide +kernel

private def box17503_14_gram2226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2226_run0 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram2226_right : Option (Grid 11) := box17503_14_gram2226_rightRows.map Grid.ofRows
private theorem box17503_14_gram2226_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2226_run0 0 0 8 10 (-65054350993799) true = box17503_14_gram2226_right := by decide +kernel

private def box17503_14_gram2227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2226_left.bind (run row17503Orientation.signs 8 0x903191a4a981938191a4a25191a851a8))).map Grid.toRows)
private def box17503_14_gram2227_run0 : Option (Grid 11) := box17503_14_gram2227_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2227_run0_eq : (box17503_14_gram2226_left.bind (run row17503Orientation.signs 8 0x903191a4a981938191a4a25191a851a8)) = box17503_14_gram2227_run0 := by decide +kernel

private theorem box17503_14_gram2227_run : box17503_14_gram2226_left.bind (run row17503Orientation.signs 8 0x903191a4a981938191a4a25191a851a8) = box17503_14_gram2227_run0 :=
  box17503_14_gram2227_run0_eq

private def box17503_14_gram2227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2227_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2227_left : Option (Grid 11) := box17503_14_gram2227_leftRows.map Grid.ofRows
private theorem box17503_14_gram2227_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2227_run0 0 0 1 8 (140773561118213) false = box17503_14_gram2227_left := by decide +kernel

private def box17503_14_gram2227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2227_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2227_right : Option (Grid 11) := box17503_14_gram2227_rightRows.map Grid.ofRows
private theorem box17503_14_gram2227_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2227_run0 0 0 1 8 (140773561118213) true = box17503_14_gram2227_right := by decide +kernel

private def box17503_14_gram2228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2227_left.bind (run row17503Orientation.signs 8 0x9084409390a2a092938190814081a94184909180a2859285905282a0a2859285954382a093a8a285a94354a1938143819081408182a053a851a850a89184908484a140a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2228_run0 : Option (Grid 11) := box17503_14_gram2228_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2228_run0_eq : (box17503_14_gram2227_left.bind (run row17503Orientation.signs 8 0x9084409390a2a092938190814081a94184909180a2859285905282a0a2859285954382a093a8a285a94354a1938143819081408182a053a851a850a89184908484a140a1a381a0818031)) = box17503_14_gram2228_run0 := by decide +kernel

private def box17503_14_gram2228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2228_run0.bind (run row17503Orientation.signs 8 0x9084409390a2a092938190814081a94184909180a2859285905282a0a2859285954382a093a8a285a94354a1938143819081408182a053a851a8))).map Grid.toRows)
private def box17503_14_gram2228_run8 : Option (Grid 11) := box17503_14_gram2228_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2228_run8_eq : (box17503_14_gram2228_run0.bind (run row17503Orientation.signs 8 0x9084409390a2a092938190814081a94184909180a2859285905282a0a2859285954382a093a8a285a94354a1938143819081408182a053a851a8)) = box17503_14_gram2228_run8 := by decide +kernel

private def box17503_14_gram2228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2228_run8.bind (run row17503Orientation.signs 8 0x9084409390a2a092938190814081a94184909180a2859285905282a0a2859285954382a093a8a285a943))).map Grid.toRows)
private def box17503_14_gram2228_run16 : Option (Grid 11) := box17503_14_gram2228_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2228_run16_eq : (box17503_14_gram2228_run8.bind (run row17503Orientation.signs 8 0x9084409390a2a092938190814081a94184909180a2859285905282a0a2859285954382a093a8a285a943)) = box17503_14_gram2228_run16 := by decide +kernel

private def box17503_14_gram2228_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2228_run16.bind (run row17503Orientation.signs 8 0x9084409390a2a092938190814081a94184909180a28592859052))).map Grid.toRows)
private def box17503_14_gram2228_run24 : Option (Grid 11) := box17503_14_gram2228_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2228_run24_eq : (box17503_14_gram2228_run16.bind (run row17503Orientation.signs 8 0x9084409390a2a092938190814081a94184909180a28592859052)) = box17503_14_gram2228_run24 := by decide +kernel

private def box17503_14_gram2228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2228_run24.bind (run row17503Orientation.signs 5 0x9084409390a2a0929381))).map Grid.toRows)
private def box17503_14_gram2228_run32 : Option (Grid 11) := box17503_14_gram2228_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2228_run32_eq : (box17503_14_gram2228_run24.bind (run row17503Orientation.signs 5 0x9084409390a2a0929381)) = box17503_14_gram2228_run32 := by decide +kernel

private theorem box17503_14_gram2228_run : box17503_14_gram2227_left.bind (run row17503Orientation.signs 37 0x9084409390a2a092938190814081a94184909180a2859285905282a0a2859285954382a093a8a285a94354a1938143819081408182a053a851a850a89184908484a140a1a381a0818031) = box17503_14_gram2228_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9084409390a2a092938190814081a94184909180a2859285905282a0a2859285954382a093a8a285a94354a1938143819081408182a053a851a850a89184908484a140a1a381a0818031 box17503_14_gram2228_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9084409390a2a092938190814081a94184909180a2859285905282a0a2859285954382a093a8a285a94354a1938143819081408182a053a851a8 box17503_14_gram2228_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9084409390a2a092938190814081a94184909180a2859285905282a0a2859285954382a093a8a285a943 box17503_14_gram2228_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9084409390a2a092938190814081a94184909180a28592859052 box17503_14_gram2228_run24_eq (box17503_14_gram2228_run32_eq))))

def box17503_14_gram2228 : Tree 11 := .close 37 0x9084409390a2a092938190814081a94184909180a2859285905282a0a2859285954382a093a8a285a94354a1938143819081408182a053a851a850a89184908484a140a1a381a0818031
private theorem box17503_14_gram2228_checked : box17503_14_gram2228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2227_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2228_run (by decide +kernel)

private def box17503_14_gram2229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2227_right.bind (run row17503Orientation.signs 8 0x809490a2a092905292a19081a941213032a993a89184a941849091809052a285928582a095a8a285a943908182a093a8a943954354a1938143814081a25153a891a851a850a884a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_14_gram2229_run0 : Option (Grid 11) := box17503_14_gram2229_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2229_run0_eq : (box17503_14_gram2227_right.bind (run row17503Orientation.signs 8 0x809490a2a092905292a19081a941213032a993a89184a941849091809052a285928582a095a8a285a943908182a093a8a943954354a1938143814081a25153a891a851a850a884a190a1a981a381a0818031)) = box17503_14_gram2229_run0 := by decide +kernel

private def box17503_14_gram2229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2229_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a19081a941213032a993a89184a941849091809052a285928582a095a8a285a943908182a093a8a943954354a1938143814081a25153a891a8))).map Grid.toRows)
private def box17503_14_gram2229_run8 : Option (Grid 11) := box17503_14_gram2229_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2229_run8_eq : (box17503_14_gram2229_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a19081a941213032a993a89184a941849091809052a285928582a095a8a285a943908182a093a8a943954354a1938143814081a25153a891a8)) = box17503_14_gram2229_run8 := by decide +kernel

private def box17503_14_gram2229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2229_run8.bind (run row17503Orientation.signs 8 0x809490a2a092905292a19081a941213032a993a89184a941849091809052a285928582a095a8a285a943908182a093a8a943))).map Grid.toRows)
private def box17503_14_gram2229_run16 : Option (Grid 11) := box17503_14_gram2229_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2229_run16_eq : (box17503_14_gram2229_run8.bind (run row17503Orientation.signs 8 0x809490a2a092905292a19081a941213032a993a89184a941849091809052a285928582a095a8a285a943908182a093a8a943)) = box17503_14_gram2229_run16 := by decide +kernel

private def box17503_14_gram2229_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2229_run16.bind (run row17503Orientation.signs 8 0x809490a2a092905292a19081a941213032a993a89184a941849091809052a2859285))).map Grid.toRows)
private def box17503_14_gram2229_run24 : Option (Grid 11) := box17503_14_gram2229_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2229_run24_eq : (box17503_14_gram2229_run16.bind (run row17503Orientation.signs 8 0x809490a2a092905292a19081a941213032a993a89184a941849091809052a2859285)) = box17503_14_gram2229_run24 := by decide +kernel

private def box17503_14_gram2229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2229_run24.bind (run row17503Orientation.signs 8 0x809490a2a092905292a19081a941213032a9))).map Grid.toRows)
private def box17503_14_gram2229_run32 : Option (Grid 11) := box17503_14_gram2229_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2229_run32_eq : (box17503_14_gram2229_run24.bind (run row17503Orientation.signs 8 0x809490a2a092905292a19081a941213032a9)) = box17503_14_gram2229_run32 := by decide +kernel

private def box17503_14_gram2229_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2229_run32.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_14_gram2229_run40 : Option (Grid 11) := box17503_14_gram2229_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2229_run40_eq : (box17503_14_gram2229_run32.bind (run row17503Orientation.signs 1 0x8094)) = box17503_14_gram2229_run40 := by decide +kernel

private theorem box17503_14_gram2229_run : box17503_14_gram2227_right.bind (run row17503Orientation.signs 41 0x809490a2a092905292a19081a941213032a993a89184a941849091809052a285928582a095a8a285a943908182a093a8a943954354a1938143814081a25153a891a851a850a884a190a1a981a381a0818031) = box17503_14_gram2229_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x809490a2a092905292a19081a941213032a993a89184a941849091809052a285928582a095a8a285a943908182a093a8a943954354a1938143814081a25153a891a851a850a884a190a1a981a381a0818031 box17503_14_gram2229_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x809490a2a092905292a19081a941213032a993a89184a941849091809052a285928582a095a8a285a943908182a093a8a943954354a1938143814081a25153a891a8 box17503_14_gram2229_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x809490a2a092905292a19081a941213032a993a89184a941849091809052a285928582a095a8a285a943908182a093a8a943 box17503_14_gram2229_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2a092905292a19081a941213032a993a89184a941849091809052a2859285 box17503_14_gram2229_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2a092905292a19081a941213032a9 box17503_14_gram2229_run32_eq (box17503_14_gram2229_run40_eq)))))

def box17503_14_gram2229 : Tree 11 := .close 41 0x809490a2a092905292a19081a941213032a993a89184a941849091809052a285928582a095a8a285a943908182a093a8a943954354a1938143814081a25153a891a851a850a884a190a1a981a381a0818031
private theorem box17503_14_gram2229_checked : box17503_14_gram2229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2227_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2229_run (by decide +kernel)

def box17503_14_gram2227 : Tree 11 := .split 8 0x903191a4a981938191a4a25191a851a8 1 8 (140773561118213) box17503_14_gram2228 box17503_14_gram2229
private theorem box17503_14_gram2227_checked : box17503_14_gram2227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2226_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2227_run box17503_14_gram2227_left_eq box17503_14_gram2227_right_eq box17503_14_gram2228_checked box17503_14_gram2229_checked

private def box17503_14_gram2230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2226_right.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_14_gram2230_run0 : Option (Grid 11) := box17503_14_gram2230_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2230_run0_eq : (box17503_14_gram2226_right.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_14_gram2230_run0 := by decide +kernel

private theorem box17503_14_gram2230_run : box17503_14_gram2226_right.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_14_gram2230_run0 :=
  box17503_14_gram2230_run0_eq

private def box17503_14_gram2230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2230_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2230_left : Option (Grid 11) := box17503_14_gram2230_leftRows.map Grid.ofRows
private theorem box17503_14_gram2230_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2230_run0 0 0 1 8 (140773561118213) false = box17503_14_gram2230_left := by decide +kernel

private def box17503_14_gram2230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2230_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2230_right : Option (Grid 11) := box17503_14_gram2230_rightRows.map Grid.ofRows
private theorem box17503_14_gram2230_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2230_run0 0 0 1 8 (140773561118213) true = box17503_14_gram2230_right := by decide +kernel

private def box17503_14_gram2231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2230_left.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a94354a1a9819381438182a053a851a850a89184908384a1a3819381a08140818031))).map Grid.toRows)
private def box17503_14_gram2231_run0 : Option (Grid 11) := box17503_14_gram2231_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2231_run0_eq : (box17503_14_gram2230_left.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a94354a1a9819381438182a053a851a850a89184908384a1a3819381a08140818031)) = box17503_14_gram2231_run0 := by decide +kernel

private def box17503_14_gram2231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2231_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a94354a1a9819381438182a053a851a850a8))).map Grid.toRows)
private def box17503_14_gram2231_run8 : Option (Grid 11) := box17503_14_gram2231_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2231_run8_eq : (box17503_14_gram2231_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a94354a1a9819381438182a053a851a850a8)) = box17503_14_gram2231_run8 := by decide +kernel

private def box17503_14_gram2231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2231_run8.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a943))).map Grid.toRows)
private def box17503_14_gram2231_run16 : Option (Grid 11) := box17503_14_gram2231_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2231_run16_eq : (box17503_14_gram2231_run8.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a943)) = box17503_14_gram2231_run16 := by decide +kernel

private def box17503_14_gram2231_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2231_run16.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_14_gram2231_run24 : Option (Grid 11) := box17503_14_gram2231_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2231_run24_eq : (box17503_14_gram2231_run16.bind (run row17503Orientation.signs 1 0x8410)) = box17503_14_gram2231_run24 := by decide +kernel

private theorem box17503_14_gram2231_run : box17503_14_gram2230_left.bind (run row17503Orientation.signs 25 0x8410409890529285954382a093a8a285a94354a1a9819381438182a053a851a850a89184908384a1a3819381a08140818031) = box17503_14_gram2231_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8410409890529285954382a093a8a285a94354a1a9819381438182a053a851a850a89184908384a1a3819381a08140818031 box17503_14_gram2231_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8410409890529285954382a093a8a285a94354a1a9819381438182a053a851a850a8 box17503_14_gram2231_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8410409890529285954382a093a8a285a943 box17503_14_gram2231_run16_eq (box17503_14_gram2231_run24_eq)))

def box17503_14_gram2231 : Tree 11 := .close 25 0x8410409890529285954382a093a8a285a94354a1a9819381438182a053a851a850a89184908384a1a3819381a08140818031
private theorem box17503_14_gram2231_checked : box17503_14_gram2231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2230_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2231_run (by decide +kernel)

private def box17503_14_gram2232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2230_right.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a943954382a093a8a94354a1a981938143814081a25153a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2232_run0 : Option (Grid 11) := box17503_14_gram2232_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2232_run0_eq : (box17503_14_gram2230_right.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a943954382a093a8a94354a1a981938143814081a25153a851a850a8918484a1a381a0818031)) = box17503_14_gram2232_run0 := by decide +kernel

private def box17503_14_gram2232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2232_run0.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a943954382a093a8a94354a1a981938143814081a251))).map Grid.toRows)
private def box17503_14_gram2232_run8 : Option (Grid 11) := box17503_14_gram2232_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2232_run8_eq : (box17503_14_gram2232_run0.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a943954382a093a8a94354a1a981938143814081a251)) = box17503_14_gram2232_run8 := by decide +kernel

private def box17503_14_gram2232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2232_run8.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a943954382a0))).map Grid.toRows)
private def box17503_14_gram2232_run16 : Option (Grid 11) := box17503_14_gram2232_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2232_run16_eq : (box17503_14_gram2232_run8.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a943954382a0)) = box17503_14_gram2232_run16 := by decide +kernel

private def box17503_14_gram2232_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2232_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_14_gram2232_run24 : Option (Grid 11) := box17503_14_gram2232_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2232_run24_eq : (box17503_14_gram2232_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_14_gram2232_run24 := by decide +kernel

private theorem box17503_14_gram2232_run : box17503_14_gram2230_right.bind (run row17503Orientation.signs 25 0x80949052928582a095a8a285a943954382a093a8a94354a1a981938143814081a25153a851a850a8918484a1a381a0818031) = box17503_14_gram2232_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x80949052928582a095a8a285a943954382a093a8a94354a1a981938143814081a25153a851a850a8918484a1a381a0818031 box17503_14_gram2232_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x80949052928582a095a8a285a943954382a093a8a94354a1a981938143814081a251 box17503_14_gram2232_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x80949052928582a095a8a285a943954382a0 box17503_14_gram2232_run16_eq (box17503_14_gram2232_run24_eq)))

def box17503_14_gram2232 : Tree 11 := .close 25 0x80949052928582a095a8a285a943954382a093a8a94354a1a981938143814081a25153a851a850a8918484a1a381a0818031
private theorem box17503_14_gram2232_checked : box17503_14_gram2232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2230_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2232_run (by decide +kernel)

def box17503_14_gram2230 : Tree 11 := .split 2 0xa25151a8 1 8 (140773561118213) box17503_14_gram2231 box17503_14_gram2232
private theorem box17503_14_gram2230_checked : box17503_14_gram2230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2226_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2230_run box17503_14_gram2230_left_eq box17503_14_gram2230_right_eq box17503_14_gram2231_checked box17503_14_gram2232_checked

def box17503_14_gram2226 : Tree 11 := .split 1 0x51a4 8 10 (-65054350993799) box17503_14_gram2227 box17503_14_gram2230
private theorem box17503_14_gram2226_checked : box17503_14_gram2226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2225_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2226_run box17503_14_gram2226_left_eq box17503_14_gram2226_right_eq box17503_14_gram2227_checked box17503_14_gram2230_checked

private def box17503_14_gram2233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2225_right.bind (run row17503Orientation.signs 3 0x91a451a4a981))).map Grid.toRows)
private def box17503_14_gram2233_run0 : Option (Grid 11) := box17503_14_gram2233_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2233_run0_eq : (box17503_14_gram2225_right.bind (run row17503Orientation.signs 3 0x91a451a4a981)) = box17503_14_gram2233_run0 := by decide +kernel

private theorem box17503_14_gram2233_run : box17503_14_gram2225_right.bind (run row17503Orientation.signs 3 0x91a451a4a981) = box17503_14_gram2233_run0 :=
  box17503_14_gram2233_run0_eq

private def box17503_14_gram2233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2233_run0 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram2233_left : Option (Grid 11) := box17503_14_gram2233_leftRows.map Grid.ofRows
private theorem box17503_14_gram2233_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2233_run0 0 0 8 10 (-65054350993799) false = box17503_14_gram2233_left := by decide +kernel

private def box17503_14_gram2233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2233_run0 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram2233_right : Option (Grid 11) := box17503_14_gram2233_rightRows.map Grid.ofRows
private theorem box17503_14_gram2233_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2233_run0 0 0 8 10 (-65054350993799) true = box17503_14_gram2233_right := by decide +kernel

private def box17503_14_gram2234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2233_left.bind (run row17503Orientation.signs 8 0x903184a5504354a19381438153a891a851a884a140a1a381))).map Grid.toRows)
private def box17503_14_gram2234_run0 : Option (Grid 11) := box17503_14_gram2234_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2234_run0_eq : (box17503_14_gram2233_left.bind (run row17503Orientation.signs 8 0x903184a5504354a19381438153a891a851a884a140a1a381)) = box17503_14_gram2234_run0 := by decide +kernel

private def box17503_14_gram2234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2234_run0.bind (run row17503Orientation.signs 4 0x903184a5504354a1))).map Grid.toRows)
private def box17503_14_gram2234_run8 : Option (Grid 11) := box17503_14_gram2234_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2234_run8_eq : (box17503_14_gram2234_run0.bind (run row17503Orientation.signs 4 0x903184a5504354a1)) = box17503_14_gram2234_run8 := by decide +kernel

private theorem box17503_14_gram2234_run : box17503_14_gram2233_left.bind (run row17503Orientation.signs 12 0x903184a5504354a19381438153a891a851a884a140a1a381) = box17503_14_gram2234_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x903184a5504354a19381438153a891a851a884a140a1a381 box17503_14_gram2234_run0_eq (box17503_14_gram2234_run8_eq)

private def box17503_14_gram2234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2234_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2234_left : Option (Grid 11) := box17503_14_gram2234_leftRows.map Grid.ofRows
private theorem box17503_14_gram2234_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2234_run8 0 0 1 8 (140773561118213) false = box17503_14_gram2234_left := by decide +kernel

private def box17503_14_gram2234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2234_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2234_right : Option (Grid 11) := box17503_14_gram2234_rightRows.map Grid.ofRows
private theorem box17503_14_gram2234_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2234_run8 0 0 1 8 (140773561118213) true = box17503_14_gram2234_right := by decide +kernel

private def box17503_14_gram2235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2234_left.bind (run row17503Orientation.signs 8 0x908490a24081a941a04184909180409890529081a285928591a482a095a8a285a94382a093a8a943954354a1938143814081a25151a890a850a891a4a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_14_gram2235_run0 : Option (Grid 11) := box17503_14_gram2235_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2235_run0_eq : (box17503_14_gram2234_left.bind (run row17503Orientation.signs 8 0x908490a24081a941a04184909180409890529081a285928591a482a095a8a285a94382a093a8a943954354a1938143814081a25151a890a850a891a4a94384a1a981a38193814381a0818031)) = box17503_14_gram2235_run0 := by decide +kernel

private def box17503_14_gram2235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2235_run0.bind (run row17503Orientation.signs 8 0x908490a24081a941a04184909180409890529081a285928591a482a095a8a285a94382a093a8a943954354a1938143814081a25151a890a850a891a4))).map Grid.toRows)
private def box17503_14_gram2235_run8 : Option (Grid 11) := box17503_14_gram2235_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2235_run8_eq : (box17503_14_gram2235_run0.bind (run row17503Orientation.signs 8 0x908490a24081a941a04184909180409890529081a285928591a482a095a8a285a94382a093a8a943954354a1938143814081a25151a890a850a891a4)) = box17503_14_gram2235_run8 := by decide +kernel

private def box17503_14_gram2235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2235_run8.bind (run row17503Orientation.signs 8 0x908490a24081a941a04184909180409890529081a285928591a482a095a8a285a94382a093a8a943954354a1))).map Grid.toRows)
private def box17503_14_gram2235_run16 : Option (Grid 11) := box17503_14_gram2235_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2235_run16_eq : (box17503_14_gram2235_run8.bind (run row17503Orientation.signs 8 0x908490a24081a941a04184909180409890529081a285928591a482a095a8a285a94382a093a8a943954354a1)) = box17503_14_gram2235_run16 := by decide +kernel

private def box17503_14_gram2235_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2235_run16.bind (run row17503Orientation.signs 8 0x908490a24081a941a04184909180409890529081a285928591a482a0))).map Grid.toRows)
private def box17503_14_gram2235_run24 : Option (Grid 11) := box17503_14_gram2235_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2235_run24_eq : (box17503_14_gram2235_run16.bind (run row17503Orientation.signs 8 0x908490a24081a941a04184909180409890529081a285928591a482a0)) = box17503_14_gram2235_run24 := by decide +kernel

private def box17503_14_gram2235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2235_run24.bind (run row17503Orientation.signs 6 0x908490a24081a941a0418490))).map Grid.toRows)
private def box17503_14_gram2235_run32 : Option (Grid 11) := box17503_14_gram2235_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2235_run32_eq : (box17503_14_gram2235_run24.bind (run row17503Orientation.signs 6 0x908490a24081a941a0418490)) = box17503_14_gram2235_run32 := by decide +kernel

private theorem box17503_14_gram2235_run : box17503_14_gram2234_left.bind (run row17503Orientation.signs 38 0x908490a24081a941a04184909180409890529081a285928591a482a095a8a285a94382a093a8a943954354a1938143814081a25151a890a850a891a4a94384a1a981a38193814381a0818031) = box17503_14_gram2235_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x908490a24081a941a04184909180409890529081a285928591a482a095a8a285a94382a093a8a943954354a1938143814081a25151a890a850a891a4a94384a1a981a38193814381a0818031 box17503_14_gram2235_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x908490a24081a941a04184909180409890529081a285928591a482a095a8a285a94382a093a8a943954354a1938143814081a25151a890a850a891a4 box17503_14_gram2235_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x908490a24081a941a04184909180409890529081a285928591a482a095a8a285a94382a093a8a943954354a1 box17503_14_gram2235_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x908490a24081a941a04184909180409890529081a285928591a482a0 box17503_14_gram2235_run24_eq (box17503_14_gram2235_run32_eq))))

def box17503_14_gram2235 : Tree 11 := .close 38 0x908490a24081a941a04184909180409890529081a285928591a482a095a8a285a94382a093a8a943954354a1938143814081a25151a890a850a891a4a94384a1a981a38193814381a0818031
private theorem box17503_14_gram2235_checked : box17503_14_gram2235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2234_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2235_run (by decide +kernel)

private def box17503_14_gram2236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2234_right.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194608487a354a37183a9438671a371a25164802150612093a853a886a791a451a4619487a354a37183a943a3716480215064a993a853a886a791a451a487a395a354a37183a943605293814381408191a851a850a887a184a1a981a381a0818031))).map Grid.toRows)
private def box17503_14_gram2236_run0 : Option (Grid 11) := box17503_14_gram2236_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2236_run0_eq : (box17503_14_gram2234_right.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194608487a354a37183a9438671a371a25164802150612093a853a886a791a451a4619487a354a37183a943a3716480215064a993a853a886a791a451a487a395a354a37183a943605293814381408191a851a850a887a184a1a981a381a0818031)) = box17503_14_gram2236_run0 := by decide +kernel

private def box17503_14_gram2236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2236_run0.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194608487a354a37183a9438671a371a25164802150612093a853a886a791a451a4619487a354a37183a943a3716480215064a993a853a886a791a451a487a395a354a37183a943605293814381408191a8))).map Grid.toRows)
private def box17503_14_gram2236_run8 : Option (Grid 11) := box17503_14_gram2236_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2236_run8_eq : (box17503_14_gram2236_run0.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194608487a354a37183a9438671a371a25164802150612093a853a886a791a451a4619487a354a37183a943a3716480215064a993a853a886a791a451a487a395a354a37183a943605293814381408191a8)) = box17503_14_gram2236_run8 := by decide +kernel

private def box17503_14_gram2236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2236_run8.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194608487a354a37183a9438671a371a25164802150612093a853a886a791a451a4619487a354a37183a943a3716480215064a993a853a886a791a451a487a395a3))).map Grid.toRows)
private def box17503_14_gram2236_run16 : Option (Grid 11) := box17503_14_gram2236_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2236_run16_eq : (box17503_14_gram2236_run8.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194608487a354a37183a9438671a371a25164802150612093a853a886a791a451a4619487a354a37183a943a3716480215064a993a853a886a791a451a487a395a3)) = box17503_14_gram2236_run16 := by decide +kernel

private def box17503_14_gram2236_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2236_run16.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194608487a354a37183a9438671a371a25164802150612093a853a886a791a451a4619487a354a37183a943a37164802150))).map Grid.toRows)
private def box17503_14_gram2236_run24 : Option (Grid 11) := box17503_14_gram2236_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2236_run24_eq : (box17503_14_gram2236_run16.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194608487a354a37183a9438671a371a25164802150612093a853a886a791a451a4619487a354a37183a943a37164802150)) = box17503_14_gram2236_run24 := by decide +kernel

private def box17503_14_gram2236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2236_run24.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194608487a354a37183a9438671a371a25164802150612093a853a886a791a451a4))).map Grid.toRows)
private def box17503_14_gram2236_run32 : Option (Grid 11) := box17503_14_gram2236_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2236_run32_eq : (box17503_14_gram2236_run24.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194608487a354a37183a9438671a371a25164802150612093a853a886a791a451a4)) = box17503_14_gram2236_run32 := by decide +kernel

private def box17503_14_gram2236_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2236_run32.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194608487a354a37183a9438671a371a251))).map Grid.toRows)
private def box17503_14_gram2236_run40 : Option (Grid 11) := box17503_14_gram2236_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2236_run40_eq : (box17503_14_gram2236_run32.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194608487a354a37183a9438671a371a251)) = box17503_14_gram2236_run40 := by decide +kernel

private def box17503_14_gram2236_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2236_run40.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194))).map Grid.toRows)
private def box17503_14_gram2236_run48 : Option (Grid 11) := box17503_14_gram2236_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2236_run48_eq : (box17503_14_gram2236_run40.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194)) = box17503_14_gram2236_run48 := by decide +kernel

private def box17503_14_gram2236_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2236_run48.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a06480))).map Grid.toRows)
private def box17503_14_gram2236_run56 : Option (Grid 11) := box17503_14_gram2236_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2236_run56_eq : (box17503_14_gram2236_run48.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a06480)) = box17503_14_gram2236_run56 := by decide +kernel

private def box17503_14_gram2236_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2236_run56.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a461946084))).map Grid.toRows)
private def box17503_14_gram2236_run64 : Option (Grid 11) := box17503_14_gram2236_run64Rows.map Grid.ofRows
private theorem box17503_14_gram2236_run64_eq : (box17503_14_gram2236_run56.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a461946084)) = box17503_14_gram2236_run64 := by decide +kernel

private def box17503_14_gram2236_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2236_run64.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120))).map Grid.toRows)
private def box17503_14_gram2236_run72 : Option (Grid 11) := box17503_14_gram2236_run72Rows.map Grid.ofRows
private theorem box17503_14_gram2236_run72_eq : (box17503_14_gram2236_run64.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120)) = box17503_14_gram2236_run72 := by decide +kernel

private def box17503_14_gram2236_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2236_run72.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183))).map Grid.toRows)
private def box17503_14_gram2236_run80 : Option (Grid 11) := box17503_14_gram2236_run80Rows.map Grid.ofRows
private theorem box17503_14_gram2236_run80_eq : (box17503_14_gram2236_run72.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183)) = box17503_14_gram2236_run80 := by decide +kernel

private def box17503_14_gram2236_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2236_run80.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a37142516480))).map Grid.toRows)
private def box17503_14_gram2236_run88 : Option (Grid 11) := box17503_14_gram2236_run88Rows.map Grid.ofRows
private theorem box17503_14_gram2236_run88_eq : (box17503_14_gram2236_run80.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a37142516480)) = box17503_14_gram2236_run88 := by decide +kernel

private def box17503_14_gram2236_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2236_run88.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240))).map Grid.toRows)
private def box17503_14_gram2236_run96 : Option (Grid 11) := box17503_14_gram2236_run96Rows.map Grid.ofRows
private theorem box17503_14_gram2236_run96_eq : (box17503_14_gram2236_run88.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a253924342513240)) = box17503_14_gram2236_run96 := by decide +kernel

private def box17503_14_gram2236_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2236_run96.bind (run row17503Orientation.signs 4 0x321032a882a5a285))).map Grid.toRows)
private def box17503_14_gram2236_run104 : Option (Grid 11) := box17503_14_gram2236_run104Rows.map Grid.ofRows
private theorem box17503_14_gram2236_run104_eq : (box17503_14_gram2236_run96.bind (run row17503Orientation.signs 4 0x321032a882a5a285)) = box17503_14_gram2236_run104 := by decide +kernel

private theorem box17503_14_gram2236_run : box17503_14_gram2234_right.bind (run row17503Orientation.signs 108 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194608487a354a37183a9438671a371a25164802150612093a853a886a791a451a4619487a354a37183a943a3716480215064a993a853a886a791a451a487a395a354a37183a943605293814381408191a851a850a887a184a1a981a381a0818031) = box17503_14_gram2236_run104 :=
  run_from_eq row17503Orientation.signs 8 100 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194608487a354a37183a9438671a371a25164802150612093a853a886a791a451a4619487a354a37183a943a3716480215064a993a853a886a791a451a487a395a354a37183a943605293814381408191a851a850a887a184a1a981a381a0818031 box17503_14_gram2236_run0_eq (run_from_eq row17503Orientation.signs 8 92 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194608487a354a37183a9438671a371a25164802150612093a853a886a791a451a4619487a354a37183a943a3716480215064a993a853a886a791a451a487a395a354a37183a943605293814381408191a8 box17503_14_gram2236_run8_eq (run_from_eq row17503Orientation.signs 8 84 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194608487a354a37183a9438671a371a25164802150612093a853a886a791a451a4619487a354a37183a943a3716480215064a993a853a886a791a451a487a395a3 box17503_14_gram2236_run16_eq (run_from_eq row17503Orientation.signs 8 76 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194608487a354a37183a9438671a371a25164802150612093a853a886a791a451a4619487a354a37183a943a37164802150 box17503_14_gram2236_run24_eq (run_from_eq row17503Orientation.signs 8 68 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194608487a354a37183a9438671a371a25164802150612093a853a886a791a451a4 box17503_14_gram2236_run32_eq (run_from_eq row17503Orientation.signs 8 60 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194608487a354a37183a9438671a371a251 box17503_14_gram2236_run40_eq (run_from_eq row17503Orientation.signs 8 52 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194 box17503_14_gram2236_run48_eq (run_from_eq row17503Orientation.signs 8 44 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a06480 box17503_14_gram2236_run56_eq (run_from_eq row17503Orientation.signs 8 36 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a461946084 box17503_14_gram2236_run64_eq (run_from_eq row17503Orientation.signs 8 28 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120 box17503_14_gram2236_run72_eq (run_from_eq row17503Orientation.signs 8 20 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183 box17503_14_gram2236_run80_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a37142516480 box17503_14_gram2236_run88_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a882a5a28521a482a3a2934293a253924342513240 box17503_14_gram2236_run96_eq (box17503_14_gram2236_run104_eq)))))))))))))

def box17503_14_gram2236 : Tree 11 := .close 108 0x321032a882a5a28521a482a3a2934293a253924342513240213093a84296a9439243a371425164802150324093a8429651a4608454a37183a94392438671a3714251648021506120321093a853a84296928551a46194608487a354a37183a9438671a37182a064802150612095a893a853a891a451a46194608487a354a37183a9438671a371a25164802150612093a853a886a791a451a4619487a354a37183a943a3716480215064a993a853a886a791a451a487a395a354a37183a943605293814381408191a851a850a887a184a1a981a381a0818031
private theorem box17503_14_gram2236_checked : box17503_14_gram2236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2234_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2236_run (by decide +kernel)

def box17503_14_gram2234 : Tree 11 := .split 12 0x903184a5504354a19381438153a891a851a884a140a1a381 1 8 (140773561118213) box17503_14_gram2235 box17503_14_gram2236
private theorem box17503_14_gram2234_checked : box17503_14_gram2234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2233_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2234_run box17503_14_gram2234_left_eq box17503_14_gram2234_right_eq box17503_14_gram2235_checked box17503_14_gram2236_checked

private def box17503_14_gram2237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2233_right.bind (run row17503Orientation.signs 2 0x91a884a1))).map Grid.toRows)
private def box17503_14_gram2237_run0 : Option (Grid 11) := box17503_14_gram2237_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2237_run0_eq : (box17503_14_gram2233_right.bind (run row17503Orientation.signs 2 0x91a884a1)) = box17503_14_gram2237_run0 := by decide +kernel

private theorem box17503_14_gram2237_run : box17503_14_gram2233_right.bind (run row17503Orientation.signs 2 0x91a884a1) = box17503_14_gram2237_run0 :=
  box17503_14_gram2237_run0_eq

private def box17503_14_gram2237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2237_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2237_left : Option (Grid 11) := box17503_14_gram2237_leftRows.map Grid.ofRows
private theorem box17503_14_gram2237_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2237_run0 0 0 1 8 (140773561118213) false = box17503_14_gram2237_left := by decide +kernel

private def box17503_14_gram2237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2237_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2237_right : Option (Grid 11) := box17503_14_gram2237_rightRows.map Grid.ofRows
private theorem box17503_14_gram2237_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2237_run0 0 0 1 8 (140773561118213) true = box17503_14_gram2237_right := by decide +kernel

private def box17503_14_gram2238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2237_left.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a943954382a093a8a94354a1a981938143814081a25153a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2238_run0 : Option (Grid 11) := box17503_14_gram2238_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2238_run0_eq : (box17503_14_gram2237_left.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a943954382a093a8a94354a1a981938143814081a25153a851a850a8918484a1a381a0818031)) = box17503_14_gram2238_run0 := by decide +kernel

private def box17503_14_gram2238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2238_run0.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a943954382a093a8a94354a1a981938143814081a251))).map Grid.toRows)
private def box17503_14_gram2238_run8 : Option (Grid 11) := box17503_14_gram2238_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2238_run8_eq : (box17503_14_gram2238_run0.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a943954382a093a8a94354a1a981938143814081a251)) = box17503_14_gram2238_run8 := by decide +kernel

private def box17503_14_gram2238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2238_run8.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a943954382a0))).map Grid.toRows)
private def box17503_14_gram2238_run16 : Option (Grid 11) := box17503_14_gram2238_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2238_run16_eq : (box17503_14_gram2238_run8.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a943954382a0)) = box17503_14_gram2238_run16 := by decide +kernel

private def box17503_14_gram2238_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2238_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_14_gram2238_run24 : Option (Grid 11) := box17503_14_gram2238_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2238_run24_eq : (box17503_14_gram2238_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_14_gram2238_run24 := by decide +kernel

private theorem box17503_14_gram2238_run : box17503_14_gram2237_left.bind (run row17503Orientation.signs 25 0x80949052928582a095a8a285a943954382a093a8a94354a1a981938143814081a25153a851a850a8918484a1a381a0818031) = box17503_14_gram2238_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x80949052928582a095a8a285a943954382a093a8a94354a1a981938143814081a25153a851a850a8918484a1a381a0818031 box17503_14_gram2238_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x80949052928582a095a8a285a943954382a093a8a94354a1a981938143814081a251 box17503_14_gram2238_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x80949052928582a095a8a285a943954382a0 box17503_14_gram2238_run16_eq (box17503_14_gram2238_run24_eq)))

def box17503_14_gram2238 : Tree 11 := .close 25 0x80949052928582a095a8a285a943954382a093a8a94354a1a981938143814081a25153a851a850a8918484a1a381a0818031
private theorem box17503_14_gram2238_checked : box17503_14_gram2238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2237_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2238_run (by decide +kernel)

private def box17503_14_gram2239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2237_right.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a14081a2512130321032a993a890a8a298519882959285a943438184909180a2859052908182a021a0a285928582a095a893a8a285a94382a093a8a943954354a143814081a2519031215093a853a891a851a850a891a4a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_14_gram2239_run0 : Option (Grid 11) := box17503_14_gram2239_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2239_run0_eq : (box17503_14_gram2237_right.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a14081a2512130321032a993a890a8a298519882959285a943438184909180a2859052908182a021a0a285928582a095a893a8a285a94382a093a8a943954354a143814081a2519031215093a853a891a851a850a891a4a94384a1a981a38193814381a0818031)) = box17503_14_gram2239_run0 := by decide +kernel

private def box17503_14_gram2239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2239_run0.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a14081a2512130321032a993a890a8a298519882959285a943438184909180a2859052908182a021a0a285928582a095a893a8a285a94382a093a8a943954354a143814081a2519031215093a853a891a851a850a891a4))).map Grid.toRows)
private def box17503_14_gram2239_run8 : Option (Grid 11) := box17503_14_gram2239_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2239_run8_eq : (box17503_14_gram2239_run0.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a14081a2512130321032a993a890a8a298519882959285a943438184909180a2859052908182a021a0a285928582a095a893a8a285a94382a093a8a943954354a143814081a2519031215093a853a891a851a850a891a4)) = box17503_14_gram2239_run8 := by decide +kernel

private def box17503_14_gram2239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2239_run8.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a14081a2512130321032a993a890a8a298519882959285a943438184909180a2859052908182a021a0a285928582a095a893a8a285a94382a093a8a943954354a143814081a251))).map Grid.toRows)
private def box17503_14_gram2239_run16 : Option (Grid 11) := box17503_14_gram2239_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2239_run16_eq : (box17503_14_gram2239_run8.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a14081a2512130321032a993a890a8a298519882959285a943438184909180a2859052908182a021a0a285928582a095a893a8a285a94382a093a8a943954354a143814081a251)) = box17503_14_gram2239_run16 := by decide +kernel

private def box17503_14_gram2239_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2239_run16.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a14081a2512130321032a993a890a8a298519882959285a943438184909180a2859052908182a021a0a285928582a095a893a8a285a943))).map Grid.toRows)
private def box17503_14_gram2239_run24 : Option (Grid 11) := box17503_14_gram2239_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2239_run24_eq : (box17503_14_gram2239_run16.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a14081a2512130321032a993a890a8a298519882959285a943438184909180a2859052908182a021a0a285928582a095a893a8a285a943)) = box17503_14_gram2239_run24 := by decide +kernel

private def box17503_14_gram2239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2239_run24.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a14081a2512130321032a993a890a8a298519882959285a943438184909180a2859052908182a0))).map Grid.toRows)
private def box17503_14_gram2239_run32 : Option (Grid 11) := box17503_14_gram2239_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2239_run32_eq : (box17503_14_gram2239_run24.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a14081a2512130321032a993a890a8a298519882959285a943438184909180a2859052908182a0)) = box17503_14_gram2239_run32 := by decide +kernel

private def box17503_14_gram2239_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2239_run32.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a14081a2512130321032a993a890a8a298519882959285))).map Grid.toRows)
private def box17503_14_gram2239_run40 : Option (Grid 11) := box17503_14_gram2239_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2239_run40_eq : (box17503_14_gram2239_run32.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a14081a2512130321032a993a890a8a298519882959285)) = box17503_14_gram2239_run40 := by decide +kernel

private def box17503_14_gram2239_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2239_run40.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a14081a2512130))).map Grid.toRows)
private def box17503_14_gram2239_run48 : Option (Grid 11) := box17503_14_gram2239_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2239_run48_eq : (box17503_14_gram2239_run40.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a14081a2512130)) = box17503_14_gram2239_run48 := by decide +kernel

private def box17503_14_gram2239_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2239_run48.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_14_gram2239_run56 : Option (Grid 11) := box17503_14_gram2239_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2239_run56_eq : (box17503_14_gram2239_run48.bind (run row17503Orientation.signs 1 0x8094)) = box17503_14_gram2239_run56 := by decide +kernel

private theorem box17503_14_gram2239_run : box17503_14_gram2237_right.bind (run row17503Orientation.signs 57 0x8094409390a2a092905292a14081a2512130321032a993a890a8a298519882959285a943438184909180a2859052908182a021a0a285928582a095a893a8a285a94382a093a8a943954354a143814081a2519031215093a853a891a851a850a891a4a94384a1a981a38193814381a0818031) = box17503_14_gram2239_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x8094409390a2a092905292a14081a2512130321032a993a890a8a298519882959285a943438184909180a2859052908182a021a0a285928582a095a893a8a285a94382a093a8a943954354a143814081a2519031215093a853a891a851a850a891a4a94384a1a981a38193814381a0818031 box17503_14_gram2239_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x8094409390a2a092905292a14081a2512130321032a993a890a8a298519882959285a943438184909180a2859052908182a021a0a285928582a095a893a8a285a94382a093a8a943954354a143814081a2519031215093a853a891a851a850a891a4 box17503_14_gram2239_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x8094409390a2a092905292a14081a2512130321032a993a890a8a298519882959285a943438184909180a2859052908182a021a0a285928582a095a893a8a285a94382a093a8a943954354a143814081a251 box17503_14_gram2239_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x8094409390a2a092905292a14081a2512130321032a993a890a8a298519882959285a943438184909180a2859052908182a021a0a285928582a095a893a8a285a943 box17503_14_gram2239_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x8094409390a2a092905292a14081a2512130321032a993a890a8a298519882959285a943438184909180a2859052908182a0 box17503_14_gram2239_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x8094409390a2a092905292a14081a2512130321032a993a890a8a298519882959285 box17503_14_gram2239_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x8094409390a2a092905292a14081a2512130 box17503_14_gram2239_run48_eq (box17503_14_gram2239_run56_eq)))))))

def box17503_14_gram2239 : Tree 11 := .close 57 0x8094409390a2a092905292a14081a2512130321032a993a890a8a298519882959285a943438184909180a2859052908182a021a0a285928582a095a893a8a285a94382a093a8a943954354a143814081a2519031215093a853a891a851a850a891a4a94384a1a981a38193814381a0818031
private theorem box17503_14_gram2239_checked : box17503_14_gram2239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2237_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2239_run (by decide +kernel)

def box17503_14_gram2237 : Tree 11 := .split 2 0x91a884a1 1 8 (140773561118213) box17503_14_gram2238 box17503_14_gram2239
private theorem box17503_14_gram2237_checked : box17503_14_gram2237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2233_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2237_run box17503_14_gram2237_left_eq box17503_14_gram2237_right_eq box17503_14_gram2238_checked box17503_14_gram2239_checked

def box17503_14_gram2233 : Tree 11 := .split 3 0x91a451a4a981 8 10 (-65054350993799) box17503_14_gram2234 box17503_14_gram2237
private theorem box17503_14_gram2233_checked : box17503_14_gram2233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2225_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2233_run box17503_14_gram2233_left_eq box17503_14_gram2233_right_eq box17503_14_gram2234_checked box17503_14_gram2237_checked

def box17503_14_gram2225 : Tree 11 := .split 0 0x0 1 10 (163680793849423) box17503_14_gram2226 box17503_14_gram2233
private theorem box17503_14_gram2225_checked : box17503_14_gram2225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2213_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2225_run box17503_14_gram2225_left_eq box17503_14_gram2225_right_eq box17503_14_gram2226_checked box17503_14_gram2233_checked

def box17503_14_gram2213 : Tree 11 := .split 0 0x0 1 8 (128795131357800) box17503_14_gram2214 box17503_14_gram2225
theorem box17503_14_gram2213_checked : box17503_14_gram2213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2175_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2213_run box17503_14_gram2213_left_eq box17503_14_gram2213_right_eq box17503_14_gram2214_checked box17503_14_gram2225_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
