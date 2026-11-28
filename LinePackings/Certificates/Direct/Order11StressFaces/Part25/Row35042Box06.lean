module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part25.Row35042Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part25.Row35042Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35042 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35042_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35042Pattern row35042Cuts (196796924326324, 197226789392319)))).map Grid.toRows)
private def box35042_6_start : Option (Grid 11) := box35042_6_startRows.map Grid.ofRows
private theorem box35042_6_start_eq : (some (angleStart row35042Pattern row35042Cuts (196796924326324, 197226789392319))) = box35042_6_start := by decide +kernel

private def box35042_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_start.bind (run row35042Orientation.signs 8 0x3210a2769853825376a2954021303210a276a083a3819541213073856385a18597a4a1835481803150319140))).map Grid.toRows)
private def box35042_6_gram0_run0 : Option (Grid 11) := box35042_6_gram0_run0Rows.map Grid.ofRows
private theorem box35042_6_gram0_run0_eq : (box35042_6_start.bind (run row35042Orientation.signs 8 0x3210a2769853825376a2954021303210a276a083a3819541213073856385a18597a4a1835481803150319140)) = box35042_6_gram0_run0 := by decide +kernel

private def box35042_6_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram0_run0.bind (run row35042Orientation.signs 8 0x3210a2769853825376a2954021303210a276a083a381954121307385))).map Grid.toRows)
private def box35042_6_gram0_run8 : Option (Grid 11) := box35042_6_gram0_run8Rows.map Grid.ofRows
private theorem box35042_6_gram0_run8_eq : (box35042_6_gram0_run0.bind (run row35042Orientation.signs 8 0x3210a2769853825376a2954021303210a276a083a381954121307385)) = box35042_6_gram0_run8 := by decide +kernel

private def box35042_6_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram0_run8.bind (run row35042Orientation.signs 6 0x3210a2769853825376a29540))).map Grid.toRows)
private def box35042_6_gram0_run16 : Option (Grid 11) := box35042_6_gram0_run16Rows.map Grid.ofRows
private theorem box35042_6_gram0_run16_eq : (box35042_6_gram0_run8.bind (run row35042Orientation.signs 6 0x3210a2769853825376a29540)) = box35042_6_gram0_run16 := by decide +kernel

private theorem box35042_6_gram0_run : box35042_6_start.bind (run row35042Orientation.signs 22 0x3210a2769853825376a2954021303210a276a083a3819541213073856385a18597a4a1835481803150319140) = box35042_6_gram0_run16 :=
  run_from_eq row35042Orientation.signs 8 14 0x3210a2769853825376a2954021303210a276a083a3819541213073856385a18597a4a1835481803150319140 box35042_6_gram0_run0_eq (run_from_eq row35042Orientation.signs 8 6 0x3210a2769853825376a2954021303210a276a083a381954121307385 box35042_6_gram0_run8_eq (box35042_6_gram0_run16_eq))

private def box35042_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_6_gram0_run16 0 0 3 7 (102704072179307) false).map Grid.toRows)
private def box35042_6_gram0_left : Option (Grid 11) := box35042_6_gram0_leftRows.map Grid.ofRows
private theorem box35042_6_gram0_left_eq : splitChild? row35042Orientation.signs box35042_6_gram0_run16 0 0 3 7 (102704072179307) false = box35042_6_gram0_left := by decide +kernel

private def box35042_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_6_gram0_run16 0 0 3 7 (102704072179307) true).map Grid.toRows)
private def box35042_6_gram0_right : Option (Grid 11) := box35042_6_gram0_rightRows.map Grid.ofRows
private theorem box35042_6_gram0_right_eq : splitChild? row35042Orientation.signs box35042_6_gram0_run16 0 0 3 7 (102704072179307) true = box35042_6_gram0_right := by decide +kernel

private def box35042_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram0_left.bind (run row35042Orientation.signs 6 0x82533250a0835273a3877583))).map Grid.toRows)
private def box35042_6_gram1_run0 : Option (Grid 11) := box35042_6_gram1_run0Rows.map Grid.ofRows
private theorem box35042_6_gram1_run0_eq : (box35042_6_gram0_left.bind (run row35042Orientation.signs 6 0x82533250a0835273a3877583)) = box35042_6_gram1_run0 := by decide +kernel

private theorem box35042_6_gram1_run : box35042_6_gram0_left.bind (run row35042Orientation.signs 6 0x82533250a0835273a3877583) = box35042_6_gram1_run0 :=
  box35042_6_gram1_run0_eq

private def box35042_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_6_gram1_run0 0 0 1 7 (-68640281904929) false).map Grid.toRows)
private def box35042_6_gram1_left : Option (Grid 11) := box35042_6_gram1_leftRows.map Grid.ofRows
private theorem box35042_6_gram1_left_eq : splitChild? row35042Orientation.signs box35042_6_gram1_run0 0 0 1 7 (-68640281904929) false = box35042_6_gram1_left := by decide +kernel

private def box35042_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_6_gram1_run0 0 0 1 7 (-68640281904929) true).map Grid.toRows)
private def box35042_6_gram1_right : Option (Grid 11) := box35042_6_gram1_rightRows.map Grid.ofRows
private theorem box35042_6_gram1_right_eq : splitChild? row35042Orientation.signs box35042_6_gram1_run0 0 0 1 7 (-68640281904929) true = box35042_6_gram1_right := by decide +kernel

private def box35042_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram1_left.bind (run row35042Orientation.signs 8 0x98406320825384713250718552737581))).map Grid.toRows)
private def box35042_6_gram2_run0 : Option (Grid 11) := box35042_6_gram2_run0Rows.map Grid.ofRows
private theorem box35042_6_gram2_run0_eq : (box35042_6_gram1_left.bind (run row35042Orientation.signs 8 0x98406320825384713250718552737581)) = box35042_6_gram2_run0 := by decide +kernel

private theorem box35042_6_gram2_run : box35042_6_gram1_left.bind (run row35042Orientation.signs 8 0x98406320825384713250718552737581) = box35042_6_gram2_run0 :=
  box35042_6_gram2_run0_eq

private def box35042_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_6_gram2_run0 0 0 3 7 (58916032845953) false).map Grid.toRows)
private def box35042_6_gram2_left : Option (Grid 11) := box35042_6_gram2_leftRows.map Grid.ofRows
private theorem box35042_6_gram2_left_eq : splitChild? row35042Orientation.signs box35042_6_gram2_run0 0 0 3 7 (58916032845953) false = box35042_6_gram2_left := by decide +kernel

private def box35042_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_6_gram2_run0 0 0 3 7 (58916032845953) true).map Grid.toRows)
private def box35042_6_gram2_right : Option (Grid 11) := box35042_6_gram2_rightRows.map Grid.ofRows
private theorem box35042_6_gram2_right_eq : splitChild? row35042Orientation.signs box35042_6_gram2_run0 0 0 3 7 (58916032845953) true = box35042_6_gram2_right := by decide +kernel

private def box35042_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram2_left.bind (run row35042Orientation.signs 8 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4a17491749753a062a2819741a490218095a891a86097a193a0838073a062a281827197419831218096a7609770949174a1939753974195a891a8a19380738271983196a7a27697a470949174a4939753765395a8a3877185437575837083a573))).map Grid.toRows)
private def box35042_6_gram3_run0 : Option (Grid 11) := box35042_6_gram3_run0Rows.map Grid.ofRows
private theorem box35042_6_gram3_run0_eq : (box35042_6_gram2_left.bind (run row35042Orientation.signs 8 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4a17491749753a062a2819741a490218095a891a86097a193a0838073a062a281827197419831218096a7609770949174a1939753974195a891a8a19380738271983196a7a27697a470949174a4939753765395a8a3877185437575837083a573)) = box35042_6_gram3_run0 := by decide +kernel

private def box35042_6_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram3_run0.bind (run row35042Orientation.signs 8 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4a17491749753a062a2819741a490218095a891a86097a193a0838073a062a281827197419831218096a7609770949174a1939753974195a891a8a19380738271983196a7a27697a470949174a4939753))).map Grid.toRows)
private def box35042_6_gram3_run8 : Option (Grid 11) := box35042_6_gram3_run8Rows.map Grid.ofRows
private theorem box35042_6_gram3_run8_eq : (box35042_6_gram3_run0.bind (run row35042Orientation.signs 8 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4a17491749753a062a2819741a490218095a891a86097a193a0838073a062a281827197419831218096a7609770949174a1939753974195a891a8a19380738271983196a7a27697a470949174a4939753)) = box35042_6_gram3_run8 := by decide +kernel

private def box35042_6_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram3_run8.bind (run row35042Orientation.signs 8 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4a17491749753a062a2819741a490218095a891a86097a193a0838073a062a281827197419831218096a7609770949174a1939753974195a891a8a19380738271))).map Grid.toRows)
private def box35042_6_gram3_run16 : Option (Grid 11) := box35042_6_gram3_run16Rows.map Grid.ofRows
private theorem box35042_6_gram3_run16_eq : (box35042_6_gram3_run8.bind (run row35042Orientation.signs 8 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4a17491749753a062a2819741a490218095a891a86097a193a0838073a062a281827197419831218096a7609770949174a1939753974195a891a8a19380738271)) = box35042_6_gram3_run16 := by decide +kernel

private def box35042_6_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram3_run16.bind (run row35042Orientation.signs 8 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4a17491749753a062a2819741a490218095a891a86097a193a0838073a062a281827197419831218096a7609770949174))).map Grid.toRows)
private def box35042_6_gram3_run24 : Option (Grid 11) := box35042_6_gram3_run24Rows.map Grid.ofRows
private theorem box35042_6_gram3_run24_eq : (box35042_6_gram3_run16.bind (run row35042Orientation.signs 8 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4a17491749753a062a2819741a490218095a891a86097a193a0838073a062a281827197419831218096a7609770949174)) = box35042_6_gram3_run24 := by decide +kernel

private def box35042_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram3_run24.bind (run row35042Orientation.signs 8 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4a17491749753a062a2819741a490218095a891a86097a193a0838073a062a281))).map Grid.toRows)
private def box35042_6_gram3_run32 : Option (Grid 11) := box35042_6_gram3_run32Rows.map Grid.ofRows
private theorem box35042_6_gram3_run32_eq : (box35042_6_gram3_run24.bind (run row35042Orientation.signs 8 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4a17491749753a062a2819741a490218095a891a86097a193a0838073a062a281)) = box35042_6_gram3_run32 := by decide +kernel

private def box35042_6_gram3_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram3_run32.bind (run row35042Orientation.signs 8 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4a17491749753a062a2819741a4902180))).map Grid.toRows)
private def box35042_6_gram3_run40 : Option (Grid 11) := box35042_6_gram3_run40Rows.map Grid.ofRows
private theorem box35042_6_gram3_run40_eq : (box35042_6_gram3_run32.bind (run row35042Orientation.signs 8 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4a17491749753a062a2819741a4902180)) = box35042_6_gram3_run40 := by decide +kernel

private def box35042_6_gram3_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram3_run40.bind (run row35042Orientation.signs 8 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4))).map Grid.toRows)
private def box35042_6_gram3_run48 : Option (Grid 11) := box35042_6_gram3_run48Rows.map Grid.ofRows
private theorem box35042_6_gram3_run48_eq : (box35042_6_gram3_run40.bind (run row35042Orientation.signs 8 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4)) = box35042_6_gram3_run48 := by decide +kernel

private def box35042_6_gram3_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram3_run48.bind (run row35042Orientation.signs 6 0x312032a721a7a397a27671a4))).map Grid.toRows)
private def box35042_6_gram3_run56 : Option (Grid 11) := box35042_6_gram3_run56Rows.map Grid.ofRows
private theorem box35042_6_gram3_run56_eq : (box35042_6_gram3_run48.bind (run row35042Orientation.signs 6 0x312032a721a7a397a27671a4)) = box35042_6_gram3_run56 := by decide +kernel

private theorem box35042_6_gram3_run : box35042_6_gram2_left.bind (run row35042Orientation.signs 62 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4a17491749753a062a2819741a490218095a891a86097a193a0838073a062a281827197419831218096a7609770949174a1939753974195a891a8a19380738271983196a7a27697a470949174a4939753765395a8a3877185437575837083a573) = box35042_6_gram3_run56 :=
  run_from_eq row35042Orientation.signs 8 54 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4a17491749753a062a2819741a490218095a891a86097a193a0838073a062a281827197419831218096a7609770949174a1939753974195a891a8a19380738271983196a7a27697a470949174a4939753765395a8a3877185437575837083a573 box35042_6_gram3_run0_eq (run_from_eq row35042Orientation.signs 8 46 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4a17491749753a062a2819741a490218095a891a86097a193a0838073a062a281827197419831218096a7609770949174a1939753974195a891a8a19380738271983196a7a27697a470949174a4939753 box35042_6_gram3_run8_eq (run_from_eq row35042Orientation.signs 8 38 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4a17491749753a062a2819741a490218095a891a86097a193a0838073a062a281827197419831218096a7609770949174a1939753974195a891a8a19380738271 box35042_6_gram3_run16_eq (run_from_eq row35042Orientation.signs 8 30 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4a17491749753a062a2819741a490218095a891a86097a193a0838073a062a281827197419831218096a7609770949174 box35042_6_gram3_run24_eq (run_from_eq row35042Orientation.signs 8 22 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4a17491749753a062a2819741a490218095a891a86097a193a0838073a062a281 box35042_6_gram3_run32_eq (run_from_eq row35042Orientation.signs 8 14 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4a17491749753a062a2819741a4902180 box35042_6_gram3_run40_eq (run_from_eq row35042Orientation.signs 8 6 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4 box35042_6_gram3_run48_eq (box35042_6_gram3_run56_eq)))))))

def box35042_6_gram3 : Tree 11 := .close 62 0x312032a721a7a397a27671a4a174a273a781a3819741a490a09771a4a17491749753a062a2819741a490218095a891a86097a193a0838073a062a281827197419831218096a7609770949174a1939753974195a891a8a19380738271983196a7a27697a470949174a4939753765395a8a3877185437575837083a573
private theorem box35042_6_gram3_checked : box35042_6_gram3.checkToFrom row35042Orientation.signs (fun _ => false) box35042_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box35042_6_gram3_run (by decide +kernel)

private def box35042_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram2_right.bind (run row35042Orientation.signs 2 0xa2736372))).map Grid.toRows)
private def box35042_6_gram4_run0 : Option (Grid 11) := box35042_6_gram4_run0Rows.map Grid.ofRows
private theorem box35042_6_gram4_run0_eq : (box35042_6_gram2_right.bind (run row35042Orientation.signs 2 0xa2736372)) = box35042_6_gram4_run0 := by decide +kernel

private theorem box35042_6_gram4_run : box35042_6_gram2_right.bind (run row35042Orientation.signs 2 0xa2736372) = box35042_6_gram4_run0 :=
  box35042_6_gram4_run0_eq

private def box35042_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_6_gram4_run0 0 0 1 7 (-106101562896995) false).map Grid.toRows)
private def box35042_6_gram4_left : Option (Grid 11) := box35042_6_gram4_leftRows.map Grid.ofRows
private theorem box35042_6_gram4_left_eq : splitChild? row35042Orientation.signs box35042_6_gram4_run0 0 0 1 7 (-106101562896995) false = box35042_6_gram4_left := by decide +kernel

private def box35042_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_6_gram4_run0 0 0 1 7 (-106101562896995) true).map Grid.toRows)
private def box35042_6_gram4_right : Option (Grid 11) := box35042_6_gram4_rightRows.map Grid.ofRows
private theorem box35042_6_gram4_right_eq : splitChild? row35042Orientation.signs box35042_6_gram4_run0 0 0 1 7 (-106101562896995) true = box35042_6_gram4_right := by decide +kernel

private def box35042_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram4_left.bind (run row35042Orientation.signs 8 0x632063a996a732a7a3976097a276967097407653758132717031))).map Grid.toRows)
private def box35042_6_gram5_run0 : Option (Grid 11) := box35042_6_gram5_run0Rows.map Grid.ofRows
private theorem box35042_6_gram5_run0_eq : (box35042_6_gram4_left.bind (run row35042Orientation.signs 8 0x632063a996a732a7a3976097a276967097407653758132717031)) = box35042_6_gram5_run0 := by decide +kernel

private def box35042_6_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram5_run0.bind (run row35042Orientation.signs 5 0x632063a996a732a7a397))).map Grid.toRows)
private def box35042_6_gram5_run8 : Option (Grid 11) := box35042_6_gram5_run8Rows.map Grid.ofRows
private theorem box35042_6_gram5_run8_eq : (box35042_6_gram5_run0.bind (run row35042Orientation.signs 5 0x632063a996a732a7a397)) = box35042_6_gram5_run8 := by decide +kernel

private theorem box35042_6_gram5_run : box35042_6_gram4_left.bind (run row35042Orientation.signs 13 0x632063a996a732a7a3976097a276967097407653758132717031) = box35042_6_gram5_run8 :=
  run_from_eq row35042Orientation.signs 8 5 0x632063a996a732a7a3976097a276967097407653758132717031 box35042_6_gram5_run0_eq (box35042_6_gram5_run8_eq)

def box35042_6_gram5 : Tree 11 := .close 13 0x632063a996a732a7a3976097a276967097407653758132717031
private theorem box35042_6_gram5_checked : box35042_6_gram5.checkToFrom row35042Orientation.signs (fun _ => false) box35042_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box35042_6_gram5_run (by decide +kernel)

private def box35042_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram4_right.bind (run row35042Orientation.signs 8 0x91a8a19391a8a19391a8a19391a8a19391a896a7978382719840a2767653758143818471))).map Grid.toRows)
private def box35042_6_gram6_run0 : Option (Grid 11) := box35042_6_gram6_run0Rows.map Grid.ofRows
private theorem box35042_6_gram6_run0_eq : (box35042_6_gram4_right.bind (run row35042Orientation.signs 8 0x91a8a19391a8a19391a8a19391a8a19391a896a7978382719840a2767653758143818471)) = box35042_6_gram6_run0 := by decide +kernel

private def box35042_6_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram6_run0.bind (run row35042Orientation.signs 8 0x91a8a19391a8a19391a8a19391a8a19391a896a7))).map Grid.toRows)
private def box35042_6_gram6_run8 : Option (Grid 11) := box35042_6_gram6_run8Rows.map Grid.ofRows
private theorem box35042_6_gram6_run8_eq : (box35042_6_gram6_run0.bind (run row35042Orientation.signs 8 0x91a8a19391a8a19391a8a19391a8a19391a896a7)) = box35042_6_gram6_run8 := by decide +kernel

private def box35042_6_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram6_run8.bind (run row35042Orientation.signs 2 0x91a8a193))).map Grid.toRows)
private def box35042_6_gram6_run16 : Option (Grid 11) := box35042_6_gram6_run16Rows.map Grid.ofRows
private theorem box35042_6_gram6_run16_eq : (box35042_6_gram6_run8.bind (run row35042Orientation.signs 2 0x91a8a193)) = box35042_6_gram6_run16 := by decide +kernel

private theorem box35042_6_gram6_run : box35042_6_gram4_right.bind (run row35042Orientation.signs 18 0x91a8a19391a8a19391a8a19391a8a19391a896a7978382719840a2767653758143818471) = box35042_6_gram6_run16 :=
  run_from_eq row35042Orientation.signs 8 10 0x91a8a19391a8a19391a8a19391a8a19391a896a7978382719840a2767653758143818471 box35042_6_gram6_run0_eq (run_from_eq row35042Orientation.signs 8 2 0x91a8a19391a8a19391a8a19391a8a19391a896a7 box35042_6_gram6_run8_eq (box35042_6_gram6_run16_eq))

private def box35042_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_6_gram6_run16 0 0 3 7 (80810052512630) false).map Grid.toRows)
private def box35042_6_gram6_left : Option (Grid 11) := box35042_6_gram6_leftRows.map Grid.ofRows
private theorem box35042_6_gram6_left_eq : splitChild? row35042Orientation.signs box35042_6_gram6_run16 0 0 3 7 (80810052512630) false = box35042_6_gram6_left := by decide +kernel

private def box35042_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_6_gram6_run16 0 0 3 7 (80810052512630) true).map Grid.toRows)
private def box35042_6_gram6_right : Option (Grid 11) := box35042_6_gram6_rightRows.map Grid.ofRows
private theorem box35042_6_gram6_right_eq : splitChild? row35042Orientation.signs box35042_6_gram6_run16 0 0 3 7 (80810052512630) true = box35042_6_gram6_right := by decide +kernel

private def box35042_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram6_left.bind (run row35042Orientation.signs 8 0x8421824021308210321042a732a721a7a27671a480a4a394a274a1747653a4814281a4902180a1938273a073a372a07243717031))).map Grid.toRows)
private def box35042_6_gram7_run0 : Option (Grid 11) := box35042_6_gram7_run0Rows.map Grid.ofRows
private theorem box35042_6_gram7_run0_eq : (box35042_6_gram6_left.bind (run row35042Orientation.signs 8 0x8421824021308210321042a732a721a7a27671a480a4a394a274a1747653a4814281a4902180a1938273a073a372a07243717031)) = box35042_6_gram7_run0 := by decide +kernel

private def box35042_6_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram7_run0.bind (run row35042Orientation.signs 8 0x8421824021308210321042a732a721a7a27671a480a4a394a274a1747653a4814281a490))).map Grid.toRows)
private def box35042_6_gram7_run8 : Option (Grid 11) := box35042_6_gram7_run8Rows.map Grid.ofRows
private theorem box35042_6_gram7_run8_eq : (box35042_6_gram7_run0.bind (run row35042Orientation.signs 8 0x8421824021308210321042a732a721a7a27671a480a4a394a274a1747653a4814281a490)) = box35042_6_gram7_run8 := by decide +kernel

private def box35042_6_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram7_run8.bind (run row35042Orientation.signs 8 0x8421824021308210321042a732a721a7a27671a4))).map Grid.toRows)
private def box35042_6_gram7_run16 : Option (Grid 11) := box35042_6_gram7_run16Rows.map Grid.ofRows
private theorem box35042_6_gram7_run16_eq : (box35042_6_gram7_run8.bind (run row35042Orientation.signs 8 0x8421824021308210321042a732a721a7a27671a4)) = box35042_6_gram7_run16 := by decide +kernel

private def box35042_6_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram7_run16.bind (run row35042Orientation.signs 2 0x84218240))).map Grid.toRows)
private def box35042_6_gram7_run24 : Option (Grid 11) := box35042_6_gram7_run24Rows.map Grid.ofRows
private theorem box35042_6_gram7_run24_eq : (box35042_6_gram7_run16.bind (run row35042Orientation.signs 2 0x84218240)) = box35042_6_gram7_run24 := by decide +kernel

private theorem box35042_6_gram7_run : box35042_6_gram6_left.bind (run row35042Orientation.signs 26 0x8421824021308210321042a732a721a7a27671a480a4a394a274a1747653a4814281a4902180a1938273a073a372a07243717031) = box35042_6_gram7_run24 :=
  run_from_eq row35042Orientation.signs 8 18 0x8421824021308210321042a732a721a7a27671a480a4a394a274a1747653a4814281a4902180a1938273a073a372a07243717031 box35042_6_gram7_run0_eq (run_from_eq row35042Orientation.signs 8 10 0x8421824021308210321042a732a721a7a27671a480a4a394a274a1747653a4814281a490 box35042_6_gram7_run8_eq (run_from_eq row35042Orientation.signs 8 2 0x8421824021308210321042a732a721a7a27671a4 box35042_6_gram7_run16_eq (box35042_6_gram7_run24_eq)))

def box35042_6_gram7 : Tree 11 := .close 26 0x8421824021308210321042a732a721a7a27671a480a4a394a274a1747653a4814281a4902180a1938273a073a372a07243717031
private theorem box35042_6_gram7_checked : box35042_6_gram7.checkToFrom row35042Orientation.signs (fun _ => false) box35042_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box35042_6_gram7_run (by decide +kernel)

private def box35042_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram6_right.bind (run row35042Orientation.signs 8 0xa174a490a094a062a481a28140812180a0976097a276a19397838273a07380737653a37263727031))).map Grid.toRows)
private def box35042_6_gram8_run0 : Option (Grid 11) := box35042_6_gram8_run0Rows.map Grid.ofRows
private theorem box35042_6_gram8_run0_eq : (box35042_6_gram6_right.bind (run row35042Orientation.signs 8 0xa174a490a094a062a481a28140812180a0976097a276a19397838273a07380737653a37263727031)) = box35042_6_gram8_run0 := by decide +kernel

private def box35042_6_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram8_run0.bind (run row35042Orientation.signs 8 0xa174a490a094a062a481a28140812180a0976097a276a193))).map Grid.toRows)
private def box35042_6_gram8_run8 : Option (Grid 11) := box35042_6_gram8_run8Rows.map Grid.ofRows
private theorem box35042_6_gram8_run8_eq : (box35042_6_gram8_run0.bind (run row35042Orientation.signs 8 0xa174a490a094a062a481a28140812180a0976097a276a193)) = box35042_6_gram8_run8 := by decide +kernel

private def box35042_6_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram8_run8.bind (run row35042Orientation.signs 4 0xa174a490a094a062))).map Grid.toRows)
private def box35042_6_gram8_run16 : Option (Grid 11) := box35042_6_gram8_run16Rows.map Grid.ofRows
private theorem box35042_6_gram8_run16_eq : (box35042_6_gram8_run8.bind (run row35042Orientation.signs 4 0xa174a490a094a062)) = box35042_6_gram8_run16 := by decide +kernel

private theorem box35042_6_gram8_run : box35042_6_gram6_right.bind (run row35042Orientation.signs 20 0xa174a490a094a062a481a28140812180a0976097a276a19397838273a07380737653a37263727031) = box35042_6_gram8_run16 :=
  run_from_eq row35042Orientation.signs 8 12 0xa174a490a094a062a481a28140812180a0976097a276a19397838273a07380737653a37263727031 box35042_6_gram8_run0_eq (run_from_eq row35042Orientation.signs 8 4 0xa174a490a094a062a481a28140812180a0976097a276a193 box35042_6_gram8_run8_eq (box35042_6_gram8_run16_eq))

def box35042_6_gram8 : Tree 11 := .close 20 0xa174a490a094a062a481a28140812180a0976097a276a19397838273a07380737653a37263727031
private theorem box35042_6_gram8_checked : box35042_6_gram8.checkToFrom row35042Orientation.signs (fun _ => false) box35042_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box35042_6_gram8_run (by decide +kernel)

def box35042_6_gram6 : Tree 11 := .split 18 0x91a8a19391a8a19391a8a19391a8a19391a896a7978382719840a2767653758143818471 3 7 (80810052512630) box35042_6_gram7 box35042_6_gram8
private theorem box35042_6_gram6_checked : box35042_6_gram6.checkToFrom row35042Orientation.signs (fun _ => false) box35042_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box35042_6_gram6_run box35042_6_gram6_left_eq box35042_6_gram6_right_eq box35042_6_gram7_checked box35042_6_gram8_checked

def box35042_6_gram4 : Tree 11 := .split 2 0xa2736372 1 7 (-106101562896995) box35042_6_gram5 box35042_6_gram6
private theorem box35042_6_gram4_checked : box35042_6_gram4.checkToFrom row35042Orientation.signs (fun _ => false) box35042_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box35042_6_gram4_run box35042_6_gram4_left_eq box35042_6_gram4_right_eq box35042_6_gram5_checked box35042_6_gram6_checked

def box35042_6_gram2 : Tree 11 := .split 8 0x98406320825384713250718552737581 3 7 (58916032845953) box35042_6_gram3 box35042_6_gram4
private theorem box35042_6_gram2_checked : box35042_6_gram2.checkToFrom row35042Orientation.signs (fun _ => false) box35042_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box35042_6_gram2_run box35042_6_gram2_left_eq box35042_6_gram2_right_eq box35042_6_gram3_checked box35042_6_gram4_checked

private def box35042_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram1_right.bind (run row35042Orientation.signs 8 0x645164a0a49061a771a4a174a083807376a2a372a0726072a7817381a2818271a4902180327080a964a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a7a27671a470a4a174a083807376a2a072a490a24042a7a27670a4a083807376a2a072a49070a4a0727031a490a07273817031))).map Grid.toRows)
private def box35042_6_gram9_run0 : Option (Grid 11) := box35042_6_gram9_run0Rows.map Grid.ofRows
private theorem box35042_6_gram9_run0_eq : (box35042_6_gram1_right.bind (run row35042Orientation.signs 8 0x645164a0a49061a771a4a174a083807376a2a372a0726072a7817381a2818271a4902180327080a964a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a7a27671a470a4a174a083807376a2a072a490a24042a7a27670a4a083807376a2a072a49070a4a0727031a490a07273817031)) = box35042_6_gram9_run0 := by decide +kernel

private def box35042_6_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram9_run0.bind (run row35042Orientation.signs 8 0x645164a0a49061a771a4a174a083807376a2a372a0726072a7817381a2818271a4902180327080a964a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a7a27671a470a4a174a083807376a2a072a490a24042a7a27670a4a083807376a2a072))).map Grid.toRows)
private def box35042_6_gram9_run8 : Option (Grid 11) := box35042_6_gram9_run8Rows.map Grid.ofRows
private theorem box35042_6_gram9_run8_eq : (box35042_6_gram9_run0.bind (run row35042Orientation.signs 8 0x645164a0a49061a771a4a174a083807376a2a372a0726072a7817381a2818271a4902180327080a964a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a7a27671a470a4a174a083807376a2a072a490a24042a7a27670a4a083807376a2a072)) = box35042_6_gram9_run8 := by decide +kernel

private def box35042_6_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram9_run8.bind (run row35042Orientation.signs 8 0x645164a0a49061a771a4a174a083807376a2a372a0726072a7817381a2818271a4902180327080a964a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a7a27671a470a4a174a083807376a2a072a490))).map Grid.toRows)
private def box35042_6_gram9_run16 : Option (Grid 11) := box35042_6_gram9_run16Rows.map Grid.ofRows
private theorem box35042_6_gram9_run16_eq : (box35042_6_gram9_run8.bind (run row35042Orientation.signs 8 0x645164a0a49061a771a4a174a083807376a2a372a0726072a7817381a2818271a4902180327080a964a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a7a27671a470a4a174a083807376a2a072a490)) = box35042_6_gram9_run16 := by decide +kernel

private def box35042_6_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram9_run16.bind (run row35042Orientation.signs 8 0x645164a0a49061a771a4a174a083807376a2a372a0726072a7817381a2818271a4902180327080a964a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a7a276))).map Grid.toRows)
private def box35042_6_gram9_run24 : Option (Grid 11) := box35042_6_gram9_run24Rows.map Grid.ofRows
private theorem box35042_6_gram9_run24_eq : (box35042_6_gram9_run16.bind (run row35042Orientation.signs 8 0x645164a0a49061a771a4a174a083807376a2a372a0726072a7817381a2818271a4902180327080a964a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a7a276)) = box35042_6_gram9_run24 := by decide +kernel

private def box35042_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram9_run24.bind (run row35042Orientation.signs 8 0x645164a0a49061a771a4a174a083807376a2a372a0726072a7817381a2818271a4902180327080a964a7a27671a470a4a174a083807376a2))).map Grid.toRows)
private def box35042_6_gram9_run32 : Option (Grid 11) := box35042_6_gram9_run32Rows.map Grid.ofRows
private theorem box35042_6_gram9_run32_eq : (box35042_6_gram9_run24.bind (run row35042Orientation.signs 8 0x645164a0a49061a771a4a174a083807376a2a372a0726072a7817381a2818271a4902180327080a964a7a27671a470a4a174a083807376a2)) = box35042_6_gram9_run32 := by decide +kernel

private def box35042_6_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram9_run32.bind (run row35042Orientation.signs 8 0x645164a0a49061a771a4a174a083807376a2a372a0726072a7817381a2818271a4902180327080a9))).map Grid.toRows)
private def box35042_6_gram9_run40 : Option (Grid 11) := box35042_6_gram9_run40Rows.map Grid.ofRows
private theorem box35042_6_gram9_run40_eq : (box35042_6_gram9_run32.bind (run row35042Orientation.signs 8 0x645164a0a49061a771a4a174a083807376a2a372a0726072a7817381a2818271a4902180327080a9)) = box35042_6_gram9_run40 := by decide +kernel

private def box35042_6_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram9_run40.bind (run row35042Orientation.signs 8 0x645164a0a49061a771a4a174a083807376a2a372a0726072))).map Grid.toRows)
private def box35042_6_gram9_run48 : Option (Grid 11) := box35042_6_gram9_run48Rows.map Grid.ofRows
private theorem box35042_6_gram9_run48_eq : (box35042_6_gram9_run40.bind (run row35042Orientation.signs 8 0x645164a0a49061a771a4a174a083807376a2a372a0726072)) = box35042_6_gram9_run48 := by decide +kernel

private def box35042_6_gram9_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram9_run48.bind (run row35042Orientation.signs 4 0x645164a0a49061a7))).map Grid.toRows)
private def box35042_6_gram9_run56 : Option (Grid 11) := box35042_6_gram9_run56Rows.map Grid.ofRows
private theorem box35042_6_gram9_run56_eq : (box35042_6_gram9_run48.bind (run row35042Orientation.signs 4 0x645164a0a49061a7)) = box35042_6_gram9_run56 := by decide +kernel

private theorem box35042_6_gram9_run : box35042_6_gram1_right.bind (run row35042Orientation.signs 60 0x645164a0a49061a771a4a174a083807376a2a372a0726072a7817381a2818271a4902180327080a964a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a7a27671a470a4a174a083807376a2a072a490a24042a7a27670a4a083807376a2a072a49070a4a0727031a490a07273817031) = box35042_6_gram9_run56 :=
  run_from_eq row35042Orientation.signs 8 52 0x645164a0a49061a771a4a174a083807376a2a372a0726072a7817381a2818271a4902180327080a964a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a7a27671a470a4a174a083807376a2a072a490a24042a7a27670a4a083807376a2a072a49070a4a0727031a490a07273817031 box35042_6_gram9_run0_eq (run_from_eq row35042Orientation.signs 8 44 0x645164a0a49061a771a4a174a083807376a2a372a0726072a7817381a2818271a4902180327080a964a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a7a27671a470a4a174a083807376a2a072a490a24042a7a27670a4a083807376a2a072 box35042_6_gram9_run8_eq (run_from_eq row35042Orientation.signs 8 36 0x645164a0a49061a771a4a174a083807376a2a372a0726072a7817381a2818271a4902180327080a964a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a7a27671a470a4a174a083807376a2a072a490 box35042_6_gram9_run16_eq (run_from_eq row35042Orientation.signs 8 28 0x645164a0a49061a771a4a174a083807376a2a372a0726072a7817381a2818271a4902180327080a964a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a7a276 box35042_6_gram9_run24_eq (run_from_eq row35042Orientation.signs 8 20 0x645164a0a49061a771a4a174a083807376a2a372a0726072a7817381a2818271a4902180327080a964a7a27671a470a4a174a083807376a2 box35042_6_gram9_run32_eq (run_from_eq row35042Orientation.signs 8 12 0x645164a0a49061a771a4a174a083807376a2a372a0726072a7817381a2818271a4902180327080a9 box35042_6_gram9_run40_eq (run_from_eq row35042Orientation.signs 8 4 0x645164a0a49061a771a4a174a083807376a2a372a0726072 box35042_6_gram9_run48_eq (box35042_6_gram9_run56_eq)))))))

def box35042_6_gram9 : Tree 11 := .close 60 0x645164a0a49061a771a4a174a083807376a2a372a0726072a7817381a2818271a4902180327080a964a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a7a27671a470a4a174a083807376a2a072a490a24042a7a27670a4a083807376a2a072a49070a4a0727031a490a07273817031
private theorem box35042_6_gram9_checked : box35042_6_gram9.checkToFrom row35042Orientation.signs (fun _ => false) box35042_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box35042_6_gram9_run (by decide +kernel)

def box35042_6_gram1 : Tree 11 := .split 6 0x82533250a0835273a3877583 1 7 (-68640281904929) box35042_6_gram2 box35042_6_gram9
private theorem box35042_6_gram1_checked : box35042_6_gram1.checkToFrom row35042Orientation.signs (fun _ => false) box35042_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box35042_6_gram1_run box35042_6_gram1_left_eq box35042_6_gram1_right_eq box35042_6_gram2_checked box35042_6_gram9_checked

private def box35042_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram0_right.bind (run row35042Orientation.signs 2 0x71837083))).map Grid.toRows)
private def box35042_6_gram10_run0 : Option (Grid 11) := box35042_6_gram10_run0Rows.map Grid.ofRows
private theorem box35042_6_gram10_run0_eq : (box35042_6_gram0_right.bind (run row35042Orientation.signs 2 0x71837083)) = box35042_6_gram10_run0 := by decide +kernel

private theorem box35042_6_gram10_run : box35042_6_gram0_right.bind (run row35042Orientation.signs 2 0x71837083) = box35042_6_gram10_run0 :=
  box35042_6_gram10_run0_eq

private def box35042_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_6_gram10_run0 0 0 1 7 (-53728047932114) false).map Grid.toRows)
private def box35042_6_gram10_left : Option (Grid 11) := box35042_6_gram10_leftRows.map Grid.ofRows
private theorem box35042_6_gram10_left_eq : splitChild? row35042Orientation.signs box35042_6_gram10_run0 0 0 1 7 (-53728047932114) false = box35042_6_gram10_left := by decide +kernel

private def box35042_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_6_gram10_run0 0 0 1 7 (-53728047932114) true).map Grid.toRows)
private def box35042_6_gram10_right : Option (Grid 11) := box35042_6_gram10_rightRows.map Grid.ofRows
private theorem box35042_6_gram10_right_eq : splitChild? row35042Orientation.signs box35042_6_gram10_run0 0 0 1 7 (-53728047932114) true = box35042_6_gram10_right := by decide +kernel

private def box35042_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram10_left.bind (run row35042Orientation.signs 8 0x63723250a2768273527376536372a072325052737653637275817381))).map Grid.toRows)
private def box35042_6_gram11_run0 : Option (Grid 11) := box35042_6_gram11_run0Rows.map Grid.ofRows
private theorem box35042_6_gram11_run0_eq : (box35042_6_gram10_left.bind (run row35042Orientation.signs 8 0x63723250a2768273527376536372a072325052737653637275817381)) = box35042_6_gram11_run0 := by decide +kernel

private def box35042_6_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram11_run0.bind (run row35042Orientation.signs 6 0x63723250a276827352737653))).map Grid.toRows)
private def box35042_6_gram11_run8 : Option (Grid 11) := box35042_6_gram11_run8Rows.map Grid.ofRows
private theorem box35042_6_gram11_run8_eq : (box35042_6_gram11_run0.bind (run row35042Orientation.signs 6 0x63723250a276827352737653)) = box35042_6_gram11_run8 := by decide +kernel

private theorem box35042_6_gram11_run : box35042_6_gram10_left.bind (run row35042Orientation.signs 14 0x63723250a2768273527376536372a072325052737653637275817381) = box35042_6_gram11_run8 :=
  run_from_eq row35042Orientation.signs 8 6 0x63723250a2768273527376536372a072325052737653637275817381 box35042_6_gram11_run0_eq (box35042_6_gram11_run8_eq)

private def box35042_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_6_gram11_run8 0 0 1 7 (-83736407651119) false).map Grid.toRows)
private def box35042_6_gram11_left : Option (Grid 11) := box35042_6_gram11_leftRows.map Grid.ofRows
private theorem box35042_6_gram11_left_eq : splitChild? row35042Orientation.signs box35042_6_gram11_run8 0 0 1 7 (-83736407651119) false = box35042_6_gram11_left := by decide +kernel

private def box35042_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_6_gram11_run8 0 0 1 7 (-83736407651119) true).map Grid.toRows)
private def box35042_6_gram11_right : Option (Grid 11) := box35042_6_gram11_rightRows.map Grid.ofRows
private theorem box35042_6_gram11_right_eq : splitChild? row35042Orientation.signs box35042_6_gram11_run8 0 0 1 7 (-83736407651119) true = box35042_6_gram11_right := by decide +kernel

private def box35042_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram11_left.bind (run row35042Orientation.signs 8 0x649364a2a4726472a281428182717690a4906390218096709740632096a760a7a0976097a276a493a1937183827391738073975376539543a372738143818471547143718271327175317031))).map Grid.toRows)
private def box35042_6_gram12_run0 : Option (Grid 11) := box35042_6_gram12_run0Rows.map Grid.ofRows
private theorem box35042_6_gram12_run0_eq : (box35042_6_gram11_left.bind (run row35042Orientation.signs 8 0x649364a2a4726472a281428182717690a4906390218096709740632096a760a7a0976097a276a493a1937183827391738073975376539543a372738143818471547143718271327175317031)) = box35042_6_gram12_run0 := by decide +kernel

private def box35042_6_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram12_run0.bind (run row35042Orientation.signs 8 0x649364a2a4726472a281428182717690a4906390218096709740632096a760a7a0976097a276a493a1937183827391738073975376539543a3727381))).map Grid.toRows)
private def box35042_6_gram12_run8 : Option (Grid 11) := box35042_6_gram12_run8Rows.map Grid.ofRows
private theorem box35042_6_gram12_run8_eq : (box35042_6_gram12_run0.bind (run row35042Orientation.signs 8 0x649364a2a4726472a281428182717690a4906390218096709740632096a760a7a0976097a276a493a1937183827391738073975376539543a3727381)) = box35042_6_gram12_run8 := by decide +kernel

private def box35042_6_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram12_run8.bind (run row35042Orientation.signs 8 0x649364a2a4726472a281428182717690a4906390218096709740632096a760a7a0976097a276a493a1937183))).map Grid.toRows)
private def box35042_6_gram12_run16 : Option (Grid 11) := box35042_6_gram12_run16Rows.map Grid.ofRows
private theorem box35042_6_gram12_run16_eq : (box35042_6_gram12_run8.bind (run row35042Orientation.signs 8 0x649364a2a4726472a281428182717690a4906390218096709740632096a760a7a0976097a276a493a1937183)) = box35042_6_gram12_run16 := by decide +kernel

private def box35042_6_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram12_run16.bind (run row35042Orientation.signs 8 0x649364a2a4726472a281428182717690a49063902180967097406320))).map Grid.toRows)
private def box35042_6_gram12_run24 : Option (Grid 11) := box35042_6_gram12_run24Rows.map Grid.ofRows
private theorem box35042_6_gram12_run24_eq : (box35042_6_gram12_run16.bind (run row35042Orientation.signs 8 0x649364a2a4726472a281428182717690a49063902180967097406320)) = box35042_6_gram12_run24 := by decide +kernel

private def box35042_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram12_run24.bind (run row35042Orientation.signs 6 0x649364a2a4726472a2814281))).map Grid.toRows)
private def box35042_6_gram12_run32 : Option (Grid 11) := box35042_6_gram12_run32Rows.map Grid.ofRows
private theorem box35042_6_gram12_run32_eq : (box35042_6_gram12_run24.bind (run row35042Orientation.signs 6 0x649364a2a4726472a2814281)) = box35042_6_gram12_run32 := by decide +kernel

private theorem box35042_6_gram12_run : box35042_6_gram11_left.bind (run row35042Orientation.signs 38 0x649364a2a4726472a281428182717690a4906390218096709740632096a760a7a0976097a276a493a1937183827391738073975376539543a372738143818471547143718271327175317031) = box35042_6_gram12_run32 :=
  run_from_eq row35042Orientation.signs 8 30 0x649364a2a4726472a281428182717690a4906390218096709740632096a760a7a0976097a276a493a1937183827391738073975376539543a372738143818471547143718271327175317031 box35042_6_gram12_run0_eq (run_from_eq row35042Orientation.signs 8 22 0x649364a2a4726472a281428182717690a4906390218096709740632096a760a7a0976097a276a493a1937183827391738073975376539543a3727381 box35042_6_gram12_run8_eq (run_from_eq row35042Orientation.signs 8 14 0x649364a2a4726472a281428182717690a4906390218096709740632096a760a7a0976097a276a493a1937183 box35042_6_gram12_run16_eq (run_from_eq row35042Orientation.signs 8 6 0x649364a2a4726472a281428182717690a49063902180967097406320 box35042_6_gram12_run24_eq (box35042_6_gram12_run32_eq))))

def box35042_6_gram12 : Tree 11 := .close 38 0x649364a2a4726472a281428182717690a4906390218096709740632096a760a7a0976097a276a493a1937183827391738073975376539543a372738143818471547143718271327175317031
private theorem box35042_6_gram12_checked : box35042_6_gram12.checkToFrom row35042Orientation.signs (fun _ => false) box35042_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box35042_6_gram12_run (by decide +kernel)

private def box35042_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram11_right.bind (run row35042Orientation.signs 8 0x95329231321095a891a892a721a752a6a574a274a17497834281a490218098409540a0979783a07270818271403121809840a083807354814381847143717031))).map Grid.toRows)
private def box35042_6_gram13_run0 : Option (Grid 11) := box35042_6_gram13_run0Rows.map Grid.ofRows
private theorem box35042_6_gram13_run0_eq : (box35042_6_gram11_right.bind (run row35042Orientation.signs 8 0x95329231321095a891a892a721a752a6a574a274a17497834281a490218098409540a0979783a07270818271403121809840a083807354814381847143717031)) = box35042_6_gram13_run0 := by decide +kernel

private def box35042_6_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram13_run0.bind (run row35042Orientation.signs 8 0x95329231321095a891a892a721a752a6a574a274a17497834281a490218098409540a0979783a0727081827140312180))).map Grid.toRows)
private def box35042_6_gram13_run8 : Option (Grid 11) := box35042_6_gram13_run8Rows.map Grid.ofRows
private theorem box35042_6_gram13_run8_eq : (box35042_6_gram13_run0.bind (run row35042Orientation.signs 8 0x95329231321095a891a892a721a752a6a574a274a17497834281a490218098409540a0979783a0727081827140312180)) = box35042_6_gram13_run8 := by decide +kernel

private def box35042_6_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram13_run8.bind (run row35042Orientation.signs 8 0x95329231321095a891a892a721a752a6a574a274a17497834281a49021809840))).map Grid.toRows)
private def box35042_6_gram13_run16 : Option (Grid 11) := box35042_6_gram13_run16Rows.map Grid.ofRows
private theorem box35042_6_gram13_run16_eq : (box35042_6_gram13_run8.bind (run row35042Orientation.signs 8 0x95329231321095a891a892a721a752a6a574a274a17497834281a49021809840)) = box35042_6_gram13_run16 := by decide +kernel

private def box35042_6_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram13_run16.bind (run row35042Orientation.signs 8 0x95329231321095a891a892a721a752a6))).map Grid.toRows)
private def box35042_6_gram13_run24 : Option (Grid 11) := box35042_6_gram13_run24Rows.map Grid.ofRows
private theorem box35042_6_gram13_run24_eq : (box35042_6_gram13_run16.bind (run row35042Orientation.signs 8 0x95329231321095a891a892a721a752a6)) = box35042_6_gram13_run24 := by decide +kernel

private theorem box35042_6_gram13_run : box35042_6_gram11_right.bind (run row35042Orientation.signs 32 0x95329231321095a891a892a721a752a6a574a274a17497834281a490218098409540a0979783a07270818271403121809840a083807354814381847143717031) = box35042_6_gram13_run24 :=
  run_from_eq row35042Orientation.signs 8 24 0x95329231321095a891a892a721a752a6a574a274a17497834281a490218098409540a0979783a07270818271403121809840a083807354814381847143717031 box35042_6_gram13_run0_eq (run_from_eq row35042Orientation.signs 8 16 0x95329231321095a891a892a721a752a6a574a274a17497834281a490218098409540a0979783a0727081827140312180 box35042_6_gram13_run8_eq (run_from_eq row35042Orientation.signs 8 8 0x95329231321095a891a892a721a752a6a574a274a17497834281a49021809840 box35042_6_gram13_run16_eq (box35042_6_gram13_run24_eq)))

def box35042_6_gram13 : Tree 11 := .close 32 0x95329231321095a891a892a721a752a6a574a274a17497834281a490218098409540a0979783a07270818271403121809840a083807354814381847143717031
private theorem box35042_6_gram13_checked : box35042_6_gram13.checkToFrom row35042Orientation.signs (fun _ => false) box35042_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box35042_6_gram13_run (by decide +kernel)

def box35042_6_gram11 : Tree 11 := .split 14 0x63723250a2768273527376536372a072325052737653637275817381 1 7 (-83736407651119) box35042_6_gram12 box35042_6_gram13
private theorem box35042_6_gram11_checked : box35042_6_gram11.checkToFrom row35042Orientation.signs (fun _ => false) box35042_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box35042_6_gram11_run box35042_6_gram11_left_eq box35042_6_gram11_right_eq box35042_6_gram12_checked box35042_6_gram13_checked

private def box35042_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram10_right.bind (run row35042Orientation.signs 8 0x521021a752a650a671a460a4a574a174a0836072a7815481645184a0a490a34080a964a761a770a4a174a08376a2a072a781a281a490a34080a9a27670a4a174a08376a2a072a281a490a34070a4a174a072a49070a4a072a27670a476a2a2818271a4902180a0727581708143718271))).map Grid.toRows)
private def box35042_6_gram14_run0 : Option (Grid 11) := box35042_6_gram14_run0Rows.map Grid.ofRows
private theorem box35042_6_gram14_run0_eq : (box35042_6_gram10_right.bind (run row35042Orientation.signs 8 0x521021a752a650a671a460a4a574a174a0836072a7815481645184a0a490a34080a964a761a770a4a174a08376a2a072a781a281a490a34080a9a27670a4a174a08376a2a072a281a490a34070a4a174a072a49070a4a072a27670a476a2a2818271a4902180a0727581708143718271)) = box35042_6_gram14_run0 := by decide +kernel

private def box35042_6_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram14_run0.bind (run row35042Orientation.signs 8 0x521021a752a650a671a460a4a574a174a0836072a7815481645184a0a490a34080a964a761a770a4a174a08376a2a072a781a281a490a34080a9a27670a4a174a08376a2a072a281a490a34070a4a174a072a49070a4a072a27670a476a2a281))).map Grid.toRows)
private def box35042_6_gram14_run8 : Option (Grid 11) := box35042_6_gram14_run8Rows.map Grid.ofRows
private theorem box35042_6_gram14_run8_eq : (box35042_6_gram14_run0.bind (run row35042Orientation.signs 8 0x521021a752a650a671a460a4a574a174a0836072a7815481645184a0a490a34080a964a761a770a4a174a08376a2a072a781a281a490a34080a9a27670a4a174a08376a2a072a281a490a34070a4a174a072a49070a4a072a27670a476a2a281)) = box35042_6_gram14_run8 := by decide +kernel

private def box35042_6_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram14_run8.bind (run row35042Orientation.signs 8 0x521021a752a650a671a460a4a574a174a0836072a7815481645184a0a490a34080a964a761a770a4a174a08376a2a072a781a281a490a34080a9a27670a4a174a08376a2a072a281a490a34070a4a174))).map Grid.toRows)
private def box35042_6_gram14_run16 : Option (Grid 11) := box35042_6_gram14_run16Rows.map Grid.ofRows
private theorem box35042_6_gram14_run16_eq : (box35042_6_gram14_run8.bind (run row35042Orientation.signs 8 0x521021a752a650a671a460a4a574a174a0836072a7815481645184a0a490a34080a964a761a770a4a174a08376a2a072a781a281a490a34080a9a27670a4a174a08376a2a072a281a490a34070a4a174)) = box35042_6_gram14_run16 := by decide +kernel

private def box35042_6_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram14_run16.bind (run row35042Orientation.signs 8 0x521021a752a650a671a460a4a574a174a0836072a7815481645184a0a490a34080a964a761a770a4a174a08376a2a072a781a281a490a34080a9a27670a4a174))).map Grid.toRows)
private def box35042_6_gram14_run24 : Option (Grid 11) := box35042_6_gram14_run24Rows.map Grid.ofRows
private theorem box35042_6_gram14_run24_eq : (box35042_6_gram14_run16.bind (run row35042Orientation.signs 8 0x521021a752a650a671a460a4a574a174a0836072a7815481645184a0a490a34080a964a761a770a4a174a08376a2a072a781a281a490a34080a9a27670a4a174)) = box35042_6_gram14_run24 := by decide +kernel

private def box35042_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram14_run24.bind (run row35042Orientation.signs 8 0x521021a752a650a671a460a4a574a174a0836072a7815481645184a0a490a34080a964a761a770a4a174a08376a2a072))).map Grid.toRows)
private def box35042_6_gram14_run32 : Option (Grid 11) := box35042_6_gram14_run32Rows.map Grid.ofRows
private theorem box35042_6_gram14_run32_eq : (box35042_6_gram14_run24.bind (run row35042Orientation.signs 8 0x521021a752a650a671a460a4a574a174a0836072a7815481645184a0a490a34080a964a761a770a4a174a08376a2a072)) = box35042_6_gram14_run32 := by decide +kernel

private def box35042_6_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram14_run32.bind (run row35042Orientation.signs 8 0x521021a752a650a671a460a4a574a174a0836072a7815481645184a0a490a340))).map Grid.toRows)
private def box35042_6_gram14_run40 : Option (Grid 11) := box35042_6_gram14_run40Rows.map Grid.ofRows
private theorem box35042_6_gram14_run40_eq : (box35042_6_gram14_run32.bind (run row35042Orientation.signs 8 0x521021a752a650a671a460a4a574a174a0836072a7815481645184a0a490a340)) = box35042_6_gram14_run40 := by decide +kernel

private def box35042_6_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_6_gram14_run40.bind (run row35042Orientation.signs 8 0x521021a752a650a671a460a4a574a174))).map Grid.toRows)
private def box35042_6_gram14_run48 : Option (Grid 11) := box35042_6_gram14_run48Rows.map Grid.ofRows
private theorem box35042_6_gram14_run48_eq : (box35042_6_gram14_run40.bind (run row35042Orientation.signs 8 0x521021a752a650a671a460a4a574a174)) = box35042_6_gram14_run48 := by decide +kernel

private theorem box35042_6_gram14_run : box35042_6_gram10_right.bind (run row35042Orientation.signs 56 0x521021a752a650a671a460a4a574a174a0836072a7815481645184a0a490a34080a964a761a770a4a174a08376a2a072a781a281a490a34080a9a27670a4a174a08376a2a072a281a490a34070a4a174a072a49070a4a072a27670a476a2a2818271a4902180a0727581708143718271) = box35042_6_gram14_run48 :=
  run_from_eq row35042Orientation.signs 8 48 0x521021a752a650a671a460a4a574a174a0836072a7815481645184a0a490a34080a964a761a770a4a174a08376a2a072a781a281a490a34080a9a27670a4a174a08376a2a072a281a490a34070a4a174a072a49070a4a072a27670a476a2a2818271a4902180a0727581708143718271 box35042_6_gram14_run0_eq (run_from_eq row35042Orientation.signs 8 40 0x521021a752a650a671a460a4a574a174a0836072a7815481645184a0a490a34080a964a761a770a4a174a08376a2a072a781a281a490a34080a9a27670a4a174a08376a2a072a281a490a34070a4a174a072a49070a4a072a27670a476a2a281 box35042_6_gram14_run8_eq (run_from_eq row35042Orientation.signs 8 32 0x521021a752a650a671a460a4a574a174a0836072a7815481645184a0a490a34080a964a761a770a4a174a08376a2a072a781a281a490a34080a9a27670a4a174a08376a2a072a281a490a34070a4a174 box35042_6_gram14_run16_eq (run_from_eq row35042Orientation.signs 8 24 0x521021a752a650a671a460a4a574a174a0836072a7815481645184a0a490a34080a964a761a770a4a174a08376a2a072a781a281a490a34080a9a27670a4a174 box35042_6_gram14_run24_eq (run_from_eq row35042Orientation.signs 8 16 0x521021a752a650a671a460a4a574a174a0836072a7815481645184a0a490a34080a964a761a770a4a174a08376a2a072 box35042_6_gram14_run32_eq (run_from_eq row35042Orientation.signs 8 8 0x521021a752a650a671a460a4a574a174a0836072a7815481645184a0a490a340 box35042_6_gram14_run40_eq (box35042_6_gram14_run48_eq))))))

def box35042_6_gram14 : Tree 11 := .close 56 0x521021a752a650a671a460a4a574a174a0836072a7815481645184a0a490a34080a964a761a770a4a174a08376a2a072a781a281a490a34080a9a27670a4a174a08376a2a072a281a490a34070a4a174a072a49070a4a072a27670a476a2a2818271a4902180a0727581708143718271
private theorem box35042_6_gram14_checked : box35042_6_gram14.checkToFrom row35042Orientation.signs (fun _ => false) box35042_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box35042_6_gram14_run (by decide +kernel)

def box35042_6_gram10 : Tree 11 := .split 2 0x71837083 1 7 (-53728047932114) box35042_6_gram11 box35042_6_gram14
private theorem box35042_6_gram10_checked : box35042_6_gram10.checkToFrom row35042Orientation.signs (fun _ => false) box35042_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box35042_6_gram10_run box35042_6_gram10_left_eq box35042_6_gram10_right_eq box35042_6_gram11_checked box35042_6_gram14_checked

def box35042_6_gram0 : Tree 11 := .split 22 0x3210a2769853825376a2954021303210a276a083a3819541213073856385a18597a4a1835481803150319140 3 7 (102704072179307) box35042_6_gram1 box35042_6_gram10
private theorem box35042_6_gram0_checked : box35042_6_gram0.checkToFrom row35042Orientation.signs (fun _ => false) box35042_6_start = true :=
  Tree.checkToFrom_split_eq box35042_6_gram0_run box35042_6_gram0_left_eq box35042_6_gram0_right_eq box35042_6_gram1_checked box35042_6_gram10_checked

def box35042_6 : CoherenceTree 11 := .box box35042_6_gram0

theorem box35042_6_checked : box35042_6.withAngles row35042Pattern row35042Orientation.signs row35042Cuts
    (fun _ _ => false) (196796924326324, 197226789392319) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35042Pattern) (s := row35042Orientation.signs) (cuts := row35042Cuts)
    (finish := (fun _ _ => false)) (b := (196796924326324, 197226789392319)) (t := box35042_6_gram0)
    box35042_6_start_eq box35042_6_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
