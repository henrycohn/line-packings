module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram1919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1893_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_11_gram1919_run0 : Option (Grid 11) := box17503_11_gram1919_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1919_run0_eq : (box17503_11_gram1893_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_11_gram1919_run0 := by decide +kernel

private theorem box17503_11_gram1919_run : box17503_11_gram1893_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_11_gram1919_run0 :=
  box17503_11_gram1919_run0_eq

private def box17503_11_gram1919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1919_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram1919_left : Option (Grid 11) := box17503_11_gram1919_leftRows.map Grid.ofRows
private theorem box17503_11_gram1919_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1919_run0 0 0 1 8 (126722505192529) false = box17503_11_gram1919_left := by decide +kernel

private def box17503_11_gram1919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1919_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram1919_right : Option (Grid 11) := box17503_11_gram1919_rightRows.map Grid.ofRows
private theorem box17503_11_gram1919_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1919_run0 0 0 1 8 (126722505192529) true = box17503_11_gram1919_right := by decide +kernel

private def box17503_11_gram1920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1919_left.bind (run row17503Orientation.signs 8 0x4031431093814031431040314310918443814081904184a0a08140818031))).map Grid.toRows)
private def box17503_11_gram1920_run0 : Option (Grid 11) := box17503_11_gram1920_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1920_run0_eq : (box17503_11_gram1919_left.bind (run row17503Orientation.signs 8 0x4031431093814031431040314310918443814081904184a0a08140818031)) = box17503_11_gram1920_run0 := by decide +kernel

private def box17503_11_gram1920_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1920_run0.bind (run row17503Orientation.signs 7 0x4031431093814031431040314310))).map Grid.toRows)
private def box17503_11_gram1920_run8 : Option (Grid 11) := box17503_11_gram1920_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1920_run8_eq : (box17503_11_gram1920_run0.bind (run row17503Orientation.signs 7 0x4031431093814031431040314310)) = box17503_11_gram1920_run8 := by decide +kernel

private theorem box17503_11_gram1920_run : box17503_11_gram1919_left.bind (run row17503Orientation.signs 15 0x4031431093814031431040314310918443814081904184a0a08140818031) = box17503_11_gram1920_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x4031431093814031431040314310918443814081904184a0a08140818031 box17503_11_gram1920_run0_eq (box17503_11_gram1920_run8_eq)

private def box17503_11_gram1920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1920_run8 0 0 1 10 (186899799350856) false).map Grid.toRows)
private def box17503_11_gram1920_left : Option (Grid 11) := box17503_11_gram1920_leftRows.map Grid.ofRows
private theorem box17503_11_gram1920_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1920_run8 0 0 1 10 (186899799350856) false = box17503_11_gram1920_left := by decide +kernel

private def box17503_11_gram1920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1920_run8 0 0 1 10 (186899799350856) true).map Grid.toRows)
private def box17503_11_gram1920_right : Option (Grid 11) := box17503_11_gram1920_rightRows.map Grid.ofRows
private theorem box17503_11_gram1920_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1920_run8 0 0 1 10 (186899799350856) true = box17503_11_gram1920_right := by decide +kernel

private def box17503_11_gram1921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1920_left.bind (run row17503Orientation.signs 8 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293a9434251a341403154a042a03280431093a851a450a4a293a943a341403154a082a0431093a850a4a254a293a94343814251a341403184a054a042a0431093a851a450a4a943a341403154a0431050a44031438184a054a051a850a8a981a081))).map Grid.toRows)
private def box17503_11_gram1921_run0 : Option (Grid 11) := box17503_11_gram1921_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1921_run0_eq : (box17503_11_gram1920_left.bind (run row17503Orientation.signs 8 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293a9434251a341403154a042a03280431093a851a450a4a293a943a341403154a082a0431093a850a4a254a293a94343814251a341403184a054a042a0431093a851a450a4a943a341403154a0431050a44031438184a054a051a850a8a981a081)) = box17503_11_gram1921_run0 := by decide +kernel

private def box17503_11_gram1921_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1921_run0.bind (run row17503Orientation.signs 8 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293a9434251a341403154a042a03280431093a851a450a4a293a943a341403154a082a0431093a850a4a254a293a94343814251a341403184a054a042a0431093a851a450a4a943a341403154a0431050a4))).map Grid.toRows)
private def box17503_11_gram1921_run8 : Option (Grid 11) := box17503_11_gram1921_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1921_run8_eq : (box17503_11_gram1921_run0.bind (run row17503Orientation.signs 8 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293a9434251a341403154a042a03280431093a851a450a4a293a943a341403154a082a0431093a850a4a254a293a94343814251a341403184a054a042a0431093a851a450a4a943a341403154a0431050a4)) = box17503_11_gram1921_run8 := by decide +kernel

private def box17503_11_gram1921_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1921_run8.bind (run row17503Orientation.signs 8 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293a9434251a341403154a042a03280431093a851a450a4a293a943a341403154a082a0431093a850a4a254a293a94343814251a341403184a054a042a0431093a8))).map Grid.toRows)
private def box17503_11_gram1921_run16 : Option (Grid 11) := box17503_11_gram1921_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1921_run16_eq : (box17503_11_gram1921_run8.bind (run row17503Orientation.signs 8 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293a9434251a341403154a042a03280431093a851a450a4a293a943a341403154a082a0431093a850a4a254a293a94343814251a341403184a054a042a0431093a8)) = box17503_11_gram1921_run16 := by decide +kernel

private def box17503_11_gram1921_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1921_run16.bind (run row17503Orientation.signs 8 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293a9434251a341403154a042a03280431093a851a450a4a293a943a341403154a082a0431093a850a4a254a293a9434381))).map Grid.toRows)
private def box17503_11_gram1921_run24 : Option (Grid 11) := box17503_11_gram1921_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1921_run24_eq : (box17503_11_gram1921_run16.bind (run row17503Orientation.signs 8 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293a9434251a341403154a042a03280431093a851a450a4a293a943a341403154a082a0431093a850a4a254a293a9434381)) = box17503_11_gram1921_run24 := by decide +kernel

private def box17503_11_gram1921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1921_run24.bind (run row17503Orientation.signs 8 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293a9434251a341403154a042a03280431093a851a450a4a293a943a341403154a0))).map Grid.toRows)
private def box17503_11_gram1921_run32 : Option (Grid 11) := box17503_11_gram1921_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1921_run32_eq : (box17503_11_gram1921_run24.bind (run row17503Orientation.signs 8 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293a9434251a341403154a042a03280431093a851a450a4a293a943a341403154a0)) = box17503_11_gram1921_run32 := by decide +kernel

private def box17503_11_gram1921_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1921_run32.bind (run row17503Orientation.signs 8 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293a9434251a341403154a042a032804310))).map Grid.toRows)
private def box17503_11_gram1921_run40 : Option (Grid 11) := box17503_11_gram1921_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1921_run40_eq : (box17503_11_gram1921_run32.bind (run row17503Orientation.signs 8 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293a9434251a341403154a042a032804310)) = box17503_11_gram1921_run40 := by decide +kernel

private def box17503_11_gram1921_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1921_run40.bind (run row17503Orientation.signs 8 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293))).map Grid.toRows)
private def box17503_11_gram1921_run48 : Option (Grid 11) := box17503_11_gram1921_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1921_run48_eq : (box17503_11_gram1921_run40.bind (run row17503Orientation.signs 8 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293)) = box17503_11_gram1921_run48 := by decide +kernel

private def box17503_11_gram1921_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1921_run48.bind (run row17503Orientation.signs 8 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a0))).map Grid.toRows)
private def box17503_11_gram1921_run56 : Option (Grid 11) := box17503_11_gram1921_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1921_run56_eq : (box17503_11_gram1921_run48.bind (run row17503Orientation.signs 8 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a0)) = box17503_11_gram1921_run56 := by decide +kernel

private def box17503_11_gram1921_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1921_run56.bind (run row17503Orientation.signs 8 0x9052923195809540213050929052923132a09580))).map Grid.toRows)
private def box17503_11_gram1921_run64 : Option (Grid 11) := box17503_11_gram1921_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1921_run64_eq : (box17503_11_gram1921_run56.bind (run row17503Orientation.signs 8 0x9052923195809540213050929052923132a09580)) = box17503_11_gram1921_run64 := by decide +kernel

private def box17503_11_gram1921_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1921_run64.bind (run row17503Orientation.signs 2 0x90529231))).map Grid.toRows)
private def box17503_11_gram1921_run72 : Option (Grid 11) := box17503_11_gram1921_run72Rows.map Grid.ofRows
private theorem box17503_11_gram1921_run72_eq : (box17503_11_gram1921_run64.bind (run row17503Orientation.signs 2 0x90529231)) = box17503_11_gram1921_run72 := by decide +kernel

private theorem box17503_11_gram1921_run : box17503_11_gram1920_left.bind (run row17503Orientation.signs 74 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293a9434251a341403154a042a03280431093a851a450a4a293a943a341403154a082a0431093a850a4a254a293a94343814251a341403184a054a042a0431093a851a450a4a943a341403154a0431050a44031438184a054a051a850a8a981a081) = box17503_11_gram1921_run72 :=
  run_from_eq row17503Orientation.signs 8 66 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293a9434251a341403154a042a03280431093a851a450a4a293a943a341403154a082a0431093a850a4a254a293a94343814251a341403184a054a042a0431093a851a450a4a943a341403154a0431050a44031438184a054a051a850a8a981a081 box17503_11_gram1921_run0_eq (run_from_eq row17503Orientation.signs 8 58 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293a9434251a341403154a042a03280431093a851a450a4a293a943a341403154a082a0431093a850a4a254a293a94343814251a341403184a054a042a0431093a851a450a4a943a341403154a0431050a4 box17503_11_gram1921_run8_eq (run_from_eq row17503Orientation.signs 8 50 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293a9434251a341403154a042a03280431093a851a450a4a293a943a341403154a082a0431093a850a4a254a293a94343814251a341403184a054a042a0431093a8 box17503_11_gram1921_run16_eq (run_from_eq row17503Orientation.signs 8 42 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293a9434251a341403154a042a03280431093a851a450a4a293a943a341403154a082a0431093a850a4a254a293a9434381 box17503_11_gram1921_run24_eq (run_from_eq row17503Orientation.signs 8 34 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293a9434251a341403154a042a03280431093a851a450a4a293a943a341403154a0 box17503_11_gram1921_run32_eq (run_from_eq row17503Orientation.signs 8 26 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293a9434251a341403154a042a032804310 box17503_11_gram1921_run40_eq (run_from_eq row17503Orientation.signs 8 18 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293 box17503_11_gram1921_run48_eq (run_from_eq row17503Orientation.signs 8 10 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a0 box17503_11_gram1921_run56_eq (run_from_eq row17503Orientation.signs 8 2 0x9052923195809540213050929052923132a09580 box17503_11_gram1921_run64_eq (box17503_11_gram1921_run72_eq)))))))))

def box17503_11_gram1921 : Tree 11 := .close 74 0x9052923195809540213050929052923132a0958032809184a2544251a341843154a082a042a02130431090a851a450a4a254a293a9434251a341403154a042a03280431093a851a450a4a293a943a341403154a082a0431093a850a4a254a293a94343814251a341403184a054a042a0431093a851a450a4a943a341403154a0431050a44031438184a054a051a850a8a981a081
private theorem box17503_11_gram1921_checked : box17503_11_gram1921.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1920_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1921_run (by decide +kernel)

private def box17503_11_gram1922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1920_right.bind (run row17503Orientation.signs 8 0x809440939062603292314031213032102193438184a032a0a31093a891a890a3a943a271a941a341a0414310))).map Grid.toRows)
private def box17503_11_gram1922_run0 : Option (Grid 11) := box17503_11_gram1922_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1922_run0_eq : (box17503_11_gram1920_right.bind (run row17503Orientation.signs 8 0x809440939062603292314031213032102193438184a032a0a31093a891a890a3a943a271a941a341a0414310)) = box17503_11_gram1922_run0 := by decide +kernel

private def box17503_11_gram1922_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1922_run0.bind (run row17503Orientation.signs 8 0x809440939062603292314031213032102193438184a032a0a31093a8))).map Grid.toRows)
private def box17503_11_gram1922_run8 : Option (Grid 11) := box17503_11_gram1922_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1922_run8_eq : (box17503_11_gram1922_run0.bind (run row17503Orientation.signs 8 0x809440939062603292314031213032102193438184a032a0a31093a8)) = box17503_11_gram1922_run8 := by decide +kernel

private def box17503_11_gram1922_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1922_run8.bind (run row17503Orientation.signs 6 0x809440939062603292314031))).map Grid.toRows)
private def box17503_11_gram1922_run16 : Option (Grid 11) := box17503_11_gram1922_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1922_run16_eq : (box17503_11_gram1922_run8.bind (run row17503Orientation.signs 6 0x809440939062603292314031)) = box17503_11_gram1922_run16 := by decide +kernel

private theorem box17503_11_gram1922_run : box17503_11_gram1920_right.bind (run row17503Orientation.signs 22 0x809440939062603292314031213032102193438184a032a0a31093a891a890a3a943a271a941a341a0414310) = box17503_11_gram1922_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809440939062603292314031213032102193438184a032a0a31093a891a890a3a943a271a941a341a0414310 box17503_11_gram1922_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809440939062603292314031213032102193438184a032a0a31093a8 box17503_11_gram1922_run8_eq (box17503_11_gram1922_run16_eq))

def box17503_11_gram1922 : Tree 11 := .close 22 0x809440939062603292314031213032102193438184a032a0a31093a891a890a3a943a271a941a341a0414310
private theorem box17503_11_gram1922_checked : box17503_11_gram1922.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1920_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1922_run (by decide +kernel)

def box17503_11_gram1920 : Tree 11 := .split 15 0x4031431093814031431040314310918443814081904184a0a08140818031 1 10 (186899799350856) box17503_11_gram1921 box17503_11_gram1922
private theorem box17503_11_gram1920_checked : box17503_11_gram1920.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1919_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1920_run box17503_11_gram1920_left_eq box17503_11_gram1920_right_eq box17503_11_gram1921_checked box17503_11_gram1922_checked

private def box17503_11_gram1923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1919_right.bind (run row17503Orientation.signs 2 0x51838031))).map Grid.toRows)
private def box17503_11_gram1923_run0 : Option (Grid 11) := box17503_11_gram1923_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1923_run0_eq : (box17503_11_gram1919_right.bind (run row17503Orientation.signs 2 0x51838031)) = box17503_11_gram1923_run0 := by decide +kernel

private theorem box17503_11_gram1923_run : box17503_11_gram1919_right.bind (run row17503Orientation.signs 2 0x51838031) = box17503_11_gram1923_run0 :=
  box17503_11_gram1923_run0_eq

private def box17503_11_gram1923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1923_run0 0 0 1 10 (186899799350856) false).map Grid.toRows)
private def box17503_11_gram1923_left : Option (Grid 11) := box17503_11_gram1923_leftRows.map Grid.ofRows
private theorem box17503_11_gram1923_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1923_run0 0 0 1 10 (186899799350856) false = box17503_11_gram1923_left := by decide +kernel

private def box17503_11_gram1923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1923_run0 0 0 1 10 (186899799350856) true).map Grid.toRows)
private def box17503_11_gram1923_right : Option (Grid 11) := box17503_11_gram1923_rightRows.map Grid.ofRows
private theorem box17503_11_gram1923_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1923_run0 0 0 1 10 (186899799350856) true = box17503_11_gram1923_right := by decide +kernel

private def box17503_11_gram1924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1923_left.bind (run row17503Orientation.signs 8 0xa25151a454a1904151a851a4918484a154a1a081))).map Grid.toRows)
private def box17503_11_gram1924_run0 : Option (Grid 11) := box17503_11_gram1924_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1924_run0_eq : (box17503_11_gram1923_left.bind (run row17503Orientation.signs 8 0xa25151a454a1904151a851a4918484a154a1a081)) = box17503_11_gram1924_run0 := by decide +kernel

private def box17503_11_gram1924_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1924_run0.bind (run row17503Orientation.signs 2 0xa25151a4))).map Grid.toRows)
private def box17503_11_gram1924_run8 : Option (Grid 11) := box17503_11_gram1924_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1924_run8_eq : (box17503_11_gram1924_run0.bind (run row17503Orientation.signs 2 0xa25151a4)) = box17503_11_gram1924_run8 := by decide +kernel

private theorem box17503_11_gram1924_run : box17503_11_gram1923_left.bind (run row17503Orientation.signs 10 0xa25151a454a1904151a851a4918484a154a1a081) = box17503_11_gram1924_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa25151a454a1904151a851a4918484a154a1a081 box17503_11_gram1924_run0_eq (box17503_11_gram1924_run8_eq)

private def box17503_11_gram1924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1924_run8 0 0 8 10 (-12231384150710) false).map Grid.toRows)
private def box17503_11_gram1924_left : Option (Grid 11) := box17503_11_gram1924_leftRows.map Grid.ofRows
private theorem box17503_11_gram1924_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1924_run8 0 0 8 10 (-12231384150710) false = box17503_11_gram1924_left := by decide +kernel

private def box17503_11_gram1924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1924_run8 0 0 8 10 (-12231384150710) true).map Grid.toRows)
private def box17503_11_gram1924_right : Option (Grid 11) := box17503_11_gram1924_rightRows.map Grid.ofRows
private theorem box17503_11_gram1924_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1924_run8 0 0 8 10 (-12231384150710) true = box17503_11_gram1924_right := by decide +kernel

private def box17503_11_gram1925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1924_left.bind (run row17503Orientation.signs 8 0x32a8a28582a0a28582a0a28582a0a28551a454a182a0a28582a0a28582a0a28582a0a28582a051a8a285))).map Grid.toRows)
private def box17503_11_gram1925_run0 : Option (Grid 11) := box17503_11_gram1925_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1925_run0_eq : (box17503_11_gram1924_left.bind (run row17503Orientation.signs 8 0x32a8a28582a0a28582a0a28582a0a28551a454a182a0a28582a0a28582a0a28582a0a28582a051a8a285)) = box17503_11_gram1925_run0 := by decide +kernel

private def box17503_11_gram1925_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1925_run0.bind (run row17503Orientation.signs 8 0x32a8a28582a0a28582a0a28582a0a28551a454a182a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1925_run8 : Option (Grid 11) := box17503_11_gram1925_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1925_run8_eq : (box17503_11_gram1925_run0.bind (run row17503Orientation.signs 8 0x32a8a28582a0a28582a0a28582a0a28551a454a182a0a28582a0)) = box17503_11_gram1925_run8 := by decide +kernel

private def box17503_11_gram1925_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1925_run8.bind (run row17503Orientation.signs 5 0x32a8a28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1925_run16 : Option (Grid 11) := box17503_11_gram1925_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1925_run16_eq : (box17503_11_gram1925_run8.bind (run row17503Orientation.signs 5 0x32a8a28582a0a28582a0)) = box17503_11_gram1925_run16 := by decide +kernel

private theorem box17503_11_gram1925_run : box17503_11_gram1924_left.bind (run row17503Orientation.signs 21 0x32a8a28582a0a28582a0a28582a0a28551a454a182a0a28582a0a28582a0a28582a0a28582a051a8a285) = box17503_11_gram1925_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x32a8a28582a0a28582a0a28582a0a28551a454a182a0a28582a0a28582a0a28582a0a28582a051a8a285 box17503_11_gram1925_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x32a8a28582a0a28582a0a28582a0a28551a454a182a0a28582a0 box17503_11_gram1925_run8_eq (box17503_11_gram1925_run16_eq))

private def box17503_11_gram1925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1925_run16 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1925_left : Option (Grid 11) := box17503_11_gram1925_leftRows.map Grid.ofRows
private theorem box17503_11_gram1925_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1925_run16 0 0 1 8 (138831440114157) false = box17503_11_gram1925_left := by decide +kernel

private def box17503_11_gram1925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1925_run16 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1925_right : Option (Grid 11) := box17503_11_gram1925_rightRows.map Grid.ofRows
private theorem box17503_11_gram1925_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1925_run16 0 0 1 8 (138831440114157) true = box17503_11_gram1925_right := by decide +kernel

private def box17503_11_gram1926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1925_left.bind (run row17503Orientation.signs 8 0xa0929052a932923132a09580213032a993a832a890a8a298a285918492a3a9439381438184a082a0431050a8a28550a4918440a1a981a381a081803182a0))).map Grid.toRows)
private def box17503_11_gram1926_run0 : Option (Grid 11) := box17503_11_gram1926_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1926_run0_eq : (box17503_11_gram1925_left.bind (run row17503Orientation.signs 8 0xa0929052a932923132a09580213032a993a832a890a8a298a285918492a3a9439381438184a082a0431050a8a28550a4918440a1a981a381a081803182a0)) = box17503_11_gram1926_run0 := by decide +kernel

private def box17503_11_gram1926_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1926_run0.bind (run row17503Orientation.signs 8 0xa0929052a932923132a09580213032a993a832a890a8a298a285918492a3a9439381438184a082a0431050a8a285))).map Grid.toRows)
private def box17503_11_gram1926_run8 : Option (Grid 11) := box17503_11_gram1926_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1926_run8_eq : (box17503_11_gram1926_run0.bind (run row17503Orientation.signs 8 0xa0929052a932923132a09580213032a993a832a890a8a298a285918492a3a9439381438184a082a0431050a8a285)) = box17503_11_gram1926_run8 := by decide +kernel

private def box17503_11_gram1926_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1926_run8.bind (run row17503Orientation.signs 8 0xa0929052a932923132a09580213032a993a832a890a8a298a285918492a3))).map Grid.toRows)
private def box17503_11_gram1926_run16 : Option (Grid 11) := box17503_11_gram1926_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1926_run16_eq : (box17503_11_gram1926_run8.bind (run row17503Orientation.signs 8 0xa0929052a932923132a09580213032a993a832a890a8a298a285918492a3)) = box17503_11_gram1926_run16 := by decide +kernel

private def box17503_11_gram1926_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1926_run16.bind (run row17503Orientation.signs 7 0xa0929052a932923132a095802130))).map Grid.toRows)
private def box17503_11_gram1926_run24 : Option (Grid 11) := box17503_11_gram1926_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1926_run24_eq : (box17503_11_gram1926_run16.bind (run row17503Orientation.signs 7 0xa0929052a932923132a095802130)) = box17503_11_gram1926_run24 := by decide +kernel

private theorem box17503_11_gram1926_run : box17503_11_gram1925_left.bind (run row17503Orientation.signs 31 0xa0929052a932923132a09580213032a993a832a890a8a298a285918492a3a9439381438184a082a0431050a8a28550a4918440a1a981a381a081803182a0) = box17503_11_gram1926_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa0929052a932923132a09580213032a993a832a890a8a298a285918492a3a9439381438184a082a0431050a8a28550a4918440a1a981a381a081803182a0 box17503_11_gram1926_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa0929052a932923132a09580213032a993a832a890a8a298a285918492a3a9439381438184a082a0431050a8a285 box17503_11_gram1926_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa0929052a932923132a09580213032a993a832a890a8a298a285918492a3 box17503_11_gram1926_run16_eq (box17503_11_gram1926_run24_eq)))

def box17503_11_gram1926 : Tree 11 := .close 31 0xa0929052a932923132a09580213032a993a832a890a8a298a285918492a3a9439381438184a082a0431050a8a28550a4918440a1a981a381a081803182a0
private theorem box17503_11_gram1926_checked : box17503_11_gram1926.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1925_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1926_run (by decide +kernel)

private def box17503_11_gram1927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1925_right.bind (run row17503Orientation.signs 8 0x521050a821a4a293429350929052508142a0324093a892a84298a28551a495a3a94354a14381408182a042a093a853a892a851a890a850a8a28592a3a94384a140a1a981a38193814381a081803182a0))).map Grid.toRows)
private def box17503_11_gram1927_run0 : Option (Grid 11) := box17503_11_gram1927_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1927_run0_eq : (box17503_11_gram1925_right.bind (run row17503Orientation.signs 8 0x521050a821a4a293429350929052508142a0324093a892a84298a28551a495a3a94354a14381408182a042a093a853a892a851a890a850a8a28592a3a94384a140a1a981a38193814381a081803182a0)) = box17503_11_gram1927_run0 := by decide +kernel

private def box17503_11_gram1927_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1927_run0.bind (run row17503Orientation.signs 8 0x521050a821a4a293429350929052508142a0324093a892a84298a28551a495a3a94354a14381408182a042a093a853a892a851a890a850a8a28592a3a94384a1))).map Grid.toRows)
private def box17503_11_gram1927_run8 : Option (Grid 11) := box17503_11_gram1927_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1927_run8_eq : (box17503_11_gram1927_run0.bind (run row17503Orientation.signs 8 0x521050a821a4a293429350929052508142a0324093a892a84298a28551a495a3a94354a14381408182a042a093a853a892a851a890a850a8a28592a3a94384a1)) = box17503_11_gram1927_run8 := by decide +kernel

private def box17503_11_gram1927_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1927_run8.bind (run row17503Orientation.signs 8 0x521050a821a4a293429350929052508142a0324093a892a84298a28551a495a3a94354a14381408182a042a093a853a8))).map Grid.toRows)
private def box17503_11_gram1927_run16 : Option (Grid 11) := box17503_11_gram1927_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1927_run16_eq : (box17503_11_gram1927_run8.bind (run row17503Orientation.signs 8 0x521050a821a4a293429350929052508142a0324093a892a84298a28551a495a3a94354a14381408182a042a093a853a8)) = box17503_11_gram1927_run16 := by decide +kernel

private def box17503_11_gram1927_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1927_run16.bind (run row17503Orientation.signs 8 0x521050a821a4a293429350929052508142a0324093a892a84298a28551a495a3))).map Grid.toRows)
private def box17503_11_gram1927_run24 : Option (Grid 11) := box17503_11_gram1927_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1927_run24_eq : (box17503_11_gram1927_run16.bind (run row17503Orientation.signs 8 0x521050a821a4a293429350929052508142a0324093a892a84298a28551a495a3)) = box17503_11_gram1927_run24 := by decide +kernel

private def box17503_11_gram1927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1927_run24.bind (run row17503Orientation.signs 8 0x521050a821a4a2934293509290525081))).map Grid.toRows)
private def box17503_11_gram1927_run32 : Option (Grid 11) := box17503_11_gram1927_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1927_run32_eq : (box17503_11_gram1927_run24.bind (run row17503Orientation.signs 8 0x521050a821a4a2934293509290525081)) = box17503_11_gram1927_run32 := by decide +kernel

private theorem box17503_11_gram1927_run : box17503_11_gram1925_right.bind (run row17503Orientation.signs 40 0x521050a821a4a293429350929052508142a0324093a892a84298a28551a495a3a94354a14381408182a042a093a853a892a851a890a850a8a28592a3a94384a140a1a981a38193814381a081803182a0) = box17503_11_gram1927_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x521050a821a4a293429350929052508142a0324093a892a84298a28551a495a3a94354a14381408182a042a093a853a892a851a890a850a8a28592a3a94384a140a1a981a38193814381a081803182a0 box17503_11_gram1927_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x521050a821a4a293429350929052508142a0324093a892a84298a28551a495a3a94354a14381408182a042a093a853a892a851a890a850a8a28592a3a94384a1 box17503_11_gram1927_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x521050a821a4a293429350929052508142a0324093a892a84298a28551a495a3a94354a14381408182a042a093a853a8 box17503_11_gram1927_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x521050a821a4a293429350929052508142a0324093a892a84298a28551a495a3 box17503_11_gram1927_run24_eq (box17503_11_gram1927_run32_eq))))

def box17503_11_gram1927 : Tree 11 := .close 40 0x521050a821a4a293429350929052508142a0324093a892a84298a28551a495a3a94354a14381408182a042a093a853a892a851a890a850a8a28592a3a94384a140a1a981a38193814381a081803182a0
private theorem box17503_11_gram1927_checked : box17503_11_gram1927.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1925_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1927_run (by decide +kernel)

def box17503_11_gram1925 : Tree 11 := .split 21 0x32a8a28582a0a28582a0a28582a0a28551a454a182a0a28582a0a28582a0a28582a0a28582a051a8a285 1 8 (138831440114157) box17503_11_gram1926 box17503_11_gram1927
private theorem box17503_11_gram1925_checked : box17503_11_gram1925.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1924_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1925_run box17503_11_gram1925_left_eq box17503_11_gram1925_right_eq box17503_11_gram1926_checked box17503_11_gram1927_checked

private def box17503_11_gram1928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1924_right.bind (run row17503Orientation.signs 8 0xa251213051a454a132a051a454a1a2512130328582a0a2512130328551a454a182a051a4918454a1a251a38053a851a8a28584a1a081))).map Grid.toRows)
private def box17503_11_gram1928_run0 : Option (Grid 11) := box17503_11_gram1928_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1928_run0_eq : (box17503_11_gram1924_right.bind (run row17503Orientation.signs 8 0xa251213051a454a132a051a454a1a2512130328582a0a2512130328551a454a182a051a4918454a1a251a38053a851a8a28584a1a081)) = box17503_11_gram1928_run0 := by decide +kernel

private def box17503_11_gram1928_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1928_run0.bind (run row17503Orientation.signs 8 0xa251213051a454a132a051a454a1a2512130328582a0a2512130328551a454a182a051a49184))).map Grid.toRows)
private def box17503_11_gram1928_run8 : Option (Grid 11) := box17503_11_gram1928_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1928_run8_eq : (box17503_11_gram1928_run0.bind (run row17503Orientation.signs 8 0xa251213051a454a132a051a454a1a2512130328582a0a2512130328551a454a182a051a49184)) = box17503_11_gram1928_run8 := by decide +kernel

private def box17503_11_gram1928_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1928_run8.bind (run row17503Orientation.signs 8 0xa251213051a454a132a051a454a1a2512130328582a0))).map Grid.toRows)
private def box17503_11_gram1928_run16 : Option (Grid 11) := box17503_11_gram1928_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1928_run16_eq : (box17503_11_gram1928_run8.bind (run row17503Orientation.signs 8 0xa251213051a454a132a051a454a1a2512130328582a0)) = box17503_11_gram1928_run16 := by decide +kernel

private def box17503_11_gram1928_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1928_run16.bind (run row17503Orientation.signs 3 0xa251213051a4))).map Grid.toRows)
private def box17503_11_gram1928_run24 : Option (Grid 11) := box17503_11_gram1928_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1928_run24_eq : (box17503_11_gram1928_run16.bind (run row17503Orientation.signs 3 0xa251213051a4)) = box17503_11_gram1928_run24 := by decide +kernel

private theorem box17503_11_gram1928_run : box17503_11_gram1924_right.bind (run row17503Orientation.signs 27 0xa251213051a454a132a051a454a1a2512130328582a0a2512130328551a454a182a051a4918454a1a251a38053a851a8a28584a1a081) = box17503_11_gram1928_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa251213051a454a132a051a454a1a2512130328582a0a2512130328551a454a182a051a4918454a1a251a38053a851a8a28584a1a081 box17503_11_gram1928_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa251213051a454a132a051a454a1a2512130328582a0a2512130328551a454a182a051a49184 box17503_11_gram1928_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa251213051a454a132a051a454a1a2512130328582a0 box17503_11_gram1928_run16_eq (box17503_11_gram1928_run24_eq)))

private def box17503_11_gram1928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1928_run24 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1928_left : Option (Grid 11) := box17503_11_gram1928_leftRows.map Grid.ofRows
private theorem box17503_11_gram1928_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1928_run24 0 0 1 8 (138831440114157) false = box17503_11_gram1928_left := by decide +kernel

private def box17503_11_gram1928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1928_run24 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1928_right : Option (Grid 11) := box17503_11_gram1928_rightRows.map Grid.ofRows
private theorem box17503_11_gram1928_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1928_run24 0 0 1 8 (138831440114157) true = box17503_11_gram1928_right := by decide +kernel

private def box17503_11_gram1929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1928_left.bind (run row17503Orientation.signs 8 0x90626032321090a821936392923132a093a89184a94384a1a981a38193814381a081))).map Grid.toRows)
private def box17503_11_gram1929_run0 : Option (Grid 11) := box17503_11_gram1929_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1929_run0_eq : (box17503_11_gram1928_left.bind (run row17503Orientation.signs 8 0x90626032321090a821936392923132a093a89184a94384a1a981a38193814381a081)) = box17503_11_gram1929_run0 := by decide +kernel

private def box17503_11_gram1929_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1929_run0.bind (run row17503Orientation.signs 8 0x90626032321090a821936392923132a093a8))).map Grid.toRows)
private def box17503_11_gram1929_run8 : Option (Grid 11) := box17503_11_gram1929_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1929_run8_eq : (box17503_11_gram1929_run0.bind (run row17503Orientation.signs 8 0x90626032321090a821936392923132a093a8)) = box17503_11_gram1929_run8 := by decide +kernel

private def box17503_11_gram1929_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1929_run8.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_11_gram1929_run16 : Option (Grid 11) := box17503_11_gram1929_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1929_run16_eq : (box17503_11_gram1929_run8.bind (run row17503Orientation.signs 1 0x9062)) = box17503_11_gram1929_run16 := by decide +kernel

private theorem box17503_11_gram1929_run : box17503_11_gram1928_left.bind (run row17503Orientation.signs 17 0x90626032321090a821936392923132a093a89184a94384a1a981a38193814381a081) = box17503_11_gram1929_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x90626032321090a821936392923132a093a89184a94384a1a981a38193814381a081 box17503_11_gram1929_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x90626032321090a821936392923132a093a8 box17503_11_gram1929_run8_eq (box17503_11_gram1929_run16_eq))

def box17503_11_gram1929 : Tree 11 := .close 17 0x90626032321090a821936392923132a093a89184a94384a1a981a38193814381a081
private theorem box17503_11_gram1929_checked : box17503_11_gram1929.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1928_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1929_run (by decide +kernel)

private def box17503_11_gram1930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1928_right.bind (run row17503Orientation.signs 8 0x32944293425192312130321051a4219354a1438184a032a0a380213093a851a89184a94384a140a1a981a38193814381a081803132a0))).map Grid.toRows)
private def box17503_11_gram1930_run0 : Option (Grid 11) := box17503_11_gram1930_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1930_run0_eq : (box17503_11_gram1928_right.bind (run row17503Orientation.signs 8 0x32944293425192312130321051a4219354a1438184a032a0a380213093a851a89184a94384a140a1a981a38193814381a081803132a0)) = box17503_11_gram1930_run0 := by decide +kernel

private def box17503_11_gram1930_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1930_run0.bind (run row17503Orientation.signs 8 0x32944293425192312130321051a4219354a1438184a032a0a380213093a851a89184a94384a1))).map Grid.toRows)
private def box17503_11_gram1930_run8 : Option (Grid 11) := box17503_11_gram1930_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1930_run8_eq : (box17503_11_gram1930_run0.bind (run row17503Orientation.signs 8 0x32944293425192312130321051a4219354a1438184a032a0a380213093a851a89184a94384a1)) = box17503_11_gram1930_run8 := by decide +kernel

private def box17503_11_gram1930_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1930_run8.bind (run row17503Orientation.signs 8 0x32944293425192312130321051a4219354a1438184a0))).map Grid.toRows)
private def box17503_11_gram1930_run16 : Option (Grid 11) := box17503_11_gram1930_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1930_run16_eq : (box17503_11_gram1930_run8.bind (run row17503Orientation.signs 8 0x32944293425192312130321051a4219354a1438184a0)) = box17503_11_gram1930_run16 := by decide +kernel

private def box17503_11_gram1930_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1930_run16.bind (run row17503Orientation.signs 3 0x329442934251))).map Grid.toRows)
private def box17503_11_gram1930_run24 : Option (Grid 11) := box17503_11_gram1930_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1930_run24_eq : (box17503_11_gram1930_run16.bind (run row17503Orientation.signs 3 0x329442934251)) = box17503_11_gram1930_run24 := by decide +kernel

private theorem box17503_11_gram1930_run : box17503_11_gram1928_right.bind (run row17503Orientation.signs 27 0x32944293425192312130321051a4219354a1438184a032a0a380213093a851a89184a94384a140a1a981a38193814381a081803132a0) = box17503_11_gram1930_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x32944293425192312130321051a4219354a1438184a032a0a380213093a851a89184a94384a140a1a981a38193814381a081803132a0 box17503_11_gram1930_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x32944293425192312130321051a4219354a1438184a032a0a380213093a851a89184a94384a1 box17503_11_gram1930_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x32944293425192312130321051a4219354a1438184a0 box17503_11_gram1930_run16_eq (box17503_11_gram1930_run24_eq)))

def box17503_11_gram1930 : Tree 11 := .close 27 0x32944293425192312130321051a4219354a1438184a032a0a380213093a851a89184a94384a140a1a981a38193814381a081803132a0
private theorem box17503_11_gram1930_checked : box17503_11_gram1930.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1928_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1930_run (by decide +kernel)

def box17503_11_gram1928 : Tree 11 := .split 27 0xa251213051a454a132a051a454a1a2512130328582a0a2512130328551a454a182a051a4918454a1a251a38053a851a8a28584a1a081 1 8 (138831440114157) box17503_11_gram1929 box17503_11_gram1930
private theorem box17503_11_gram1928_checked : box17503_11_gram1928.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1924_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1928_run box17503_11_gram1928_left_eq box17503_11_gram1928_right_eq box17503_11_gram1929_checked box17503_11_gram1930_checked

def box17503_11_gram1924 : Tree 11 := .split 10 0xa25151a454a1904151a851a4918484a154a1a081 8 10 (-12231384150710) box17503_11_gram1925 box17503_11_gram1928
private theorem box17503_11_gram1924_checked : box17503_11_gram1924.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1923_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1924_run box17503_11_gram1924_left_eq box17503_11_gram1924_right_eq box17503_11_gram1925_checked box17503_11_gram1928_checked

private def box17503_11_gram1931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1923_right.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a454a151a454a151a454a151a49041918484a1a041))).map Grid.toRows)
private def box17503_11_gram1931_run0 : Option (Grid 11) := box17503_11_gram1931_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1931_run0_eq : (box17503_11_gram1923_right.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a454a151a454a151a454a151a49041918484a1a041)) = box17503_11_gram1931_run0 := by decide +kernel

private def box17503_11_gram1931_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1931_run0.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a454a151a4))).map Grid.toRows)
private def box17503_11_gram1931_run8 : Option (Grid 11) := box17503_11_gram1931_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1931_run8_eq : (box17503_11_gram1931_run0.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a454a151a4)) = box17503_11_gram1931_run8 := by decide +kernel

private theorem box17503_11_gram1931_run : box17503_11_gram1923_right.bind (run row17503Orientation.signs 16 0xa25151a454a151a454a151a454a151a454a151a454a151a49041918484a1a041) = box17503_11_gram1931_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa25151a454a151a454a151a454a151a454a151a454a151a49041918484a1a041 box17503_11_gram1931_run0_eq (box17503_11_gram1931_run8_eq)

private def box17503_11_gram1931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1931_run8 0 0 8 10 (-12231384150710) false).map Grid.toRows)
private def box17503_11_gram1931_left : Option (Grid 11) := box17503_11_gram1931_leftRows.map Grid.ofRows
private theorem box17503_11_gram1931_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1931_run8 0 0 8 10 (-12231384150710) false = box17503_11_gram1931_left := by decide +kernel

private def box17503_11_gram1931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1931_run8 0 0 8 10 (-12231384150710) true).map Grid.toRows)
private def box17503_11_gram1931_right : Option (Grid 11) := box17503_11_gram1931_rightRows.map Grid.ofRows
private theorem box17503_11_gram1931_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1931_run8 0 0 8 10 (-12231384150710) true = box17503_11_gram1931_right := by decide +kernel

private def box17503_11_gram1932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1931_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a053a8a28582a0a31095a8a285a083))).map Grid.toRows)
private def box17503_11_gram1932_run0 : Option (Grid 11) := box17503_11_gram1932_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1932_run0_eq : (box17503_11_gram1931_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a053a8a28582a0a31095a8a285a083)) = box17503_11_gram1932_run0 := by decide +kernel

private def box17503_11_gram1932_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1932_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_11_gram1932_run8 : Option (Grid 11) := box17503_11_gram1932_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1932_run8_eq : (box17503_11_gram1932_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285)) = box17503_11_gram1932_run8 := by decide +kernel

private theorem box17503_11_gram1932_run : box17503_11_gram1931_left.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a28582a0a28582a053a8a28582a0a31095a8a285a083) = box17503_11_gram1932_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0a28582a053a8a28582a0a31095a8a285a083 box17503_11_gram1932_run0_eq (box17503_11_gram1932_run8_eq)

private def box17503_11_gram1932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1932_run8 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1932_left : Option (Grid 11) := box17503_11_gram1932_leftRows.map Grid.ofRows
private theorem box17503_11_gram1932_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1932_run8 0 0 1 8 (138831440114157) false = box17503_11_gram1932_left := by decide +kernel

private def box17503_11_gram1932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1932_run8 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1932_right : Option (Grid 11) := box17503_11_gram1932_rightRows.map Grid.ofRows
private theorem box17503_11_gram1932_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1932_run8 0 0 1 8 (138831440114157) true = box17503_11_gram1932_right := by decide +kernel

private def box17503_11_gram1933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1932_left.bind (run row17503Orientation.signs 8 0x905292a890a8a285928595a3a943a9819381438182a053a850a850a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1933_run0 : Option (Grid 11) := box17503_11_gram1933_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1933_run0_eq : (box17503_11_gram1932_left.bind (run row17503Orientation.signs 8 0x905292a890a8a285928595a3a943a9819381438182a053a850a850a4918484a140a1a381a0818031)) = box17503_11_gram1933_run0 := by decide +kernel

private def box17503_11_gram1933_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1933_run0.bind (run row17503Orientation.signs 8 0x905292a890a8a285928595a3a943a9819381438182a053a8))).map Grid.toRows)
private def box17503_11_gram1933_run8 : Option (Grid 11) := box17503_11_gram1933_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1933_run8_eq : (box17503_11_gram1933_run0.bind (run row17503Orientation.signs 8 0x905292a890a8a285928595a3a943a9819381438182a053a8)) = box17503_11_gram1933_run8 := by decide +kernel

private def box17503_11_gram1933_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1933_run8.bind (run row17503Orientation.signs 4 0x905292a890a8a285))).map Grid.toRows)
private def box17503_11_gram1933_run16 : Option (Grid 11) := box17503_11_gram1933_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1933_run16_eq : (box17503_11_gram1933_run8.bind (run row17503Orientation.signs 4 0x905292a890a8a285)) = box17503_11_gram1933_run16 := by decide +kernel

private theorem box17503_11_gram1933_run : box17503_11_gram1932_left.bind (run row17503Orientation.signs 20 0x905292a890a8a285928595a3a943a9819381438182a053a850a850a4918484a140a1a381a0818031) = box17503_11_gram1933_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x905292a890a8a285928595a3a943a9819381438182a053a850a850a4918484a140a1a381a0818031 box17503_11_gram1933_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x905292a890a8a285928595a3a943a9819381438182a053a8 box17503_11_gram1933_run8_eq (box17503_11_gram1933_run16_eq))

def box17503_11_gram1933 : Tree 11 := .close 20 0x905292a890a8a285928595a3a943a9819381438182a053a850a850a4918484a140a1a381a0818031
private theorem box17503_11_gram1933_checked : box17503_11_gram1933.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1932_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1933_run (by decide +kernel)

private def box17503_11_gram1934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1932_right.bind (run row17503Orientation.signs 8 0xa8408410a0984098a9439052958093a892a890a850a8928595a3a083a94384a140a1a981a38193814381a08150818031))).map Grid.toRows)
private def box17503_11_gram1934_run0 : Option (Grid 11) := box17503_11_gram1934_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1934_run0_eq : (box17503_11_gram1932_right.bind (run row17503Orientation.signs 8 0xa8408410a0984098a9439052958093a892a890a850a8928595a3a083a94384a140a1a981a38193814381a08150818031)) = box17503_11_gram1934_run0 := by decide +kernel

private def box17503_11_gram1934_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1934_run0.bind (run row17503Orientation.signs 8 0xa8408410a0984098a9439052958093a892a890a850a8928595a3a083a94384a1))).map Grid.toRows)
private def box17503_11_gram1934_run8 : Option (Grid 11) := box17503_11_gram1934_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1934_run8_eq : (box17503_11_gram1934_run0.bind (run row17503Orientation.signs 8 0xa8408410a0984098a9439052958093a892a890a850a8928595a3a083a94384a1)) = box17503_11_gram1934_run8 := by decide +kernel

private def box17503_11_gram1934_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1934_run8.bind (run row17503Orientation.signs 8 0xa8408410a0984098a9439052958093a8))).map Grid.toRows)
private def box17503_11_gram1934_run16 : Option (Grid 11) := box17503_11_gram1934_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1934_run16_eq : (box17503_11_gram1934_run8.bind (run row17503Orientation.signs 8 0xa8408410a0984098a9439052958093a8)) = box17503_11_gram1934_run16 := by decide +kernel

private theorem box17503_11_gram1934_run : box17503_11_gram1932_right.bind (run row17503Orientation.signs 24 0xa8408410a0984098a9439052958093a892a890a850a8928595a3a083a94384a140a1a981a38193814381a08150818031) = box17503_11_gram1934_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa8408410a0984098a9439052958093a892a890a850a8928595a3a083a94384a140a1a981a38193814381a08150818031 box17503_11_gram1934_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa8408410a0984098a9439052958093a892a890a850a8928595a3a083a94384a1 box17503_11_gram1934_run8_eq (box17503_11_gram1934_run16_eq))

def box17503_11_gram1934 : Tree 11 := .close 24 0xa8408410a0984098a9439052958093a892a890a850a8928595a3a083a94384a140a1a981a38193814381a08150818031
private theorem box17503_11_gram1934_checked : box17503_11_gram1934.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1932_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1934_run (by decide +kernel)

def box17503_11_gram1932 : Tree 11 := .split 15 0xa28582a0a28582a0a28582a0a28582a053a8a28582a0a31095a8a285a083 1 8 (138831440114157) box17503_11_gram1933 box17503_11_gram1934
private theorem box17503_11_gram1932_checked : box17503_11_gram1932.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1931_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1932_run box17503_11_gram1932_left_eq box17503_11_gram1932_right_eq box17503_11_gram1933_checked box17503_11_gram1934_checked

private def box17503_11_gram1935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1931_right.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a4a25182a02130325454a1a2514251213051a4325454a1425193a851a4518354a1a98193814381a31095a853a851a8a2859184a08384a1))).map Grid.toRows)
private def box17503_11_gram1935_run0 : Option (Grid 11) := box17503_11_gram1935_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1935_run0_eq : (box17503_11_gram1931_right.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a4a25182a02130325454a1a2514251213051a4325454a1425193a851a4518354a1a98193814381a31095a853a851a8a2859184a08384a1)) = box17503_11_gram1935_run0 := by decide +kernel

private def box17503_11_gram1935_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1935_run0.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a4a25182a02130325454a1a2514251213051a4325454a1425193a851a4518354a1a98193814381))).map Grid.toRows)
private def box17503_11_gram1935_run8 : Option (Grid 11) := box17503_11_gram1935_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1935_run8_eq : (box17503_11_gram1935_run0.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a4a25182a02130325454a1a2514251213051a4325454a1425193a851a4518354a1a98193814381)) = box17503_11_gram1935_run8 := by decide +kernel

private def box17503_11_gram1935_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1935_run8.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a4a25182a02130325454a1a2514251213051a4325454a1))).map Grid.toRows)
private def box17503_11_gram1935_run16 : Option (Grid 11) := box17503_11_gram1935_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1935_run16_eq : (box17503_11_gram1935_run8.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a4a25182a02130325454a1a2514251213051a4325454a1)) = box17503_11_gram1935_run16 := by decide +kernel

private def box17503_11_gram1935_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1935_run16.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a4a25182a02130))).map Grid.toRows)
private def box17503_11_gram1935_run24 : Option (Grid 11) := box17503_11_gram1935_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1935_run24_eq : (box17503_11_gram1935_run16.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a4a25182a02130)) = box17503_11_gram1935_run24 := by decide +kernel

private def box17503_11_gram1935_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1935_run24.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1))).map Grid.toRows)
private def box17503_11_gram1935_run32 : Option (Grid 11) := box17503_11_gram1935_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1935_run32_eq : (box17503_11_gram1935_run24.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1)) = box17503_11_gram1935_run32 := by decide +kernel

private def box17503_11_gram1935_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1935_run32.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a021303285))).map Grid.toRows)
private def box17503_11_gram1935_run40 : Option (Grid 11) := box17503_11_gram1935_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1935_run40_eq : (box17503_11_gram1935_run32.bind (run row17503Orientation.signs 8 0x3285a25182a021303285a25182a021303285)) = box17503_11_gram1935_run40 := by decide +kernel

private def box17503_11_gram1935_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1935_run40.bind (run row17503Orientation.signs 1 0x3285))).map Grid.toRows)
private def box17503_11_gram1935_run48 : Option (Grid 11) := box17503_11_gram1935_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1935_run48_eq : (box17503_11_gram1935_run40.bind (run row17503Orientation.signs 1 0x3285)) = box17503_11_gram1935_run48 := by decide +kernel

private theorem box17503_11_gram1935_run : box17503_11_gram1931_right.bind (run row17503Orientation.signs 49 0x3285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a4a25182a02130325454a1a2514251213051a4325454a1425193a851a4518354a1a98193814381a31095a853a851a8a2859184a08384a1) = box17503_11_gram1935_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x3285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a4a25182a02130325454a1a2514251213051a4325454a1425193a851a4518354a1a98193814381a31095a853a851a8a2859184a08384a1 box17503_11_gram1935_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x3285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a4a25182a02130325454a1a2514251213051a4325454a1425193a851a4518354a1a98193814381 box17503_11_gram1935_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x3285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a4a25182a02130325454a1a2514251213051a4325454a1 box17503_11_gram1935_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x3285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a4a25182a02130 box17503_11_gram1935_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x3285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1 box17503_11_gram1935_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x3285a25182a021303285a25182a021303285 box17503_11_gram1935_run40_eq (box17503_11_gram1935_run48_eq))))))

private def box17503_11_gram1935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1935_run48 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1935_left : Option (Grid 11) := box17503_11_gram1935_leftRows.map Grid.ofRows
private theorem box17503_11_gram1935_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1935_run48 0 0 1 8 (138831440114157) false = box17503_11_gram1935_left := by decide +kernel

private def box17503_11_gram1935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1935_run48 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1935_right : Option (Grid 11) := box17503_11_gram1935_rightRows.map Grid.ofRows
private theorem box17503_11_gram1935_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1935_run48 0 0 1 8 (138831440114157) true = box17503_11_gram1935_right := by decide +kernel

private def box17503_11_gram1936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1935_left.bind (run row17503Orientation.signs 8 0x9432439142519231542191802130321093a891a842a521a5a293a9439052923132a09580a380431093a890a850a49184a94384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_11_gram1936_run0 : Option (Grid 11) := box17503_11_gram1936_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1936_run0_eq : (box17503_11_gram1935_left.bind (run row17503Orientation.signs 8 0x9432439142519231542191802130321093a891a842a521a5a293a9439052923132a09580a380431093a890a850a49184a94384a140a1a3814381a0818031)) = box17503_11_gram1936_run0 := by decide +kernel

private def box17503_11_gram1936_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1936_run0.bind (run row17503Orientation.signs 8 0x9432439142519231542191802130321093a891a842a521a5a293a9439052923132a09580a380431093a890a850a4))).map Grid.toRows)
private def box17503_11_gram1936_run8 : Option (Grid 11) := box17503_11_gram1936_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1936_run8_eq : (box17503_11_gram1936_run0.bind (run row17503Orientation.signs 8 0x9432439142519231542191802130321093a891a842a521a5a293a9439052923132a09580a380431093a890a850a4)) = box17503_11_gram1936_run8 := by decide +kernel

private def box17503_11_gram1936_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1936_run8.bind (run row17503Orientation.signs 8 0x9432439142519231542191802130321093a891a842a521a5a293a9439052))).map Grid.toRows)
private def box17503_11_gram1936_run16 : Option (Grid 11) := box17503_11_gram1936_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1936_run16_eq : (box17503_11_gram1936_run8.bind (run row17503Orientation.signs 8 0x9432439142519231542191802130321093a891a842a521a5a293a9439052)) = box17503_11_gram1936_run16 := by decide +kernel

private def box17503_11_gram1936_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1936_run16.bind (run row17503Orientation.signs 7 0x9432439142519231542191802130))).map Grid.toRows)
private def box17503_11_gram1936_run24 : Option (Grid 11) := box17503_11_gram1936_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1936_run24_eq : (box17503_11_gram1936_run16.bind (run row17503Orientation.signs 7 0x9432439142519231542191802130)) = box17503_11_gram1936_run24 := by decide +kernel

private theorem box17503_11_gram1936_run : box17503_11_gram1935_left.bind (run row17503Orientation.signs 31 0x9432439142519231542191802130321093a891a842a521a5a293a9439052923132a09580a380431093a890a850a49184a94384a140a1a3814381a0818031) = box17503_11_gram1936_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9432439142519231542191802130321093a891a842a521a5a293a9439052923132a09580a380431093a890a850a49184a94384a140a1a3814381a0818031 box17503_11_gram1936_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9432439142519231542191802130321093a891a842a521a5a293a9439052923132a09580a380431093a890a850a4 box17503_11_gram1936_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9432439142519231542191802130321093a891a842a521a5a293a9439052 box17503_11_gram1936_run16_eq (box17503_11_gram1936_run24_eq)))

def box17503_11_gram1936 : Tree 11 := .close 31 0x9432439142519231542191802130321093a891a842a521a5a293a9439052923132a09580a380431093a890a850a49184a94384a140a1a3814381a0818031
private theorem box17503_11_gram1936_checked : box17503_11_gram1936.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1935_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1936_run (by decide +kernel)

private def box17503_11_gram1937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1935_right.bind (run row17503Orientation.signs 8 0x5410409851a45092905284a154a1958192a891a890a850a89285a1545183a9439543a381538143815081a251803182a02130))).map Grid.toRows)
private def box17503_11_gram1937_run0 : Option (Grid 11) := box17503_11_gram1937_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1937_run0_eq : (box17503_11_gram1935_right.bind (run row17503Orientation.signs 8 0x5410409851a45092905284a154a1958192a891a890a850a89285a1545183a9439543a381538143815081a251803182a02130)) = box17503_11_gram1937_run0 := by decide +kernel

private def box17503_11_gram1937_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1937_run0.bind (run row17503Orientation.signs 8 0x5410409851a45092905284a154a1958192a891a890a850a89285a1545183a9439543))).map Grid.toRows)
private def box17503_11_gram1937_run8 : Option (Grid 11) := box17503_11_gram1937_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1937_run8_eq : (box17503_11_gram1937_run0.bind (run row17503Orientation.signs 8 0x5410409851a45092905284a154a1958192a891a890a850a89285a1545183a9439543)) = box17503_11_gram1937_run8 := by decide +kernel

private def box17503_11_gram1937_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1937_run8.bind (run row17503Orientation.signs 8 0x5410409851a45092905284a154a1958192a8))).map Grid.toRows)
private def box17503_11_gram1937_run16 : Option (Grid 11) := box17503_11_gram1937_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1937_run16_eq : (box17503_11_gram1937_run8.bind (run row17503Orientation.signs 8 0x5410409851a45092905284a154a1958192a8)) = box17503_11_gram1937_run16 := by decide +kernel

private def box17503_11_gram1937_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1937_run16.bind (run row17503Orientation.signs 1 0x5410))).map Grid.toRows)
private def box17503_11_gram1937_run24 : Option (Grid 11) := box17503_11_gram1937_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1937_run24_eq : (box17503_11_gram1937_run16.bind (run row17503Orientation.signs 1 0x5410)) = box17503_11_gram1937_run24 := by decide +kernel

private theorem box17503_11_gram1937_run : box17503_11_gram1935_right.bind (run row17503Orientation.signs 25 0x5410409851a45092905284a154a1958192a891a890a850a89285a1545183a9439543a381538143815081a251803182a02130) = box17503_11_gram1937_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x5410409851a45092905284a154a1958192a891a890a850a89285a1545183a9439543a381538143815081a251803182a02130 box17503_11_gram1937_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x5410409851a45092905284a154a1958192a891a890a850a89285a1545183a9439543 box17503_11_gram1937_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x5410409851a45092905284a154a1958192a8 box17503_11_gram1937_run16_eq (box17503_11_gram1937_run24_eq)))

def box17503_11_gram1937 : Tree 11 := .close 25 0x5410409851a45092905284a154a1958192a891a890a850a89285a1545183a9439543a381538143815081a251803182a02130
private theorem box17503_11_gram1937_checked : box17503_11_gram1937.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1935_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1937_run (by decide +kernel)

def box17503_11_gram1935 : Tree 11 := .split 49 0x3285a25182a021303285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a4a25182a02130325454a1a2514251213051a4325454a1425193a851a4518354a1a98193814381a31095a853a851a8a2859184a08384a1 1 8 (138831440114157) box17503_11_gram1936 box17503_11_gram1937
private theorem box17503_11_gram1935_checked : box17503_11_gram1935.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1931_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1935_run box17503_11_gram1935_left_eq box17503_11_gram1935_right_eq box17503_11_gram1936_checked box17503_11_gram1937_checked

def box17503_11_gram1931 : Tree 11 := .split 16 0xa25151a454a151a454a151a454a151a454a151a454a151a49041918484a1a041 8 10 (-12231384150710) box17503_11_gram1932 box17503_11_gram1935
private theorem box17503_11_gram1931_checked : box17503_11_gram1931.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1923_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1931_run box17503_11_gram1931_left_eq box17503_11_gram1931_right_eq box17503_11_gram1932_checked box17503_11_gram1935_checked

def box17503_11_gram1923 : Tree 11 := .split 2 0x51838031 1 10 (186899799350856) box17503_11_gram1924 box17503_11_gram1931
private theorem box17503_11_gram1923_checked : box17503_11_gram1923.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1919_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1923_run box17503_11_gram1923_left_eq box17503_11_gram1923_right_eq box17503_11_gram1924_checked box17503_11_gram1931_checked

def box17503_11_gram1919 : Tree 11 := .split 1 0x53a8 1 8 (126722505192529) box17503_11_gram1920 box17503_11_gram1923
theorem box17503_11_gram1919_checked : box17503_11_gram1919.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1893_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1919_run box17503_11_gram1919_left_eq box17503_11_gram1919_right_eq box17503_11_gram1920_checked box17503_11_gram1923_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
