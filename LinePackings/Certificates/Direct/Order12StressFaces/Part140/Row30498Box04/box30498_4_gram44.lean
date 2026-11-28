module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box04.Bounds

/-! # Gram checks for row 30498 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30498_4_gram44_run : box30498_4_gram4_right.bind (run row30498Orientation.signs 0 0x0) = box30498_4_gram4_right :=
  run_from_zero row30498Orientation.signs 0 box30498_4_gram4_right

private def box30498_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram4_right 0 0 2 10 (-64837470614227) false).map Grid.toRows)
private def box30498_4_gram44_left : Option (Grid 12) := box30498_4_gram44_leftRows.map Grid.ofRows
private theorem box30498_4_gram44_left_eq : splitChild? row30498Orientation.signs box30498_4_gram4_right 0 0 2 10 (-64837470614227) false = box30498_4_gram44_left := by decide +kernel

private def box30498_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram4_right 0 0 2 10 (-64837470614227) true).map Grid.toRows)
private def box30498_4_gram44_right : Option (Grid 12) := box30498_4_gram44_rightRows.map Grid.ofRows
private theorem box30498_4_gram44_right_eq : splitChild? row30498Orientation.signs box30498_4_gram4_right 0 0 2 10 (-64837470614227) true = box30498_4_gram44_right := by decide +kernel

private def box30498_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram44_left.bind (run row30498Orientation.signs 1 0xa082))).map Grid.toRows)
private def box30498_4_gram45_run0 : Option (Grid 12) := box30498_4_gram45_run0Rows.map Grid.ofRows
private theorem box30498_4_gram45_run0_eq : (box30498_4_gram44_left.bind (run row30498Orientation.signs 1 0xa082)) = box30498_4_gram45_run0 := by decide +kernel

private theorem box30498_4_gram45_run : box30498_4_gram44_left.bind (run row30498Orientation.signs 1 0xa082) = box30498_4_gram45_run0 :=
  box30498_4_gram45_run0_eq

private def box30498_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram45_run0 0 0 5 10 (139007630679486) false).map Grid.toRows)
private def box30498_4_gram45_left : Option (Grid 12) := box30498_4_gram45_leftRows.map Grid.ofRows
private theorem box30498_4_gram45_left_eq : splitChild? row30498Orientation.signs box30498_4_gram45_run0 0 0 5 10 (139007630679486) false = box30498_4_gram45_left := by decide +kernel

private def box30498_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram45_run0 0 0 5 10 (139007630679486) true).map Grid.toRows)
private def box30498_4_gram45_right : Option (Grid 12) := box30498_4_gram45_rightRows.map Grid.ofRows
private theorem box30498_4_gram45_right_eq : splitChild? row30498Orientation.signs box30498_4_gram45_run0 0 0 5 10 (139007630679486) true = box30498_4_gram45_right := by decide +kernel

private theorem box30498_4_gram46_run : box30498_4_gram45_left.bind (run row30498Orientation.signs 0 0x0) = box30498_4_gram45_left :=
  run_from_zero row30498Orientation.signs 0 box30498_4_gram45_left

private def box30498_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram45_left 0 0 2 10 (-88303735957386) false).map Grid.toRows)
private def box30498_4_gram46_left : Option (Grid 12) := box30498_4_gram46_leftRows.map Grid.ofRows
private theorem box30498_4_gram46_left_eq : splitChild? row30498Orientation.signs box30498_4_gram45_left 0 0 2 10 (-88303735957386) false = box30498_4_gram46_left := by decide +kernel

private def box30498_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram45_left 0 0 2 10 (-88303735957386) true).map Grid.toRows)
private def box30498_4_gram46_right : Option (Grid 12) := box30498_4_gram46_rightRows.map Grid.ofRows
private theorem box30498_4_gram46_right_eq : splitChild? row30498Orientation.signs box30498_4_gram45_left 0 0 2 10 (-88303735957386) true = box30498_4_gram46_right := by decide +kernel

private def box30498_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram46_left.bind (run row30498Orientation.signs 18 0xb0a4b0524051504140ba54b7b49750a2a072ba62b762b05250a870a6b2a576a2a082a072))).map Grid.toRows)
private def box30498_4_gram47_run0 : Option (Grid 12) := box30498_4_gram47_run0Rows.map Grid.ofRows
private theorem box30498_4_gram47_run0_eq : (box30498_4_gram46_left.bind (run row30498Orientation.signs 18 0xb0a4b0524051504140ba54b7b49750a2a072ba62b762b05250a870a6b2a576a2a082a072)) = box30498_4_gram47_run0 := by decide +kernel

private theorem box30498_4_gram47_run : box30498_4_gram46_left.bind (run row30498Orientation.signs 18 0xb0a4b0524051504140ba54b7b49750a2a072ba62b762b05250a870a6b2a576a2a082a072) = box30498_4_gram47_run0 :=
  box30498_4_gram47_run0_eq

def box30498_4_gram47 : Tree 12 := .close 18 0xb0a4b0524051504140ba54b7b49750a2a072ba62b762b05250a870a6b2a576a2a082a072
private theorem box30498_4_gram47_checked : box30498_4_gram47.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram46_left = true :=
  Tree.checkToFrom_close_eq box30498_4_gram47_run (by decide +kernel)

private def box30498_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram46_right.bind (run row30498Orientation.signs 5 0xa072876270a676a2a072))).map Grid.toRows)
private def box30498_4_gram48_run0 : Option (Grid 12) := box30498_4_gram48_run0Rows.map Grid.ofRows
private theorem box30498_4_gram48_run0_eq : (box30498_4_gram46_right.bind (run row30498Orientation.signs 5 0xa072876270a676a2a072)) = box30498_4_gram48_run0 := by decide +kernel

private theorem box30498_4_gram48_run : box30498_4_gram46_right.bind (run row30498Orientation.signs 5 0xa072876270a676a2a072) = box30498_4_gram48_run0 :=
  box30498_4_gram48_run0_eq

private def box30498_4_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram48_run0 0 0 5 10 (120006195806457) false).map Grid.toRows)
private def box30498_4_gram48_left : Option (Grid 12) := box30498_4_gram48_leftRows.map Grid.ofRows
private theorem box30498_4_gram48_left_eq : splitChild? row30498Orientation.signs box30498_4_gram48_run0 0 0 5 10 (120006195806457) false = box30498_4_gram48_left := by decide +kernel

private def box30498_4_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram48_run0 0 0 5 10 (120006195806457) true).map Grid.toRows)
private def box30498_4_gram48_right : Option (Grid 12) := box30498_4_gram48_rightRows.map Grid.ofRows
private theorem box30498_4_gram48_right_eq : splitChild? row30498Orientation.signs box30498_4_gram48_run0 0 0 5 10 (120006195806457) true = box30498_4_gram48_right := by decide +kernel

private def box30498_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram48_left.bind (run row30498Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box30498_4_gram49_run0 : Option (Grid 12) := box30498_4_gram49_run0Rows.map Grid.ofRows
private theorem box30498_4_gram49_run0_eq : (box30498_4_gram48_left.bind (run row30498Orientation.signs 1 0xb7a5)) = box30498_4_gram49_run0 := by decide +kernel

private theorem box30498_4_gram49_run : box30498_4_gram48_left.bind (run row30498Orientation.signs 1 0xb7a5) = box30498_4_gram49_run0 :=
  box30498_4_gram49_run0_eq

private def box30498_4_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram49_run0 0 0 2 10 (-76570603285807) false).map Grid.toRows)
private def box30498_4_gram49_left : Option (Grid 12) := box30498_4_gram49_leftRows.map Grid.ofRows
private theorem box30498_4_gram49_left_eq : splitChild? row30498Orientation.signs box30498_4_gram49_run0 0 0 2 10 (-76570603285807) false = box30498_4_gram49_left := by decide +kernel

private def box30498_4_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram49_run0 0 0 2 10 (-76570603285807) true).map Grid.toRows)
private def box30498_4_gram49_right : Option (Grid 12) := box30498_4_gram49_rightRows.map Grid.ofRows
private theorem box30498_4_gram49_right_eq : splitChild? row30498Orientation.signs box30498_4_gram49_run0 0 0 2 10 (-76570603285807) true = box30498_4_gram49_right := by decide +kernel

private def box30498_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram49_left.bind (run row30498Orientation.signs 32 0xb0a4b0544051b0415041541050a854b740a6a0b4b794b05260525041b4a064a0648040a684a56475a0b4b052605240515041541040ba5497b0524051504140ba95b754b7b497b0a250a2a0726072ba62b762b052b2a5807387a276a265a270a2a082))).map Grid.toRows)
private def box30498_4_gram50_run0 : Option (Grid 12) := box30498_4_gram50_run0Rows.map Grid.ofRows
private theorem box30498_4_gram50_run0_eq : (box30498_4_gram49_left.bind (run row30498Orientation.signs 32 0xb0a4b0544051b0415041541050a854b740a6a0b4b794b05260525041b4a064a0648040a684a56475a0b4b052605240515041541040ba5497b0524051504140ba95b754b7b497b0a250a2a0726072ba62b762b052b2a5807387a276a265a270a2a082)) = box30498_4_gram50_run0 := by decide +kernel

private def box30498_4_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram50_run0.bind (run row30498Orientation.signs 17 0xb0a4b0544051b0415041541050a854b740a6a0b4b794b05260525041b4a064a06480))).map Grid.toRows)
private def box30498_4_gram50_run32 : Option (Grid 12) := box30498_4_gram50_run32Rows.map Grid.ofRows
private theorem box30498_4_gram50_run32_eq : (box30498_4_gram50_run0.bind (run row30498Orientation.signs 17 0xb0a4b0544051b0415041541050a854b740a6a0b4b794b05260525041b4a064a06480)) = box30498_4_gram50_run32 := by decide +kernel

private theorem box30498_4_gram50_run : box30498_4_gram49_left.bind (run row30498Orientation.signs 49 0xb0a4b0544051b0415041541050a854b740a6a0b4b794b05260525041b4a064a0648040a684a56475a0b4b052605240515041541040ba5497b0524051504140ba95b754b7b497b0a250a2a0726072ba62b762b052b2a5807387a276a265a270a2a082) = box30498_4_gram50_run32 :=
  run_from_eq row30498Orientation.signs 32 17 0xb0a4b0544051b0415041541050a854b740a6a0b4b794b05260525041b4a064a0648040a684a56475a0b4b052605240515041541040ba5497b0524051504140ba95b754b7b497b0a250a2a0726072ba62b762b052b2a5807387a276a265a270a2a082 box30498_4_gram50_run0_eq (box30498_4_gram50_run32_eq)

def box30498_4_gram50 : Tree 12 := .close 49 0xb0a4b0544051b0415041541050a854b740a6a0b4b794b05260525041b4a064a0648040a684a56475a0b4b052605240515041541040ba5497b0524051504140ba95b754b7b497b0a250a2a0726072ba62b762b052b2a5807387a276a265a270a2a082
private theorem box30498_4_gram50_checked : box30498_4_gram50.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram49_left = true :=
  Tree.checkToFrom_close_eq box30498_4_gram50_run (by decide +kernel)

private def box30498_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram49_right.bind (run row30498Orientation.signs 3 0xa07270a676a2))).map Grid.toRows)
private def box30498_4_gram51_run0 : Option (Grid 12) := box30498_4_gram51_run0Rows.map Grid.ofRows
private theorem box30498_4_gram51_run0_eq : (box30498_4_gram49_right.bind (run row30498Orientation.signs 3 0xa07270a676a2)) = box30498_4_gram51_run0 := by decide +kernel

private theorem box30498_4_gram51_run : box30498_4_gram49_right.bind (run row30498Orientation.signs 3 0xa07270a676a2) = box30498_4_gram51_run0 :=
  box30498_4_gram51_run0_eq

private def box30498_4_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram51_run0 0 0 5 10 (110505478369942) false).map Grid.toRows)
private def box30498_4_gram51_left : Option (Grid 12) := box30498_4_gram51_leftRows.map Grid.ofRows
private theorem box30498_4_gram51_left_eq : splitChild? row30498Orientation.signs box30498_4_gram51_run0 0 0 5 10 (110505478369942) false = box30498_4_gram51_left := by decide +kernel

private def box30498_4_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram51_run0 0 0 5 10 (110505478369942) true).map Grid.toRows)
private def box30498_4_gram51_right : Option (Grid 12) := box30498_4_gram51_rightRows.map Grid.ofRows
private theorem box30498_4_gram51_right_eq : splitChild? row30498Orientation.signs box30498_4_gram51_run0 0 0 5 10 (110505478369942) true = box30498_4_gram51_right := by decide +kernel

private def box30498_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram51_left.bind (run row30498Orientation.signs 32 0x50a8549740a5a08597839842a04240515041428092ba50a895b75497978384a24082a9429842a0424051428092ba50a89274a05484a254a24082a94250414280541084a240824280923032a742a6a375907584a250416480428053a840a6a37584a26480428084a24280421053a842a640a6a375648084a54051549792b6967550a2a08295b72185ba75807386a265a26082b762b7a587a5b2a582a581a5a97575a2))).map Grid.toRows)
private def box30498_4_gram52_run0 : Option (Grid 12) := box30498_4_gram52_run0Rows.map Grid.ofRows
private theorem box30498_4_gram52_run0_eq : (box30498_4_gram51_left.bind (run row30498Orientation.signs 32 0x50a8549740a5a08597839842a04240515041428092ba50a895b75497978384a24082a9429842a0424051428092ba50a89274a05484a254a24082a94250414280541084a240824280923032a742a6a375907584a250416480428053a840a6a37584a26480428084a24280421053a842a640a6a375648084a54051549792b6967550a2a08295b72185ba75807386a265a26082b762b7a587a5b2a582a581a5a97575a2)) = box30498_4_gram52_run0 := by decide +kernel

private def box30498_4_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram52_run0.bind (run row30498Orientation.signs 32 0x50a8549740a5a08597839842a04240515041428092ba50a895b75497978384a24082a9429842a0424051428092ba50a89274a05484a254a24082a94250414280541084a240824280923032a742a6a375907584a250416480428053a840a6a37584a2))).map Grid.toRows)
private def box30498_4_gram52_run32 : Option (Grid 12) := box30498_4_gram52_run32Rows.map Grid.ofRows
private theorem box30498_4_gram52_run32_eq : (box30498_4_gram52_run0.bind (run row30498Orientation.signs 32 0x50a8549740a5a08597839842a04240515041428092ba50a895b75497978384a24082a9429842a0424051428092ba50a89274a05484a254a24082a94250414280541084a240824280923032a742a6a375907584a250416480428053a840a6a37584a2)) = box30498_4_gram52_run32 := by decide +kernel

private def box30498_4_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram52_run32.bind (run row30498Orientation.signs 17 0x50a8549740a5a08597839842a04240515041428092ba50a895b75497978384a24082))).map Grid.toRows)
private def box30498_4_gram52_run64 : Option (Grid 12) := box30498_4_gram52_run64Rows.map Grid.ofRows
private theorem box30498_4_gram52_run64_eq : (box30498_4_gram52_run32.bind (run row30498Orientation.signs 17 0x50a8549740a5a08597839842a04240515041428092ba50a895b75497978384a24082)) = box30498_4_gram52_run64 := by decide +kernel

private theorem box30498_4_gram52_run : box30498_4_gram51_left.bind (run row30498Orientation.signs 81 0x50a8549740a5a08597839842a04240515041428092ba50a895b75497978384a24082a9429842a0424051428092ba50a89274a05484a254a24082a94250414280541084a240824280923032a742a6a375907584a250416480428053a840a6a37584a26480428084a24280421053a842a640a6a375648084a54051549792b6967550a2a08295b72185ba75807386a265a26082b762b7a587a5b2a582a581a5a97575a2) = box30498_4_gram52_run64 :=
  run_from_eq row30498Orientation.signs 32 49 0x50a8549740a5a08597839842a04240515041428092ba50a895b75497978384a24082a9429842a0424051428092ba50a89274a05484a254a24082a94250414280541084a240824280923032a742a6a375907584a250416480428053a840a6a37584a26480428084a24280421053a842a640a6a375648084a54051549792b6967550a2a08295b72185ba75807386a265a26082b762b7a587a5b2a582a581a5a97575a2 box30498_4_gram52_run0_eq (run_from_eq row30498Orientation.signs 32 17 0x50a8549740a5a08597839842a04240515041428092ba50a895b75497978384a24082a9429842a0424051428092ba50a89274a05484a254a24082a94250414280541084a240824280923032a742a6a375907584a250416480428053a840a6a37584a2 box30498_4_gram52_run32_eq (box30498_4_gram52_run64_eq))

private def box30498_4_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram52_run64 0 0 2 10 (-70704036950017) false).map Grid.toRows)
private def box30498_4_gram52_left : Option (Grid 12) := box30498_4_gram52_leftRows.map Grid.ofRows
private theorem box30498_4_gram52_left_eq : splitChild? row30498Orientation.signs box30498_4_gram52_run64 0 0 2 10 (-70704036950017) false = box30498_4_gram52_left := by decide +kernel

private def box30498_4_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram52_run64 0 0 2 10 (-70704036950017) true).map Grid.toRows)
private def box30498_4_gram52_right : Option (Grid 12) := box30498_4_gram52_rightRows.map Grid.ofRows
private theorem box30498_4_gram52_right_eq : splitChild? row30498Orientation.signs box30498_4_gram52_run64 0 0 2 10 (-70704036950017) true = box30498_4_gram52_right := by decide +kernel

private def box30498_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram52_left.bind (run row30498Orientation.signs 1 0x5410))).map Grid.toRows)
private def box30498_4_gram53_run0 : Option (Grid 12) := box30498_4_gram53_run0Rows.map Grid.ofRows
private theorem box30498_4_gram53_run0_eq : (box30498_4_gram52_left.bind (run row30498Orientation.signs 1 0x5410)) = box30498_4_gram53_run0 := by decide +kernel

private theorem box30498_4_gram53_run : box30498_4_gram52_left.bind (run row30498Orientation.signs 1 0x5410) = box30498_4_gram53_run0 :=
  box30498_4_gram53_run0_eq

def box30498_4_gram53 : Tree 12 := .close 1 0x5410
private theorem box30498_4_gram53_checked : box30498_4_gram53.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram52_left = true :=
  Tree.checkToFrom_close_eq box30498_4_gram53_run (by decide +kernel)

private def box30498_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram52_right.bind (run row30498Orientation.signs 1 0x5410))).map Grid.toRows)
private def box30498_4_gram54_run0 : Option (Grid 12) := box30498_4_gram54_run0Rows.map Grid.ofRows
private theorem box30498_4_gram54_run0_eq : (box30498_4_gram52_right.bind (run row30498Orientation.signs 1 0x5410)) = box30498_4_gram54_run0 := by decide +kernel

private theorem box30498_4_gram54_run : box30498_4_gram52_right.bind (run row30498Orientation.signs 1 0x5410) = box30498_4_gram54_run0 :=
  box30498_4_gram54_run0_eq

def box30498_4_gram54 : Tree 12 := .close 1 0x5410
private theorem box30498_4_gram54_checked : box30498_4_gram54.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram52_right = true :=
  Tree.checkToFrom_close_eq box30498_4_gram54_run (by decide +kernel)

def box30498_4_gram52 : Tree 12 := .split 81 0x50a8549740a5a08597839842a04240515041428092ba50a895b75497978384a24082a9429842a0424051428092ba50a89274a05484a254a24082a94250414280541084a240824280923032a742a6a375907584a250416480428053a840a6a37584a26480428084a24280421053a842a640a6a375648084a54051549792b6967550a2a08295b72185ba75807386a265a26082b762b7a587a5b2a582a581a5a97575a2 2 10 (-70704036950017) box30498_4_gram53 box30498_4_gram54
private theorem box30498_4_gram52_checked : box30498_4_gram52.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram51_left = true :=
  Tree.checkToFrom_split_eq box30498_4_gram52_run box30498_4_gram52_left_eq box30498_4_gram52_right_eq box30498_4_gram53_checked box30498_4_gram54_checked

private def box30498_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram51_right.bind (run row30498Orientation.signs 32 0x5420541050a842a640a6a0b4b05240515041b4a064a0648050a8549784a5a0b48073b0524051504140ba95b7549787a5ba7575a275a895b7b49787a2b0a2a0826082ba62b762b052b7a5b2a582a550a2))).map Grid.toRows)
private def box30498_4_gram55_run0 : Option (Grid 12) := box30498_4_gram55_run0Rows.map Grid.ofRows
private theorem box30498_4_gram55_run0_eq : (box30498_4_gram51_right.bind (run row30498Orientation.signs 32 0x5420541050a842a640a6a0b4b05240515041b4a064a0648050a8549784a5a0b48073b0524051504140ba95b7549787a5ba7575a275a895b7b49787a2b0a2a0826082ba62b762b052b7a5b2a582a550a2)) = box30498_4_gram55_run0 := by decide +kernel

private def box30498_4_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram55_run0.bind (run row30498Orientation.signs 8 0x5420541050a842a640a6a0b4b0524051))).map Grid.toRows)
private def box30498_4_gram55_run32 : Option (Grid 12) := box30498_4_gram55_run32Rows.map Grid.ofRows
private theorem box30498_4_gram55_run32_eq : (box30498_4_gram55_run0.bind (run row30498Orientation.signs 8 0x5420541050a842a640a6a0b4b0524051)) = box30498_4_gram55_run32 := by decide +kernel

private theorem box30498_4_gram55_run : box30498_4_gram51_right.bind (run row30498Orientation.signs 40 0x5420541050a842a640a6a0b4b05240515041b4a064a0648050a8549784a5a0b48073b0524051504140ba95b7549787a5ba7575a275a895b7b49787a2b0a2a0826082ba62b762b052b7a5b2a582a550a2) = box30498_4_gram55_run32 :=
  run_from_eq row30498Orientation.signs 32 8 0x5420541050a842a640a6a0b4b05240515041b4a064a0648050a8549784a5a0b48073b0524051504140ba95b7549787a5ba7575a275a895b7b49787a2b0a2a0826082ba62b762b052b7a5b2a582a550a2 box30498_4_gram55_run0_eq (box30498_4_gram55_run32_eq)

def box30498_4_gram55 : Tree 12 := .close 40 0x5420541050a842a640a6a0b4b05240515041b4a064a0648050a8549784a5a0b48073b0524051504140ba95b7549787a5ba7575a275a895b7b49787a2b0a2a0826082ba62b762b052b7a5b2a582a550a2
private theorem box30498_4_gram55_checked : box30498_4_gram55.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram51_right = true :=
  Tree.checkToFrom_close_eq box30498_4_gram55_run (by decide +kernel)

def box30498_4_gram51 : Tree 12 := .split 3 0xa07270a676a2 5 10 (110505478369942) box30498_4_gram52 box30498_4_gram55
private theorem box30498_4_gram51_checked : box30498_4_gram51.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram49_right = true :=
  Tree.checkToFrom_split_eq box30498_4_gram51_run box30498_4_gram51_left_eq box30498_4_gram51_right_eq box30498_4_gram52_checked box30498_4_gram55_checked

def box30498_4_gram49 : Tree 12 := .split 1 0xb7a5 2 10 (-76570603285807) box30498_4_gram50 box30498_4_gram51
private theorem box30498_4_gram49_checked : box30498_4_gram49.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram48_left = true :=
  Tree.checkToFrom_split_eq box30498_4_gram49_run box30498_4_gram49_left_eq box30498_4_gram49_right_eq box30498_4_gram50_checked box30498_4_gram51_checked

private def box30498_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram48_right.bind (run row30498Orientation.signs 32 0x5041542050a842a640a6a0b460a4b05240515041b4a06450541040ba50a8a0b4b0524051504140ba54b7b497ba7550a2a072b762b052703250a832a7b7a5b2a5a37565a250a2))).map Grid.toRows)
private def box30498_4_gram56_run0 : Option (Grid 12) := box30498_4_gram56_run0Rows.map Grid.ofRows
private theorem box30498_4_gram56_run0_eq : (box30498_4_gram48_right.bind (run row30498Orientation.signs 32 0x5041542050a842a640a6a0b460a4b05240515041b4a06450541040ba50a8a0b4b0524051504140ba54b7b497ba7550a2a072b762b052703250a832a7b7a5b2a5a37565a250a2)) = box30498_4_gram56_run0 := by decide +kernel

private def box30498_4_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram56_run0.bind (run row30498Orientation.signs 3 0x5041542050a8))).map Grid.toRows)
private def box30498_4_gram56_run32 : Option (Grid 12) := box30498_4_gram56_run32Rows.map Grid.ofRows
private theorem box30498_4_gram56_run32_eq : (box30498_4_gram56_run0.bind (run row30498Orientation.signs 3 0x5041542050a8)) = box30498_4_gram56_run32 := by decide +kernel

private theorem box30498_4_gram56_run : box30498_4_gram48_right.bind (run row30498Orientation.signs 35 0x5041542050a842a640a6a0b460a4b05240515041b4a06450541040ba50a8a0b4b0524051504140ba54b7b497ba7550a2a072b762b052703250a832a7b7a5b2a5a37565a250a2) = box30498_4_gram56_run32 :=
  run_from_eq row30498Orientation.signs 32 3 0x5041542050a842a640a6a0b460a4b05240515041b4a06450541040ba50a8a0b4b0524051504140ba54b7b497ba7550a2a072b762b052703250a832a7b7a5b2a5a37565a250a2 box30498_4_gram56_run0_eq (box30498_4_gram56_run32_eq)

def box30498_4_gram56 : Tree 12 := .close 35 0x5041542050a842a640a6a0b460a4b05240515041b4a06450541040ba50a8a0b4b0524051504140ba54b7b497ba7550a2a072b762b052703250a832a7b7a5b2a5a37565a250a2
private theorem box30498_4_gram56_checked : box30498_4_gram56.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram48_right = true :=
  Tree.checkToFrom_close_eq box30498_4_gram56_run (by decide +kernel)

def box30498_4_gram48 : Tree 12 := .split 5 0xa072876270a676a2a072 5 10 (120006195806457) box30498_4_gram49 box30498_4_gram56
private theorem box30498_4_gram48_checked : box30498_4_gram48.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram46_right = true :=
  Tree.checkToFrom_split_eq box30498_4_gram48_run box30498_4_gram48_left_eq box30498_4_gram48_right_eq box30498_4_gram49_checked box30498_4_gram56_checked

def box30498_4_gram46 : Tree 12 := .split 0 0x0 2 10 (-88303735957386) box30498_4_gram47 box30498_4_gram48
private theorem box30498_4_gram46_checked : box30498_4_gram46.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram45_left = true :=
  Tree.checkToFrom_split_eq box30498_4_gram46_run box30498_4_gram46_left_eq box30498_4_gram46_right_eq box30498_4_gram47_checked box30498_4_gram48_checked

private def box30498_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram45_right.bind (run row30498Orientation.signs 1 0xb2a5))).map Grid.toRows)
private def box30498_4_gram57_run0 : Option (Grid 12) := box30498_4_gram57_run0Rows.map Grid.ofRows
private theorem box30498_4_gram57_run0_eq : (box30498_4_gram45_right.bind (run row30498Orientation.signs 1 0xb2a5)) = box30498_4_gram57_run0 := by decide +kernel

private theorem box30498_4_gram57_run : box30498_4_gram45_right.bind (run row30498Orientation.signs 1 0xb2a5) = box30498_4_gram57_run0 :=
  box30498_4_gram57_run0_eq

def box30498_4_gram57 : Tree 12 := .close 1 0xb2a5
private theorem box30498_4_gram57_checked : box30498_4_gram57.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram45_right = true :=
  Tree.checkToFrom_close_eq box30498_4_gram57_run (by decide +kernel)

def box30498_4_gram45 : Tree 12 := .split 1 0xa082 5 10 (139007630679486) box30498_4_gram46 box30498_4_gram57
private theorem box30498_4_gram45_checked : box30498_4_gram45.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram44_left = true :=
  Tree.checkToFrom_split_eq box30498_4_gram45_run box30498_4_gram45_left_eq box30498_4_gram45_right_eq box30498_4_gram46_checked box30498_4_gram57_checked

private def box30498_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram44_right.bind (run row30498Orientation.signs 15 0xa27676a2a27676a2a27676a270a6a27676a2a082876242a7a27676a2a062))).map Grid.toRows)
private def box30498_4_gram58_run0 : Option (Grid 12) := box30498_4_gram58_run0Rows.map Grid.ofRows
private theorem box30498_4_gram58_run0_eq : (box30498_4_gram44_right.bind (run row30498Orientation.signs 15 0xa27676a2a27676a2a27676a270a6a27676a2a082876242a7a27676a2a062)) = box30498_4_gram58_run0 := by decide +kernel

private theorem box30498_4_gram58_run : box30498_4_gram44_right.bind (run row30498Orientation.signs 15 0xa27676a2a27676a2a27676a270a6a27676a2a082876242a7a27676a2a062) = box30498_4_gram58_run0 :=
  box30498_4_gram58_run0_eq

private def box30498_4_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram58_run0 0 0 5 10 (137599160420709) false).map Grid.toRows)
private def box30498_4_gram58_left : Option (Grid 12) := box30498_4_gram58_leftRows.map Grid.ofRows
private theorem box30498_4_gram58_left_eq : splitChild? row30498Orientation.signs box30498_4_gram58_run0 0 0 5 10 (137599160420709) false = box30498_4_gram58_left := by decide +kernel

private def box30498_4_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram58_run0 0 0 5 10 (137599160420709) true).map Grid.toRows)
private def box30498_4_gram58_right : Option (Grid 12) := box30498_4_gram58_rightRows.map Grid.ofRows
private theorem box30498_4_gram58_right_eq : splitChild? row30498Orientation.signs box30498_4_gram58_run0 0 0 5 10 (137599160420709) true = box30498_4_gram58_right := by decide +kernel

private def box30498_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram58_left.bind (run row30498Orientation.signs 14 0xb762b052a276b265807387a276a265a270a2a082a27676a2a27676a2))).map Grid.toRows)
private def box30498_4_gram59_run0 : Option (Grid 12) := box30498_4_gram59_run0Rows.map Grid.ofRows
private theorem box30498_4_gram59_run0_eq : (box30498_4_gram58_left.bind (run row30498Orientation.signs 14 0xb762b052a276b265807387a276a265a270a2a082a27676a2a27676a2)) = box30498_4_gram59_run0 := by decide +kernel

private theorem box30498_4_gram59_run : box30498_4_gram58_left.bind (run row30498Orientation.signs 14 0xb762b052a276b265807387a276a265a270a2a082a27676a2a27676a2) = box30498_4_gram59_run0 :=
  box30498_4_gram59_run0_eq

private def box30498_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram59_run0 0 0 5 10 (119301960677068) false).map Grid.toRows)
private def box30498_4_gram59_left : Option (Grid 12) := box30498_4_gram59_leftRows.map Grid.ofRows
private theorem box30498_4_gram59_left_eq : splitChild? row30498Orientation.signs box30498_4_gram59_run0 0 0 5 10 (119301960677068) false = box30498_4_gram59_left := by decide +kernel

private def box30498_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram59_run0 0 0 5 10 (119301960677068) true).map Grid.toRows)
private def box30498_4_gram59_right : Option (Grid 12) := box30498_4_gram59_rightRows.map Grid.ofRows
private theorem box30498_4_gram59_right_eq : splitChild? row30498Orientation.signs box30498_4_gram59_run0 0 0 5 10 (119301960677068) true = box30498_4_gram59_right := by decide +kernel

private def box30498_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram59_left.bind (run row30498Orientation.signs 25 0x504140ba549750b6b0a4a082ba62b052405195b754b7b49740a66475b765b265807387a265a250a2a08265a7549782a575a2))).map Grid.toRows)
private def box30498_4_gram60_run0 : Option (Grid 12) := box30498_4_gram60_run0Rows.map Grid.ofRows
private theorem box30498_4_gram60_run0_eq : (box30498_4_gram59_left.bind (run row30498Orientation.signs 25 0x504140ba549750b6b0a4a082ba62b052405195b754b7b49740a66475b765b265807387a265a250a2a08265a7549782a575a2)) = box30498_4_gram60_run0 := by decide +kernel

private theorem box30498_4_gram60_run : box30498_4_gram59_left.bind (run row30498Orientation.signs 25 0x504140ba549750b6b0a4a082ba62b052405195b754b7b49740a66475b765b265807387a265a250a2a08265a7549782a575a2) = box30498_4_gram60_run0 :=
  box30498_4_gram60_run0_eq

def box30498_4_gram60 : Tree 12 := .close 25 0x504140ba549750b6b0a4a082ba62b052405195b754b7b49740a66475b765b265807387a265a250a2a08265a7549782a575a2
private theorem box30498_4_gram60_checked : box30498_4_gram60.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram59_left = true :=
  Tree.checkToFrom_close_eq box30498_4_gram60_run (by decide +kernel)

private def box30498_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram59_right.bind (run row30498Orientation.signs 20 0x50415420421040ba50a8b497a0b4ba62b762b0524051504140bab497b7a5b2a554a2b0a250a2ba52))).map Grid.toRows)
private def box30498_4_gram61_run0 : Option (Grid 12) := box30498_4_gram61_run0Rows.map Grid.ofRows
private theorem box30498_4_gram61_run0_eq : (box30498_4_gram59_right.bind (run row30498Orientation.signs 20 0x50415420421040ba50a8b497a0b4ba62b762b0524051504140bab497b7a5b2a554a2b0a250a2ba52)) = box30498_4_gram61_run0 := by decide +kernel

private theorem box30498_4_gram61_run : box30498_4_gram59_right.bind (run row30498Orientation.signs 20 0x50415420421040ba50a8b497a0b4ba62b762b0524051504140bab497b7a5b2a554a2b0a250a2ba52) = box30498_4_gram61_run0 :=
  box30498_4_gram61_run0_eq

def box30498_4_gram61 : Tree 12 := .close 20 0x50415420421040ba50a8b497a0b4ba62b762b0524051504140bab497b7a5b2a554a2b0a250a2ba52
private theorem box30498_4_gram61_checked : box30498_4_gram61.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram59_right = true :=
  Tree.checkToFrom_close_eq box30498_4_gram61_run (by decide +kernel)

def box30498_4_gram59 : Tree 12 := .split 14 0xb762b052a276b265807387a276a265a270a2a082a27676a2a27676a2 5 10 (119301960677068) box30498_4_gram60 box30498_4_gram61
private theorem box30498_4_gram59_checked : box30498_4_gram59.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram58_left = true :=
  Tree.checkToFrom_split_eq box30498_4_gram59_run box30498_4_gram59_left_eq box30498_4_gram59_right_eq box30498_4_gram60_checked box30498_4_gram61_checked

private def box30498_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram58_right.bind (run row30498Orientation.signs 1 0xba52))).map Grid.toRows)
private def box30498_4_gram62_run0 : Option (Grid 12) := box30498_4_gram62_run0Rows.map Grid.ofRows
private theorem box30498_4_gram62_run0_eq : (box30498_4_gram58_right.bind (run row30498Orientation.signs 1 0xba52)) = box30498_4_gram62_run0 := by decide +kernel

private theorem box30498_4_gram62_run : box30498_4_gram58_right.bind (run row30498Orientation.signs 1 0xba52) = box30498_4_gram62_run0 :=
  box30498_4_gram62_run0_eq

def box30498_4_gram62 : Tree 12 := .close 1 0xba52
private theorem box30498_4_gram62_checked : box30498_4_gram62.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram58_right = true :=
  Tree.checkToFrom_close_eq box30498_4_gram62_run (by decide +kernel)

def box30498_4_gram58 : Tree 12 := .split 15 0xa27676a2a27676a2a27676a270a6a27676a2a082876242a7a27676a2a062 5 10 (137599160420709) box30498_4_gram59 box30498_4_gram62
private theorem box30498_4_gram58_checked : box30498_4_gram58.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram44_right = true :=
  Tree.checkToFrom_split_eq box30498_4_gram58_run box30498_4_gram58_left_eq box30498_4_gram58_right_eq box30498_4_gram59_checked box30498_4_gram62_checked

def box30498_4_gram44 : Tree 12 := .split 0 0x0 2 10 (-64837470614227) box30498_4_gram45 box30498_4_gram58
theorem box30498_4_gram44_checked : box30498_4_gram44.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box30498_4_gram44_run box30498_4_gram44_left_eq box30498_4_gram44_right_eq box30498_4_gram45_checked box30498_4_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
