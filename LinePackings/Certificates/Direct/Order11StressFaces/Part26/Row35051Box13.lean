module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35051 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35051_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35051Pattern row35051Cuts (199805979788291, 200235844854287)))).map Grid.toRows)
private def box35051_13_start : Option (Grid 11) := box35051_13_startRows.map Grid.ofRows
private theorem box35051_13_start_eq : (some (angleStart row35051Pattern row35051Cuts (199805979788291, 200235844854287))) = box35051_13_start := by decide +kernel

private def box35051_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_start.bind (run row35051Orientation.signs 8 0x21303210213032102130321021303210a3989184))).map Grid.toRows)
private def box35051_13_gram0_run0 : Option (Grid 11) := box35051_13_gram0_run0Rows.map Grid.ofRows
private theorem box35051_13_gram0_run0_eq : (box35051_13_start.bind (run row35051Orientation.signs 8 0x21303210213032102130321021303210a3989184)) = box35051_13_gram0_run0 := by decide +kernel

private def box35051_13_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram0_run0.bind (run row35051Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box35051_13_gram0_run8 : Option (Grid 11) := box35051_13_gram0_run8Rows.map Grid.ofRows
private theorem box35051_13_gram0_run8_eq : (box35051_13_gram0_run0.bind (run row35051Orientation.signs 2 0x21303210)) = box35051_13_gram0_run8 := by decide +kernel

private theorem box35051_13_gram0_run : box35051_13_start.bind (run row35051Orientation.signs 10 0x21303210213032102130321021303210a3989184) = box35051_13_gram0_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x21303210213032102130321021303210a3989184 box35051_13_gram0_run0_eq (box35051_13_gram0_run8_eq)

private def box35051_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram0_run8 0 0 5 9 (-101213395657589) false).map Grid.toRows)
private def box35051_13_gram0_left : Option (Grid 11) := box35051_13_gram0_leftRows.map Grid.ofRows
private theorem box35051_13_gram0_left_eq : splitChild? row35051Orientation.signs box35051_13_gram0_run8 0 0 5 9 (-101213395657589) false = box35051_13_gram0_left := by decide +kernel

private def box35051_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram0_run8 0 0 5 9 (-101213395657589) true).map Grid.toRows)
private def box35051_13_gram0_right : Option (Grid 11) := box35051_13_gram0_rightRows.map Grid.ofRows
private theorem box35051_13_gram0_right_eq : splitChild? row35051Orientation.signs box35051_13_gram0_run8 0 0 5 9 (-101213395657589) true = box35051_13_gram0_right := by decide +kernel

private def box35051_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram0_left.bind (run row35051Orientation.signs 1 0x5296))).map Grid.toRows)
private def box35051_13_gram1_run0 : Option (Grid 11) := box35051_13_gram1_run0Rows.map Grid.ofRows
private theorem box35051_13_gram1_run0_eq : (box35051_13_gram0_left.bind (run row35051Orientation.signs 1 0x5296)) = box35051_13_gram1_run0 := by decide +kernel

private theorem box35051_13_gram1_run : box35051_13_gram0_left.bind (run row35051Orientation.signs 1 0x5296) = box35051_13_gram1_run0 :=
  box35051_13_gram1_run0_eq

private def box35051_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram1_run0 0 0 1 9 (92809279765513) false).map Grid.toRows)
private def box35051_13_gram1_left : Option (Grid 11) := box35051_13_gram1_leftRows.map Grid.ofRows
private theorem box35051_13_gram1_left_eq : splitChild? row35051Orientation.signs box35051_13_gram1_run0 0 0 1 9 (92809279765513) false = box35051_13_gram1_left := by decide +kernel

private def box35051_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram1_run0 0 0 1 9 (92809279765513) true).map Grid.toRows)
private def box35051_13_gram1_right : Option (Grid 11) := box35051_13_gram1_rightRows.map Grid.ofRows
private theorem box35051_13_gram1_right_eq : splitChild? row35051Orientation.signs box35051_13_gram1_run0 0 0 1 9 (92809279765513) true = box35051_13_gram1_right := by decide +kernel

private theorem box35051_13_gram2_run : box35051_13_gram1_left.bind (run row35051Orientation.signs 0 0x0) = box35051_13_gram1_left :=
  run_from_zero row35051Orientation.signs 0 box35051_13_gram1_left

private def box35051_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram1_left 0 0 5 9 (-150613755416434) false).map Grid.toRows)
private def box35051_13_gram2_left : Option (Grid 11) := box35051_13_gram2_leftRows.map Grid.ofRows
private theorem box35051_13_gram2_left_eq : splitChild? row35051Orientation.signs box35051_13_gram1_left 0 0 5 9 (-150613755416434) false = box35051_13_gram2_left := by decide +kernel

private def box35051_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram1_left 0 0 5 9 (-150613755416434) true).map Grid.toRows)
private def box35051_13_gram2_right : Option (Grid 11) := box35051_13_gram2_rightRows.map Grid.ofRows
private theorem box35051_13_gram2_right_eq : splitChild? row35051Orientation.signs box35051_13_gram1_left 0 0 5 9 (-150613755416434) true = box35051_13_gram2_right := by decide +kernel

private def box35051_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram2_left.bind (run row35051Orientation.signs 1 0xa953))).map Grid.toRows)
private def box35051_13_gram3_run0 : Option (Grid 11) := box35051_13_gram3_run0Rows.map Grid.ofRows
private theorem box35051_13_gram3_run0_eq : (box35051_13_gram2_left.bind (run row35051Orientation.signs 1 0xa953)) = box35051_13_gram3_run0 := by decide +kernel

private theorem box35051_13_gram3_run : box35051_13_gram2_left.bind (run row35051Orientation.signs 1 0xa953) = box35051_13_gram3_run0 :=
  box35051_13_gram3_run0_eq

private def box35051_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram3_run0 0 0 1 9 (63745513156635) false).map Grid.toRows)
private def box35051_13_gram3_left : Option (Grid 11) := box35051_13_gram3_leftRows.map Grid.ofRows
private theorem box35051_13_gram3_left_eq : splitChild? row35051Orientation.signs box35051_13_gram3_run0 0 0 1 9 (63745513156635) false = box35051_13_gram3_left := by decide +kernel

private def box35051_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram3_run0 0 0 1 9 (63745513156635) true).map Grid.toRows)
private def box35051_13_gram3_right : Option (Grid 11) := box35051_13_gram3_rightRows.map Grid.ofRows
private theorem box35051_13_gram3_right_eq : splitChild? row35051Orientation.signs box35051_13_gram3_run0 0 0 1 9 (63745513156635) true = box35051_13_gram3_right := by decide +kernel

private def box35051_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram3_left.bind (run row35051Orientation.signs 7 0x91848491a19885948193a983a398))).map Grid.toRows)
private def box35051_13_gram4_run0 : Option (Grid 11) := box35051_13_gram4_run0Rows.map Grid.ofRows
private theorem box35051_13_gram4_run0_eq : (box35051_13_gram3_left.bind (run row35051Orientation.signs 7 0x91848491a19885948193a983a398)) = box35051_13_gram4_run0 := by decide +kernel

private theorem box35051_13_gram4_run : box35051_13_gram3_left.bind (run row35051Orientation.signs 7 0x91848491a19885948193a983a398) = box35051_13_gram4_run0 :=
  box35051_13_gram4_run0_eq

private def box35051_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram4_run0 0 0 5 9 (-170788729232997) false).map Grid.toRows)
private def box35051_13_gram4_left : Option (Grid 11) := box35051_13_gram4_leftRows.map Grid.ofRows
private theorem box35051_13_gram4_left_eq : splitChild? row35051Orientation.signs box35051_13_gram4_run0 0 0 5 9 (-170788729232997) false = box35051_13_gram4_left := by decide +kernel

private def box35051_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram4_run0 0 0 5 9 (-170788729232997) true).map Grid.toRows)
private def box35051_13_gram4_right : Option (Grid 11) := box35051_13_gram4_rightRows.map Grid.ofRows
private theorem box35051_13_gram4_right_eq : splitChild? row35051Orientation.signs box35051_13_gram4_run0 0 0 5 9 (-170788729232997) true = box35051_13_gram4_right := by decide +kernel

private def box35051_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram4_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_13_gram5_run0 : Option (Grid 11) := box35051_13_gram5_run0Rows.map Grid.ofRows
private theorem box35051_13_gram5_run0_eq : (box35051_13_gram4_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_13_gram5_run0 := by decide +kernel

private theorem box35051_13_gram5_run : box35051_13_gram4_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_13_gram5_run0 :=
  box35051_13_gram5_run0_eq

def box35051_13_gram5 : Tree 11 := .close 1 0x9051
private theorem box35051_13_gram5_checked : box35051_13_gram5.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram5_run (by decide +kernel)

private def box35051_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram4_right.bind (run row35051Orientation.signs 3 0xa69586956195))).map Grid.toRows)
private def box35051_13_gram6_run0 : Option (Grid 11) := box35051_13_gram6_run0Rows.map Grid.ofRows
private theorem box35051_13_gram6_run0_eq : (box35051_13_gram4_right.bind (run row35051Orientation.signs 3 0xa69586956195)) = box35051_13_gram6_run0 := by decide +kernel

private theorem box35051_13_gram6_run : box35051_13_gram4_right.bind (run row35051Orientation.signs 3 0xa69586956195) = box35051_13_gram6_run0 :=
  box35051_13_gram6_run0_eq

private def box35051_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram6_run0 0 0 1 9 (50743157523268) false).map Grid.toRows)
private def box35051_13_gram6_left : Option (Grid 11) := box35051_13_gram6_leftRows.map Grid.ofRows
private theorem box35051_13_gram6_left_eq : splitChild? row35051Orientation.signs box35051_13_gram6_run0 0 0 1 9 (50743157523268) false = box35051_13_gram6_left := by decide +kernel

private def box35051_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram6_run0 0 0 1 9 (50743157523268) true).map Grid.toRows)
private def box35051_13_gram6_right : Option (Grid 11) := box35051_13_gram6_rightRows.map Grid.ofRows
private theorem box35051_13_gram6_right_eq : splitChild? row35051Orientation.signs box35051_13_gram6_run0 0 0 1 9 (50743157523268) true = box35051_13_gram6_right := by decide +kernel

private def box35051_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram6_left.bind (run row35051Orientation.signs 8 0x3240321042a7a263a65340312190a4809280428032808240321042a7a386a083a263a6538691809182619031a480428032802180a098a386a69561958193a083914386914391809182614031a98021808230619581949184849381938093a083914386914391a09180919041))).map Grid.toRows)
private def box35051_13_gram7_run0 : Option (Grid 11) := box35051_13_gram7_run0Rows.map Grid.ofRows
private theorem box35051_13_gram7_run0_eq : (box35051_13_gram6_left.bind (run row35051Orientation.signs 8 0x3240321042a7a263a65340312190a4809280428032808240321042a7a386a083a263a6538691809182619031a480428032802180a098a386a69561958193a083914386914391809182614031a98021808230619581949184849381938093a083914386914391a09180919041)) = box35051_13_gram7_run0 := by decide +kernel

private def box35051_13_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram7_run0.bind (run row35051Orientation.signs 8 0x3240321042a7a263a65340312190a4809280428032808240321042a7a386a083a263a6538691809182619031a480428032802180a098a386a69561958193a083914386914391809182614031a9802180823061958194918484938193))).map Grid.toRows)
private def box35051_13_gram7_run8 : Option (Grid 11) := box35051_13_gram7_run8Rows.map Grid.ofRows
private theorem box35051_13_gram7_run8_eq : (box35051_13_gram7_run0.bind (run row35051Orientation.signs 8 0x3240321042a7a263a65340312190a4809280428032808240321042a7a386a083a263a6538691809182619031a480428032802180a098a386a69561958193a083914386914391809182614031a9802180823061958194918484938193)) = box35051_13_gram7_run8 := by decide +kernel

private def box35051_13_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram7_run8.bind (run row35051Orientation.signs 8 0x3240321042a7a263a65340312190a4809280428032808240321042a7a386a083a263a6538691809182619031a480428032802180a098a386a69561958193a083914386914391809182614031))).map Grid.toRows)
private def box35051_13_gram7_run16 : Option (Grid 11) := box35051_13_gram7_run16Rows.map Grid.ofRows
private theorem box35051_13_gram7_run16_eq : (box35051_13_gram7_run8.bind (run row35051Orientation.signs 8 0x3240321042a7a263a65340312190a4809280428032808240321042a7a386a083a263a6538691809182619031a480428032802180a098a386a69561958193a083914386914391809182614031)) = box35051_13_gram7_run16 := by decide +kernel

private def box35051_13_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram7_run16.bind (run row35051Orientation.signs 8 0x3240321042a7a263a65340312190a4809280428032808240321042a7a386a083a263a6538691809182619031a480428032802180a098a386a6956195))).map Grid.toRows)
private def box35051_13_gram7_run24 : Option (Grid 11) := box35051_13_gram7_run24Rows.map Grid.ofRows
private theorem box35051_13_gram7_run24_eq : (box35051_13_gram7_run16.bind (run row35051Orientation.signs 8 0x3240321042a7a263a65340312190a4809280428032808240321042a7a386a083a263a6538691809182619031a480428032802180a098a386a6956195)) = box35051_13_gram7_run24 := by decide +kernel

private def box35051_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram7_run24.bind (run row35051Orientation.signs 8 0x3240321042a7a263a65340312190a4809280428032808240321042a7a386a083a263a6538691809182619031))).map Grid.toRows)
private def box35051_13_gram7_run32 : Option (Grid 11) := box35051_13_gram7_run32Rows.map Grid.ofRows
private theorem box35051_13_gram7_run32_eq : (box35051_13_gram7_run24.bind (run row35051Orientation.signs 8 0x3240321042a7a263a65340312190a4809280428032808240321042a7a386a083a263a6538691809182619031)) = box35051_13_gram7_run32 := by decide +kernel

private def box35051_13_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram7_run32.bind (run row35051Orientation.signs 8 0x3240321042a7a263a65340312190a4809280428032808240321042a7))).map Grid.toRows)
private def box35051_13_gram7_run40 : Option (Grid 11) := box35051_13_gram7_run40Rows.map Grid.ofRows
private theorem box35051_13_gram7_run40_eq : (box35051_13_gram7_run32.bind (run row35051Orientation.signs 8 0x3240321042a7a263a65340312190a4809280428032808240321042a7)) = box35051_13_gram7_run40 := by decide +kernel

private def box35051_13_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram7_run40.bind (run row35051Orientation.signs 6 0x3240321042a7a263a6534031))).map Grid.toRows)
private def box35051_13_gram7_run48 : Option (Grid 11) := box35051_13_gram7_run48Rows.map Grid.ofRows
private theorem box35051_13_gram7_run48_eq : (box35051_13_gram7_run40.bind (run row35051Orientation.signs 6 0x3240321042a7a263a6534031)) = box35051_13_gram7_run48 := by decide +kernel

private theorem box35051_13_gram7_run : box35051_13_gram6_left.bind (run row35051Orientation.signs 54 0x3240321042a7a263a65340312190a4809280428032808240321042a7a386a083a263a6538691809182619031a480428032802180a098a386a69561958193a083914386914391809182614031a98021808230619581949184849381938093a083914386914391a09180919041) = box35051_13_gram7_run48 :=
  run_from_eq row35051Orientation.signs 8 46 0x3240321042a7a263a65340312190a4809280428032808240321042a7a386a083a263a6538691809182619031a480428032802180a098a386a69561958193a083914386914391809182614031a98021808230619581949184849381938093a083914386914391a09180919041 box35051_13_gram7_run0_eq (run_from_eq row35051Orientation.signs 8 38 0x3240321042a7a263a65340312190a4809280428032808240321042a7a386a083a263a6538691809182619031a480428032802180a098a386a69561958193a083914386914391809182614031a9802180823061958194918484938193 box35051_13_gram7_run8_eq (run_from_eq row35051Orientation.signs 8 30 0x3240321042a7a263a65340312190a4809280428032808240321042a7a386a083a263a6538691809182619031a480428032802180a098a386a69561958193a083914386914391809182614031 box35051_13_gram7_run16_eq (run_from_eq row35051Orientation.signs 8 22 0x3240321042a7a263a65340312190a4809280428032808240321042a7a386a083a263a6538691809182619031a480428032802180a098a386a6956195 box35051_13_gram7_run24_eq (run_from_eq row35051Orientation.signs 8 14 0x3240321042a7a263a65340312190a4809280428032808240321042a7a386a083a263a6538691809182619031 box35051_13_gram7_run32_eq (run_from_eq row35051Orientation.signs 8 6 0x3240321042a7a263a65340312190a4809280428032808240321042a7 box35051_13_gram7_run40_eq (box35051_13_gram7_run48_eq))))))

def box35051_13_gram7 : Tree 11 := .close 54 0x3240321042a7a263a65340312190a4809280428032808240321042a7a386a083a263a6538691809182619031a480428032802180a098a386a69561958193a083914386914391809182614031a98021808230619581949184849381938093a083914386914391a09180919041
private theorem box35051_13_gram7_checked : box35051_13_gram7.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram7_run (by decide +kernel)

private def box35051_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram6_right.bind (run row35051Orientation.signs 8 0x40a5a074a4537092a4729742a2904290924042a7a386a983a263a65392818240321042a7a263a45321903210a386a65392818261a0512180a386a653826142802180a386a186869180918261403182308695619585948193a08354914391809150919031))).map Grid.toRows)
private def box35051_13_gram8_run0 : Option (Grid 11) := box35051_13_gram8_run0Rows.map Grid.ofRows
private theorem box35051_13_gram8_run0_eq : (box35051_13_gram6_right.bind (run row35051Orientation.signs 8 0x40a5a074a4537092a4729742a2904290924042a7a386a983a263a65392818240321042a7a263a45321903210a386a65392818261a0512180a386a653826142802180a386a186869180918261403182308695619585948193a08354914391809150919031)) = box35051_13_gram8_run0 := by decide +kernel

private def box35051_13_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram8_run0.bind (run row35051Orientation.signs 8 0x40a5a074a4537092a4729742a2904290924042a7a386a983a263a65392818240321042a7a263a45321903210a386a65392818261a0512180a386a653826142802180a386a1868691809182614031823086956195))).map Grid.toRows)
private def box35051_13_gram8_run8 : Option (Grid 11) := box35051_13_gram8_run8Rows.map Grid.ofRows
private theorem box35051_13_gram8_run8_eq : (box35051_13_gram8_run0.bind (run row35051Orientation.signs 8 0x40a5a074a4537092a4729742a2904290924042a7a386a983a263a65392818240321042a7a263a45321903210a386a65392818261a0512180a386a653826142802180a386a1868691809182614031823086956195)) = box35051_13_gram8_run8 := by decide +kernel

private def box35051_13_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram8_run8.bind (run row35051Orientation.signs 8 0x40a5a074a4537092a4729742a2904290924042a7a386a983a263a65392818240321042a7a263a45321903210a386a65392818261a0512180a386a653826142802180a386))).map Grid.toRows)
private def box35051_13_gram8_run16 : Option (Grid 11) := box35051_13_gram8_run16Rows.map Grid.ofRows
private theorem box35051_13_gram8_run16_eq : (box35051_13_gram8_run8.bind (run row35051Orientation.signs 8 0x40a5a074a4537092a4729742a2904290924042a7a386a983a263a65392818240321042a7a263a45321903210a386a65392818261a0512180a386a653826142802180a386)) = box35051_13_gram8_run16 := by decide +kernel

private def box35051_13_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram8_run16.bind (run row35051Orientation.signs 8 0x40a5a074a4537092a4729742a2904290924042a7a386a983a263a65392818240321042a7a263a45321903210a386a65392818261))).map Grid.toRows)
private def box35051_13_gram8_run24 : Option (Grid 11) := box35051_13_gram8_run24Rows.map Grid.ofRows
private theorem box35051_13_gram8_run24_eq : (box35051_13_gram8_run16.bind (run row35051Orientation.signs 8 0x40a5a074a4537092a4729742a2904290924042a7a386a983a263a65392818240321042a7a263a45321903210a386a65392818261)) = box35051_13_gram8_run24 := by decide +kernel

private def box35051_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram8_run24.bind (run row35051Orientation.signs 8 0x40a5a074a4537092a4729742a2904290924042a7a386a983a263a65392818240321042a7))).map Grid.toRows)
private def box35051_13_gram8_run32 : Option (Grid 11) := box35051_13_gram8_run32Rows.map Grid.ofRows
private theorem box35051_13_gram8_run32_eq : (box35051_13_gram8_run24.bind (run row35051Orientation.signs 8 0x40a5a074a4537092a4729742a2904290924042a7a386a983a263a65392818240321042a7)) = box35051_13_gram8_run32 := by decide +kernel

private def box35051_13_gram8_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram8_run32.bind (run row35051Orientation.signs 8 0x40a5a074a4537092a4729742a2904290924042a7))).map Grid.toRows)
private def box35051_13_gram8_run40 : Option (Grid 11) := box35051_13_gram8_run40Rows.map Grid.ofRows
private theorem box35051_13_gram8_run40_eq : (box35051_13_gram8_run32.bind (run row35051Orientation.signs 8 0x40a5a074a4537092a4729742a2904290924042a7)) = box35051_13_gram8_run40 := by decide +kernel

private def box35051_13_gram8_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram8_run40.bind (run row35051Orientation.signs 2 0x40a5a074))).map Grid.toRows)
private def box35051_13_gram8_run48 : Option (Grid 11) := box35051_13_gram8_run48Rows.map Grid.ofRows
private theorem box35051_13_gram8_run48_eq : (box35051_13_gram8_run40.bind (run row35051Orientation.signs 2 0x40a5a074)) = box35051_13_gram8_run48 := by decide +kernel

private theorem box35051_13_gram8_run : box35051_13_gram6_right.bind (run row35051Orientation.signs 50 0x40a5a074a4537092a4729742a2904290924042a7a386a983a263a65392818240321042a7a263a45321903210a386a65392818261a0512180a386a653826142802180a386a186869180918261403182308695619585948193a08354914391809150919031) = box35051_13_gram8_run48 :=
  run_from_eq row35051Orientation.signs 8 42 0x40a5a074a4537092a4729742a2904290924042a7a386a983a263a65392818240321042a7a263a45321903210a386a65392818261a0512180a386a653826142802180a386a186869180918261403182308695619585948193a08354914391809150919031 box35051_13_gram8_run0_eq (run_from_eq row35051Orientation.signs 8 34 0x40a5a074a4537092a4729742a2904290924042a7a386a983a263a65392818240321042a7a263a45321903210a386a65392818261a0512180a386a653826142802180a386a1868691809182614031823086956195 box35051_13_gram8_run8_eq (run_from_eq row35051Orientation.signs 8 26 0x40a5a074a4537092a4729742a2904290924042a7a386a983a263a65392818240321042a7a263a45321903210a386a65392818261a0512180a386a653826142802180a386 box35051_13_gram8_run16_eq (run_from_eq row35051Orientation.signs 8 18 0x40a5a074a4537092a4729742a2904290924042a7a386a983a263a65392818240321042a7a263a45321903210a386a65392818261 box35051_13_gram8_run24_eq (run_from_eq row35051Orientation.signs 8 10 0x40a5a074a4537092a4729742a2904290924042a7a386a983a263a65392818240321042a7 box35051_13_gram8_run32_eq (run_from_eq row35051Orientation.signs 8 2 0x40a5a074a4537092a4729742a2904290924042a7 box35051_13_gram8_run40_eq (box35051_13_gram8_run48_eq))))))

def box35051_13_gram8 : Tree 11 := .close 50 0x40a5a074a4537092a4729742a2904290924042a7a386a983a263a65392818240321042a7a263a45321903210a386a65392818261a0512180a386a653826142802180a386a186869180918261403182308695619585948193a08354914391809150919031
private theorem box35051_13_gram8_checked : box35051_13_gram8.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram8_run (by decide +kernel)

def box35051_13_gram6 : Tree 11 := .split 3 0xa69586956195 1 9 (50743157523268) box35051_13_gram7 box35051_13_gram8
private theorem box35051_13_gram6_checked : box35051_13_gram6.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram6_run box35051_13_gram6_left_eq box35051_13_gram6_right_eq box35051_13_gram7_checked box35051_13_gram8_checked

def box35051_13_gram4 : Tree 11 := .split 7 0x91848491a19885948193a983a398 5 9 (-170788729232997) box35051_13_gram5 box35051_13_gram6
private theorem box35051_13_gram4_checked : box35051_13_gram4.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram4_run box35051_13_gram4_left_eq box35051_13_gram4_right_eq box35051_13_gram5_checked box35051_13_gram6_checked

private def box35051_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram3_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_13_gram9_run0 : Option (Grid 11) := box35051_13_gram9_run0Rows.map Grid.ofRows
private theorem box35051_13_gram9_run0_eq : (box35051_13_gram3_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_13_gram9_run0 := by decide +kernel

private theorem box35051_13_gram9_run : box35051_13_gram3_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_13_gram9_run0 :=
  box35051_13_gram9_run0_eq

def box35051_13_gram9 : Tree 11 := .close 1 0x9051
private theorem box35051_13_gram9_checked : box35051_13_gram9.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram9_run (by decide +kernel)

def box35051_13_gram3 : Tree 11 := .split 1 0xa953 1 9 (63745513156635) box35051_13_gram4 box35051_13_gram9
private theorem box35051_13_gram3_checked : box35051_13_gram3.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram3_run box35051_13_gram3_left_eq box35051_13_gram3_right_eq box35051_13_gram4_checked box35051_13_gram9_checked

private theorem box35051_13_gram10_run : box35051_13_gram2_right.bind (run row35051Orientation.signs 0 0x0) = box35051_13_gram2_right :=
  run_from_zero row35051Orientation.signs 0 box35051_13_gram2_right

private def box35051_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram2_right 0 0 1 9 (63745513156635) false).map Grid.toRows)
private def box35051_13_gram10_left : Option (Grid 11) := box35051_13_gram10_leftRows.map Grid.ofRows
private theorem box35051_13_gram10_left_eq : splitChild? row35051Orientation.signs box35051_13_gram2_right 0 0 1 9 (63745513156635) false = box35051_13_gram10_left := by decide +kernel

private def box35051_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram2_right 0 0 1 9 (63745513156635) true).map Grid.toRows)
private def box35051_13_gram10_right : Option (Grid 11) := box35051_13_gram10_rightRows.map Grid.ofRows
private theorem box35051_13_gram10_right_eq : splitChild? row35051Orientation.signs box35051_13_gram2_right 0 0 1 9 (63745513156635) true = box35051_13_gram10_right := by decide +kernel

private def box35051_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram10_left.bind (run row35051Orientation.signs 8 0x804140318193a08391848493439180919041))).map Grid.toRows)
private def box35051_13_gram11_run0 : Option (Grid 11) := box35051_13_gram11_run0Rows.map Grid.ofRows
private theorem box35051_13_gram11_run0_eq : (box35051_13_gram10_left.bind (run row35051Orientation.signs 8 0x804140318193a08391848493439180919041)) = box35051_13_gram11_run0 := by decide +kernel

private def box35051_13_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram11_run0.bind (run row35051Orientation.signs 1 0x8041))).map Grid.toRows)
private def box35051_13_gram11_run8 : Option (Grid 11) := box35051_13_gram11_run8Rows.map Grid.ofRows
private theorem box35051_13_gram11_run8_eq : (box35051_13_gram11_run0.bind (run row35051Orientation.signs 1 0x8041)) = box35051_13_gram11_run8 := by decide +kernel

private theorem box35051_13_gram11_run : box35051_13_gram10_left.bind (run row35051Orientation.signs 9 0x804140318193a08391848493439180919041) = box35051_13_gram11_run8 :=
  run_from_eq row35051Orientation.signs 8 1 0x804140318193a08391848493439180919041 box35051_13_gram11_run0_eq (box35051_13_gram11_run8_eq)

private def box35051_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram11_run8 0 0 5 9 (-125913575537012) false).map Grid.toRows)
private def box35051_13_gram11_left : Option (Grid 11) := box35051_13_gram11_leftRows.map Grid.ofRows
private theorem box35051_13_gram11_left_eq : splitChild? row35051Orientation.signs box35051_13_gram11_run8 0 0 5 9 (-125913575537012) false = box35051_13_gram11_left := by decide +kernel

private def box35051_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram11_run8 0 0 5 9 (-125913575537012) true).map Grid.toRows)
private def box35051_13_gram11_right : Option (Grid 11) := box35051_13_gram11_rightRows.map Grid.ofRows
private theorem box35051_13_gram11_right_eq : splitChild? row35051Orientation.signs box35051_13_gram11_run8 0 0 5 9 (-125913575537012) true = box35051_13_gram11_right := by decide +kernel

private theorem box35051_13_gram12_run : box35051_13_gram11_left.bind (run row35051Orientation.signs 0 0x0) = box35051_13_gram11_left :=
  run_from_zero row35051Orientation.signs 0 box35051_13_gram11_left

private def box35051_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram11_left 0 0 1 9 (50743157523268) false).map Grid.toRows)
private def box35051_13_gram12_left : Option (Grid 11) := box35051_13_gram12_leftRows.map Grid.ofRows
private theorem box35051_13_gram12_left_eq : splitChild? row35051Orientation.signs box35051_13_gram11_left 0 0 1 9 (50743157523268) false = box35051_13_gram12_left := by decide +kernel

private def box35051_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram11_left 0 0 1 9 (50743157523268) true).map Grid.toRows)
private def box35051_13_gram12_right : Option (Grid 11) := box35051_13_gram12_rightRows.map Grid.ofRows
private theorem box35051_13_gram12_right_eq : splitChild? row35051Orientation.signs box35051_13_gram11_left 0 0 1 9 (50743157523268) true = box35051_13_gram12_right := by decide +kernel

private def box35051_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram12_left.bind (run row35051Orientation.signs 8 0x914343918091a940a0548193a0839143549143918091504190314031a48091435491439180918531403181949184a054849381935093a083914354914391809140919041))).map Grid.toRows)
private def box35051_13_gram13_run0 : Option (Grid 11) := box35051_13_gram13_run0Rows.map Grid.ofRows
private theorem box35051_13_gram13_run0_eq : (box35051_13_gram12_left.bind (run row35051Orientation.signs 8 0x914343918091a940a0548193a0839143549143918091504190314031a48091435491439180918531403181949184a054849381935093a083914354914391809140919041)) = box35051_13_gram13_run0 := by decide +kernel

private def box35051_13_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram13_run0.bind (run row35051Orientation.signs 8 0x914343918091a940a0548193a0839143549143918091504190314031a48091435491439180918531403181949184a05484938193))).map Grid.toRows)
private def box35051_13_gram13_run8 : Option (Grid 11) := box35051_13_gram13_run8Rows.map Grid.ofRows
private theorem box35051_13_gram13_run8_eq : (box35051_13_gram13_run0.bind (run row35051Orientation.signs 8 0x914343918091a940a0548193a0839143549143918091504190314031a48091435491439180918531403181949184a05484938193)) = box35051_13_gram13_run8 := by decide +kernel

private def box35051_13_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram13_run8.bind (run row35051Orientation.signs 8 0x914343918091a940a0548193a0839143549143918091504190314031a480914354914391))).map Grid.toRows)
private def box35051_13_gram13_run16 : Option (Grid 11) := box35051_13_gram13_run16Rows.map Grid.ofRows
private theorem box35051_13_gram13_run16_eq : (box35051_13_gram13_run8.bind (run row35051Orientation.signs 8 0x914343918091a940a0548193a0839143549143918091504190314031a480914354914391)) = box35051_13_gram13_run16 := by decide +kernel

private def box35051_13_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram13_run16.bind (run row35051Orientation.signs 8 0x914343918091a940a0548193a083914354914391))).map Grid.toRows)
private def box35051_13_gram13_run24 : Option (Grid 11) := box35051_13_gram13_run24Rows.map Grid.ofRows
private theorem box35051_13_gram13_run24_eq : (box35051_13_gram13_run16.bind (run row35051Orientation.signs 8 0x914343918091a940a0548193a083914354914391)) = box35051_13_gram13_run24 := by decide +kernel

private def box35051_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram13_run24.bind (run row35051Orientation.signs 2 0x91434391))).map Grid.toRows)
private def box35051_13_gram13_run32 : Option (Grid 11) := box35051_13_gram13_run32Rows.map Grid.ofRows
private theorem box35051_13_gram13_run32_eq : (box35051_13_gram13_run24.bind (run row35051Orientation.signs 2 0x91434391)) = box35051_13_gram13_run32 := by decide +kernel

private theorem box35051_13_gram13_run : box35051_13_gram12_left.bind (run row35051Orientation.signs 34 0x914343918091a940a0548193a0839143549143918091504190314031a48091435491439180918531403181949184a054849381935093a083914354914391809140919041) = box35051_13_gram13_run32 :=
  run_from_eq row35051Orientation.signs 8 26 0x914343918091a940a0548193a0839143549143918091504190314031a48091435491439180918531403181949184a054849381935093a083914354914391809140919041 box35051_13_gram13_run0_eq (run_from_eq row35051Orientation.signs 8 18 0x914343918091a940a0548193a0839143549143918091504190314031a48091435491439180918531403181949184a05484938193 box35051_13_gram13_run8_eq (run_from_eq row35051Orientation.signs 8 10 0x914343918091a940a0548193a0839143549143918091504190314031a480914354914391 box35051_13_gram13_run16_eq (run_from_eq row35051Orientation.signs 8 2 0x914343918091a940a0548193a083914354914391 box35051_13_gram13_run24_eq (box35051_13_gram13_run32_eq))))

private def box35051_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram13_run32 0 0 5 9 (-138263665476723) false).map Grid.toRows)
private def box35051_13_gram13_left : Option (Grid 11) := box35051_13_gram13_leftRows.map Grid.ofRows
private theorem box35051_13_gram13_left_eq : splitChild? row35051Orientation.signs box35051_13_gram13_run32 0 0 5 9 (-138263665476723) false = box35051_13_gram13_left := by decide +kernel

private def box35051_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram13_run32 0 0 5 9 (-138263665476723) true).map Grid.toRows)
private def box35051_13_gram13_right : Option (Grid 11) := box35051_13_gram13_rightRows.map Grid.ofRows
private theorem box35051_13_gram13_right_eq : splitChild? row35051Orientation.signs box35051_13_gram13_run32 0 0 5 9 (-138263665476723) true = box35051_13_gram13_right := by decide +kernel

private def box35051_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram13_left.bind (run row35051Orientation.signs 8 0xa0747092a082974292804280824042a7a2638291a48021803210a386a6958261a9802180a08386918091826190312180823086956195a05481939143549143918091509190314031a480))).map Grid.toRows)
private def box35051_13_gram14_run0 : Option (Grid 11) := box35051_13_gram14_run0Rows.map Grid.ofRows
private theorem box35051_13_gram14_run0_eq : (box35051_13_gram13_left.bind (run row35051Orientation.signs 8 0xa0747092a082974292804280824042a7a2638291a48021803210a386a6958261a9802180a08386918091826190312180823086956195a05481939143549143918091509190314031a480)) = box35051_13_gram14_run0 := by decide +kernel

private def box35051_13_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram14_run0.bind (run row35051Orientation.signs 8 0xa0747092a082974292804280824042a7a2638291a48021803210a386a6958261a9802180a08386918091826190312180823086956195a0548193))).map Grid.toRows)
private def box35051_13_gram14_run8 : Option (Grid 11) := box35051_13_gram14_run8Rows.map Grid.ofRows
private theorem box35051_13_gram14_run8_eq : (box35051_13_gram14_run0.bind (run row35051Orientation.signs 8 0xa0747092a082974292804280824042a7a2638291a48021803210a386a6958261a9802180a08386918091826190312180823086956195a0548193)) = box35051_13_gram14_run8 := by decide +kernel

private def box35051_13_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram14_run8.bind (run row35051Orientation.signs 8 0xa0747092a082974292804280824042a7a2638291a48021803210a386a6958261a9802180a08386918091))).map Grid.toRows)
private def box35051_13_gram14_run16 : Option (Grid 11) := box35051_13_gram14_run16Rows.map Grid.ofRows
private theorem box35051_13_gram14_run16_eq : (box35051_13_gram14_run8.bind (run row35051Orientation.signs 8 0xa0747092a082974292804280824042a7a2638291a48021803210a386a6958261a9802180a08386918091)) = box35051_13_gram14_run16 := by decide +kernel

private def box35051_13_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram14_run16.bind (run row35051Orientation.signs 8 0xa0747092a082974292804280824042a7a2638291a48021803210))).map Grid.toRows)
private def box35051_13_gram14_run24 : Option (Grid 11) := box35051_13_gram14_run24Rows.map Grid.ofRows
private theorem box35051_13_gram14_run24_eq : (box35051_13_gram14_run16.bind (run row35051Orientation.signs 8 0xa0747092a082974292804280824042a7a2638291a48021803210)) = box35051_13_gram14_run24 := by decide +kernel

private def box35051_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram14_run24.bind (run row35051Orientation.signs 5 0xa0747092a08297429280))).map Grid.toRows)
private def box35051_13_gram14_run32 : Option (Grid 11) := box35051_13_gram14_run32Rows.map Grid.ofRows
private theorem box35051_13_gram14_run32_eq : (box35051_13_gram14_run24.bind (run row35051Orientation.signs 5 0xa0747092a08297429280)) = box35051_13_gram14_run32 := by decide +kernel

private theorem box35051_13_gram14_run : box35051_13_gram13_left.bind (run row35051Orientation.signs 37 0xa0747092a082974292804280824042a7a2638291a48021803210a386a6958261a9802180a08386918091826190312180823086956195a05481939143549143918091509190314031a480) = box35051_13_gram14_run32 :=
  run_from_eq row35051Orientation.signs 8 29 0xa0747092a082974292804280824042a7a2638291a48021803210a386a6958261a9802180a08386918091826190312180823086956195a05481939143549143918091509190314031a480 box35051_13_gram14_run0_eq (run_from_eq row35051Orientation.signs 8 21 0xa0747092a082974292804280824042a7a2638291a48021803210a386a6958261a9802180a08386918091826190312180823086956195a0548193 box35051_13_gram14_run8_eq (run_from_eq row35051Orientation.signs 8 13 0xa0747092a082974292804280824042a7a2638291a48021803210a386a6958261a9802180a08386918091 box35051_13_gram14_run16_eq (run_from_eq row35051Orientation.signs 8 5 0xa0747092a082974292804280824042a7a2638291a48021803210 box35051_13_gram14_run24_eq (box35051_13_gram14_run32_eq))))

def box35051_13_gram14 : Tree 11 := .close 37 0xa0747092a082974292804280824042a7a2638291a48021803210a386a6958261a9802180a08386918091826190312180823086956195a05481939143549143918091509190314031a480
private theorem box35051_13_gram14_checked : box35051_13_gram14.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram14_run (by decide +kernel)

private def box35051_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram13_right.bind (run row35051Orientation.signs 8 0xa274a263a653a48042503250a3956395a095a9855263859153915091))).map Grid.toRows)
private def box35051_13_gram15_run0 : Option (Grid 11) := box35051_13_gram15_run0Rows.map Grid.ofRows
private theorem box35051_13_gram15_run0_eq : (box35051_13_gram13_right.bind (run row35051Orientation.signs 8 0xa274a263a653a48042503250a3956395a095a9855263859153915091)) = box35051_13_gram15_run0 := by decide +kernel

private def box35051_13_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram15_run0.bind (run row35051Orientation.signs 6 0xa274a263a653a48042503250))).map Grid.toRows)
private def box35051_13_gram15_run8 : Option (Grid 11) := box35051_13_gram15_run8Rows.map Grid.ofRows
private theorem box35051_13_gram15_run8_eq : (box35051_13_gram15_run0.bind (run row35051Orientation.signs 6 0xa274a263a653a48042503250)) = box35051_13_gram15_run8 := by decide +kernel

private theorem box35051_13_gram15_run : box35051_13_gram13_right.bind (run row35051Orientation.signs 14 0xa274a263a653a48042503250a3956395a095a9855263859153915091) = box35051_13_gram15_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0xa274a263a653a48042503250a3956395a095a9855263859153915091 box35051_13_gram15_run0_eq (box35051_13_gram15_run8_eq)

def box35051_13_gram15 : Tree 11 := .close 14 0xa274a263a653a48042503250a3956395a095a9855263859153915091
private theorem box35051_13_gram15_checked : box35051_13_gram15.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram15_run (by decide +kernel)

def box35051_13_gram13 : Tree 11 := .split 34 0x914343918091a940a0548193a0839143549143918091504190314031a48091435491439180918531403181949184a054849381935093a083914354914391809140919041 5 9 (-138263665476723) box35051_13_gram14 box35051_13_gram15
private theorem box35051_13_gram13_checked : box35051_13_gram13.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram13_run box35051_13_gram13_left_eq box35051_13_gram13_right_eq box35051_13_gram14_checked box35051_13_gram15_checked

private def box35051_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram12_right.bind (run row35051Orientation.signs 2 0x82308193))).map Grid.toRows)
private def box35051_13_gram16_run0 : Option (Grid 11) := box35051_13_gram16_run0Rows.map Grid.ofRows
private theorem box35051_13_gram16_run0_eq : (box35051_13_gram12_right.bind (run row35051Orientation.signs 2 0x82308193)) = box35051_13_gram16_run0 := by decide +kernel

private theorem box35051_13_gram16_run : box35051_13_gram12_right.bind (run row35051Orientation.signs 2 0x82308193) = box35051_13_gram16_run0 :=
  box35051_13_gram16_run0_eq

private def box35051_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram16_run0 0 0 5 9 (-138263665476723) false).map Grid.toRows)
private def box35051_13_gram16_left : Option (Grid 11) := box35051_13_gram16_leftRows.map Grid.ofRows
private theorem box35051_13_gram16_left_eq : splitChild? row35051Orientation.signs box35051_13_gram16_run0 0 0 5 9 (-138263665476723) false = box35051_13_gram16_left := by decide +kernel

private def box35051_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram16_run0 0 0 5 9 (-138263665476723) true).map Grid.toRows)
private def box35051_13_gram16_right : Option (Grid 11) := box35051_13_gram16_rightRows.map Grid.ofRows
private theorem box35051_13_gram16_right_eq : splitChild? row35051Orientation.signs box35051_13_gram16_run0 0 0 5 9 (-138263665476723) true = box35051_13_gram16_right := by decide +kernel

private def box35051_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram16_left.bind (run row35051Orientation.signs 6 0xa983a3868691a69586956195))).map Grid.toRows)
private def box35051_13_gram17_run0 : Option (Grid 11) := box35051_13_gram17_run0Rows.map Grid.ofRows
private theorem box35051_13_gram17_run0_eq : (box35051_13_gram16_left.bind (run row35051Orientation.signs 6 0xa983a3868691a69586956195)) = box35051_13_gram17_run0 := by decide +kernel

private theorem box35051_13_gram17_run : box35051_13_gram16_left.bind (run row35051Orientation.signs 6 0xa983a3868691a69586956195) = box35051_13_gram17_run0 :=
  box35051_13_gram17_run0_eq

private def box35051_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram17_run0 0 0 1 9 (57244335339951) false).map Grid.toRows)
private def box35051_13_gram17_left : Option (Grid 11) := box35051_13_gram17_leftRows.map Grid.ofRows
private theorem box35051_13_gram17_left_eq : splitChild? row35051Orientation.signs box35051_13_gram17_run0 0 0 1 9 (57244335339951) false = box35051_13_gram17_left := by decide +kernel

private def box35051_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram17_run0 0 0 1 9 (57244335339951) true).map Grid.toRows)
private def box35051_13_gram17_right : Option (Grid 11) := box35051_13_gram17_rightRows.map Grid.ofRows
private theorem box35051_13_gram17_right_eq : splitChild? row35051Orientation.signs box35051_13_gram17_run0 0 0 1 9 (57244335339951) true = box35051_13_gram17_right := by decide +kernel

private def box35051_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram17_left.bind (run row35051Orientation.signs 8 0x21803210826121804280849180918261218081938691549143918091409182619031))).map Grid.toRows)
private def box35051_13_gram18_run0 : Option (Grid 11) := box35051_13_gram18_run0Rows.map Grid.ofRows
private theorem box35051_13_gram18_run0_eq : (box35051_13_gram17_left.bind (run row35051Orientation.signs 8 0x21803210826121804280849180918261218081938691549143918091409182619031)) = box35051_13_gram18_run0 := by decide +kernel

private def box35051_13_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram18_run0.bind (run row35051Orientation.signs 8 0x218032108261218042808491809182612180))).map Grid.toRows)
private def box35051_13_gram18_run8 : Option (Grid 11) := box35051_13_gram18_run8Rows.map Grid.ofRows
private theorem box35051_13_gram18_run8_eq : (box35051_13_gram18_run0.bind (run row35051Orientation.signs 8 0x218032108261218042808491809182612180)) = box35051_13_gram18_run8 := by decide +kernel

private def box35051_13_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram18_run8.bind (run row35051Orientation.signs 1 0x2180))).map Grid.toRows)
private def box35051_13_gram18_run16 : Option (Grid 11) := box35051_13_gram18_run16Rows.map Grid.ofRows
private theorem box35051_13_gram18_run16_eq : (box35051_13_gram18_run8.bind (run row35051Orientation.signs 1 0x2180)) = box35051_13_gram18_run16 := by decide +kernel

private theorem box35051_13_gram18_run : box35051_13_gram17_left.bind (run row35051Orientation.signs 17 0x21803210826121804280849180918261218081938691549143918091409182619031) = box35051_13_gram18_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0x21803210826121804280849180918261218081938691549143918091409182619031 box35051_13_gram18_run0_eq (run_from_eq row35051Orientation.signs 8 1 0x218032108261218042808491809182612180 box35051_13_gram18_run8_eq (box35051_13_gram18_run16_eq))

private def box35051_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram18_run16 0 0 5 9 (-144438710446579) false).map Grid.toRows)
private def box35051_13_gram18_left : Option (Grid 11) := box35051_13_gram18_leftRows.map Grid.ofRows
private theorem box35051_13_gram18_left_eq : splitChild? row35051Orientation.signs box35051_13_gram18_run16 0 0 5 9 (-144438710446579) false = box35051_13_gram18_left := by decide +kernel

private def box35051_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram18_run16 0 0 5 9 (-144438710446579) true).map Grid.toRows)
private def box35051_13_gram18_right : Option (Grid 11) := box35051_13_gram18_rightRows.map Grid.ofRows
private theorem box35051_13_gram18_right_eq : splitChild? row35051Orientation.signs box35051_13_gram18_run16 0 0 5 9 (-144438710446579) true = box35051_13_gram18_right := by decide +kernel

private def box35051_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram18_left.bind (run row35051Orientation.signs 8 0xa074a453709297424291a051924121909280824042a7a386a263a653a453a386a186a695a9838691a386a6956195a95354915091))).map Grid.toRows)
private def box35051_13_gram19_run0 : Option (Grid 11) := box35051_13_gram19_run0Rows.map Grid.ofRows
private theorem box35051_13_gram19_run0_eq : (box35051_13_gram18_left.bind (run row35051Orientation.signs 8 0xa074a453709297424291a051924121909280824042a7a386a263a653a453a386a186a695a9838691a386a6956195a95354915091)) = box35051_13_gram19_run0 := by decide +kernel

private def box35051_13_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram19_run0.bind (run row35051Orientation.signs 8 0xa074a453709297424291a051924121909280824042a7a386a263a653a453a386a186a695))).map Grid.toRows)
private def box35051_13_gram19_run8 : Option (Grid 11) := box35051_13_gram19_run8Rows.map Grid.ofRows
private theorem box35051_13_gram19_run8_eq : (box35051_13_gram19_run0.bind (run row35051Orientation.signs 8 0xa074a453709297424291a051924121909280824042a7a386a263a653a453a386a186a695)) = box35051_13_gram19_run8 := by decide +kernel

private def box35051_13_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram19_run8.bind (run row35051Orientation.signs 8 0xa074a453709297424291a0519241219092808240))).map Grid.toRows)
private def box35051_13_gram19_run16 : Option (Grid 11) := box35051_13_gram19_run16Rows.map Grid.ofRows
private theorem box35051_13_gram19_run16_eq : (box35051_13_gram19_run8.bind (run row35051Orientation.signs 8 0xa074a453709297424291a0519241219092808240)) = box35051_13_gram19_run16 := by decide +kernel

private def box35051_13_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram19_run16.bind (run row35051Orientation.signs 2 0xa074a453))).map Grid.toRows)
private def box35051_13_gram19_run24 : Option (Grid 11) := box35051_13_gram19_run24Rows.map Grid.ofRows
private theorem box35051_13_gram19_run24_eq : (box35051_13_gram19_run16.bind (run row35051Orientation.signs 2 0xa074a453)) = box35051_13_gram19_run24 := by decide +kernel

private theorem box35051_13_gram19_run : box35051_13_gram18_left.bind (run row35051Orientation.signs 26 0xa074a453709297424291a051924121909280824042a7a386a263a653a453a386a186a695a9838691a386a6956195a95354915091) = box35051_13_gram19_run24 :=
  run_from_eq row35051Orientation.signs 8 18 0xa074a453709297424291a051924121909280824042a7a386a263a653a453a386a186a695a9838691a386a6956195a95354915091 box35051_13_gram19_run0_eq (run_from_eq row35051Orientation.signs 8 10 0xa074a453709297424291a051924121909280824042a7a386a263a653a453a386a186a695 box35051_13_gram19_run8_eq (run_from_eq row35051Orientation.signs 8 2 0xa074a453709297424291a0519241219092808240 box35051_13_gram19_run16_eq (box35051_13_gram19_run24_eq)))

def box35051_13_gram19 : Tree 11 := .close 26 0xa074a453709297424291a051924121909280824042a7a386a263a653a453a386a186a695a9838691a386a6956195a95354915091
private theorem box35051_13_gram19_checked : box35051_13_gram19.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram19_run (by decide +kernel)

private def box35051_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram18_right.bind (run row35051Orientation.signs 8 0x4032324142314031432121909240321042a7a263a653329121909240321042a7a386a263a653a45332919281219092808240321042a7a386a263a653a45321803210a386a65382612180a386a695a98386918261a386a6956195))).map Grid.toRows)
private def box35051_13_gram20_run0 : Option (Grid 11) := box35051_13_gram20_run0Rows.map Grid.ofRows
private theorem box35051_13_gram20_run0_eq : (box35051_13_gram18_right.bind (run row35051Orientation.signs 8 0x4032324142314031432121909240321042a7a263a653329121909240321042a7a386a263a653a45332919281219092808240321042a7a386a263a653a45321803210a386a65382612180a386a695a98386918261a386a6956195)) = box35051_13_gram20_run0 := by decide +kernel

private def box35051_13_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram20_run0.bind (run row35051Orientation.signs 8 0x4032324142314031432121909240321042a7a263a653329121909240321042a7a386a263a653a45332919281219092808240321042a7a386a263a653a45321803210a386a65382612180))).map Grid.toRows)
private def box35051_13_gram20_run8 : Option (Grid 11) := box35051_13_gram20_run8Rows.map Grid.ofRows
private theorem box35051_13_gram20_run8_eq : (box35051_13_gram20_run0.bind (run row35051Orientation.signs 8 0x4032324142314031432121909240321042a7a263a653329121909240321042a7a386a263a653a45332919281219092808240321042a7a386a263a653a45321803210a386a65382612180)) = box35051_13_gram20_run8 := by decide +kernel

private def box35051_13_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram20_run8.bind (run row35051Orientation.signs 8 0x4032324142314031432121909240321042a7a263a653329121909240321042a7a386a263a653a45332919281219092808240321042a7a386a263))).map Grid.toRows)
private def box35051_13_gram20_run16 : Option (Grid 11) := box35051_13_gram20_run16Rows.map Grid.ofRows
private theorem box35051_13_gram20_run16_eq : (box35051_13_gram20_run8.bind (run row35051Orientation.signs 8 0x4032324142314031432121909240321042a7a263a653329121909240321042a7a386a263a653a45332919281219092808240321042a7a386a263)) = box35051_13_gram20_run16 := by decide +kernel

private def box35051_13_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram20_run16.bind (run row35051Orientation.signs 8 0x4032324142314031432121909240321042a7a263a653329121909240321042a7a386a263a653a4533291))).map Grid.toRows)
private def box35051_13_gram20_run24 : Option (Grid 11) := box35051_13_gram20_run24Rows.map Grid.ofRows
private theorem box35051_13_gram20_run24_eq : (box35051_13_gram20_run16.bind (run row35051Orientation.signs 8 0x4032324142314031432121909240321042a7a263a653329121909240321042a7a386a263a653a4533291)) = box35051_13_gram20_run24 := by decide +kernel

private def box35051_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram20_run24.bind (run row35051Orientation.signs 8 0x4032324142314031432121909240321042a7a263a65332912190))).map Grid.toRows)
private def box35051_13_gram20_run32 : Option (Grid 11) := box35051_13_gram20_run32Rows.map Grid.ofRows
private theorem box35051_13_gram20_run32_eq : (box35051_13_gram20_run24.bind (run row35051Orientation.signs 8 0x4032324142314031432121909240321042a7a263a65332912190)) = box35051_13_gram20_run32 := by decide +kernel

private def box35051_13_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram20_run32.bind (run row35051Orientation.signs 5 0x40323241423140314321))).map Grid.toRows)
private def box35051_13_gram20_run40 : Option (Grid 11) := box35051_13_gram20_run40Rows.map Grid.ofRows
private theorem box35051_13_gram20_run40_eq : (box35051_13_gram20_run32.bind (run row35051Orientation.signs 5 0x40323241423140314321)) = box35051_13_gram20_run40 := by decide +kernel

private theorem box35051_13_gram20_run : box35051_13_gram18_right.bind (run row35051Orientation.signs 45 0x4032324142314031432121909240321042a7a263a653329121909240321042a7a386a263a653a45332919281219092808240321042a7a386a263a653a45321803210a386a65382612180a386a695a98386918261a386a6956195) = box35051_13_gram20_run40 :=
  run_from_eq row35051Orientation.signs 8 37 0x4032324142314031432121909240321042a7a263a653329121909240321042a7a386a263a653a45332919281219092808240321042a7a386a263a653a45321803210a386a65382612180a386a695a98386918261a386a6956195 box35051_13_gram20_run0_eq (run_from_eq row35051Orientation.signs 8 29 0x4032324142314031432121909240321042a7a263a653329121909240321042a7a386a263a653a45332919281219092808240321042a7a386a263a653a45321803210a386a65382612180 box35051_13_gram20_run8_eq (run_from_eq row35051Orientation.signs 8 21 0x4032324142314031432121909240321042a7a263a653329121909240321042a7a386a263a653a45332919281219092808240321042a7a386a263 box35051_13_gram20_run16_eq (run_from_eq row35051Orientation.signs 8 13 0x4032324142314031432121909240321042a7a263a653329121909240321042a7a386a263a653a4533291 box35051_13_gram20_run24_eq (run_from_eq row35051Orientation.signs 8 5 0x4032324142314031432121909240321042a7a263a65332912190 box35051_13_gram20_run32_eq (box35051_13_gram20_run40_eq)))))

def box35051_13_gram20 : Tree 11 := .close 45 0x4032324142314031432121909240321042a7a263a653329121909240321042a7a386a263a653a45332919281219092808240321042a7a386a263a653a45321803210a386a65382612180a386a695a98386918261a386a6956195
private theorem box35051_13_gram20_checked : box35051_13_gram20.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram20_run (by decide +kernel)

def box35051_13_gram18 : Tree 11 := .split 17 0x21803210826121804280849180918261218081938691549143918091409182619031 5 9 (-144438710446579) box35051_13_gram19 box35051_13_gram20
private theorem box35051_13_gram18_checked : box35051_13_gram18.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram18_run box35051_13_gram18_left_eq box35051_13_gram18_right_eq box35051_13_gram19_checked box35051_13_gram20_checked

private def box35051_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram17_right.bind (run row35051Orientation.signs 8 0x705475a37092509273415421719021909740924042a7a386a2635263a653a45370927082974282913291928142318621219092808240321042a7a386a263a653a45321803210a386a65382612180a386a695869180918261403121806195819354914391809182619031))).map Grid.toRows)
private def box35051_13_gram21_run0 : Option (Grid 11) := box35051_13_gram21_run0Rows.map Grid.ofRows
private theorem box35051_13_gram21_run0_eq : (box35051_13_gram17_right.bind (run row35051Orientation.signs 8 0x705475a37092509273415421719021909740924042a7a386a2635263a653a45370927082974282913291928142318621219092808240321042a7a386a263a653a45321803210a386a65382612180a386a695869180918261403121806195819354914391809182619031)) = box35051_13_gram21_run0 := by decide +kernel

private def box35051_13_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram21_run0.bind (run row35051Orientation.signs 8 0x705475a37092509273415421719021909740924042a7a386a2635263a653a45370927082974282913291928142318621219092808240321042a7a386a263a653a45321803210a386a65382612180a386a6958691809182614031))).map Grid.toRows)
private def box35051_13_gram21_run8 : Option (Grid 11) := box35051_13_gram21_run8Rows.map Grid.ofRows
private theorem box35051_13_gram21_run8_eq : (box35051_13_gram21_run0.bind (run row35051Orientation.signs 8 0x705475a37092509273415421719021909740924042a7a386a2635263a653a45370927082974282913291928142318621219092808240321042a7a386a263a653a45321803210a386a65382612180a386a6958691809182614031)) = box35051_13_gram21_run8 := by decide +kernel

private def box35051_13_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram21_run8.bind (run row35051Orientation.signs 8 0x705475a37092509273415421719021909740924042a7a386a2635263a653a45370927082974282913291928142318621219092808240321042a7a386a263a653a45321803210a386a653))).map Grid.toRows)
private def box35051_13_gram21_run16 : Option (Grid 11) := box35051_13_gram21_run16Rows.map Grid.ofRows
private theorem box35051_13_gram21_run16_eq : (box35051_13_gram21_run8.bind (run row35051Orientation.signs 8 0x705475a37092509273415421719021909740924042a7a386a2635263a653a45370927082974282913291928142318621219092808240321042a7a386a263a653a45321803210a386a653)) = box35051_13_gram21_run16 := by decide +kernel

private def box35051_13_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram21_run16.bind (run row35051Orientation.signs 8 0x705475a37092509273415421719021909740924042a7a386a2635263a653a45370927082974282913291928142318621219092808240321042a7))).map Grid.toRows)
private def box35051_13_gram21_run24 : Option (Grid 11) := box35051_13_gram21_run24Rows.map Grid.ofRows
private theorem box35051_13_gram21_run24_eq : (box35051_13_gram21_run16.bind (run row35051Orientation.signs 8 0x705475a37092509273415421719021909740924042a7a386a2635263a653a45370927082974282913291928142318621219092808240321042a7)) = box35051_13_gram21_run24 := by decide +kernel

private def box35051_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram21_run24.bind (run row35051Orientation.signs 8 0x705475a37092509273415421719021909740924042a7a386a2635263a653a45370927082974282913291))).map Grid.toRows)
private def box35051_13_gram21_run32 : Option (Grid 11) := box35051_13_gram21_run32Rows.map Grid.ofRows
private theorem box35051_13_gram21_run32_eq : (box35051_13_gram21_run24.bind (run row35051Orientation.signs 8 0x705475a37092509273415421719021909740924042a7a386a2635263a653a45370927082974282913291)) = box35051_13_gram21_run32 := by decide +kernel

private def box35051_13_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram21_run32.bind (run row35051Orientation.signs 8 0x705475a37092509273415421719021909740924042a7a386a263))).map Grid.toRows)
private def box35051_13_gram21_run40 : Option (Grid 11) := box35051_13_gram21_run40Rows.map Grid.ofRows
private theorem box35051_13_gram21_run40_eq : (box35051_13_gram21_run32.bind (run row35051Orientation.signs 8 0x705475a37092509273415421719021909740924042a7a386a263)) = box35051_13_gram21_run40 := by decide +kernel

private def box35051_13_gram21_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram21_run40.bind (run row35051Orientation.signs 5 0x705475a3709250927341))).map Grid.toRows)
private def box35051_13_gram21_run48 : Option (Grid 11) := box35051_13_gram21_run48Rows.map Grid.ofRows
private theorem box35051_13_gram21_run48_eq : (box35051_13_gram21_run40.bind (run row35051Orientation.signs 5 0x705475a3709250927341)) = box35051_13_gram21_run48 := by decide +kernel

private theorem box35051_13_gram21_run : box35051_13_gram17_right.bind (run row35051Orientation.signs 53 0x705475a37092509273415421719021909740924042a7a386a2635263a653a45370927082974282913291928142318621219092808240321042a7a386a263a653a45321803210a386a65382612180a386a695869180918261403121806195819354914391809182619031) = box35051_13_gram21_run48 :=
  run_from_eq row35051Orientation.signs 8 45 0x705475a37092509273415421719021909740924042a7a386a2635263a653a45370927082974282913291928142318621219092808240321042a7a386a263a653a45321803210a386a65382612180a386a695869180918261403121806195819354914391809182619031 box35051_13_gram21_run0_eq (run_from_eq row35051Orientation.signs 8 37 0x705475a37092509273415421719021909740924042a7a386a2635263a653a45370927082974282913291928142318621219092808240321042a7a386a263a653a45321803210a386a65382612180a386a6958691809182614031 box35051_13_gram21_run8_eq (run_from_eq row35051Orientation.signs 8 29 0x705475a37092509273415421719021909740924042a7a386a2635263a653a45370927082974282913291928142318621219092808240321042a7a386a263a653a45321803210a386a653 box35051_13_gram21_run16_eq (run_from_eq row35051Orientation.signs 8 21 0x705475a37092509273415421719021909740924042a7a386a2635263a653a45370927082974282913291928142318621219092808240321042a7 box35051_13_gram21_run24_eq (run_from_eq row35051Orientation.signs 8 13 0x705475a37092509273415421719021909740924042a7a386a2635263a653a45370927082974282913291 box35051_13_gram21_run32_eq (run_from_eq row35051Orientation.signs 8 5 0x705475a37092509273415421719021909740924042a7a386a263 box35051_13_gram21_run40_eq (box35051_13_gram21_run48_eq))))))

def box35051_13_gram21 : Tree 11 := .close 53 0x705475a37092509273415421719021909740924042a7a386a2635263a653a45370927082974282913291928142318621219092808240321042a7a386a263a653a45321803210a386a65382612180a386a695869180918261403121806195819354914391809182619031
private theorem box35051_13_gram21_checked : box35051_13_gram21.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram21_run (by decide +kernel)

def box35051_13_gram17 : Tree 11 := .split 6 0xa983a3868691a69586956195 1 9 (57244335339951) box35051_13_gram18 box35051_13_gram21
private theorem box35051_13_gram17_checked : box35051_13_gram17.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram17_run box35051_13_gram17_left_eq box35051_13_gram17_right_eq box35051_13_gram18_checked box35051_13_gram21_checked

private def box35051_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram16_right.bind (run row35051Orientation.signs 1 0x8593))).map Grid.toRows)
private def box35051_13_gram22_run0 : Option (Grid 11) := box35051_13_gram22_run0Rows.map Grid.ofRows
private theorem box35051_13_gram22_run0_eq : (box35051_13_gram16_right.bind (run row35051Orientation.signs 1 0x8593)) = box35051_13_gram22_run0 := by decide +kernel

private theorem box35051_13_gram22_run : box35051_13_gram16_right.bind (run row35051Orientation.signs 1 0x8593) = box35051_13_gram22_run0 :=
  box35051_13_gram22_run0_eq

private def box35051_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram22_run0 0 0 1 9 (57244335339951) false).map Grid.toRows)
private def box35051_13_gram22_left : Option (Grid 11) := box35051_13_gram22_leftRows.map Grid.ofRows
private theorem box35051_13_gram22_left_eq : splitChild? row35051Orientation.signs box35051_13_gram22_run0 0 0 1 9 (57244335339951) false = box35051_13_gram22_left := by decide +kernel

private def box35051_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram22_run0 0 0 1 9 (57244335339951) true).map Grid.toRows)
private def box35051_13_gram22_right : Option (Grid 11) := box35051_13_gram22_rightRows.map Grid.ofRows
private theorem box35051_13_gram22_right_eq : splitChild? row35051Orientation.signs box35051_13_gram22_run0 0 0 1 9 (57244335339951) true = box35051_13_gram22_right := by decide +kernel

private def box35051_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram22_left.bind (run row35051Orientation.signs 8 0x32a632a5a2745263a653a490a48042503250a386a69586956395a095a98552638591549153918091509140919031))).map Grid.toRows)
private def box35051_13_gram23_run0 : Option (Grid 11) := box35051_13_gram23_run0Rows.map Grid.ofRows
private theorem box35051_13_gram23_run0_eq : (box35051_13_gram22_left.bind (run row35051Orientation.signs 8 0x32a632a5a2745263a653a490a48042503250a386a69586956395a095a98552638591549153918091509140919031)) = box35051_13_gram23_run0 := by decide +kernel

private def box35051_13_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram23_run0.bind (run row35051Orientation.signs 8 0x32a632a5a2745263a653a490a48042503250a386a69586956395a095a985))).map Grid.toRows)
private def box35051_13_gram23_run8 : Option (Grid 11) := box35051_13_gram23_run8Rows.map Grid.ofRows
private theorem box35051_13_gram23_run8_eq : (box35051_13_gram23_run0.bind (run row35051Orientation.signs 8 0x32a632a5a2745263a653a490a48042503250a386a69586956395a095a985)) = box35051_13_gram23_run8 := by decide +kernel

private def box35051_13_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram23_run8.bind (run row35051Orientation.signs 7 0x32a632a5a2745263a653a490a480))).map Grid.toRows)
private def box35051_13_gram23_run16 : Option (Grid 11) := box35051_13_gram23_run16Rows.map Grid.ofRows
private theorem box35051_13_gram23_run16_eq : (box35051_13_gram23_run8.bind (run row35051Orientation.signs 7 0x32a632a5a2745263a653a490a480)) = box35051_13_gram23_run16 := by decide +kernel

private theorem box35051_13_gram23_run : box35051_13_gram22_left.bind (run row35051Orientation.signs 23 0x32a632a5a2745263a653a490a48042503250a386a69586956395a095a98552638591549153918091509140919031) = box35051_13_gram23_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x32a632a5a2745263a653a490a48042503250a386a69586956395a095a98552638591549153918091509140919031 box35051_13_gram23_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x32a632a5a2745263a653a490a48042503250a386a69586956395a095a985 box35051_13_gram23_run8_eq (box35051_13_gram23_run16_eq))

def box35051_13_gram23 : Tree 11 := .close 23 0x32a632a5a2745263a653a490a48042503250a386a69586956395a095a98552638591549153918091509140919031
private theorem box35051_13_gram23_checked : box35051_13_gram23.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram23_run (by decide +kernel)

private def box35051_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram22_right.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a453549150915031a386a69586956395859354935391))).map Grid.toRows)
private def box35051_13_gram24_run0 : Option (Grid 11) := box35051_13_gram24_run0Rows.map Grid.ofRows
private theorem box35051_13_gram24_run0_eq : (box35051_13_gram22_right.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a453549150915031a386a69586956395859354935391)) = box35051_13_gram24_run0 := by decide +kernel

private def box35051_13_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram24_run0.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a45354915091))).map Grid.toRows)
private def box35051_13_gram24_run8 : Option (Grid 11) := box35051_13_gram24_run8Rows.map Grid.ofRows
private theorem box35051_13_gram24_run8_eq : (box35051_13_gram24_run0.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a45354915091)) = box35051_13_gram24_run8 := by decide +kernel

private theorem box35051_13_gram24_run : box35051_13_gram22_right.bind (run row35051Orientation.signs 16 0x542042a7a2635263a653a453549150915031a386a69586956395859354935391) = box35051_13_gram24_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x542042a7a2635263a653a453549150915031a386a69586956395859354935391 box35051_13_gram24_run0_eq (box35051_13_gram24_run8_eq)

def box35051_13_gram24 : Tree 11 := .close 16 0x542042a7a2635263a653a453549150915031a386a69586956395859354935391
private theorem box35051_13_gram24_checked : box35051_13_gram24.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram24_run (by decide +kernel)

def box35051_13_gram22 : Tree 11 := .split 1 0x8593 1 9 (57244335339951) box35051_13_gram23 box35051_13_gram24
private theorem box35051_13_gram22_checked : box35051_13_gram22.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram22_run box35051_13_gram22_left_eq box35051_13_gram22_right_eq box35051_13_gram23_checked box35051_13_gram24_checked

def box35051_13_gram16 : Tree 11 := .split 2 0x82308193 5 9 (-138263665476723) box35051_13_gram17 box35051_13_gram22
private theorem box35051_13_gram16_checked : box35051_13_gram16.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram16_run box35051_13_gram16_left_eq box35051_13_gram16_right_eq box35051_13_gram17_checked box35051_13_gram22_checked

def box35051_13_gram12 : Tree 11 := .split 0 0x0 1 9 (50743157523268) box35051_13_gram13 box35051_13_gram16
private theorem box35051_13_gram12_checked : box35051_13_gram12.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram12_run box35051_13_gram12_left_eq box35051_13_gram12_right_eq box35051_13_gram13_checked box35051_13_gram16_checked

private def box35051_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram11_right.bind (run row35051Orientation.signs 8 0x3250a3985296a9858541549092505296549150415490a4809250a095a98550915031859352635391))).map Grid.toRows)
private def box35051_13_gram25_run0 : Option (Grid 11) := box35051_13_gram25_run0Rows.map Grid.ofRows
private theorem box35051_13_gram25_run0_eq : (box35051_13_gram11_right.bind (run row35051Orientation.signs 8 0x3250a3985296a9858541549092505296549150415490a4809250a095a98550915031859352635391)) = box35051_13_gram25_run0 := by decide +kernel

private def box35051_13_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram25_run0.bind (run row35051Orientation.signs 8 0x3250a3985296a9858541549092505296549150415490a480))).map Grid.toRows)
private def box35051_13_gram25_run8 : Option (Grid 11) := box35051_13_gram25_run8Rows.map Grid.ofRows
private theorem box35051_13_gram25_run8_eq : (box35051_13_gram25_run0.bind (run row35051Orientation.signs 8 0x3250a3985296a9858541549092505296549150415490a480)) = box35051_13_gram25_run8 := by decide +kernel

private def box35051_13_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram25_run8.bind (run row35051Orientation.signs 4 0x3250a3985296a985))).map Grid.toRows)
private def box35051_13_gram25_run16 : Option (Grid 11) := box35051_13_gram25_run16Rows.map Grid.ofRows
private theorem box35051_13_gram25_run16_eq : (box35051_13_gram25_run8.bind (run row35051Orientation.signs 4 0x3250a3985296a985)) = box35051_13_gram25_run16 := by decide +kernel

private theorem box35051_13_gram25_run : box35051_13_gram11_right.bind (run row35051Orientation.signs 20 0x3250a3985296a9858541549092505296549150415490a4809250a095a98550915031859352635391) = box35051_13_gram25_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x3250a3985296a9858541549092505296549150415490a4809250a095a98550915031859352635391 box35051_13_gram25_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x3250a3985296a9858541549092505296549150415490a480 box35051_13_gram25_run8_eq (box35051_13_gram25_run16_eq))

private def box35051_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram25_run16 0 0 1 9 (50743157523268) false).map Grid.toRows)
private def box35051_13_gram25_left : Option (Grid 11) := box35051_13_gram25_leftRows.map Grid.ofRows
private theorem box35051_13_gram25_left_eq : splitChild? row35051Orientation.signs box35051_13_gram25_run16 0 0 1 9 (50743157523268) false = box35051_13_gram25_left := by decide +kernel

private def box35051_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram25_run16 0 0 1 9 (50743157523268) true).map Grid.toRows)
private def box35051_13_gram25_right : Option (Grid 11) := box35051_13_gram25_rightRows.map Grid.ofRows
private theorem box35051_13_gram25_right_eq : splitChild? row35051Orientation.signs box35051_13_gram25_run16 0 0 1 9 (50743157523268) true = box35051_13_gram25_right := by decide +kernel

private def box35051_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram25_left.bind (run row35051Orientation.signs 8 0xa274a253a4725391a381a48042503250a39842a75296a195a095a98581949184849381938093a2539253914385915491539143918091509140919041a190))).map Grid.toRows)
private def box35051_13_gram26_run0 : Option (Grid 11) := box35051_13_gram26_run0Rows.map Grid.ofRows
private theorem box35051_13_gram26_run0_eq : (box35051_13_gram25_left.bind (run row35051Orientation.signs 8 0xa274a253a4725391a381a48042503250a39842a75296a195a095a98581949184849381938093a2539253914385915491539143918091509140919041a190)) = box35051_13_gram26_run0 := by decide +kernel

private def box35051_13_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram26_run0.bind (run row35051Orientation.signs 8 0xa274a253a4725391a381a48042503250a39842a75296a195a095a98581949184849381938093a253925391438591))).map Grid.toRows)
private def box35051_13_gram26_run8 : Option (Grid 11) := box35051_13_gram26_run8Rows.map Grid.ofRows
private theorem box35051_13_gram26_run8_eq : (box35051_13_gram26_run0.bind (run row35051Orientation.signs 8 0xa274a253a4725391a381a48042503250a39842a75296a195a095a98581949184849381938093a253925391438591)) = box35051_13_gram26_run8 := by decide +kernel

private def box35051_13_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram26_run8.bind (run row35051Orientation.signs 8 0xa274a253a4725391a381a48042503250a39842a75296a195a095a9858194))).map Grid.toRows)
private def box35051_13_gram26_run16 : Option (Grid 11) := box35051_13_gram26_run16Rows.map Grid.ofRows
private theorem box35051_13_gram26_run16_eq : (box35051_13_gram26_run8.bind (run row35051Orientation.signs 8 0xa274a253a4725391a381a48042503250a39842a75296a195a095a9858194)) = box35051_13_gram26_run16 := by decide +kernel

private def box35051_13_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram26_run16.bind (run row35051Orientation.signs 7 0xa274a253a4725391a381a4804250))).map Grid.toRows)
private def box35051_13_gram26_run24 : Option (Grid 11) := box35051_13_gram26_run24Rows.map Grid.ofRows
private theorem box35051_13_gram26_run24_eq : (box35051_13_gram26_run16.bind (run row35051Orientation.signs 7 0xa274a253a4725391a381a4804250)) = box35051_13_gram26_run24 := by decide +kernel

private theorem box35051_13_gram26_run : box35051_13_gram25_left.bind (run row35051Orientation.signs 31 0xa274a253a4725391a381a48042503250a39842a75296a195a095a98581949184849381938093a2539253914385915491539143918091509140919041a190) = box35051_13_gram26_run24 :=
  run_from_eq row35051Orientation.signs 8 23 0xa274a253a4725391a381a48042503250a39842a75296a195a095a98581949184849381938093a2539253914385915491539143918091509140919041a190 box35051_13_gram26_run0_eq (run_from_eq row35051Orientation.signs 8 15 0xa274a253a4725391a381a48042503250a39842a75296a195a095a98581949184849381938093a253925391438591 box35051_13_gram26_run8_eq (run_from_eq row35051Orientation.signs 8 7 0xa274a253a4725391a381a48042503250a39842a75296a195a095a9858194 box35051_13_gram26_run16_eq (box35051_13_gram26_run24_eq)))

def box35051_13_gram26 : Tree 11 := .close 31 0xa274a253a4725391a381a48042503250a39842a75296a195a095a98581949184849381938093a2539253914385915491539143918091509140919041a190
private theorem box35051_13_gram26_checked : box35051_13_gram26.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram26_run (by decide +kernel)

private def box35051_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram25_right.bind (run row35051Orientation.signs 8 0x42a7a2535341a48042505296a095a98592538591549153914391809150919031))).map Grid.toRows)
private def box35051_13_gram27_run0 : Option (Grid 11) := box35051_13_gram27_run0Rows.map Grid.ofRows
private theorem box35051_13_gram27_run0_eq : (box35051_13_gram25_right.bind (run row35051Orientation.signs 8 0x42a7a2535341a48042505296a095a98592538591549153914391809150919031)) = box35051_13_gram27_run0 := by decide +kernel

private def box35051_13_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram27_run0.bind (run row35051Orientation.signs 8 0x42a7a2535341a48042505296a095a985))).map Grid.toRows)
private def box35051_13_gram27_run8 : Option (Grid 11) := box35051_13_gram27_run8Rows.map Grid.ofRows
private theorem box35051_13_gram27_run8_eq : (box35051_13_gram27_run0.bind (run row35051Orientation.signs 8 0x42a7a2535341a48042505296a095a985)) = box35051_13_gram27_run8 := by decide +kernel

private theorem box35051_13_gram27_run : box35051_13_gram25_right.bind (run row35051Orientation.signs 16 0x42a7a2535341a48042505296a095a98592538591549153914391809150919031) = box35051_13_gram27_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x42a7a2535341a48042505296a095a98592538591549153914391809150919031 box35051_13_gram27_run0_eq (box35051_13_gram27_run8_eq)

def box35051_13_gram27 : Tree 11 := .close 16 0x42a7a2535341a48042505296a095a98592538591549153914391809150919031
private theorem box35051_13_gram27_checked : box35051_13_gram27.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram27_run (by decide +kernel)

def box35051_13_gram25 : Tree 11 := .split 20 0x3250a3985296a9858541549092505296549150415490a4809250a095a98550915031859352635391 1 9 (50743157523268) box35051_13_gram26 box35051_13_gram27
private theorem box35051_13_gram25_checked : box35051_13_gram25.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram25_run box35051_13_gram25_left_eq box35051_13_gram25_right_eq box35051_13_gram26_checked box35051_13_gram27_checked

def box35051_13_gram11 : Tree 11 := .split 9 0x804140318193a08391848493439180919041 5 9 (-125913575537012) box35051_13_gram12 box35051_13_gram25
private theorem box35051_13_gram11_checked : box35051_13_gram11.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram11_run box35051_13_gram11_left_eq box35051_13_gram11_right_eq box35051_13_gram12_checked box35051_13_gram25_checked

private theorem box35051_13_gram28_run : box35051_13_gram10_right.bind (run row35051Orientation.signs 0 0x0) = box35051_13_gram10_right :=
  run_from_zero row35051Orientation.signs 0 box35051_13_gram10_right

private def box35051_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram10_right 0 0 5 9 (-125913575537012) false).map Grid.toRows)
private def box35051_13_gram28_left : Option (Grid 11) := box35051_13_gram28_leftRows.map Grid.ofRows
private theorem box35051_13_gram28_left_eq : splitChild? row35051Orientation.signs box35051_13_gram10_right 0 0 5 9 (-125913575537012) false = box35051_13_gram28_left := by decide +kernel

private def box35051_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram10_right 0 0 5 9 (-125913575537012) true).map Grid.toRows)
private def box35051_13_gram28_right : Option (Grid 11) := box35051_13_gram28_rightRows.map Grid.ofRows
private theorem box35051_13_gram28_right_eq : splitChild? row35051Orientation.signs box35051_13_gram10_right 0 0 5 9 (-125913575537012) true = box35051_13_gram28_right := by decide +kernel

private theorem box35051_13_gram29_run : box35051_13_gram28_left.bind (run row35051Orientation.signs 0 0x0) = box35051_13_gram28_left :=
  run_from_zero row35051Orientation.signs 0 box35051_13_gram28_left

private def box35051_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram28_left 0 0 1 9 (78277396461074) false).map Grid.toRows)
private def box35051_13_gram29_left : Option (Grid 11) := box35051_13_gram29_leftRows.map Grid.ofRows
private theorem box35051_13_gram29_left_eq : splitChild? row35051Orientation.signs box35051_13_gram28_left 0 0 1 9 (78277396461074) false = box35051_13_gram29_left := by decide +kernel

private def box35051_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram28_left 0 0 1 9 (78277396461074) true).map Grid.toRows)
private def box35051_13_gram29_right : Option (Grid 11) := box35051_13_gram29_rightRows.map Grid.ofRows
private theorem box35051_13_gram29_right_eq : splitChild? row35051Orientation.signs box35051_13_gram28_left 0 0 1 9 (78277396461074) true = box35051_13_gram29_right := by decide +kernel

private def box35051_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram29_left.bind (run row35051Orientation.signs 8 0x84918091403182308193a083439180919031))).map Grid.toRows)
private def box35051_13_gram30_run0 : Option (Grid 11) := box35051_13_gram30_run0Rows.map Grid.ofRows
private theorem box35051_13_gram30_run0_eq : (box35051_13_gram29_left.bind (run row35051Orientation.signs 8 0x84918091403182308193a083439180919031)) = box35051_13_gram30_run0 := by decide +kernel

private def box35051_13_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram30_run0.bind (run row35051Orientation.signs 1 0x8491))).map Grid.toRows)
private def box35051_13_gram30_run8 : Option (Grid 11) := box35051_13_gram30_run8Rows.map Grid.ofRows
private theorem box35051_13_gram30_run8_eq : (box35051_13_gram30_run0.bind (run row35051Orientation.signs 1 0x8491)) = box35051_13_gram30_run8 := by decide +kernel

private theorem box35051_13_gram30_run : box35051_13_gram29_left.bind (run row35051Orientation.signs 9 0x84918091403182308193a083439180919031) = box35051_13_gram30_run8 :=
  run_from_eq row35051Orientation.signs 8 1 0x84918091403182308193a083439180919031 box35051_13_gram30_run0_eq (box35051_13_gram30_run8_eq)

private def box35051_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram30_run8 0 0 5 9 (-138263665476723) false).map Grid.toRows)
private def box35051_13_gram30_left : Option (Grid 11) := box35051_13_gram30_leftRows.map Grid.ofRows
private theorem box35051_13_gram30_left_eq : splitChild? row35051Orientation.signs box35051_13_gram30_run8 0 0 5 9 (-138263665476723) false = box35051_13_gram30_left := by decide +kernel

private def box35051_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram30_run8 0 0 5 9 (-138263665476723) true).map Grid.toRows)
private def box35051_13_gram30_right : Option (Grid 11) := box35051_13_gram30_rightRows.map Grid.ofRows
private theorem box35051_13_gram30_right_eq : splitChild? row35051Orientation.signs box35051_13_gram30_run8 0 0 5 9 (-138263665476723) true = box35051_13_gram30_right := by decide +kernel

private def box35051_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram30_left.bind (run row35051Orientation.signs 8 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240321042a7a386a26332919281219092808240321042a7a263a653a45321903210a386a653928182612190a386a65392818261a0512190a386a186a695a983a653928182612180a386a695a9838691a3818261a186a69586956195859154915091))).map Grid.toRows)
private def box35051_13_gram31_run0 : Option (Grid 11) := box35051_13_gram31_run0Rows.map Grid.ofRows
private theorem box35051_13_gram31_run0_eq : (box35051_13_gram30_left.bind (run row35051Orientation.signs 8 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240321042a7a386a26332919281219092808240321042a7a263a653a45321903210a386a653928182612190a386a65392818261a0512190a386a186a695a983a653928182612180a386a695a9838691a3818261a186a69586956195859154915091)) = box35051_13_gram31_run0 := by decide +kernel

private def box35051_13_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram31_run0.bind (run row35051Orientation.signs 8 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240321042a7a386a26332919281219092808240321042a7a263a653a45321903210a386a653928182612190a386a65392818261a0512190a386a186a695a983a653928182612180a386a695a9838691a381))).map Grid.toRows)
private def box35051_13_gram31_run8 : Option (Grid 11) := box35051_13_gram31_run8Rows.map Grid.ofRows
private theorem box35051_13_gram31_run8_eq : (box35051_13_gram31_run0.bind (run row35051Orientation.signs 8 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240321042a7a386a26332919281219092808240321042a7a263a653a45321903210a386a653928182612190a386a65392818261a0512190a386a186a695a983a653928182612180a386a695a9838691a381)) = box35051_13_gram31_run8 := by decide +kernel

private def box35051_13_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram31_run8.bind (run row35051Orientation.signs 8 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240321042a7a386a26332919281219092808240321042a7a263a653a45321903210a386a653928182612190a386a65392818261a0512190a386a186a695a983a653))).map Grid.toRows)
private def box35051_13_gram31_run16 : Option (Grid 11) := box35051_13_gram31_run16Rows.map Grid.ofRows
private theorem box35051_13_gram31_run16_eq : (box35051_13_gram31_run8.bind (run row35051Orientation.signs 8 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240321042a7a386a26332919281219092808240321042a7a263a653a45321903210a386a653928182612190a386a65392818261a0512190a386a186a695a983a653)) = box35051_13_gram31_run16 := by decide +kernel

private def box35051_13_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram31_run16.bind (run row35051Orientation.signs 8 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240321042a7a386a26332919281219092808240321042a7a263a653a45321903210a386a653928182612190a386a6539281))).map Grid.toRows)
private def box35051_13_gram31_run24 : Option (Grid 11) := box35051_13_gram31_run24Rows.map Grid.ofRows
private theorem box35051_13_gram31_run24_eq : (box35051_13_gram31_run16.bind (run row35051Orientation.signs 8 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240321042a7a386a26332919281219092808240321042a7a263a653a45321903210a386a653928182612190a386a6539281)) = box35051_13_gram31_run24 := by decide +kernel

private def box35051_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram31_run24.bind (run row35051Orientation.signs 8 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240321042a7a386a26332919281219092808240321042a7a263a653a45321903210))).map Grid.toRows)
private def box35051_13_gram31_run32 : Option (Grid 11) := box35051_13_gram31_run32Rows.map Grid.ofRows
private theorem box35051_13_gram31_run32_eq : (box35051_13_gram31_run24.bind (run row35051Orientation.signs 8 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240321042a7a386a26332919281219092808240321042a7a263a653a45321903210)) = box35051_13_gram31_run32 := by decide +kernel

private def box35051_13_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram31_run32.bind (run row35051Orientation.signs 8 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240321042a7a386a2633291928121909280))).map Grid.toRows)
private def box35051_13_gram31_run40 : Option (Grid 11) := box35051_13_gram31_run40Rows.map Grid.ofRows
private theorem box35051_13_gram31_run40_eq : (box35051_13_gram31_run32.bind (run row35051Orientation.signs 8 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240321042a7a386a2633291928121909280)) = box35051_13_gram31_run40 := by decide +kernel

private def box35051_13_gram31_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram31_run40.bind (run row35051Orientation.signs 8 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240))).map Grid.toRows)
private def box35051_13_gram31_run48 : Option (Grid 11) := box35051_13_gram31_run48Rows.map Grid.ofRows
private theorem box35051_13_gram31_run48_eq : (box35051_13_gram31_run40.bind (run row35051Orientation.signs 8 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240)) = box35051_13_gram31_run48 := by decide +kernel

private def box35051_13_gram31_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram31_run48.bind (run row35051Orientation.signs 8 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263))).map Grid.toRows)
private def box35051_13_gram31_run56 : Option (Grid 11) := box35051_13_gram31_run56Rows.map Grid.ofRows
private theorem box35051_13_gram31_run56_eq : (box35051_13_gram31_run48.bind (run row35051Orientation.signs 8 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263)) = box35051_13_gram31_run56 := by decide +kernel

private def box35051_13_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram31_run56.bind (run row35051Orientation.signs 8 0x40a550a4a074a054a4537092a47297429231423140314321a290))).map Grid.toRows)
private def box35051_13_gram31_run64 : Option (Grid 11) := box35051_13_gram31_run64Rows.map Grid.ofRows
private theorem box35051_13_gram31_run64_eq : (box35051_13_gram31_run56.bind (run row35051Orientation.signs 8 0x40a550a4a074a054a4537092a47297429231423140314321a290)) = box35051_13_gram31_run64 := by decide +kernel

private def box35051_13_gram31_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram31_run64.bind (run row35051Orientation.signs 5 0x40a550a4a074a054a453))).map Grid.toRows)
private def box35051_13_gram31_run72 : Option (Grid 11) := box35051_13_gram31_run72Rows.map Grid.ofRows
private theorem box35051_13_gram31_run72_eq : (box35051_13_gram31_run64.bind (run row35051Orientation.signs 5 0x40a550a4a074a054a453)) = box35051_13_gram31_run72 := by decide +kernel

private theorem box35051_13_gram31_run : box35051_13_gram30_left.bind (run row35051Orientation.signs 77 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240321042a7a386a26332919281219092808240321042a7a263a653a45321903210a386a653928182612190a386a65392818261a0512190a386a186a695a983a653928182612180a386a695a9838691a3818261a186a69586956195859154915091) = box35051_13_gram31_run72 :=
  run_from_eq row35051Orientation.signs 8 69 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240321042a7a386a26332919281219092808240321042a7a263a653a45321903210a386a653928182612190a386a65392818261a0512190a386a186a695a983a653928182612180a386a695a9838691a3818261a186a69586956195859154915091 box35051_13_gram31_run0_eq (run_from_eq row35051Orientation.signs 8 61 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240321042a7a386a26332919281219092808240321042a7a263a653a45321903210a386a653928182612190a386a65392818261a0512190a386a186a695a983a653928182612180a386a695a9838691a381 box35051_13_gram31_run8_eq (run_from_eq row35051Orientation.signs 8 53 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240321042a7a386a26332919281219092808240321042a7a263a653a45321903210a386a653928182612190a386a65392818261a0512190a386a186a695a983a653 box35051_13_gram31_run16_eq (run_from_eq row35051Orientation.signs 8 45 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240321042a7a386a26332919281219092808240321042a7a263a653a45321903210a386a653928182612190a386a6539281 box35051_13_gram31_run24_eq (run_from_eq row35051Orientation.signs 8 37 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240321042a7a386a26332919281219092808240321042a7a263a653a45321903210 box35051_13_gram31_run32_eq (run_from_eq row35051Orientation.signs 8 29 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240321042a7a386a2633291928121909280 box35051_13_gram31_run40_eq (run_from_eq row35051Orientation.signs 8 21 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240 box35051_13_gram31_run48_eq (run_from_eq row35051Orientation.signs 8 13 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263 box35051_13_gram31_run56_eq (run_from_eq row35051Orientation.signs 8 5 0x40a550a4a074a054a4537092a47297429231423140314321a290 box35051_13_gram31_run64_eq (box35051_13_gram31_run72_eq)))))))))

def box35051_13_gram31 : Tree 11 := .close 77 0x40a550a4a074a054a4537092a47297429231423140314321a29021909240321042a7a386a274a983a263a653a453a47232919281423121908240321042a7a386a26332919281219092808240321042a7a263a653a45321903210a386a653928182612190a386a65392818261a0512190a386a186a695a983a653928182612180a386a695a9838691a3818261a186a69586956195859154915091
private theorem box35051_13_gram31_checked : box35051_13_gram31.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram31_run (by decide +kernel)

private def box35051_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram30_right.bind (run row35051Orientation.signs 3 0x869561958593))).map Grid.toRows)
private def box35051_13_gram32_run0 : Option (Grid 11) := box35051_13_gram32_run0Rows.map Grid.ofRows
private theorem box35051_13_gram32_run0_eq : (box35051_13_gram30_right.bind (run row35051Orientation.signs 3 0x869561958593)) = box35051_13_gram32_run0 := by decide +kernel

private theorem box35051_13_gram32_run : box35051_13_gram30_right.bind (run row35051Orientation.signs 3 0x869561958593) = box35051_13_gram32_run0 :=
  box35051_13_gram32_run0_eq

private def box35051_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram32_run0 0 0 1 9 (71011454808854) false).map Grid.toRows)
private def box35051_13_gram32_left : Option (Grid 11) := box35051_13_gram32_leftRows.map Grid.ofRows
private theorem box35051_13_gram32_left_eq : splitChild? row35051Orientation.signs box35051_13_gram32_run0 0 0 1 9 (71011454808854) false = box35051_13_gram32_left := by decide +kernel

private def box35051_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram32_run0 0 0 1 9 (71011454808854) true).map Grid.toRows)
private def box35051_13_gram32_right : Option (Grid 11) := box35051_13_gram32_rightRows.map Grid.ofRows
private theorem box35051_13_gram32_right_eq : splitChild? row35051Orientation.signs box35051_13_gram32_run0 0 0 1 9 (71011454808854) true = box35051_13_gram32_right := by decide +kernel

private def box35051_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram32_left.bind (run row35051Orientation.signs 8 0x3210a980218082612180a9838261a0512180a386a186a695a98384918091a381826140318230a186a6958193a083869154914391809150919031))).map Grid.toRows)
private def box35051_13_gram33_run0 : Option (Grid 11) := box35051_13_gram33_run0Rows.map Grid.ofRows
private theorem box35051_13_gram33_run0_eq : (box35051_13_gram32_left.bind (run row35051Orientation.signs 8 0x3210a980218082612180a9838261a0512180a386a186a695a98384918091a381826140318230a186a6958193a083869154914391809150919031)) = box35051_13_gram33_run0 := by decide +kernel

private def box35051_13_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram33_run0.bind (run row35051Orientation.signs 8 0x3210a980218082612180a9838261a0512180a386a186a695a98384918091a381826140318230a186a695))).map Grid.toRows)
private def box35051_13_gram33_run8 : Option (Grid 11) := box35051_13_gram33_run8Rows.map Grid.ofRows
private theorem box35051_13_gram33_run8_eq : (box35051_13_gram33_run0.bind (run row35051Orientation.signs 8 0x3210a980218082612180a9838261a0512180a386a186a695a98384918091a381826140318230a186a695)) = box35051_13_gram33_run8 := by decide +kernel

private def box35051_13_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram33_run8.bind (run row35051Orientation.signs 8 0x3210a980218082612180a9838261a0512180a386a186a695a983))).map Grid.toRows)
private def box35051_13_gram33_run16 : Option (Grid 11) := box35051_13_gram33_run16Rows.map Grid.ofRows
private theorem box35051_13_gram33_run16_eq : (box35051_13_gram33_run8.bind (run row35051Orientation.signs 8 0x3210a980218082612180a9838261a0512180a386a186a695a983)) = box35051_13_gram33_run16 := by decide +kernel

private def box35051_13_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram33_run16.bind (run row35051Orientation.signs 5 0x3210a980218082612180))).map Grid.toRows)
private def box35051_13_gram33_run24 : Option (Grid 11) := box35051_13_gram33_run24Rows.map Grid.ofRows
private theorem box35051_13_gram33_run24_eq : (box35051_13_gram33_run16.bind (run row35051Orientation.signs 5 0x3210a980218082612180)) = box35051_13_gram33_run24 := by decide +kernel

private theorem box35051_13_gram33_run : box35051_13_gram32_left.bind (run row35051Orientation.signs 29 0x3210a980218082612180a9838261a0512180a386a186a695a98384918091a381826140318230a186a6958193a083869154914391809150919031) = box35051_13_gram33_run24 :=
  run_from_eq row35051Orientation.signs 8 21 0x3210a980218082612180a9838261a0512180a386a186a695a98384918091a381826140318230a186a6958193a083869154914391809150919031 box35051_13_gram33_run0_eq (run_from_eq row35051Orientation.signs 8 13 0x3210a980218082612180a9838261a0512180a386a186a695a98384918091a381826140318230a186a695 box35051_13_gram33_run8_eq (run_from_eq row35051Orientation.signs 8 5 0x3210a980218082612180a9838261a0512180a386a186a695a983 box35051_13_gram33_run16_eq (box35051_13_gram33_run24_eq)))

private def box35051_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram33_run24 0 0 5 9 (-132088620506868) false).map Grid.toRows)
private def box35051_13_gram33_left : Option (Grid 11) := box35051_13_gram33_leftRows.map Grid.ofRows
private theorem box35051_13_gram33_left_eq : splitChild? row35051Orientation.signs box35051_13_gram33_run24 0 0 5 9 (-132088620506868) false = box35051_13_gram33_left := by decide +kernel

private def box35051_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram33_run24 0 0 5 9 (-132088620506868) true).map Grid.toRows)
private def box35051_13_gram33_right : Option (Grid 11) := box35051_13_gram33_rightRows.map Grid.ofRows
private theorem box35051_13_gram33_right_eq : splitChild? row35051Orientation.signs box35051_13_gram33_run24 0 0 5 9 (-132088620506868) true = box35051_13_gram33_right := by decide +kernel

private def box35051_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram33_left.bind (run row35051Orientation.signs 8 0x75a37592974273419231423152907190219097409240321042a75296a386a263a653a453709270829742829132919281423121909280824042a7a386a695a26386918261a980a480a386a69586956195a0958593859154915091))).map Grid.toRows)
private def box35051_13_gram34_run0 : Option (Grid 11) := box35051_13_gram34_run0Rows.map Grid.ofRows
private theorem box35051_13_gram34_run0_eq : (box35051_13_gram33_left.bind (run row35051Orientation.signs 8 0x75a37592974273419231423152907190219097409240321042a75296a386a263a653a453709270829742829132919281423121909280824042a7a386a695a26386918261a980a480a386a69586956195a0958593859154915091)) = box35051_13_gram34_run0 := by decide +kernel

private def box35051_13_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram34_run0.bind (run row35051Orientation.signs 8 0x75a37592974273419231423152907190219097409240321042a75296a386a263a653a453709270829742829132919281423121909280824042a7a386a695a26386918261a980a480a386))).map Grid.toRows)
private def box35051_13_gram34_run8 : Option (Grid 11) := box35051_13_gram34_run8Rows.map Grid.ofRows
private theorem box35051_13_gram34_run8_eq : (box35051_13_gram34_run0.bind (run row35051Orientation.signs 8 0x75a37592974273419231423152907190219097409240321042a75296a386a263a653a453709270829742829132919281423121909280824042a7a386a695a26386918261a980a480a386)) = box35051_13_gram34_run8 := by decide +kernel

private def box35051_13_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram34_run8.bind (run row35051Orientation.signs 8 0x75a37592974273419231423152907190219097409240321042a75296a386a263a653a453709270829742829132919281423121909280824042a7))).map Grid.toRows)
private def box35051_13_gram34_run16 : Option (Grid 11) := box35051_13_gram34_run16Rows.map Grid.ofRows
private theorem box35051_13_gram34_run16_eq : (box35051_13_gram34_run8.bind (run row35051Orientation.signs 8 0x75a37592974273419231423152907190219097409240321042a75296a386a263a653a453709270829742829132919281423121909280824042a7)) = box35051_13_gram34_run16 := by decide +kernel

private def box35051_13_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram34_run16.bind (run row35051Orientation.signs 8 0x75a37592974273419231423152907190219097409240321042a75296a386a263a653a453709270829742))).map Grid.toRows)
private def box35051_13_gram34_run24 : Option (Grid 11) := box35051_13_gram34_run24Rows.map Grid.ofRows
private theorem box35051_13_gram34_run24_eq : (box35051_13_gram34_run16.bind (run row35051Orientation.signs 8 0x75a37592974273419231423152907190219097409240321042a75296a386a263a653a453709270829742)) = box35051_13_gram34_run24 := by decide +kernel

private def box35051_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram34_run24.bind (run row35051Orientation.signs 8 0x75a37592974273419231423152907190219097409240321042a7))).map Grid.toRows)
private def box35051_13_gram34_run32 : Option (Grid 11) := box35051_13_gram34_run32Rows.map Grid.ofRows
private theorem box35051_13_gram34_run32_eq : (box35051_13_gram34_run24.bind (run row35051Orientation.signs 8 0x75a37592974273419231423152907190219097409240321042a7)) = box35051_13_gram34_run32 := by decide +kernel

private def box35051_13_gram34_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram34_run32.bind (run row35051Orientation.signs 5 0x75a37592974273419231))).map Grid.toRows)
private def box35051_13_gram34_run40 : Option (Grid 11) := box35051_13_gram34_run40Rows.map Grid.ofRows
private theorem box35051_13_gram34_run40_eq : (box35051_13_gram34_run32.bind (run row35051Orientation.signs 5 0x75a37592974273419231)) = box35051_13_gram34_run40 := by decide +kernel

private theorem box35051_13_gram34_run : box35051_13_gram33_left.bind (run row35051Orientation.signs 45 0x75a37592974273419231423152907190219097409240321042a75296a386a263a653a453709270829742829132919281423121909280824042a7a386a695a26386918261a980a480a386a69586956195a0958593859154915091) = box35051_13_gram34_run40 :=
  run_from_eq row35051Orientation.signs 8 37 0x75a37592974273419231423152907190219097409240321042a75296a386a263a653a453709270829742829132919281423121909280824042a7a386a695a26386918261a980a480a386a69586956195a0958593859154915091 box35051_13_gram34_run0_eq (run_from_eq row35051Orientation.signs 8 29 0x75a37592974273419231423152907190219097409240321042a75296a386a263a653a453709270829742829132919281423121909280824042a7a386a695a26386918261a980a480a386 box35051_13_gram34_run8_eq (run_from_eq row35051Orientation.signs 8 21 0x75a37592974273419231423152907190219097409240321042a75296a386a263a653a453709270829742829132919281423121909280824042a7 box35051_13_gram34_run16_eq (run_from_eq row35051Orientation.signs 8 13 0x75a37592974273419231423152907190219097409240321042a75296a386a263a653a453709270829742 box35051_13_gram34_run24_eq (run_from_eq row35051Orientation.signs 8 5 0x75a37592974273419231423152907190219097409240321042a7 box35051_13_gram34_run32_eq (box35051_13_gram34_run40_eq)))))

def box35051_13_gram34 : Tree 11 := .close 45 0x75a37592974273419231423152907190219097409240321042a75296a386a263a653a453709270829742829132919281423121909280824042a7a386a695a26386918261a980a480a386a69586956195a0958593859154915091
private theorem box35051_13_gram34_checked : box35051_13_gram34.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram34_run (by decide +kernel)

private def box35051_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram33_right.bind (run row35051Orientation.signs 8 0x542042a7a48585935493a2635263a65353915091))).map Grid.toRows)
private def box35051_13_gram35_run0 : Option (Grid 11) := box35051_13_gram35_run0Rows.map Grid.ofRows
private theorem box35051_13_gram35_run0_eq : (box35051_13_gram33_right.bind (run row35051Orientation.signs 8 0x542042a7a48585935493a2635263a65353915091)) = box35051_13_gram35_run0 := by decide +kernel

private def box35051_13_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram35_run0.bind (run row35051Orientation.signs 2 0x542042a7))).map Grid.toRows)
private def box35051_13_gram35_run8 : Option (Grid 11) := box35051_13_gram35_run8Rows.map Grid.ofRows
private theorem box35051_13_gram35_run8_eq : (box35051_13_gram35_run0.bind (run row35051Orientation.signs 2 0x542042a7)) = box35051_13_gram35_run8 := by decide +kernel

private theorem box35051_13_gram35_run : box35051_13_gram33_right.bind (run row35051Orientation.signs 10 0x542042a7a48585935493a2635263a65353915091) = box35051_13_gram35_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x542042a7a48585935493a2635263a65353915091 box35051_13_gram35_run0_eq (box35051_13_gram35_run8_eq)

def box35051_13_gram35 : Tree 11 := .close 10 0x542042a7a48585935493a2635263a65353915091
private theorem box35051_13_gram35_checked : box35051_13_gram35.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram35_run (by decide +kernel)

def box35051_13_gram33 : Tree 11 := .split 29 0x3210a980218082612180a9838261a0512180a386a186a695a98384918091a381826140318230a186a6958193a083869154914391809150919031 5 9 (-132088620506868) box35051_13_gram34 box35051_13_gram35
private theorem box35051_13_gram33_checked : box35051_13_gram33.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram33_run box35051_13_gram33_left_eq box35051_13_gram33_right_eq box35051_13_gram34_checked box35051_13_gram35_checked

private def box35051_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram32_right.bind (run row35051Orientation.signs 8 0x40a5a0747092a4729742928192314231219092808240321042a7a274a263a480428021808230321042a7a386a695a2638261a051a980a48021803210a386a186a695a98382918261a0512180a386a186a6958691849180918261403161958193a08354914391809150919031))).map Grid.toRows)
private def box35051_13_gram36_run0 : Option (Grid 11) := box35051_13_gram36_run0Rows.map Grid.ofRows
private theorem box35051_13_gram36_run0_eq : (box35051_13_gram32_right.bind (run row35051Orientation.signs 8 0x40a5a0747092a4729742928192314231219092808240321042a7a274a263a480428021808230321042a7a386a695a2638261a051a980a48021803210a386a186a695a98382918261a0512180a386a186a6958691849180918261403161958193a08354914391809150919031)) = box35051_13_gram36_run0 := by decide +kernel

private def box35051_13_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram36_run0.bind (run row35051Orientation.signs 8 0x40a5a0747092a4729742928192314231219092808240321042a7a274a263a480428021808230321042a7a386a695a2638261a051a980a48021803210a386a186a695a98382918261a0512180a386a186a69586918491809182614031))).map Grid.toRows)
private def box35051_13_gram36_run8 : Option (Grid 11) := box35051_13_gram36_run8Rows.map Grid.ofRows
private theorem box35051_13_gram36_run8_eq : (box35051_13_gram36_run0.bind (run row35051Orientation.signs 8 0x40a5a0747092a4729742928192314231219092808240321042a7a274a263a480428021808230321042a7a386a695a2638261a051a980a48021803210a386a186a695a98382918261a0512180a386a186a69586918491809182614031)) = box35051_13_gram36_run8 := by decide +kernel

private def box35051_13_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram36_run8.bind (run row35051Orientation.signs 8 0x40a5a0747092a4729742928192314231219092808240321042a7a274a263a480428021808230321042a7a386a695a2638261a051a980a48021803210a386a186a695a98382918261a0512180))).map Grid.toRows)
private def box35051_13_gram36_run16 : Option (Grid 11) := box35051_13_gram36_run16Rows.map Grid.ofRows
private theorem box35051_13_gram36_run16_eq : (box35051_13_gram36_run8.bind (run row35051Orientation.signs 8 0x40a5a0747092a4729742928192314231219092808240321042a7a274a263a480428021808230321042a7a386a695a2638261a051a980a48021803210a386a186a695a98382918261a0512180)) = box35051_13_gram36_run16 := by decide +kernel

private def box35051_13_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram36_run16.bind (run row35051Orientation.signs 8 0x40a5a0747092a4729742928192314231219092808240321042a7a274a263a480428021808230321042a7a386a695a2638261a051a980a48021803210))).map Grid.toRows)
private def box35051_13_gram36_run24 : Option (Grid 11) := box35051_13_gram36_run24Rows.map Grid.ofRows
private theorem box35051_13_gram36_run24_eq : (box35051_13_gram36_run16.bind (run row35051Orientation.signs 8 0x40a5a0747092a4729742928192314231219092808240321042a7a274a263a480428021808230321042a7a386a695a2638261a051a980a48021803210)) = box35051_13_gram36_run24 := by decide +kernel

private def box35051_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram36_run24.bind (run row35051Orientation.signs 8 0x40a5a0747092a4729742928192314231219092808240321042a7a274a263a480428021808230321042a7a386))).map Grid.toRows)
private def box35051_13_gram36_run32 : Option (Grid 11) := box35051_13_gram36_run32Rows.map Grid.ofRows
private theorem box35051_13_gram36_run32_eq : (box35051_13_gram36_run24.bind (run row35051Orientation.signs 8 0x40a5a0747092a4729742928192314231219092808240321042a7a274a263a480428021808230321042a7a386)) = box35051_13_gram36_run32 := by decide +kernel

private def box35051_13_gram36_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram36_run32.bind (run row35051Orientation.signs 8 0x40a5a0747092a4729742928192314231219092808240321042a7a274))).map Grid.toRows)
private def box35051_13_gram36_run40 : Option (Grid 11) := box35051_13_gram36_run40Rows.map Grid.ofRows
private theorem box35051_13_gram36_run40_eq : (box35051_13_gram36_run32.bind (run row35051Orientation.signs 8 0x40a5a0747092a4729742928192314231219092808240321042a7a274)) = box35051_13_gram36_run40 := by decide +kernel

private def box35051_13_gram36_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram36_run40.bind (run row35051Orientation.signs 6 0x40a5a0747092a47297429281))).map Grid.toRows)
private def box35051_13_gram36_run48 : Option (Grid 11) := box35051_13_gram36_run48Rows.map Grid.ofRows
private theorem box35051_13_gram36_run48_eq : (box35051_13_gram36_run40.bind (run row35051Orientation.signs 6 0x40a5a0747092a47297429281)) = box35051_13_gram36_run48 := by decide +kernel

private theorem box35051_13_gram36_run : box35051_13_gram32_right.bind (run row35051Orientation.signs 54 0x40a5a0747092a4729742928192314231219092808240321042a7a274a263a480428021808230321042a7a386a695a2638261a051a980a48021803210a386a186a695a98382918261a0512180a386a186a6958691849180918261403161958193a08354914391809150919031) = box35051_13_gram36_run48 :=
  run_from_eq row35051Orientation.signs 8 46 0x40a5a0747092a4729742928192314231219092808240321042a7a274a263a480428021808230321042a7a386a695a2638261a051a980a48021803210a386a186a695a98382918261a0512180a386a186a6958691849180918261403161958193a08354914391809150919031 box35051_13_gram36_run0_eq (run_from_eq row35051Orientation.signs 8 38 0x40a5a0747092a4729742928192314231219092808240321042a7a274a263a480428021808230321042a7a386a695a2638261a051a980a48021803210a386a186a695a98382918261a0512180a386a186a69586918491809182614031 box35051_13_gram36_run8_eq (run_from_eq row35051Orientation.signs 8 30 0x40a5a0747092a4729742928192314231219092808240321042a7a274a263a480428021808230321042a7a386a695a2638261a051a980a48021803210a386a186a695a98382918261a0512180 box35051_13_gram36_run16_eq (run_from_eq row35051Orientation.signs 8 22 0x40a5a0747092a4729742928192314231219092808240321042a7a274a263a480428021808230321042a7a386a695a2638261a051a980a48021803210 box35051_13_gram36_run24_eq (run_from_eq row35051Orientation.signs 8 14 0x40a5a0747092a4729742928192314231219092808240321042a7a274a263a480428021808230321042a7a386 box35051_13_gram36_run32_eq (run_from_eq row35051Orientation.signs 8 6 0x40a5a0747092a4729742928192314231219092808240321042a7a274 box35051_13_gram36_run40_eq (box35051_13_gram36_run48_eq))))))

def box35051_13_gram36 : Tree 11 := .close 54 0x40a5a0747092a4729742928192314231219092808240321042a7a274a263a480428021808230321042a7a386a695a2638261a051a980a48021803210a386a186a695a98382918261a0512180a386a186a6958691849180918261403161958193a08354914391809150919031
private theorem box35051_13_gram36_checked : box35051_13_gram36.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram36_run (by decide +kernel)

def box35051_13_gram32 : Tree 11 := .split 3 0x869561958593 1 9 (71011454808854) box35051_13_gram33 box35051_13_gram36
private theorem box35051_13_gram32_checked : box35051_13_gram32.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram32_run box35051_13_gram32_left_eq box35051_13_gram32_right_eq box35051_13_gram33_checked box35051_13_gram36_checked

def box35051_13_gram30 : Tree 11 := .split 9 0x84918091403182308193a083439180919031 5 9 (-138263665476723) box35051_13_gram31 box35051_13_gram32
private theorem box35051_13_gram30_checked : box35051_13_gram30.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram30_run box35051_13_gram30_left_eq box35051_13_gram30_right_eq box35051_13_gram31_checked box35051_13_gram32_checked

private def box35051_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram29_right.bind (run row35051Orientation.signs 8 0xa381a186a69586918491809140318230869561958193439180919031))).map Grid.toRows)
private def box35051_13_gram37_run0 : Option (Grid 11) := box35051_13_gram37_run0Rows.map Grid.ofRows
private theorem box35051_13_gram37_run0_eq : (box35051_13_gram29_right.bind (run row35051Orientation.signs 8 0xa381a186a69586918491809140318230869561958193439180919031)) = box35051_13_gram37_run0 := by decide +kernel

private def box35051_13_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram37_run0.bind (run row35051Orientation.signs 6 0xa381a186a695869184918091))).map Grid.toRows)
private def box35051_13_gram37_run8 : Option (Grid 11) := box35051_13_gram37_run8Rows.map Grid.ofRows
private theorem box35051_13_gram37_run8_eq : (box35051_13_gram37_run0.bind (run row35051Orientation.signs 6 0xa381a186a695869184918091)) = box35051_13_gram37_run8 := by decide +kernel

private theorem box35051_13_gram37_run : box35051_13_gram29_right.bind (run row35051Orientation.signs 14 0xa381a186a69586918491809140318230869561958193439180919031) = box35051_13_gram37_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0xa381a186a69586918491809140318230869561958193439180919031 box35051_13_gram37_run0_eq (box35051_13_gram37_run8_eq)

private def box35051_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram37_run8 0 0 5 9 (-138263665476723) false).map Grid.toRows)
private def box35051_13_gram37_left : Option (Grid 11) := box35051_13_gram37_leftRows.map Grid.ofRows
private theorem box35051_13_gram37_left_eq : splitChild? row35051Orientation.signs box35051_13_gram37_run8 0 0 5 9 (-138263665476723) false = box35051_13_gram37_left := by decide +kernel

private def box35051_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram37_run8 0 0 5 9 (-138263665476723) true).map Grid.toRows)
private def box35051_13_gram37_right : Option (Grid 11) := box35051_13_gram37_rightRows.map Grid.ofRows
private theorem box35051_13_gram37_right_eq : splitChild? row35051Orientation.signs box35051_13_gram37_run8 0 0 5 9 (-138263665476723) true = box35051_13_gram37_right := by decide +kernel

private def box35051_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram37_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_13_gram38_run0 : Option (Grid 11) := box35051_13_gram38_run0Rows.map Grid.ofRows
private theorem box35051_13_gram38_run0_eq : (box35051_13_gram37_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_13_gram38_run0 := by decide +kernel

private theorem box35051_13_gram38_run : box35051_13_gram37_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_13_gram38_run0 :=
  box35051_13_gram38_run0_eq

def box35051_13_gram38 : Tree 11 := .close 1 0x9051
private theorem box35051_13_gram38_checked : box35051_13_gram38.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram38_run (by decide +kernel)

private def box35051_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram37_right.bind (run row35051Orientation.signs 8 0x928182612190928182612190a695a983928182612180826121606120a386a6956094a9836481a38686916195))).map Grid.toRows)
private def box35051_13_gram39_run0 : Option (Grid 11) := box35051_13_gram39_run0Rows.map Grid.ofRows
private theorem box35051_13_gram39_run0_eq : (box35051_13_gram37_right.bind (run row35051Orientation.signs 8 0x928182612190928182612190a695a983928182612180826121606120a386a6956094a9836481a38686916195)) = box35051_13_gram39_run0 := by decide +kernel

private def box35051_13_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram39_run0.bind (run row35051Orientation.signs 8 0x928182612190928182612190a695a983928182612180826121606120))).map Grid.toRows)
private def box35051_13_gram39_run8 : Option (Grid 11) := box35051_13_gram39_run8Rows.map Grid.ofRows
private theorem box35051_13_gram39_run8_eq : (box35051_13_gram39_run0.bind (run row35051Orientation.signs 8 0x928182612190928182612190a695a983928182612180826121606120)) = box35051_13_gram39_run8 := by decide +kernel

private def box35051_13_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram39_run8.bind (run row35051Orientation.signs 6 0x928182612190928182612190))).map Grid.toRows)
private def box35051_13_gram39_run16 : Option (Grid 11) := box35051_13_gram39_run16Rows.map Grid.ofRows
private theorem box35051_13_gram39_run16_eq : (box35051_13_gram39_run8.bind (run row35051Orientation.signs 6 0x928182612190928182612190)) = box35051_13_gram39_run16 := by decide +kernel

private theorem box35051_13_gram39_run : box35051_13_gram37_right.bind (run row35051Orientation.signs 22 0x928182612190928182612190a695a983928182612180826121606120a386a6956094a9836481a38686916195) = box35051_13_gram39_run16 :=
  run_from_eq row35051Orientation.signs 8 14 0x928182612190928182612190a695a983928182612180826121606120a386a6956094a9836481a38686916195 box35051_13_gram39_run0_eq (run_from_eq row35051Orientation.signs 8 6 0x928182612190928182612190a695a983928182612180826121606120 box35051_13_gram39_run8_eq (box35051_13_gram39_run16_eq))

private def box35051_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram39_run16 0 0 1 9 (85543338113293) false).map Grid.toRows)
private def box35051_13_gram39_left : Option (Grid 11) := box35051_13_gram39_leftRows.map Grid.ofRows
private theorem box35051_13_gram39_left_eq : splitChild? row35051Orientation.signs box35051_13_gram39_run16 0 0 1 9 (85543338113293) false = box35051_13_gram39_left := by decide +kernel

private def box35051_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram39_run16 0 0 1 9 (85543338113293) true).map Grid.toRows)
private def box35051_13_gram39_right : Option (Grid 11) := box35051_13_gram39_rightRows.map Grid.ofRows
private theorem box35051_13_gram39_right_eq : splitChild? row35051Orientation.signs box35051_13_gram39_run16 0 0 1 9 (85543338113293) true = box35051_13_gram39_right := by decide +kernel

private def box35051_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram39_left.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a653a45354314031218082303210a38686918491549143918091826190312190))).map Grid.toRows)
private def box35051_13_gram40_run0 : Option (Grid 11) := box35051_13_gram40_run0Rows.map Grid.ofRows
private theorem box35051_13_gram40_run0_eq : (box35051_13_gram39_left.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a653a45354314031218082303210a38686918491549143918091826190312190)) = box35051_13_gram40_run0 := by decide +kernel

private def box35051_13_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram40_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a653a45354314031218082303210a386))).map Grid.toRows)
private def box35051_13_gram40_run8 : Option (Grid 11) := box35051_13_gram40_run8Rows.map Grid.ofRows
private theorem box35051_13_gram40_run8_eq : (box35051_13_gram40_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a263a653a45354314031218082303210a386)) = box35051_13_gram40_run8 := by decide +kernel

private def box35051_13_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram40_run8.bind (run row35051Orientation.signs 6 0x328082403240321042a7a263))).map Grid.toRows)
private def box35051_13_gram40_run16 : Option (Grid 11) := box35051_13_gram40_run16Rows.map Grid.ofRows
private theorem box35051_13_gram40_run16_eq : (box35051_13_gram40_run8.bind (run row35051Orientation.signs 6 0x328082403240321042a7a263)) = box35051_13_gram40_run16 := by decide +kernel

private theorem box35051_13_gram40_run : box35051_13_gram39_left.bind (run row35051Orientation.signs 22 0x328082403240321042a7a263a653a45354314031218082303210a38686918491549143918091826190312190) = box35051_13_gram40_run16 :=
  run_from_eq row35051Orientation.signs 8 14 0x328082403240321042a7a263a653a45354314031218082303210a38686918491549143918091826190312190 box35051_13_gram40_run0_eq (run_from_eq row35051Orientation.signs 8 6 0x328082403240321042a7a263a653a45354314031218082303210a386 box35051_13_gram40_run8_eq (box35051_13_gram40_run16_eq))

def box35051_13_gram40 : Tree 11 := .close 22 0x328082403240321042a7a263a653a45354314031218082303210a38686918491549143918091826190312190
private theorem box35051_13_gram40_checked : box35051_13_gram40.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram40_run (by decide +kernel)

private def box35051_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram39_right.bind (run row35051Orientation.signs 8 0xa074a054a453a0437092a47297429281a25154319231423140312180824052408230321042a7a386a186a69586956195a985a48584938193a2635263859154915391439180915091903121903210))).map Grid.toRows)
private def box35051_13_gram41_run0 : Option (Grid 11) := box35051_13_gram41_run0Rows.map Grid.ofRows
private theorem box35051_13_gram41_run0_eq : (box35051_13_gram39_right.bind (run row35051Orientation.signs 8 0xa074a054a453a0437092a47297429281a25154319231423140312180824052408230321042a7a386a186a69586956195a985a48584938193a2635263859154915391439180915091903121903210)) = box35051_13_gram41_run0 := by decide +kernel

private def box35051_13_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram41_run0.bind (run row35051Orientation.signs 8 0xa074a054a453a0437092a47297429281a25154319231423140312180824052408230321042a7a386a186a69586956195a985a48584938193a26352638591))).map Grid.toRows)
private def box35051_13_gram41_run8 : Option (Grid 11) := box35051_13_gram41_run8Rows.map Grid.ofRows
private theorem box35051_13_gram41_run8_eq : (box35051_13_gram41_run0.bind (run row35051Orientation.signs 8 0xa074a054a453a0437092a47297429281a25154319231423140312180824052408230321042a7a386a186a69586956195a985a48584938193a26352638591)) = box35051_13_gram41_run8 := by decide +kernel

private def box35051_13_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram41_run8.bind (run row35051Orientation.signs 8 0xa074a054a453a0437092a47297429281a25154319231423140312180824052408230321042a7a386a186a6958695))).map Grid.toRows)
private def box35051_13_gram41_run16 : Option (Grid 11) := box35051_13_gram41_run16Rows.map Grid.ofRows
private theorem box35051_13_gram41_run16_eq : (box35051_13_gram41_run8.bind (run row35051Orientation.signs 8 0xa074a054a453a0437092a47297429281a25154319231423140312180824052408230321042a7a386a186a6958695)) = box35051_13_gram41_run16 := by decide +kernel

private def box35051_13_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram41_run16.bind (run row35051Orientation.signs 8 0xa074a054a453a0437092a47297429281a251543192314231403121808240))).map Grid.toRows)
private def box35051_13_gram41_run24 : Option (Grid 11) := box35051_13_gram41_run24Rows.map Grid.ofRows
private theorem box35051_13_gram41_run24_eq : (box35051_13_gram41_run16.bind (run row35051Orientation.signs 8 0xa074a054a453a0437092a47297429281a251543192314231403121808240)) = box35051_13_gram41_run24 := by decide +kernel

private def box35051_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram41_run24.bind (run row35051Orientation.signs 7 0xa074a054a453a0437092a4729742))).map Grid.toRows)
private def box35051_13_gram41_run32 : Option (Grid 11) := box35051_13_gram41_run32Rows.map Grid.ofRows
private theorem box35051_13_gram41_run32_eq : (box35051_13_gram41_run24.bind (run row35051Orientation.signs 7 0xa074a054a453a0437092a4729742)) = box35051_13_gram41_run32 := by decide +kernel

private theorem box35051_13_gram41_run : box35051_13_gram39_right.bind (run row35051Orientation.signs 39 0xa074a054a453a0437092a47297429281a25154319231423140312180824052408230321042a7a386a186a69586956195a985a48584938193a2635263859154915391439180915091903121903210) = box35051_13_gram41_run32 :=
  run_from_eq row35051Orientation.signs 8 31 0xa074a054a453a0437092a47297429281a25154319231423140312180824052408230321042a7a386a186a69586956195a985a48584938193a2635263859154915391439180915091903121903210 box35051_13_gram41_run0_eq (run_from_eq row35051Orientation.signs 8 23 0xa074a054a453a0437092a47297429281a25154319231423140312180824052408230321042a7a386a186a69586956195a985a48584938193a26352638591 box35051_13_gram41_run8_eq (run_from_eq row35051Orientation.signs 8 15 0xa074a054a453a0437092a47297429281a25154319231423140312180824052408230321042a7a386a186a6958695 box35051_13_gram41_run16_eq (run_from_eq row35051Orientation.signs 8 7 0xa074a054a453a0437092a47297429281a251543192314231403121808240 box35051_13_gram41_run24_eq (box35051_13_gram41_run32_eq))))

def box35051_13_gram41 : Tree 11 := .close 39 0xa074a054a453a0437092a47297429281a25154319231423140312180824052408230321042a7a386a186a69586956195a985a48584938193a2635263859154915391439180915091903121903210
private theorem box35051_13_gram41_checked : box35051_13_gram41.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram41_run (by decide +kernel)

def box35051_13_gram39 : Tree 11 := .split 22 0x928182612190928182612190a695a983928182612180826121606120a386a6956094a9836481a38686916195 1 9 (85543338113293) box35051_13_gram40 box35051_13_gram41
private theorem box35051_13_gram39_checked : box35051_13_gram39.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram39_run box35051_13_gram39_left_eq box35051_13_gram39_right_eq box35051_13_gram40_checked box35051_13_gram41_checked

def box35051_13_gram37 : Tree 11 := .split 14 0xa381a186a69586918491809140318230869561958193439180919031 5 9 (-138263665476723) box35051_13_gram38 box35051_13_gram39
private theorem box35051_13_gram37_checked : box35051_13_gram37.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram37_run box35051_13_gram37_left_eq box35051_13_gram37_right_eq box35051_13_gram38_checked box35051_13_gram39_checked

def box35051_13_gram29 : Tree 11 := .split 0 0x0 1 9 (78277396461074) box35051_13_gram30 box35051_13_gram37
private theorem box35051_13_gram29_checked : box35051_13_gram29.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram29_run box35051_13_gram29_left_eq box35051_13_gram29_right_eq box35051_13_gram30_checked box35051_13_gram37_checked

private def box35051_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram28_right.bind (run row35051Orientation.signs 1 0x8593))).map Grid.toRows)
private def box35051_13_gram42_run0 : Option (Grid 11) := box35051_13_gram42_run0Rows.map Grid.ofRows
private theorem box35051_13_gram42_run0_eq : (box35051_13_gram28_right.bind (run row35051Orientation.signs 1 0x8593)) = box35051_13_gram42_run0 := by decide +kernel

private theorem box35051_13_gram42_run : box35051_13_gram28_right.bind (run row35051Orientation.signs 1 0x8593) = box35051_13_gram42_run0 :=
  box35051_13_gram42_run0_eq

private def box35051_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram42_run0 0 0 1 9 (78277396461074) false).map Grid.toRows)
private def box35051_13_gram42_left : Option (Grid 11) := box35051_13_gram42_leftRows.map Grid.ofRows
private theorem box35051_13_gram42_left_eq : splitChild? row35051Orientation.signs box35051_13_gram42_run0 0 0 1 9 (78277396461074) false = box35051_13_gram42_left := by decide +kernel

private def box35051_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram42_run0 0 0 1 9 (78277396461074) true).map Grid.toRows)
private def box35051_13_gram42_right : Option (Grid 11) := box35051_13_gram42_rightRows.map Grid.ofRows
private theorem box35051_13_gram42_right_eq : splitChild? row35051Orientation.signs box35051_13_gram42_run0 0 0 1 9 (78277396461074) true = box35051_13_gram42_right := by decide +kernel

private def box35051_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram42_left.bind (run row35051Orientation.signs 8 0x6532534132505240542042a75296a263a480925042503250a398a695a095a985859180915091503140318193a083526354915391439180919031))).map Grid.toRows)
private def box35051_13_gram43_run0 : Option (Grid 11) := box35051_13_gram43_run0Rows.map Grid.ofRows
private theorem box35051_13_gram43_run0_eq : (box35051_13_gram42_left.bind (run row35051Orientation.signs 8 0x6532534132505240542042a75296a263a480925042503250a398a695a095a985859180915091503140318193a083526354915391439180919031)) = box35051_13_gram43_run0 := by decide +kernel

private def box35051_13_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram43_run0.bind (run row35051Orientation.signs 8 0x6532534132505240542042a75296a263a480925042503250a398a695a095a98585918091509150314031))).map Grid.toRows)
private def box35051_13_gram43_run8 : Option (Grid 11) := box35051_13_gram43_run8Rows.map Grid.ofRows
private theorem box35051_13_gram43_run8_eq : (box35051_13_gram43_run0.bind (run row35051Orientation.signs 8 0x6532534132505240542042a75296a263a480925042503250a398a695a095a98585918091509150314031)) = box35051_13_gram43_run8 := by decide +kernel

private def box35051_13_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram43_run8.bind (run row35051Orientation.signs 8 0x6532534132505240542042a75296a263a480925042503250a398))).map Grid.toRows)
private def box35051_13_gram43_run16 : Option (Grid 11) := box35051_13_gram43_run16Rows.map Grid.ofRows
private theorem box35051_13_gram43_run16_eq : (box35051_13_gram43_run8.bind (run row35051Orientation.signs 8 0x6532534132505240542042a75296a263a480925042503250a398)) = box35051_13_gram43_run16 := by decide +kernel

private def box35051_13_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram43_run16.bind (run row35051Orientation.signs 5 0x65325341325052405420))).map Grid.toRows)
private def box35051_13_gram43_run24 : Option (Grid 11) := box35051_13_gram43_run24Rows.map Grid.ofRows
private theorem box35051_13_gram43_run24_eq : (box35051_13_gram43_run16.bind (run row35051Orientation.signs 5 0x65325341325052405420)) = box35051_13_gram43_run24 := by decide +kernel

private theorem box35051_13_gram43_run : box35051_13_gram42_left.bind (run row35051Orientation.signs 29 0x6532534132505240542042a75296a263a480925042503250a398a695a095a985859180915091503140318193a083526354915391439180919031) = box35051_13_gram43_run24 :=
  run_from_eq row35051Orientation.signs 8 21 0x6532534132505240542042a75296a263a480925042503250a398a695a095a985859180915091503140318193a083526354915391439180919031 box35051_13_gram43_run0_eq (run_from_eq row35051Orientation.signs 8 13 0x6532534132505240542042a75296a263a480925042503250a398a695a095a98585918091509150314031 box35051_13_gram43_run8_eq (run_from_eq row35051Orientation.signs 8 5 0x6532534132505240542042a75296a263a480925042503250a398 box35051_13_gram43_run16_eq (box35051_13_gram43_run24_eq)))

def box35051_13_gram43 : Tree 11 := .close 29 0x6532534132505240542042a75296a263a480925042503250a398a695a095a985859180915091503140318193a083526354915391439180919031
private theorem box35051_13_gram43_checked : box35051_13_gram43.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram43_run (by decide +kernel)

private def box35051_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram42_right.bind (run row35051Orientation.signs 5 0x80918193a08380919031))).map Grid.toRows)
private def box35051_13_gram44_run0 : Option (Grid 11) := box35051_13_gram44_run0Rows.map Grid.ofRows
private theorem box35051_13_gram44_run0_eq : (box35051_13_gram42_right.bind (run row35051Orientation.signs 5 0x80918193a08380919031)) = box35051_13_gram44_run0 := by decide +kernel

private theorem box35051_13_gram44_run : box35051_13_gram42_right.bind (run row35051Orientation.signs 5 0x80918193a08380919031) = box35051_13_gram44_run0 :=
  box35051_13_gram44_run0_eq

private def box35051_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram44_run0 0 0 5 9 (-113563485597301) false).map Grid.toRows)
private def box35051_13_gram44_left : Option (Grid 11) := box35051_13_gram44_leftRows.map Grid.ofRows
private theorem box35051_13_gram44_left_eq : splitChild? row35051Orientation.signs box35051_13_gram44_run0 0 0 5 9 (-113563485597301) false = box35051_13_gram44_left := by decide +kernel

private def box35051_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram44_run0 0 0 5 9 (-113563485597301) true).map Grid.toRows)
private def box35051_13_gram44_right : Option (Grid 11) := box35051_13_gram44_rightRows.map Grid.ofRows
private theorem box35051_13_gram44_right_eq : splitChild? row35051Orientation.signs box35051_13_gram44_run0 0 0 5 9 (-113563485597301) true = box35051_13_gram44_right := by decide +kernel

private def box35051_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram44_left.bind (run row35051Orientation.signs 4 0x86956195a9858593))).map Grid.toRows)
private def box35051_13_gram45_run0 : Option (Grid 11) := box35051_13_gram45_run0Rows.map Grid.ofRows
private theorem box35051_13_gram45_run0_eq : (box35051_13_gram44_left.bind (run row35051Orientation.signs 4 0x86956195a9858593)) = box35051_13_gram45_run0 := by decide +kernel

private theorem box35051_13_gram45_run : box35051_13_gram44_left.bind (run row35051Orientation.signs 4 0x86956195a9858593) = box35051_13_gram45_run0 :=
  box35051_13_gram45_run0_eq

private def box35051_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram45_run0 0 0 1 9 (85543338113293) false).map Grid.toRows)
private def box35051_13_gram45_left : Option (Grid 11) := box35051_13_gram45_leftRows.map Grid.ofRows
private theorem box35051_13_gram45_left_eq : splitChild? row35051Orientation.signs box35051_13_gram45_run0 0 0 1 9 (85543338113293) false = box35051_13_gram45_left := by decide +kernel

private def box35051_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram45_run0 0 0 1 9 (85543338113293) true).map Grid.toRows)
private def box35051_13_gram45_right : Option (Grid 11) := box35051_13_gram45_rightRows.map Grid.ofRows
private theorem box35051_13_gram45_right_eq : splitChild? row35051Orientation.signs box35051_13_gram45_run0 0 0 1 9 (85543338113293) true = box35051_13_gram45_right := by decide +kernel

private def box35051_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram45_left.bind (run row35051Orientation.signs 8 0x2180823032108261218082303210826121808491829180918261403121808230819386914391809150919031))).map Grid.toRows)
private def box35051_13_gram46_run0 : Option (Grid 11) := box35051_13_gram46_run0Rows.map Grid.ofRows
private theorem box35051_13_gram46_run0_eq : (box35051_13_gram45_left.bind (run row35051Orientation.signs 8 0x2180823032108261218082303210826121808491829180918261403121808230819386914391809150919031)) = box35051_13_gram46_run0 := by decide +kernel

private def box35051_13_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram46_run0.bind (run row35051Orientation.signs 8 0x21808230321082612180823032108261218084918291809182614031))).map Grid.toRows)
private def box35051_13_gram46_run8 : Option (Grid 11) := box35051_13_gram46_run8Rows.map Grid.ofRows
private theorem box35051_13_gram46_run8_eq : (box35051_13_gram46_run0.bind (run row35051Orientation.signs 8 0x21808230321082612180823032108261218084918291809182614031)) = box35051_13_gram46_run8 := by decide +kernel

private def box35051_13_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram46_run8.bind (run row35051Orientation.signs 6 0x218082303210826121808230))).map Grid.toRows)
private def box35051_13_gram46_run16 : Option (Grid 11) := box35051_13_gram46_run16Rows.map Grid.ofRows
private theorem box35051_13_gram46_run16_eq : (box35051_13_gram46_run8.bind (run row35051Orientation.signs 6 0x218082303210826121808230)) = box35051_13_gram46_run16 := by decide +kernel

private theorem box35051_13_gram46_run : box35051_13_gram45_left.bind (run row35051Orientation.signs 22 0x2180823032108261218082303210826121808491829180918261403121808230819386914391809150919031) = box35051_13_gram46_run16 :=
  run_from_eq row35051Orientation.signs 8 14 0x2180823032108261218082303210826121808491829180918261403121808230819386914391809150919031 box35051_13_gram46_run0_eq (run_from_eq row35051Orientation.signs 8 6 0x21808230321082612180823032108261218084918291809182614031 box35051_13_gram46_run8_eq (box35051_13_gram46_run16_eq))

private def box35051_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram46_run16 0 0 5 9 (-119738530567157) false).map Grid.toRows)
private def box35051_13_gram46_left : Option (Grid 11) := box35051_13_gram46_leftRows.map Grid.ofRows
private theorem box35051_13_gram46_left_eq : splitChild? row35051Orientation.signs box35051_13_gram46_run16 0 0 5 9 (-119738530567157) false = box35051_13_gram46_left := by decide +kernel

private def box35051_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram46_run16 0 0 5 9 (-119738530567157) true).map Grid.toRows)
private def box35051_13_gram46_right : Option (Grid 11) := box35051_13_gram46_rightRows.map Grid.ofRows
private theorem box35051_13_gram46_right_eq : splitChild? row35051Orientation.signs box35051_13_gram46_run16 0 0 5 9 (-119738530567157) true = box35051_13_gram46_right := by decide +kernel

private def box35051_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram46_left.bind (run row35051Orientation.signs 8 0x705475a354a37392709250927382a4729742a25192413241923142315021219092808240524042a7a386a186a695a274a2635263869192315490a980a4804280218082303210a386a695869563956195a095a9858593859154915091218082303210))).map Grid.toRows)
private def box35051_13_gram47_run0 : Option (Grid 11) := box35051_13_gram47_run0Rows.map Grid.ofRows
private theorem box35051_13_gram47_run0_eq : (box35051_13_gram46_left.bind (run row35051Orientation.signs 8 0x705475a354a37392709250927382a4729742a25192413241923142315021219092808240524042a7a386a186a695a274a2635263869192315490a980a4804280218082303210a386a695869563956195a095a9858593859154915091218082303210)) = box35051_13_gram47_run0 := by decide +kernel

private def box35051_13_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram47_run0.bind (run row35051Orientation.signs 8 0x705475a354a37392709250927382a4729742a25192413241923142315021219092808240524042a7a386a186a695a274a2635263869192315490a980a4804280218082303210a386a695869563956195a095))).map Grid.toRows)
private def box35051_13_gram47_run8 : Option (Grid 11) := box35051_13_gram47_run8Rows.map Grid.ofRows
private theorem box35051_13_gram47_run8_eq : (box35051_13_gram47_run0.bind (run row35051Orientation.signs 8 0x705475a354a37392709250927382a4729742a25192413241923142315021219092808240524042a7a386a186a695a274a2635263869192315490a980a4804280218082303210a386a695869563956195a095)) = box35051_13_gram47_run8 := by decide +kernel

private def box35051_13_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram47_run8.bind (run row35051Orientation.signs 8 0x705475a354a37392709250927382a4729742a25192413241923142315021219092808240524042a7a386a186a695a274a2635263869192315490a980a48042802180))).map Grid.toRows)
private def box35051_13_gram47_run16 : Option (Grid 11) := box35051_13_gram47_run16Rows.map Grid.ofRows
private theorem box35051_13_gram47_run16_eq : (box35051_13_gram47_run8.bind (run row35051Orientation.signs 8 0x705475a354a37392709250927382a4729742a25192413241923142315021219092808240524042a7a386a186a695a274a2635263869192315490a980a48042802180)) = box35051_13_gram47_run16 := by decide +kernel

private def box35051_13_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram47_run16.bind (run row35051Orientation.signs 8 0x705475a354a37392709250927382a4729742a25192413241923142315021219092808240524042a7a386a186a695a274a263))).map Grid.toRows)
private def box35051_13_gram47_run24 : Option (Grid 11) := box35051_13_gram47_run24Rows.map Grid.ofRows
private theorem box35051_13_gram47_run24_eq : (box35051_13_gram47_run16.bind (run row35051Orientation.signs 8 0x705475a354a37392709250927382a4729742a25192413241923142315021219092808240524042a7a386a186a695a274a263)) = box35051_13_gram47_run24 := by decide +kernel

private def box35051_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram47_run24.bind (run row35051Orientation.signs 8 0x705475a354a37392709250927382a4729742a2519241324192314231502121909280))).map Grid.toRows)
private def box35051_13_gram47_run32 : Option (Grid 11) := box35051_13_gram47_run32Rows.map Grid.ofRows
private theorem box35051_13_gram47_run32_eq : (box35051_13_gram47_run24.bind (run row35051Orientation.signs 8 0x705475a354a37392709250927382a4729742a2519241324192314231502121909280)) = box35051_13_gram47_run32 := by decide +kernel

private def box35051_13_gram47_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram47_run32.bind (run row35051Orientation.signs 8 0x705475a354a37392709250927382a4729742))).map Grid.toRows)
private def box35051_13_gram47_run40 : Option (Grid 11) := box35051_13_gram47_run40Rows.map Grid.ofRows
private theorem box35051_13_gram47_run40_eq : (box35051_13_gram47_run32.bind (run row35051Orientation.signs 8 0x705475a354a37392709250927382a4729742)) = box35051_13_gram47_run40 := by decide +kernel

private def box35051_13_gram47_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram47_run40.bind (run row35051Orientation.signs 1 0x7054))).map Grid.toRows)
private def box35051_13_gram47_run48 : Option (Grid 11) := box35051_13_gram47_run48Rows.map Grid.ofRows
private theorem box35051_13_gram47_run48_eq : (box35051_13_gram47_run40.bind (run row35051Orientation.signs 1 0x7054)) = box35051_13_gram47_run48 := by decide +kernel

private theorem box35051_13_gram47_run : box35051_13_gram46_left.bind (run row35051Orientation.signs 49 0x705475a354a37392709250927382a4729742a25192413241923142315021219092808240524042a7a386a186a695a274a2635263869192315490a980a4804280218082303210a386a695869563956195a095a9858593859154915091218082303210) = box35051_13_gram47_run48 :=
  run_from_eq row35051Orientation.signs 8 41 0x705475a354a37392709250927382a4729742a25192413241923142315021219092808240524042a7a386a186a695a274a2635263869192315490a980a4804280218082303210a386a695869563956195a095a9858593859154915091218082303210 box35051_13_gram47_run0_eq (run_from_eq row35051Orientation.signs 8 33 0x705475a354a37392709250927382a4729742a25192413241923142315021219092808240524042a7a386a186a695a274a2635263869192315490a980a4804280218082303210a386a695869563956195a095 box35051_13_gram47_run8_eq (run_from_eq row35051Orientation.signs 8 25 0x705475a354a37392709250927382a4729742a25192413241923142315021219092808240524042a7a386a186a695a274a2635263869192315490a980a48042802180 box35051_13_gram47_run16_eq (run_from_eq row35051Orientation.signs 8 17 0x705475a354a37392709250927382a4729742a25192413241923142315021219092808240524042a7a386a186a695a274a263 box35051_13_gram47_run24_eq (run_from_eq row35051Orientation.signs 8 9 0x705475a354a37392709250927382a4729742a2519241324192314231502121909280 box35051_13_gram47_run32_eq (run_from_eq row35051Orientation.signs 8 1 0x705475a354a37392709250927382a4729742 box35051_13_gram47_run40_eq (box35051_13_gram47_run48_eq))))))

def box35051_13_gram47 : Tree 11 := .close 49 0x705475a354a37392709250927382a4729742a25192413241923142315021219092808240524042a7a386a186a695a274a2635263869192315490a980a4804280218082303210a386a695869563956195a095a9858593859154915091218082303210
private theorem box35051_13_gram47_checked : box35051_13_gram47.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram47_run (by decide +kernel)

private def box35051_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram46_right.bind (run row35051Orientation.signs 8 0x542042a7a295a985a48554935263859153915091928154903210))).map Grid.toRows)
private def box35051_13_gram48_run0 : Option (Grid 11) := box35051_13_gram48_run0Rows.map Grid.ofRows
private theorem box35051_13_gram48_run0_eq : (box35051_13_gram46_right.bind (run row35051Orientation.signs 8 0x542042a7a295a985a48554935263859153915091928154903210)) = box35051_13_gram48_run0 := by decide +kernel

private def box35051_13_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram48_run0.bind (run row35051Orientation.signs 5 0x542042a7a295a985a485))).map Grid.toRows)
private def box35051_13_gram48_run8 : Option (Grid 11) := box35051_13_gram48_run8Rows.map Grid.ofRows
private theorem box35051_13_gram48_run8_eq : (box35051_13_gram48_run0.bind (run row35051Orientation.signs 5 0x542042a7a295a985a485)) = box35051_13_gram48_run8 := by decide +kernel

private theorem box35051_13_gram48_run : box35051_13_gram46_right.bind (run row35051Orientation.signs 13 0x542042a7a295a985a48554935263859153915091928154903210) = box35051_13_gram48_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x542042a7a295a985a48554935263859153915091928154903210 box35051_13_gram48_run0_eq (box35051_13_gram48_run8_eq)

def box35051_13_gram48 : Tree 11 := .close 13 0x542042a7a295a985a48554935263859153915091928154903210
private theorem box35051_13_gram48_checked : box35051_13_gram48.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram48_run (by decide +kernel)

def box35051_13_gram46 : Tree 11 := .split 22 0x2180823032108261218082303210826121808491829180918261403121808230819386914391809150919031 5 9 (-119738530567157) box35051_13_gram47 box35051_13_gram48
private theorem box35051_13_gram46_checked : box35051_13_gram46.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram46_run box35051_13_gram46_left_eq box35051_13_gram46_right_eq box35051_13_gram47_checked box35051_13_gram48_checked

private def box35051_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram45_right.bind (run row35051Orientation.signs 8 0xa07470929281824042a7a2638261a48097403210a386a695a09597848490a98021608740612060947062869180916481403182306195a095609481936453849154914391509140919031))).map Grid.toRows)
private def box35051_13_gram49_run0 : Option (Grid 11) := box35051_13_gram49_run0Rows.map Grid.ofRows
private theorem box35051_13_gram49_run0_eq : (box35051_13_gram45_right.bind (run row35051Orientation.signs 8 0xa07470929281824042a7a2638261a48097403210a386a695a09597848490a98021608740612060947062869180916481403182306195a095609481936453849154914391509140919031)) = box35051_13_gram49_run0 := by decide +kernel

private def box35051_13_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram49_run0.bind (run row35051Orientation.signs 8 0xa07470929281824042a7a2638261a48097403210a386a695a09597848490a98021608740612060947062869180916481403182306195a0956094))).map Grid.toRows)
private def box35051_13_gram49_run8 : Option (Grid 11) := box35051_13_gram49_run8Rows.map Grid.ofRows
private theorem box35051_13_gram49_run8_eq : (box35051_13_gram49_run0.bind (run row35051Orientation.signs 8 0xa07470929281824042a7a2638261a48097403210a386a695a09597848490a98021608740612060947062869180916481403182306195a0956094)) = box35051_13_gram49_run8 := by decide +kernel

private def box35051_13_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram49_run8.bind (run row35051Orientation.signs 8 0xa07470929281824042a7a2638261a48097403210a386a695a09597848490a98021608740612060947062))).map Grid.toRows)
private def box35051_13_gram49_run16 : Option (Grid 11) := box35051_13_gram49_run16Rows.map Grid.ofRows
private theorem box35051_13_gram49_run16_eq : (box35051_13_gram49_run8.bind (run row35051Orientation.signs 8 0xa07470929281824042a7a2638261a48097403210a386a695a09597848490a98021608740612060947062)) = box35051_13_gram49_run16 := by decide +kernel

private def box35051_13_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram49_run16.bind (run row35051Orientation.signs 8 0xa07470929281824042a7a2638261a48097403210a386a695a095))).map Grid.toRows)
private def box35051_13_gram49_run24 : Option (Grid 11) := box35051_13_gram49_run24Rows.map Grid.ofRows
private theorem box35051_13_gram49_run24_eq : (box35051_13_gram49_run16.bind (run row35051Orientation.signs 8 0xa07470929281824042a7a2638261a48097403210a386a695a095)) = box35051_13_gram49_run24 := by decide +kernel

private def box35051_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram49_run24.bind (run row35051Orientation.signs 5 0xa07470929281824042a7))).map Grid.toRows)
private def box35051_13_gram49_run32 : Option (Grid 11) := box35051_13_gram49_run32Rows.map Grid.ofRows
private theorem box35051_13_gram49_run32_eq : (box35051_13_gram49_run24.bind (run row35051Orientation.signs 5 0xa07470929281824042a7)) = box35051_13_gram49_run32 := by decide +kernel

private theorem box35051_13_gram49_run : box35051_13_gram45_right.bind (run row35051Orientation.signs 37 0xa07470929281824042a7a2638261a48097403210a386a695a09597848490a98021608740612060947062869180916481403182306195a095609481936453849154914391509140919031) = box35051_13_gram49_run32 :=
  run_from_eq row35051Orientation.signs 8 29 0xa07470929281824042a7a2638261a48097403210a386a695a09597848490a98021608740612060947062869180916481403182306195a095609481936453849154914391509140919031 box35051_13_gram49_run0_eq (run_from_eq row35051Orientation.signs 8 21 0xa07470929281824042a7a2638261a48097403210a386a695a09597848490a98021608740612060947062869180916481403182306195a0956094 box35051_13_gram49_run8_eq (run_from_eq row35051Orientation.signs 8 13 0xa07470929281824042a7a2638261a48097403210a386a695a09597848490a98021608740612060947062 box35051_13_gram49_run16_eq (run_from_eq row35051Orientation.signs 8 5 0xa07470929281824042a7a2638261a48097403210a386a695a095 box35051_13_gram49_run24_eq (box35051_13_gram49_run32_eq))))

def box35051_13_gram49 : Tree 11 := .close 37 0xa07470929281824042a7a2638261a48097403210a386a695a09597848490a98021608740612060947062869180916481403182306195a095609481936453849154914391509140919031
private theorem box35051_13_gram49_checked : box35051_13_gram49.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram49_run (by decide +kernel)

def box35051_13_gram45 : Tree 11 := .split 4 0x86956195a9858593 1 9 (85543338113293) box35051_13_gram46 box35051_13_gram49
private theorem box35051_13_gram45_checked : box35051_13_gram45.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram44_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram45_run box35051_13_gram45_left_eq box35051_13_gram45_right_eq box35051_13_gram46_checked box35051_13_gram49_checked

private def box35051_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram44_right.bind (run row35051Orientation.signs 8 0x542042a7a2965296a6955491a980a4809250a095a9858593526353915091))).map Grid.toRows)
private def box35051_13_gram50_run0 : Option (Grid 11) := box35051_13_gram50_run0Rows.map Grid.ofRows
private theorem box35051_13_gram50_run0_eq : (box35051_13_gram44_right.bind (run row35051Orientation.signs 8 0x542042a7a2965296a6955491a980a4809250a095a9858593526353915091)) = box35051_13_gram50_run0 := by decide +kernel

private def box35051_13_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram50_run0.bind (run row35051Orientation.signs 7 0x542042a7a2965296a6955491a980))).map Grid.toRows)
private def box35051_13_gram50_run8 : Option (Grid 11) := box35051_13_gram50_run8Rows.map Grid.ofRows
private theorem box35051_13_gram50_run8_eq : (box35051_13_gram50_run0.bind (run row35051Orientation.signs 7 0x542042a7a2965296a6955491a980)) = box35051_13_gram50_run8 := by decide +kernel

private theorem box35051_13_gram50_run : box35051_13_gram44_right.bind (run row35051Orientation.signs 15 0x542042a7a2965296a6955491a980a4809250a095a9858593526353915091) = box35051_13_gram50_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x542042a7a2965296a6955491a980a4809250a095a9858593526353915091 box35051_13_gram50_run0_eq (box35051_13_gram50_run8_eq)

def box35051_13_gram50 : Tree 11 := .close 15 0x542042a7a2965296a6955491a980a4809250a095a9858593526353915091
private theorem box35051_13_gram50_checked : box35051_13_gram50.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram50_run (by decide +kernel)

def box35051_13_gram44 : Tree 11 := .split 5 0x80918193a08380919031 5 9 (-113563485597301) box35051_13_gram45 box35051_13_gram50
private theorem box35051_13_gram44_checked : box35051_13_gram44.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram44_run box35051_13_gram44_left_eq box35051_13_gram44_right_eq box35051_13_gram45_checked box35051_13_gram50_checked

def box35051_13_gram42 : Tree 11 := .split 1 0x8593 1 9 (78277396461074) box35051_13_gram43 box35051_13_gram44
private theorem box35051_13_gram42_checked : box35051_13_gram42.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram42_run box35051_13_gram42_left_eq box35051_13_gram42_right_eq box35051_13_gram43_checked box35051_13_gram44_checked

def box35051_13_gram28 : Tree 11 := .split 0 0x0 5 9 (-125913575537012) box35051_13_gram29 box35051_13_gram42
private theorem box35051_13_gram28_checked : box35051_13_gram28.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram28_run box35051_13_gram28_left_eq box35051_13_gram28_right_eq box35051_13_gram29_checked box35051_13_gram42_checked

def box35051_13_gram10 : Tree 11 := .split 0 0x0 1 9 (63745513156635) box35051_13_gram11 box35051_13_gram28
private theorem box35051_13_gram10_checked : box35051_13_gram10.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram10_run box35051_13_gram10_left_eq box35051_13_gram10_right_eq box35051_13_gram11_checked box35051_13_gram28_checked

def box35051_13_gram2 : Tree 11 := .split 0 0x0 5 9 (-150613755416434) box35051_13_gram3 box35051_13_gram10
private theorem box35051_13_gram2_checked : box35051_13_gram2.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram2_run box35051_13_gram2_left_eq box35051_13_gram2_right_eq box35051_13_gram3_checked box35051_13_gram10_checked

private theorem box35051_13_gram51_run : box35051_13_gram1_right.bind (run row35051Orientation.signs 0 0x0) = box35051_13_gram1_right :=
  run_from_zero row35051Orientation.signs 0 box35051_13_gram1_right

private def box35051_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram1_right 0 0 5 9 (-131409778288991) false).map Grid.toRows)
private def box35051_13_gram51_left : Option (Grid 11) := box35051_13_gram51_leftRows.map Grid.ofRows
private theorem box35051_13_gram51_left_eq : splitChild? row35051Orientation.signs box35051_13_gram1_right 0 0 5 9 (-131409778288991) false = box35051_13_gram51_left := by decide +kernel

private def box35051_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram1_right 0 0 5 9 (-131409778288991) true).map Grid.toRows)
private def box35051_13_gram51_right : Option (Grid 11) := box35051_13_gram51_rightRows.map Grid.ofRows
private theorem box35051_13_gram51_right_eq : splitChild? row35051Orientation.signs box35051_13_gram1_right 0 0 5 9 (-131409778288991) true = box35051_13_gram51_right := by decide +kernel

private def box35051_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram51_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_13_gram52_run0 : Option (Grid 11) := box35051_13_gram52_run0Rows.map Grid.ofRows
private theorem box35051_13_gram52_run0_eq : (box35051_13_gram51_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_13_gram52_run0 := by decide +kernel

private theorem box35051_13_gram52_run : box35051_13_gram51_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_13_gram52_run0 :=
  box35051_13_gram52_run0_eq

def box35051_13_gram52 : Tree 11 := .close 1 0x9051
private theorem box35051_13_gram52_checked : box35051_13_gram52.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram52_run (by decide +kernel)

private theorem box35051_13_gram53_run : box35051_13_gram51_right.bind (run row35051Orientation.signs 0 0x0) = box35051_13_gram51_right :=
  run_from_zero row35051Orientation.signs 0 box35051_13_gram51_right

private def box35051_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram51_right 0 0 1 9 (121873046374391) false).map Grid.toRows)
private def box35051_13_gram53_left : Option (Grid 11) := box35051_13_gram53_leftRows.map Grid.ofRows
private theorem box35051_13_gram53_left_eq : splitChild? row35051Orientation.signs box35051_13_gram51_right 0 0 1 9 (121873046374391) false = box35051_13_gram53_left := by decide +kernel

private def box35051_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram51_right 0 0 1 9 (121873046374391) true).map Grid.toRows)
private def box35051_13_gram53_right : Option (Grid 11) := box35051_13_gram53_rightRows.map Grid.ofRows
private theorem box35051_13_gram53_right_eq : splitChild? row35051Orientation.signs box35051_13_gram51_right 0 0 1 9 (121873046374391) true = box35051_13_gram53_right := by decide +kernel

private def box35051_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram53_left.bind (run row35051Orientation.signs 4 0x4031819343919031))).map Grid.toRows)
private def box35051_13_gram54_run0 : Option (Grid 11) := box35051_13_gram54_run0Rows.map Grid.ofRows
private theorem box35051_13_gram54_run0_eq : (box35051_13_gram53_left.bind (run row35051Orientation.signs 4 0x4031819343919031)) = box35051_13_gram54_run0 := by decide +kernel

private theorem box35051_13_gram54_run : box35051_13_gram53_left.bind (run row35051Orientation.signs 4 0x4031819343919031) = box35051_13_gram54_run0 :=
  box35051_13_gram54_run0_eq

private def box35051_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram54_run0 0 0 5 9 (-116311586973290) false).map Grid.toRows)
private def box35051_13_gram54_left : Option (Grid 11) := box35051_13_gram54_leftRows.map Grid.ofRows
private theorem box35051_13_gram54_left_eq : splitChild? row35051Orientation.signs box35051_13_gram54_run0 0 0 5 9 (-116311586973290) false = box35051_13_gram54_left := by decide +kernel

private def box35051_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram54_run0 0 0 5 9 (-116311586973290) true).map Grid.toRows)
private def box35051_13_gram54_right : Option (Grid 11) := box35051_13_gram54_rightRows.map Grid.ofRows
private theorem box35051_13_gram54_right_eq : splitChild? row35051Orientation.signs box35051_13_gram54_run0 0 0 5 9 (-116311586973290) true = box35051_13_gram54_right := by decide +kernel

private def box35051_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram54_left.bind (run row35051Orientation.signs 7 0x706260946481a695869561958593))).map Grid.toRows)
private def box35051_13_gram55_run0 : Option (Grid 11) := box35051_13_gram55_run0Rows.map Grid.ofRows
private theorem box35051_13_gram55_run0_eq : (box35051_13_gram54_left.bind (run row35051Orientation.signs 7 0x706260946481a695869561958593)) = box35051_13_gram55_run0 := by decide +kernel

private theorem box35051_13_gram55_run : box35051_13_gram54_left.bind (run row35051Orientation.signs 7 0x706260946481a695869561958593) = box35051_13_gram55_run0 :=
  box35051_13_gram55_run0_eq

private def box35051_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram55_run0 0 0 1 9 (107341163069952) false).map Grid.toRows)
private def box35051_13_gram55_left : Option (Grid 11) := box35051_13_gram55_leftRows.map Grid.ofRows
private theorem box35051_13_gram55_left_eq : splitChild? row35051Orientation.signs box35051_13_gram55_run0 0 0 1 9 (107341163069952) false = box35051_13_gram55_left := by decide +kernel

private def box35051_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram55_run0 0 0 1 9 (107341163069952) true).map Grid.toRows)
private def box35051_13_gram55_right : Option (Grid 11) := box35051_13_gram55_rightRows.map Grid.ofRows
private theorem box35051_13_gram55_right_eq : splitChild? row35051Orientation.signs box35051_13_gram55_run0 0 0 1 9 (107341163069952) true = box35051_13_gram55_right := by decide +kernel

private def box35051_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram55_left.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186a695869192818261a0512190a98097406120a18660949784a983a653869192818261a0515341643154318490216087406120a386a186a6956094a983a653869180916481a381534140318230a186619584938193869154914391809150919031))).map Grid.toRows)
private def box35051_13_gram56_run0 : Option (Grid 11) := box35051_13_gram56_run0Rows.map Grid.ofRows
private theorem box35051_13_gram56_run0_eq : (box35051_13_gram55_left.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186a695869192818261a0512190a98097406120a18660949784a983a653869192818261a0515341643154318490216087406120a386a186a6956094a983a653869180916481a381534140318230a186619584938193869154914391809150919031)) = box35051_13_gram56_run0 := by decide +kernel

private def box35051_13_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram56_run0.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186a695869192818261a0512190a98097406120a18660949784a983a653869192818261a0515341643154318490216087406120a386a186a6956094a983a653869180916481a381534140318230a1866195))).map Grid.toRows)
private def box35051_13_gram56_run8 : Option (Grid 11) := box35051_13_gram56_run8Rows.map Grid.ofRows
private theorem box35051_13_gram56_run8_eq : (box35051_13_gram56_run0.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186a695869192818261a0512190a98097406120a18660949784a983a653869192818261a0515341643154318490216087406120a386a186a6956094a983a653869180916481a381534140318230a1866195)) = box35051_13_gram56_run8 := by decide +kernel

private def box35051_13_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram56_run8.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186a695869192818261a0512190a98097406120a18660949784a983a653869192818261a0515341643154318490216087406120a386a186a6956094a983a6538691))).map Grid.toRows)
private def box35051_13_gram56_run16 : Option (Grid 11) := box35051_13_gram56_run16Rows.map Grid.ofRows
private theorem box35051_13_gram56_run16_eq : (box35051_13_gram56_run8.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186a695869192818261a0512190a98097406120a18660949784a983a653869192818261a0515341643154318490216087406120a386a186a6956094a983a6538691)) = box35051_13_gram56_run16 := by decide +kernel

private def box35051_13_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram56_run16.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186a695869192818261a0512190a98097406120a18660949784a983a653869192818261a051534164315431849021608740))).map Grid.toRows)
private def box35051_13_gram56_run24 : Option (Grid 11) := box35051_13_gram56_run24Rows.map Grid.ofRows
private theorem box35051_13_gram56_run24_eq : (box35051_13_gram56_run16.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186a695869192818261a0512190a98097406120a18660949784a983a653869192818261a051534164315431849021608740)) = box35051_13_gram56_run24 := by decide +kernel

private def box35051_13_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram56_run24.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186a695869192818261a0512190a98097406120a18660949784a983a65386919281))).map Grid.toRows)
private def box35051_13_gram56_run32 : Option (Grid 11) := box35051_13_gram56_run32Rows.map Grid.ofRows
private theorem box35051_13_gram56_run32_eq : (box35051_13_gram56_run24.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186a695869192818261a0512190a98097406120a18660949784a983a65386919281)) = box35051_13_gram56_run32 := by decide +kernel

private def box35051_13_gram56_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram56_run32.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186a695869192818261a0512190a9809740))).map Grid.toRows)
private def box35051_13_gram56_run40 : Option (Grid 11) := box35051_13_gram56_run40Rows.map Grid.ofRows
private theorem box35051_13_gram56_run40_eq : (box35051_13_gram56_run32.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186a695869192818261a0512190a9809740)) = box35051_13_gram56_run40 := by decide +kernel

private def box35051_13_gram56_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram56_run40.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186))).map Grid.toRows)
private def box35051_13_gram56_run48 : Option (Grid 11) := box35051_13_gram56_run48Rows.map Grid.ofRows
private theorem box35051_13_gram56_run48_eq : (box35051_13_gram56_run40.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186)) = box35051_13_gram56_run48 := by decide +kernel

private def box35051_13_gram56_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram56_run48.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261))).map Grid.toRows)
private def box35051_13_gram56_run56 : Option (Grid 11) := box35051_13_gram56_run56Rows.map Grid.ofRows
private theorem box35051_13_gram56_run56_eq : (box35051_13_gram56_run48.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261)) = box35051_13_gram56_run56 := by decide +kernel

private def box35051_13_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram56_run56.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a9809280))).map Grid.toRows)
private def box35051_13_gram56_run64 : Option (Grid 11) := box35051_13_gram56_run64Rows.map Grid.ofRows
private theorem box35051_13_gram56_run64_eq : (box35051_13_gram56_run56.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a9809280)) = box35051_13_gram56_run64 := by decide +kernel

private def box35051_13_gram56_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram56_run64.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a263))).map Grid.toRows)
private def box35051_13_gram56_run72 : Option (Grid 11) := box35051_13_gram56_run72Rows.map Grid.ofRows
private theorem box35051_13_gram56_run72_eq : (box35051_13_gram56_run64.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a263)) = box35051_13_gram56_run72 := by decide +kernel

private def box35051_13_gram56_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram56_run72.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980))).map Grid.toRows)
private def box35051_13_gram56_run80 : Option (Grid 11) := box35051_13_gram56_run80Rows.map Grid.ofRows
private theorem box35051_13_gram56_run80_eq : (box35051_13_gram56_run72.bind (run row35051Orientation.signs 8 0xa083a3723291a2517341a19071902190a980)) = box35051_13_gram56_run80 := by decide +kernel

private def box35051_13_gram56_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram56_run80.bind (run row35051Orientation.signs 1 0xa083))).map Grid.toRows)
private def box35051_13_gram56_run88 : Option (Grid 11) := box35051_13_gram56_run88Rows.map Grid.ofRows
private theorem box35051_13_gram56_run88_eq : (box35051_13_gram56_run80.bind (run row35051Orientation.signs 1 0xa083)) = box35051_13_gram56_run88 := by decide +kernel

private theorem box35051_13_gram56_run : box35051_13_gram55_left.bind (run row35051Orientation.signs 89 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186a695869192818261a0512190a98097406120a18660949784a983a653869192818261a0515341643154318490216087406120a386a186a6956094a983a653869180916481a381534140318230a186619584938193869154914391809150919031) = box35051_13_gram56_run88 :=
  run_from_eq row35051Orientation.signs 8 81 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186a695869192818261a0512190a98097406120a18660949784a983a653869192818261a0515341643154318490216087406120a386a186a6956094a983a653869180916481a381534140318230a186619584938193869154914391809150919031 box35051_13_gram56_run0_eq (run_from_eq row35051Orientation.signs 8 73 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186a695869192818261a0512190a98097406120a18660949784a983a653869192818261a0515341643154318490216087406120a386a186a6956094a983a653869180916481a381534140318230a1866195 box35051_13_gram56_run8_eq (run_from_eq row35051Orientation.signs 8 65 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186a695869192818261a0512190a98097406120a18660949784a983a653869192818261a0515341643154318490216087406120a386a186a6956094a983a6538691 box35051_13_gram56_run16_eq (run_from_eq row35051Orientation.signs 8 57 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186a695869192818261a0512190a98097406120a18660949784a983a653869192818261a051534164315431849021608740 box35051_13_gram56_run24_eq (run_from_eq row35051Orientation.signs 8 49 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186a695869192818261a0512190a98097406120a18660949784a983a65386919281 box35051_13_gram56_run32_eq (run_from_eq row35051Orientation.signs 8 41 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186a695869192818261a0512190a9809740 box35051_13_gram56_run40_eq (run_from_eq row35051Orientation.signs 8 33 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186 box35051_13_gram56_run48_eq (run_from_eq row35051Orientation.signs 8 25 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261 box35051_13_gram56_run56_eq (run_from_eq row35051Orientation.signs 8 17 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a9809280 box35051_13_gram56_run64_eq (run_from_eq row35051Orientation.signs 8 9 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a263 box35051_13_gram56_run72_eq (run_from_eq row35051Orientation.signs 8 1 0xa083a3723291a2517341a19071902190a980 box35051_13_gram56_run80_eq (box35051_13_gram56_run88_eq)))))))))))

def box35051_13_gram56 : Tree 11 := .close 89 0xa083a3723291a2517341a19071902190a980974092405240321042a75296a074a2637092928192314231a4902190a980928032808240321042a7a386a695a2633261a0519231a4902190a9803210a386a186a695869192818261a0512190a98097406120a18660949784a983a653869192818261a0515341643154318490216087406120a386a186a6956094a983a653869180916481a381534140318230a186619584938193869154914391809150919031
private theorem box35051_13_gram56_checked : box35051_13_gram56.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram55_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram56_run (by decide +kernel)

private def box35051_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram55_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_13_gram57_run0 : Option (Grid 11) := box35051_13_gram57_run0Rows.map Grid.ofRows
private theorem box35051_13_gram57_run0_eq : (box35051_13_gram55_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_13_gram57_run0 := by decide +kernel

private theorem box35051_13_gram57_run : box35051_13_gram55_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_13_gram57_run0 :=
  box35051_13_gram57_run0_eq

def box35051_13_gram57 : Tree 11 := .close 1 0x9051
private theorem box35051_13_gram57_checked : box35051_13_gram57.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram55_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram57_run (by decide +kernel)

def box35051_13_gram55 : Tree 11 := .split 7 0x706260946481a695869561958593 1 9 (107341163069952) box35051_13_gram56 box35051_13_gram57
private theorem box35051_13_gram55_checked : box35051_13_gram55.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram55_run box35051_13_gram55_left_eq box35051_13_gram55_right_eq box35051_13_gram56_checked box35051_13_gram57_checked

private def box35051_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram54_right.bind (run row35051Orientation.signs 4 0x86956195a9858593))).map Grid.toRows)
private def box35051_13_gram58_run0 : Option (Grid 11) := box35051_13_gram58_run0Rows.map Grid.ofRows
private theorem box35051_13_gram58_run0_eq : (box35051_13_gram54_right.bind (run row35051Orientation.signs 4 0x86956195a9858593)) = box35051_13_gram58_run0 := by decide +kernel

private theorem box35051_13_gram58_run : box35051_13_gram54_right.bind (run row35051Orientation.signs 4 0x86956195a9858593) = box35051_13_gram58_run0 :=
  box35051_13_gram58_run0_eq

private def box35051_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram58_run0 0 0 1 9 (107341163069952) false).map Grid.toRows)
private def box35051_13_gram58_left : Option (Grid 11) := box35051_13_gram58_leftRows.map Grid.ofRows
private theorem box35051_13_gram58_left_eq : splitChild? row35051Orientation.signs box35051_13_gram58_run0 0 0 1 9 (107341163069952) false = box35051_13_gram58_left := by decide +kernel

private def box35051_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram58_run0 0 0 1 9 (107341163069952) true).map Grid.toRows)
private def box35051_13_gram58_right : Option (Grid 11) := box35051_13_gram58_rightRows.map Grid.ofRows
private theorem box35051_13_gram58_right_eq : splitChild? row35051Orientation.signs box35051_13_gram58_run0 0 0 1 9 (107341163069952) true = box35051_13_gram58_right := by decide +kernel

private def box35051_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram58_left.bind (run row35051Orientation.signs 8 0x87417394719497409784874070628490609480916481403184938193a0834391809150919031))).map Grid.toRows)
private def box35051_13_gram59_run0 : Option (Grid 11) := box35051_13_gram59_run0Rows.map Grid.ofRows
private theorem box35051_13_gram59_run0_eq : (box35051_13_gram58_left.bind (run row35051Orientation.signs 8 0x87417394719497409784874070628490609480916481403184938193a0834391809150919031)) = box35051_13_gram59_run0 := by decide +kernel

private def box35051_13_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram59_run0.bind (run row35051Orientation.signs 8 0x87417394719497409784874070628490609480916481))).map Grid.toRows)
private def box35051_13_gram59_run8 : Option (Grid 11) := box35051_13_gram59_run8Rows.map Grid.ofRows
private theorem box35051_13_gram59_run8_eq : (box35051_13_gram59_run0.bind (run row35051Orientation.signs 8 0x87417394719497409784874070628490609480916481)) = box35051_13_gram59_run8 := by decide +kernel

private def box35051_13_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram59_run8.bind (run row35051Orientation.signs 3 0x874173947194))).map Grid.toRows)
private def box35051_13_gram59_run16 : Option (Grid 11) := box35051_13_gram59_run16Rows.map Grid.ofRows
private theorem box35051_13_gram59_run16_eq : (box35051_13_gram59_run8.bind (run row35051Orientation.signs 3 0x874173947194)) = box35051_13_gram59_run16 := by decide +kernel

private theorem box35051_13_gram59_run : box35051_13_gram58_left.bind (run row35051Orientation.signs 19 0x87417394719497409784874070628490609480916481403184938193a0834391809150919031) = box35051_13_gram59_run16 :=
  run_from_eq row35051Orientation.signs 8 11 0x87417394719497409784874070628490609480916481403184938193a0834391809150919031 box35051_13_gram59_run0_eq (run_from_eq row35051Orientation.signs 8 3 0x87417394719497409784874070628490609480916481 box35051_13_gram59_run8_eq (box35051_13_gram59_run16_eq))

private def box35051_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram59_run16 0 0 5 9 (-108762491315440) false).map Grid.toRows)
private def box35051_13_gram59_left : Option (Grid 11) := box35051_13_gram59_leftRows.map Grid.ofRows
private theorem box35051_13_gram59_left_eq : splitChild? row35051Orientation.signs box35051_13_gram59_run16 0 0 5 9 (-108762491315440) false = box35051_13_gram59_left := by decide +kernel

private def box35051_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram59_run16 0 0 5 9 (-108762491315440) true).map Grid.toRows)
private def box35051_13_gram59_right : Option (Grid 11) := box35051_13_gram59_rightRows.map Grid.ofRows
private theorem box35051_13_gram59_right_eq : splitChild? row35051Orientation.signs box35051_13_gram59_run16 0 0 5 9 (-108762491315440) true = box35051_13_gram59_right := by decide +kernel

private def box35051_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram59_left.bind (run row35051Orientation.signs 8 0x32102160a69560946481a980869563956195a095))).map Grid.toRows)
private def box35051_13_gram60_run0 : Option (Grid 11) := box35051_13_gram60_run0Rows.map Grid.ofRows
private theorem box35051_13_gram60_run0_eq : (box35051_13_gram59_left.bind (run row35051Orientation.signs 8 0x32102160a69560946481a980869563956195a095)) = box35051_13_gram60_run0 := by decide +kernel

private def box35051_13_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram60_run0.bind (run row35051Orientation.signs 2 0x32102160))).map Grid.toRows)
private def box35051_13_gram60_run8 : Option (Grid 11) := box35051_13_gram60_run8Rows.map Grid.ofRows
private theorem box35051_13_gram60_run8_eq : (box35051_13_gram60_run0.bind (run row35051Orientation.signs 2 0x32102160)) = box35051_13_gram60_run8 := by decide +kernel

private theorem box35051_13_gram60_run : box35051_13_gram59_left.bind (run row35051Orientation.signs 10 0x32102160a69560946481a980869563956195a095) = box35051_13_gram60_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x32102160a69560946481a980869563956195a095 box35051_13_gram60_run0_eq (box35051_13_gram60_run8_eq)

private def box35051_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram60_run8 0 0 1 9 (100075221417732) false).map Grid.toRows)
private def box35051_13_gram60_left : Option (Grid 11) := box35051_13_gram60_leftRows.map Grid.ofRows
private theorem box35051_13_gram60_left_eq : splitChild? row35051Orientation.signs box35051_13_gram60_run8 0 0 1 9 (100075221417732) false = box35051_13_gram60_left := by decide +kernel

private def box35051_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram60_run8 0 0 1 9 (100075221417732) true).map Grid.toRows)
private def box35051_13_gram60_right : Option (Grid 11) := box35051_13_gram60_rightRows.map Grid.ofRows
private theorem box35051_13_gram60_right_eq : splitChild? row35051Orientation.signs box35051_13_gram60_run8 0 0 1 9 (100075221417732) true = box35051_13_gram60_right := by decide +kernel

private def box35051_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram60_left.bind (run row35051Orientation.signs 8 0x328082403240321042a7a26382614031a490a980216082306120a386a095609486914391809150919031))).map Grid.toRows)
private def box35051_13_gram61_run0 : Option (Grid 11) := box35051_13_gram61_run0Rows.map Grid.ofRows
private theorem box35051_13_gram61_run0_eq : (box35051_13_gram60_left.bind (run row35051Orientation.signs 8 0x328082403240321042a7a26382614031a490a980216082306120a386a095609486914391809150919031)) = box35051_13_gram61_run0 := by decide +kernel

private def box35051_13_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram61_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a26382614031a490a980216082306120))).map Grid.toRows)
private def box35051_13_gram61_run8 : Option (Grid 11) := box35051_13_gram61_run8Rows.map Grid.ofRows
private theorem box35051_13_gram61_run8_eq : (box35051_13_gram61_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a26382614031a490a980216082306120)) = box35051_13_gram61_run8 := by decide +kernel

private def box35051_13_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram61_run8.bind (run row35051Orientation.signs 5 0x328082403240321042a7))).map Grid.toRows)
private def box35051_13_gram61_run16 : Option (Grid 11) := box35051_13_gram61_run16Rows.map Grid.ofRows
private theorem box35051_13_gram61_run16_eq : (box35051_13_gram61_run8.bind (run row35051Orientation.signs 5 0x328082403240321042a7)) = box35051_13_gram61_run16 := by decide +kernel

private theorem box35051_13_gram61_run : box35051_13_gram60_left.bind (run row35051Orientation.signs 21 0x328082403240321042a7a26382614031a490a980216082306120a386a095609486914391809150919031) = box35051_13_gram61_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0x328082403240321042a7a26382614031a490a980216082306120a386a095609486914391809150919031 box35051_13_gram61_run0_eq (run_from_eq row35051Orientation.signs 8 5 0x328082403240321042a7a26382614031a490a980216082306120 box35051_13_gram61_run8_eq (box35051_13_gram61_run16_eq))

def box35051_13_gram61 : Tree 11 := .close 21 0x328082403240321042a7a26382614031a490a980216082306120a386a095609486914391809150919031
private theorem box35051_13_gram61_checked : box35051_13_gram61.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram60_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram61_run (by decide +kernel)

private def box35051_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram60_right.bind (run row35051Orientation.signs 8 0x842042a7a26382614031a4908490a9808230a386869563956195a095859153914391809150919031))).map Grid.toRows)
private def box35051_13_gram62_run0 : Option (Grid 11) := box35051_13_gram62_run0Rows.map Grid.ofRows
private theorem box35051_13_gram62_run0_eq : (box35051_13_gram60_right.bind (run row35051Orientation.signs 8 0x842042a7a26382614031a4908490a9808230a386869563956195a095859153914391809150919031)) = box35051_13_gram62_run0 := by decide +kernel

private def box35051_13_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram62_run0.bind (run row35051Orientation.signs 8 0x842042a7a26382614031a4908490a9808230a38686956395))).map Grid.toRows)
private def box35051_13_gram62_run8 : Option (Grid 11) := box35051_13_gram62_run8Rows.map Grid.ofRows
private theorem box35051_13_gram62_run8_eq : (box35051_13_gram62_run0.bind (run row35051Orientation.signs 8 0x842042a7a26382614031a4908490a9808230a38686956395)) = box35051_13_gram62_run8 := by decide +kernel

private def box35051_13_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram62_run8.bind (run row35051Orientation.signs 4 0x842042a7a2638261))).map Grid.toRows)
private def box35051_13_gram62_run16 : Option (Grid 11) := box35051_13_gram62_run16Rows.map Grid.ofRows
private theorem box35051_13_gram62_run16_eq : (box35051_13_gram62_run8.bind (run row35051Orientation.signs 4 0x842042a7a2638261)) = box35051_13_gram62_run16 := by decide +kernel

private theorem box35051_13_gram62_run : box35051_13_gram60_right.bind (run row35051Orientation.signs 20 0x842042a7a26382614031a4908490a9808230a386869563956195a095859153914391809150919031) = box35051_13_gram62_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x842042a7a26382614031a4908490a9808230a386869563956195a095859153914391809150919031 box35051_13_gram62_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x842042a7a26382614031a4908490a9808230a38686956395 box35051_13_gram62_run8_eq (box35051_13_gram62_run16_eq))

def box35051_13_gram62 : Tree 11 := .close 20 0x842042a7a26382614031a4908490a9808230a386869563956195a095859153914391809150919031
private theorem box35051_13_gram62_checked : box35051_13_gram62.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram62_run (by decide +kernel)

def box35051_13_gram60 : Tree 11 := .split 10 0x32102160a69560946481a980869563956195a095 1 9 (100075221417732) box35051_13_gram61 box35051_13_gram62
private theorem box35051_13_gram60_checked : box35051_13_gram60.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram59_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram60_run box35051_13_gram60_left_eq box35051_13_gram60_right_eq box35051_13_gram61_checked box35051_13_gram62_checked

private def box35051_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram59_right.bind (run row35051Orientation.signs 8 0xa398a695a980a095a98075a8a09585935490))).map Grid.toRows)
private def box35051_13_gram63_run0 : Option (Grid 11) := box35051_13_gram63_run0Rows.map Grid.ofRows
private theorem box35051_13_gram63_run0_eq : (box35051_13_gram59_right.bind (run row35051Orientation.signs 8 0xa398a695a980a095a98075a8a09585935490)) = box35051_13_gram63_run0 := by decide +kernel

private def box35051_13_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram63_run0.bind (run row35051Orientation.signs 1 0xa398))).map Grid.toRows)
private def box35051_13_gram63_run8 : Option (Grid 11) := box35051_13_gram63_run8Rows.map Grid.ofRows
private theorem box35051_13_gram63_run8_eq : (box35051_13_gram63_run0.bind (run row35051Orientation.signs 1 0xa398)) = box35051_13_gram63_run8 := by decide +kernel

private theorem box35051_13_gram63_run : box35051_13_gram59_right.bind (run row35051Orientation.signs 9 0xa398a695a980a095a98075a8a09585935490) = box35051_13_gram63_run8 :=
  run_from_eq row35051Orientation.signs 8 1 0xa398a695a980a095a98075a8a09585935490 box35051_13_gram63_run0_eq (box35051_13_gram63_run8_eq)

private def box35051_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram63_run8 0 0 1 9 (100075221417732) false).map Grid.toRows)
private def box35051_13_gram63_left : Option (Grid 11) := box35051_13_gram63_leftRows.map Grid.ofRows
private theorem box35051_13_gram63_left_eq : splitChild? row35051Orientation.signs box35051_13_gram63_run8 0 0 1 9 (100075221417732) false = box35051_13_gram63_left := by decide +kernel

private def box35051_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram63_run8 0 0 1 9 (100075221417732) true).map Grid.toRows)
private def box35051_13_gram63_right : Option (Grid 11) := box35051_13_gram63_rightRows.map Grid.ofRows
private theorem box35051_13_gram63_right_eq : splitChild? row35051Orientation.signs box35051_13_gram63_run8 0 0 1 9 (100075221417732) true = box35051_13_gram63_right := by decide +kernel

private def box35051_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram63_left.bind (run row35051Orientation.signs 8 0xa07470624031a480762070a8a095609584934391809150919031))).map Grid.toRows)
private def box35051_13_gram64_run0 : Option (Grid 11) := box35051_13_gram64_run0Rows.map Grid.ofRows
private theorem box35051_13_gram64_run0_eq : (box35051_13_gram63_left.bind (run row35051Orientation.signs 8 0xa07470624031a480762070a8a095609584934391809150919031)) = box35051_13_gram64_run0 := by decide +kernel

private def box35051_13_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram64_run0.bind (run row35051Orientation.signs 5 0xa07470624031a4807620))).map Grid.toRows)
private def box35051_13_gram64_run8 : Option (Grid 11) := box35051_13_gram64_run8Rows.map Grid.ofRows
private theorem box35051_13_gram64_run8_eq : (box35051_13_gram64_run0.bind (run row35051Orientation.signs 5 0xa07470624031a4807620)) = box35051_13_gram64_run8 := by decide +kernel

private theorem box35051_13_gram64_run : box35051_13_gram63_left.bind (run row35051Orientation.signs 13 0xa07470624031a480762070a8a095609584934391809150919031) = box35051_13_gram64_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0xa07470624031a480762070a8a095609584934391809150919031 box35051_13_gram64_run0_eq (box35051_13_gram64_run8_eq)

def box35051_13_gram64 : Tree 11 := .close 13 0xa07470624031a480762070a8a095609584934391809150919031
private theorem box35051_13_gram64_checked : box35051_13_gram64.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram64_run (by decide +kernel)

private def box35051_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram63_right.bind (run row35051Orientation.signs 8 0x40a77062a490a980762070a9a095609476a364814031a980639561957354549153914391809150919031))).map Grid.toRows)
private def box35051_13_gram65_run0 : Option (Grid 11) := box35051_13_gram65_run0Rows.map Grid.ofRows
private theorem box35051_13_gram65_run0_eq : (box35051_13_gram63_right.bind (run row35051Orientation.signs 8 0x40a77062a490a980762070a9a095609476a364814031a980639561957354549153914391809150919031)) = box35051_13_gram65_run0 := by decide +kernel

private def box35051_13_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram65_run0.bind (run row35051Orientation.signs 8 0x40a77062a490a980762070a9a095609476a364814031a9806395))).map Grid.toRows)
private def box35051_13_gram65_run8 : Option (Grid 11) := box35051_13_gram65_run8Rows.map Grid.ofRows
private theorem box35051_13_gram65_run8_eq : (box35051_13_gram65_run0.bind (run row35051Orientation.signs 8 0x40a77062a490a980762070a9a095609476a364814031a9806395)) = box35051_13_gram65_run8 := by decide +kernel

private def box35051_13_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram65_run8.bind (run row35051Orientation.signs 5 0x40a77062a490a9807620))).map Grid.toRows)
private def box35051_13_gram65_run16 : Option (Grid 11) := box35051_13_gram65_run16Rows.map Grid.ofRows
private theorem box35051_13_gram65_run16_eq : (box35051_13_gram65_run8.bind (run row35051Orientation.signs 5 0x40a77062a490a9807620)) = box35051_13_gram65_run16 := by decide +kernel

private theorem box35051_13_gram65_run : box35051_13_gram63_right.bind (run row35051Orientation.signs 21 0x40a77062a490a980762070a9a095609476a364814031a980639561957354549153914391809150919031) = box35051_13_gram65_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0x40a77062a490a980762070a9a095609476a364814031a980639561957354549153914391809150919031 box35051_13_gram65_run0_eq (run_from_eq row35051Orientation.signs 8 5 0x40a77062a490a980762070a9a095609476a364814031a9806395 box35051_13_gram65_run8_eq (box35051_13_gram65_run16_eq))

def box35051_13_gram65 : Tree 11 := .close 21 0x40a77062a490a980762070a9a095609476a364814031a980639561957354549153914391809150919031
private theorem box35051_13_gram65_checked : box35051_13_gram65.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram65_run (by decide +kernel)

def box35051_13_gram63 : Tree 11 := .split 9 0xa398a695a980a095a98075a8a09585935490 1 9 (100075221417732) box35051_13_gram64 box35051_13_gram65
private theorem box35051_13_gram63_checked : box35051_13_gram63.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram63_run box35051_13_gram63_left_eq box35051_13_gram63_right_eq box35051_13_gram64_checked box35051_13_gram65_checked

def box35051_13_gram59 : Tree 11 := .split 19 0x87417394719497409784874070628490609480916481403184938193a0834391809150919031 5 9 (-108762491315440) box35051_13_gram60 box35051_13_gram63
private theorem box35051_13_gram59_checked : box35051_13_gram59.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram59_run box35051_13_gram59_left_eq box35051_13_gram59_right_eq box35051_13_gram60_checked box35051_13_gram63_checked

private def box35051_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram58_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a490a98087403210a398a6956395a0957062809153414031a98021505210a095609484938193a0835263645354914391809150919031))).map Grid.toRows)
private def box35051_13_gram66_run0 : Option (Grid 11) := box35051_13_gram66_run0Rows.map Grid.ofRows
private theorem box35051_13_gram66_run0_eq : (box35051_13_gram58_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a490a98087403210a398a6956395a0957062809153414031a98021505210a095609484938193a0835263645354914391809150919031)) = box35051_13_gram66_run0 := by decide +kernel

private def box35051_13_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram66_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a490a98087403210a398a6956395a0957062809153414031a98021505210a095609484938193))).map Grid.toRows)
private def box35051_13_gram66_run8 : Option (Grid 11) := box35051_13_gram66_run8Rows.map Grid.ofRows
private theorem box35051_13_gram66_run8_eq : (box35051_13_gram66_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a490a98087403210a398a6956395a0957062809153414031a98021505210a095609484938193)) = box35051_13_gram66_run8 := by decide +kernel

private def box35051_13_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram66_run8.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a490a98087403210a398a6956395a095706280915341))).map Grid.toRows)
private def box35051_13_gram66_run16 : Option (Grid 11) := box35051_13_gram66_run16Rows.map Grid.ofRows
private theorem box35051_13_gram66_run16_eq : (box35051_13_gram66_run8.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a490a98087403210a398a6956395a095706280915341)) = box35051_13_gram66_run16 := by decide +kernel

private def box35051_13_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram66_run16.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a490a9808740))).map Grid.toRows)
private def box35051_13_gram66_run24 : Option (Grid 11) := box35051_13_gram66_run24Rows.map Grid.ofRows
private theorem box35051_13_gram66_run24_eq : (box35051_13_gram66_run16.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a490a9808740)) = box35051_13_gram66_run24 := by decide +kernel

private def box35051_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram66_run24.bind (run row35051Orientation.signs 1 0x3280))).map Grid.toRows)
private def box35051_13_gram66_run32 : Option (Grid 11) := box35051_13_gram66_run32Rows.map Grid.ofRows
private theorem box35051_13_gram66_run32_eq : (box35051_13_gram66_run24.bind (run row35051Orientation.signs 1 0x3280)) = box35051_13_gram66_run32 := by decide +kernel

private theorem box35051_13_gram66_run : box35051_13_gram58_right.bind (run row35051Orientation.signs 33 0x32808240324082a742a7a263a490a98087403210a398a6956395a0957062809153414031a98021505210a095609484938193a0835263645354914391809150919031) = box35051_13_gram66_run32 :=
  run_from_eq row35051Orientation.signs 8 25 0x32808240324082a742a7a263a490a98087403210a398a6956395a0957062809153414031a98021505210a095609484938193a0835263645354914391809150919031 box35051_13_gram66_run0_eq (run_from_eq row35051Orientation.signs 8 17 0x32808240324082a742a7a263a490a98087403210a398a6956395a0957062809153414031a98021505210a095609484938193 box35051_13_gram66_run8_eq (run_from_eq row35051Orientation.signs 8 9 0x32808240324082a742a7a263a490a98087403210a398a6956395a095706280915341 box35051_13_gram66_run16_eq (run_from_eq row35051Orientation.signs 8 1 0x32808240324082a742a7a263a490a9808740 box35051_13_gram66_run24_eq (box35051_13_gram66_run32_eq))))

def box35051_13_gram66 : Tree 11 := .close 33 0x32808240324082a742a7a263a490a98087403210a398a6956395a0957062809153414031a98021505210a095609484938193a0835263645354914391809150919031
private theorem box35051_13_gram66_checked : box35051_13_gram66.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram58_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram66_run (by decide +kernel)

def box35051_13_gram58 : Tree 11 := .split 4 0x86956195a9858593 1 9 (107341163069952) box35051_13_gram59 box35051_13_gram66
private theorem box35051_13_gram58_checked : box35051_13_gram58.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram58_run box35051_13_gram58_left_eq box35051_13_gram58_right_eq box35051_13_gram59_checked box35051_13_gram66_checked

def box35051_13_gram54 : Tree 11 := .split 4 0x4031819343919031 5 9 (-116311586973290) box35051_13_gram55 box35051_13_gram58
private theorem box35051_13_gram54_checked : box35051_13_gram54.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram53_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram54_run box35051_13_gram54_left_eq box35051_13_gram54_right_eq box35051_13_gram55_checked box35051_13_gram58_checked

private def box35051_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram53_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_13_gram67_run0 : Option (Grid 11) := box35051_13_gram67_run0Rows.map Grid.ofRows
private theorem box35051_13_gram67_run0_eq : (box35051_13_gram53_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_13_gram67_run0 := by decide +kernel

private theorem box35051_13_gram67_run : box35051_13_gram53_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_13_gram67_run0 :=
  box35051_13_gram67_run0_eq

def box35051_13_gram67 : Tree 11 := .close 1 0x9051
private theorem box35051_13_gram67_checked : box35051_13_gram67.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram67_run (by decide +kernel)

def box35051_13_gram53 : Tree 11 := .split 0 0x0 1 9 (121873046374391) box35051_13_gram54 box35051_13_gram67
private theorem box35051_13_gram53_checked : box35051_13_gram53.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram51_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram53_run box35051_13_gram53_left_eq box35051_13_gram53_right_eq box35051_13_gram54_checked box35051_13_gram67_checked

def box35051_13_gram51 : Tree 11 := .split 0 0x0 5 9 (-131409778288991) box35051_13_gram52 box35051_13_gram53
private theorem box35051_13_gram51_checked : box35051_13_gram51.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram51_run box35051_13_gram51_left_eq box35051_13_gram51_right_eq box35051_13_gram52_checked box35051_13_gram53_checked

def box35051_13_gram1 : Tree 11 := .split 1 0x5296 1 9 (92809279765513) box35051_13_gram2 box35051_13_gram51
private theorem box35051_13_gram1_checked : box35051_13_gram1.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram1_run box35051_13_gram1_left_eq box35051_13_gram1_right_eq box35051_13_gram2_checked box35051_13_gram51_checked

private theorem box35051_13_gram68_run : box35051_13_gram0_right.bind (run row35051Orientation.signs 0 0x0) = box35051_13_gram0_right :=
  run_from_zero row35051Orientation.signs 0 box35051_13_gram0_right

private def box35051_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram0_right 0 0 1 9 (117458795701022) false).map Grid.toRows)
private def box35051_13_gram68_left : Option (Grid 11) := box35051_13_gram68_leftRows.map Grid.ofRows
private theorem box35051_13_gram68_left_eq : splitChild? row35051Orientation.signs box35051_13_gram0_right 0 0 1 9 (117458795701022) false = box35051_13_gram68_left := by decide +kernel

private def box35051_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram0_right 0 0 1 9 (117458795701022) true).map Grid.toRows)
private def box35051_13_gram68_right : Option (Grid 11) := box35051_13_gram68_rightRows.map Grid.ofRows
private theorem box35051_13_gram68_right_eq : splitChild? row35051Orientation.signs box35051_13_gram0_right 0 0 1 9 (117458795701022) true = box35051_13_gram68_right := by decide +kernel

private theorem box35051_13_gram69_run : box35051_13_gram68_left.bind (run row35051Orientation.signs 0 0x0) = box35051_13_gram68_left :=
  run_from_zero row35051Orientation.signs 0 box35051_13_gram68_left

private def box35051_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram68_left 0 0 5 9 (-51702171059240) false).map Grid.toRows)
private def box35051_13_gram69_left : Option (Grid 11) := box35051_13_gram69_leftRows.map Grid.ofRows
private theorem box35051_13_gram69_left_eq : splitChild? row35051Orientation.signs box35051_13_gram68_left 0 0 5 9 (-51702171059240) false = box35051_13_gram69_left := by decide +kernel

private def box35051_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram68_left 0 0 5 9 (-51702171059240) true).map Grid.toRows)
private def box35051_13_gram69_right : Option (Grid 11) := box35051_13_gram69_rightRows.map Grid.ofRows
private theorem box35051_13_gram69_right_eq : splitChild? row35051Orientation.signs box35051_13_gram68_left 0 0 5 9 (-51702171059240) true = box35051_13_gram69_right := by decide +kernel

private theorem box35051_13_gram70_run : box35051_13_gram69_left.bind (run row35051Orientation.signs 0 0x0) = box35051_13_gram69_left :=
  run_from_zero row35051Orientation.signs 0 box35051_13_gram69_left

private def box35051_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram69_left 0 0 1 9 (76070271124390) false).map Grid.toRows)
private def box35051_13_gram70_left : Option (Grid 11) := box35051_13_gram70_leftRows.map Grid.ofRows
private theorem box35051_13_gram70_left_eq : splitChild? row35051Orientation.signs box35051_13_gram69_left 0 0 1 9 (76070271124390) false = box35051_13_gram70_left := by decide +kernel

private def box35051_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram69_left 0 0 1 9 (76070271124390) true).map Grid.toRows)
private def box35051_13_gram70_right : Option (Grid 11) := box35051_13_gram70_rightRows.map Grid.ofRows
private theorem box35051_13_gram70_right_eq : splitChild? row35051Orientation.signs box35051_13_gram69_left 0 0 1 9 (76070271124390) true = box35051_13_gram70_right := by decide +kernel

private def box35051_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram70_left.bind (run row35051Orientation.signs 8 0xa190a095a985a0838541549081934391809150919031))).map Grid.toRows)
private def box35051_13_gram71_run0 : Option (Grid 11) := box35051_13_gram71_run0Rows.map Grid.ofRows
private theorem box35051_13_gram71_run0_eq : (box35051_13_gram70_left.bind (run row35051Orientation.signs 8 0xa190a095a985a0838541549081934391809150919031)) = box35051_13_gram71_run0 := by decide +kernel

private def box35051_13_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram71_run0.bind (run row35051Orientation.signs 3 0xa190a095a985))).map Grid.toRows)
private def box35051_13_gram71_run8 : Option (Grid 11) := box35051_13_gram71_run8Rows.map Grid.ofRows
private theorem box35051_13_gram71_run8_eq : (box35051_13_gram71_run0.bind (run row35051Orientation.signs 3 0xa190a095a985)) = box35051_13_gram71_run8 := by decide +kernel

private theorem box35051_13_gram71_run : box35051_13_gram70_left.bind (run row35051Orientation.signs 11 0xa190a095a985a0838541549081934391809150919031) = box35051_13_gram71_run8 :=
  run_from_eq row35051Orientation.signs 8 3 0xa190a095a985a0838541549081934391809150919031 box35051_13_gram71_run0_eq (box35051_13_gram71_run8_eq)

private def box35051_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram71_run8 0 0 5 9 (-76457783358415) false).map Grid.toRows)
private def box35051_13_gram71_left : Option (Grid 11) := box35051_13_gram71_leftRows.map Grid.ofRows
private theorem box35051_13_gram71_left_eq : splitChild? row35051Orientation.signs box35051_13_gram71_run8 0 0 5 9 (-76457783358415) false = box35051_13_gram71_left := by decide +kernel

private def box35051_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram71_run8 0 0 5 9 (-76457783358415) true).map Grid.toRows)
private def box35051_13_gram71_right : Option (Grid 11) := box35051_13_gram71_rightRows.map Grid.ofRows
private theorem box35051_13_gram71_right_eq : splitChild? row35051Orientation.signs box35051_13_gram71_run8 0 0 5 9 (-76457783358415) true = box35051_13_gram71_right := by decide +kernel

private def box35051_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram71_left.bind (run row35051Orientation.signs 8 0x61a9a653a981a195a985859353415490a190a398a095a985))).map Grid.toRows)
private def box35051_13_gram72_run0 : Option (Grid 11) := box35051_13_gram72_run0Rows.map Grid.ofRows
private theorem box35051_13_gram72_run0_eq : (box35051_13_gram71_left.bind (run row35051Orientation.signs 8 0x61a9a653a981a195a985859353415490a190a398a095a985)) = box35051_13_gram72_run0 := by decide +kernel

private def box35051_13_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram72_run0.bind (run row35051Orientation.signs 4 0x61a9a653a981a195))).map Grid.toRows)
private def box35051_13_gram72_run8 : Option (Grid 11) := box35051_13_gram72_run8Rows.map Grid.ofRows
private theorem box35051_13_gram72_run8_eq : (box35051_13_gram72_run0.bind (run row35051Orientation.signs 4 0x61a9a653a981a195)) = box35051_13_gram72_run8 := by decide +kernel

private theorem box35051_13_gram72_run : box35051_13_gram71_left.bind (run row35051Orientation.signs 12 0x61a9a653a981a195a985859353415490a190a398a095a985) = box35051_13_gram72_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x61a9a653a981a195a985859353415490a190a398a095a985 box35051_13_gram72_run0_eq (box35051_13_gram72_run8_eq)

private def box35051_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram72_run8 0 0 1 9 (55686406997216) false).map Grid.toRows)
private def box35051_13_gram72_left : Option (Grid 11) := box35051_13_gram72_leftRows.map Grid.ofRows
private theorem box35051_13_gram72_left_eq : splitChild? row35051Orientation.signs box35051_13_gram72_run8 0 0 1 9 (55686406997216) false = box35051_13_gram72_left := by decide +kernel

private def box35051_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram72_run8 0 0 1 9 (55686406997216) true).map Grid.toRows)
private def box35051_13_gram72_right : Option (Grid 11) := box35051_13_gram72_rightRows.map Grid.ofRows
private theorem box35051_13_gram72_right_eq : splitChild? row35051Orientation.signs box35051_13_gram72_run8 0 0 1 9 (55686406997216) true = box35051_13_gram72_right := by decide +kernel

private def box35051_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram72_left.bind (run row35051Orientation.signs 8 0x542042a7a296a695526353415041a490549092503250521050914091a9819041))).map Grid.toRows)
private def box35051_13_gram73_run0 : Option (Grid 11) := box35051_13_gram73_run0Rows.map Grid.ofRows
private theorem box35051_13_gram73_run0_eq : (box35051_13_gram72_left.bind (run row35051Orientation.signs 8 0x542042a7a296a695526353415041a490549092503250521050914091a9819041)) = box35051_13_gram73_run0 := by decide +kernel

private def box35051_13_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram73_run0.bind (run row35051Orientation.signs 8 0x542042a7a296a695526353415041a490))).map Grid.toRows)
private def box35051_13_gram73_run8 : Option (Grid 11) := box35051_13_gram73_run8Rows.map Grid.ofRows
private theorem box35051_13_gram73_run8_eq : (box35051_13_gram73_run0.bind (run row35051Orientation.signs 8 0x542042a7a296a695526353415041a490)) = box35051_13_gram73_run8 := by decide +kernel

private theorem box35051_13_gram73_run : box35051_13_gram72_left.bind (run row35051Orientation.signs 16 0x542042a7a296a695526353415041a490549092503250521050914091a9819041) = box35051_13_gram73_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x542042a7a296a695526353415041a490549092503250521050914091a9819041 box35051_13_gram73_run0_eq (box35051_13_gram73_run8_eq)

def box35051_13_gram73 : Tree 11 := .close 16 0x542042a7a296a695526353415041a490549092503250521050914091a9819041
private theorem box35051_13_gram73_checked : box35051_13_gram73.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram72_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram73_run (by decide +kernel)

private def box35051_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram72_right.bind (run row35051Orientation.signs 8 0x642042a7a263a4813250a398a695a195a98152616451403161988695619560958193549150919031))).map Grid.toRows)
private def box35051_13_gram74_run0 : Option (Grid 11) := box35051_13_gram74_run0Rows.map Grid.ofRows
private theorem box35051_13_gram74_run0_eq : (box35051_13_gram72_right.bind (run row35051Orientation.signs 8 0x642042a7a263a4813250a398a695a195a98152616451403161988695619560958193549150919031)) = box35051_13_gram74_run0 := by decide +kernel

private def box35051_13_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram74_run0.bind (run row35051Orientation.signs 8 0x642042a7a263a4813250a398a695a195a981526164514031))).map Grid.toRows)
private def box35051_13_gram74_run8 : Option (Grid 11) := box35051_13_gram74_run8Rows.map Grid.ofRows
private theorem box35051_13_gram74_run8_eq : (box35051_13_gram74_run0.bind (run row35051Orientation.signs 8 0x642042a7a263a4813250a398a695a195a981526164514031)) = box35051_13_gram74_run8 := by decide +kernel

private def box35051_13_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram74_run8.bind (run row35051Orientation.signs 4 0x642042a7a263a481))).map Grid.toRows)
private def box35051_13_gram74_run16 : Option (Grid 11) := box35051_13_gram74_run16Rows.map Grid.ofRows
private theorem box35051_13_gram74_run16_eq : (box35051_13_gram74_run8.bind (run row35051Orientation.signs 4 0x642042a7a263a481)) = box35051_13_gram74_run16 := by decide +kernel

private theorem box35051_13_gram74_run : box35051_13_gram72_right.bind (run row35051Orientation.signs 20 0x642042a7a263a4813250a398a695a195a98152616451403161988695619560958193549150919031) = box35051_13_gram74_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x642042a7a263a4813250a398a695a195a98152616451403161988695619560958193549150919031 box35051_13_gram74_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x642042a7a263a4813250a398a695a195a981526164514031 box35051_13_gram74_run8_eq (box35051_13_gram74_run16_eq))

def box35051_13_gram74 : Tree 11 := .close 20 0x642042a7a263a4813250a398a695a195a98152616451403161988695619560958193549150919031
private theorem box35051_13_gram74_checked : box35051_13_gram74.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram72_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram74_run (by decide +kernel)

def box35051_13_gram72 : Tree 11 := .split 12 0x61a9a653a981a195a985859353415490a190a398a095a985 1 9 (55686406997216) box35051_13_gram73 box35051_13_gram74
private theorem box35051_13_gram72_checked : box35051_13_gram72.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram71_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram72_run box35051_13_gram72_left_eq box35051_13_gram72_right_eq box35051_13_gram73_checked box35051_13_gram74_checked

private def box35051_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram71_right.bind (run row35051Orientation.signs 8 0x42a7a274a263426364513250a39842a7a695a29561955263a981a48154903250521061988695a195a9855091854153415490))).map Grid.toRows)
private def box35051_13_gram75_run0 : Option (Grid 11) := box35051_13_gram75_run0Rows.map Grid.ofRows
private theorem box35051_13_gram75_run0_eq : (box35051_13_gram71_right.bind (run row35051Orientation.signs 8 0x42a7a274a263426364513250a39842a7a695a29561955263a981a48154903250521061988695a195a9855091854153415490)) = box35051_13_gram75_run0 := by decide +kernel

private def box35051_13_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram75_run0.bind (run row35051Orientation.signs 8 0x42a7a274a263426364513250a39842a7a695a29561955263a981a481549032505210))).map Grid.toRows)
private def box35051_13_gram75_run8 : Option (Grid 11) := box35051_13_gram75_run8Rows.map Grid.ofRows
private theorem box35051_13_gram75_run8_eq : (box35051_13_gram75_run0.bind (run row35051Orientation.signs 8 0x42a7a274a263426364513250a39842a7a695a29561955263a981a481549032505210)) = box35051_13_gram75_run8 := by decide +kernel

private def box35051_13_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram75_run8.bind (run row35051Orientation.signs 8 0x42a7a274a263426364513250a39842a7a695))).map Grid.toRows)
private def box35051_13_gram75_run16 : Option (Grid 11) := box35051_13_gram75_run16Rows.map Grid.ofRows
private theorem box35051_13_gram75_run16_eq : (box35051_13_gram75_run8.bind (run row35051Orientation.signs 8 0x42a7a274a263426364513250a39842a7a695)) = box35051_13_gram75_run16 := by decide +kernel

private def box35051_13_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram75_run16.bind (run row35051Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box35051_13_gram75_run24 : Option (Grid 11) := box35051_13_gram75_run24Rows.map Grid.ofRows
private theorem box35051_13_gram75_run24_eq : (box35051_13_gram75_run16.bind (run row35051Orientation.signs 1 0x42a7)) = box35051_13_gram75_run24 := by decide +kernel

private theorem box35051_13_gram75_run : box35051_13_gram71_right.bind (run row35051Orientation.signs 25 0x42a7a274a263426364513250a39842a7a695a29561955263a981a48154903250521061988695a195a9855091854153415490) = box35051_13_gram75_run24 :=
  run_from_eq row35051Orientation.signs 8 17 0x42a7a274a263426364513250a39842a7a695a29561955263a981a48154903250521061988695a195a9855091854153415490 box35051_13_gram75_run0_eq (run_from_eq row35051Orientation.signs 8 9 0x42a7a274a263426364513250a39842a7a695a29561955263a981a481549032505210 box35051_13_gram75_run8_eq (run_from_eq row35051Orientation.signs 8 1 0x42a7a274a263426364513250a39842a7a695 box35051_13_gram75_run16_eq (box35051_13_gram75_run24_eq)))

def box35051_13_gram75 : Tree 11 := .close 25 0x42a7a274a263426364513250a39842a7a695a29561955263a981a48154903250521061988695a195a9855091854153415490
private theorem box35051_13_gram75_checked : box35051_13_gram75.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram71_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram75_run (by decide +kernel)

def box35051_13_gram71 : Tree 11 := .split 11 0xa190a095a985a0838541549081934391809150919031 5 9 (-76457783358415) box35051_13_gram72 box35051_13_gram75
private theorem box35051_13_gram71_checked : box35051_13_gram71.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram70_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram71_run box35051_13_gram71_left_eq box35051_13_gram71_right_eq box35051_13_gram72_checked box35051_13_gram75_checked

private theorem box35051_13_gram76_run : box35051_13_gram70_right.bind (run row35051Orientation.signs 0 0x0) = box35051_13_gram70_right :=
  run_from_zero row35051Orientation.signs 0 box35051_13_gram70_right

private def box35051_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram70_right 0 0 5 9 (-76457783358415) false).map Grid.toRows)
private def box35051_13_gram76_left : Option (Grid 11) := box35051_13_gram76_leftRows.map Grid.ofRows
private theorem box35051_13_gram76_left_eq : splitChild? row35051Orientation.signs box35051_13_gram70_right 0 0 5 9 (-76457783358415) false = box35051_13_gram76_left := by decide +kernel

private def box35051_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram70_right 0 0 5 9 (-76457783358415) true).map Grid.toRows)
private def box35051_13_gram76_right : Option (Grid 11) := box35051_13_gram76_rightRows.map Grid.ofRows
private theorem box35051_13_gram76_right_eq : splitChild? row35051Orientation.signs box35051_13_gram70_right 0 0 5 9 (-76457783358415) true = box35051_13_gram76_right := by decide +kernel

private theorem box35051_13_gram77_run : box35051_13_gram76_left.bind (run row35051Orientation.signs 0 0x0) = box35051_13_gram76_left :=
  run_from_zero row35051Orientation.signs 0 box35051_13_gram76_left

private def box35051_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram76_left 0 0 1 9 (96764533412706) false).map Grid.toRows)
private def box35051_13_gram77_left : Option (Grid 11) := box35051_13_gram77_leftRows.map Grid.ofRows
private theorem box35051_13_gram77_left_eq : splitChild? row35051Orientation.signs box35051_13_gram76_left 0 0 1 9 (96764533412706) false = box35051_13_gram77_left := by decide +kernel

private def box35051_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram76_left 0 0 1 9 (96764533412706) true).map Grid.toRows)
private def box35051_13_gram77_right : Option (Grid 11) := box35051_13_gram77_rightRows.map Grid.ofRows
private theorem box35051_13_gram77_right_eq : splitChild? row35051Orientation.signs box35051_13_gram76_left 0 0 1 9 (96764533412706) true = box35051_13_gram77_right := by decide +kernel

private def box35051_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram77_left.bind (run row35051Orientation.signs 8 0xa193a398a98161988695a195a98585415341a190a095a98554918541403154908193a0834391809150919031))).map Grid.toRows)
private def box35051_13_gram78_run0 : Option (Grid 11) := box35051_13_gram78_run0Rows.map Grid.ofRows
private theorem box35051_13_gram78_run0_eq : (box35051_13_gram77_left.bind (run row35051Orientation.signs 8 0xa193a398a98161988695a195a98585415341a190a095a98554918541403154908193a0834391809150919031)) = box35051_13_gram78_run0 := by decide +kernel

private def box35051_13_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram78_run0.bind (run row35051Orientation.signs 8 0xa193a398a98161988695a195a98585415341a190a095a98554918541))).map Grid.toRows)
private def box35051_13_gram78_run8 : Option (Grid 11) := box35051_13_gram78_run8Rows.map Grid.ofRows
private theorem box35051_13_gram78_run8_eq : (box35051_13_gram78_run0.bind (run row35051Orientation.signs 8 0xa193a398a98161988695a195a98585415341a190a095a98554918541)) = box35051_13_gram78_run8 := by decide +kernel

private def box35051_13_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram78_run8.bind (run row35051Orientation.signs 6 0xa193a398a98161988695a195))).map Grid.toRows)
private def box35051_13_gram78_run16 : Option (Grid 11) := box35051_13_gram78_run16Rows.map Grid.ofRows
private theorem box35051_13_gram78_run16_eq : (box35051_13_gram78_run8.bind (run row35051Orientation.signs 6 0xa193a398a98161988695a195)) = box35051_13_gram78_run16 := by decide +kernel

private theorem box35051_13_gram78_run : box35051_13_gram77_left.bind (run row35051Orientation.signs 22 0xa193a398a98161988695a195a98585415341a190a095a98554918541403154908193a0834391809150919031) = box35051_13_gram78_run16 :=
  run_from_eq row35051Orientation.signs 8 14 0xa193a398a98161988695a195a98585415341a190a095a98554918541403154908193a0834391809150919031 box35051_13_gram78_run0_eq (run_from_eq row35051Orientation.signs 8 6 0xa193a398a98161988695a195a98585415341a190a095a98554918541 box35051_13_gram78_run8_eq (box35051_13_gram78_run16_eq))

private def box35051_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram78_run16 0 0 5 9 (-88835589508002) false).map Grid.toRows)
private def box35051_13_gram78_left : Option (Grid 11) := box35051_13_gram78_leftRows.map Grid.ofRows
private theorem box35051_13_gram78_left_eq : splitChild? row35051Orientation.signs box35051_13_gram78_run16 0 0 5 9 (-88835589508002) false = box35051_13_gram78_left := by decide +kernel

private def box35051_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram78_run16 0 0 5 9 (-88835589508002) true).map Grid.toRows)
private def box35051_13_gram78_right : Option (Grid 11) := box35051_13_gram78_rightRows.map Grid.ofRows
private theorem box35051_13_gram78_right_eq : splitChild? row35051Orientation.signs box35051_13_gram78_run16 0 0 5 9 (-88835589508002) true = box35051_13_gram78_right := by decide +kernel

private def box35051_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram78_left.bind (run row35051Orientation.signs 8 0x5240542042a7a2635263a4905490a695a3956395a0955091a981))).map Grid.toRows)
private def box35051_13_gram79_run0 : Option (Grid 11) := box35051_13_gram79_run0Rows.map Grid.ofRows
private theorem box35051_13_gram79_run0_eq : (box35051_13_gram78_left.bind (run row35051Orientation.signs 8 0x5240542042a7a2635263a4905490a695a3956395a0955091a981)) = box35051_13_gram79_run0 := by decide +kernel

private def box35051_13_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram79_run0.bind (run row35051Orientation.signs 5 0x5240542042a7a2635263))).map Grid.toRows)
private def box35051_13_gram79_run8 : Option (Grid 11) := box35051_13_gram79_run8Rows.map Grid.ofRows
private theorem box35051_13_gram79_run8_eq : (box35051_13_gram79_run0.bind (run row35051Orientation.signs 5 0x5240542042a7a2635263)) = box35051_13_gram79_run8 := by decide +kernel

private theorem box35051_13_gram79_run : box35051_13_gram78_left.bind (run row35051Orientation.signs 13 0x5240542042a7a2635263a4905490a695a3956395a0955091a981) = box35051_13_gram79_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x5240542042a7a2635263a4905490a695a3956395a0955091a981 box35051_13_gram79_run0_eq (box35051_13_gram79_run8_eq)

def box35051_13_gram79 : Tree 11 := .close 13 0x5240542042a7a2635263a4905490a695a3956395a0955091a981
private theorem box35051_13_gram79_checked : box35051_13_gram79.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram78_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram79_run (by decide +kernel)

private def box35051_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram78_right.bind (run row35051Orientation.signs 8 0x642042a7a263a65364515341a4905490a39863956195a09560955091a98153415490))).map Grid.toRows)
private def box35051_13_gram80_run0 : Option (Grid 11) := box35051_13_gram80_run0Rows.map Grid.ofRows
private theorem box35051_13_gram80_run0_eq : (box35051_13_gram78_right.bind (run row35051Orientation.signs 8 0x642042a7a263a65364515341a4905490a39863956195a09560955091a98153415490)) = box35051_13_gram80_run0 := by decide +kernel

private def box35051_13_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram80_run0.bind (run row35051Orientation.signs 8 0x642042a7a263a65364515341a4905490a398))).map Grid.toRows)
private def box35051_13_gram80_run8 : Option (Grid 11) := box35051_13_gram80_run8Rows.map Grid.ofRows
private theorem box35051_13_gram80_run8_eq : (box35051_13_gram80_run0.bind (run row35051Orientation.signs 8 0x642042a7a263a65364515341a4905490a398)) = box35051_13_gram80_run8 := by decide +kernel

private def box35051_13_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram80_run8.bind (run row35051Orientation.signs 1 0x6420))).map Grid.toRows)
private def box35051_13_gram80_run16 : Option (Grid 11) := box35051_13_gram80_run16Rows.map Grid.ofRows
private theorem box35051_13_gram80_run16_eq : (box35051_13_gram80_run8.bind (run row35051Orientation.signs 1 0x6420)) = box35051_13_gram80_run16 := by decide +kernel

private theorem box35051_13_gram80_run : box35051_13_gram78_right.bind (run row35051Orientation.signs 17 0x642042a7a263a65364515341a4905490a39863956195a09560955091a98153415490) = box35051_13_gram80_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0x642042a7a263a65364515341a4905490a39863956195a09560955091a98153415490 box35051_13_gram80_run0_eq (run_from_eq row35051Orientation.signs 8 1 0x642042a7a263a65364515341a4905490a398 box35051_13_gram80_run8_eq (box35051_13_gram80_run16_eq))

def box35051_13_gram80 : Tree 11 := .close 17 0x642042a7a263a65364515341a4905490a39863956195a09560955091a98153415490
private theorem box35051_13_gram80_checked : box35051_13_gram80.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram78_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram80_run (by decide +kernel)

def box35051_13_gram78 : Tree 11 := .split 22 0xa193a398a98161988695a195a98585415341a190a095a98554918541403154908193a0834391809150919031 5 9 (-88835589508002) box35051_13_gram79 box35051_13_gram80
private theorem box35051_13_gram78_checked : box35051_13_gram78.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram77_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram78_run box35051_13_gram78_left_eq box35051_13_gram78_right_eq box35051_13_gram79_checked box35051_13_gram80_checked

private def box35051_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram77_right.bind (run row35051Orientation.signs 6 0x81936093a083809140919031))).map Grid.toRows)
private def box35051_13_gram81_run0 : Option (Grid 11) := box35051_13_gram81_run0Rows.map Grid.ofRows
private theorem box35051_13_gram81_run0_eq : (box35051_13_gram77_right.bind (run row35051Orientation.signs 6 0x81936093a083809140919031)) = box35051_13_gram81_run0 := by decide +kernel

private theorem box35051_13_gram81_run : box35051_13_gram77_right.bind (run row35051Orientation.signs 6 0x81936093a083809140919031) = box35051_13_gram81_run0 :=
  box35051_13_gram81_run0_eq

private def box35051_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram81_run0 0 0 5 9 (-88835589508002) false).map Grid.toRows)
private def box35051_13_gram81_left : Option (Grid 11) := box35051_13_gram81_leftRows.map Grid.ofRows
private theorem box35051_13_gram81_left_eq : splitChild? row35051Orientation.signs box35051_13_gram81_run0 0 0 5 9 (-88835589508002) false = box35051_13_gram81_left := by decide +kernel

private def box35051_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram81_run0 0 0 5 9 (-88835589508002) true).map Grid.toRows)
private def box35051_13_gram81_right : Option (Grid 11) := box35051_13_gram81_rightRows.map Grid.ofRows
private theorem box35051_13_gram81_right_eq : splitChild? row35051Orientation.signs box35051_13_gram81_run0 0 0 5 9 (-88835589508002) true = box35051_13_gram81_right := by decide +kernel

private def box35051_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram81_left.bind (run row35051Orientation.signs 3 0x5296a9858593))).map Grid.toRows)
private def box35051_13_gram82_run0 : Option (Grid 11) := box35051_13_gram82_run0Rows.map Grid.ofRows
private theorem box35051_13_gram82_run0_eq : (box35051_13_gram81_left.bind (run row35051Orientation.signs 3 0x5296a9858593)) = box35051_13_gram82_run0 := by decide +kernel

private theorem box35051_13_gram82_run : box35051_13_gram81_left.bind (run row35051Orientation.signs 3 0x5296a9858593) = box35051_13_gram82_run0 :=
  box35051_13_gram82_run0_eq

private def box35051_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram82_run0 0 0 1 9 (107111664556864) false).map Grid.toRows)
private def box35051_13_gram82_left : Option (Grid 11) := box35051_13_gram82_leftRows.map Grid.ofRows
private theorem box35051_13_gram82_left_eq : splitChild? row35051Orientation.signs box35051_13_gram82_run0 0 0 1 9 (107111664556864) false = box35051_13_gram82_left := by decide +kernel

private def box35051_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram82_run0 0 0 1 9 (107111664556864) true).map Grid.toRows)
private def box35051_13_gram82_right : Option (Grid 11) := box35051_13_gram82_rightRows.map Grid.ofRows
private theorem box35051_13_gram82_right_eq : splitChild? row35051Orientation.signs box35051_13_gram82_run0 0 0 1 9 (107111664556864) true = box35051_13_gram82_right := by decide +kernel

private def box35051_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram82_left.bind (run row35051Orientation.signs 8 0x842042a7a296a69582918091826140318490a980a48021609250823061988695a0956095a985819385914391809150919031))).map Grid.toRows)
private def box35051_13_gram83_run0 : Option (Grid 11) := box35051_13_gram83_run0Rows.map Grid.ofRows
private theorem box35051_13_gram83_run0_eq : (box35051_13_gram82_left.bind (run row35051Orientation.signs 8 0x842042a7a296a69582918091826140318490a980a48021609250823061988695a0956095a985819385914391809150919031)) = box35051_13_gram83_run0 := by decide +kernel

private def box35051_13_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram83_run0.bind (run row35051Orientation.signs 8 0x842042a7a296a69582918091826140318490a980a48021609250823061988695a095))).map Grid.toRows)
private def box35051_13_gram83_run8 : Option (Grid 11) := box35051_13_gram83_run8Rows.map Grid.ofRows
private theorem box35051_13_gram83_run8_eq : (box35051_13_gram83_run0.bind (run row35051Orientation.signs 8 0x842042a7a296a69582918091826140318490a980a48021609250823061988695a095)) = box35051_13_gram83_run8 := by decide +kernel

private def box35051_13_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram83_run8.bind (run row35051Orientation.signs 8 0x842042a7a296a69582918091826140318490))).map Grid.toRows)
private def box35051_13_gram83_run16 : Option (Grid 11) := box35051_13_gram83_run16Rows.map Grid.ofRows
private theorem box35051_13_gram83_run16_eq : (box35051_13_gram83_run8.bind (run row35051Orientation.signs 8 0x842042a7a296a69582918091826140318490)) = box35051_13_gram83_run16 := by decide +kernel

private def box35051_13_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram83_run16.bind (run row35051Orientation.signs 1 0x8420))).map Grid.toRows)
private def box35051_13_gram83_run24 : Option (Grid 11) := box35051_13_gram83_run24Rows.map Grid.ofRows
private theorem box35051_13_gram83_run24_eq : (box35051_13_gram83_run16.bind (run row35051Orientation.signs 1 0x8420)) = box35051_13_gram83_run24 := by decide +kernel

private theorem box35051_13_gram83_run : box35051_13_gram82_left.bind (run row35051Orientation.signs 25 0x842042a7a296a69582918091826140318490a980a48021609250823061988695a0956095a985819385914391809150919031) = box35051_13_gram83_run24 :=
  run_from_eq row35051Orientation.signs 8 17 0x842042a7a296a69582918091826140318490a980a48021609250823061988695a0956095a985819385914391809150919031 box35051_13_gram83_run0_eq (run_from_eq row35051Orientation.signs 8 9 0x842042a7a296a69582918091826140318490a980a48021609250823061988695a095 box35051_13_gram83_run8_eq (run_from_eq row35051Orientation.signs 8 1 0x842042a7a296a69582918091826140318490 box35051_13_gram83_run16_eq (box35051_13_gram83_run24_eq)))

def box35051_13_gram83 : Tree 11 := .close 25 0x842042a7a296a69582918091826140318490a980a48021609250823061988695a0956095a985819385914391809150919031
private theorem box35051_13_gram83_checked : box35051_13_gram83.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram82_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram83_run (by decide +kernel)

private def box35051_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram82_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a49084908740a398a6956395a095706253414031a980a095609554914391809150919031))).map Grid.toRows)
private def box35051_13_gram84_run0 : Option (Grid 11) := box35051_13_gram84_run0Rows.map Grid.ofRows
private theorem box35051_13_gram84_run0_eq : (box35051_13_gram82_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a49084908740a398a6956395a095706253414031a980a095609554914391809150919031)) = box35051_13_gram84_run0 := by decide +kernel

private def box35051_13_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram84_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a49084908740a398a6956395a095706253414031))).map Grid.toRows)
private def box35051_13_gram84_run8 : Option (Grid 11) := box35051_13_gram84_run8Rows.map Grid.ofRows
private theorem box35051_13_gram84_run8_eq : (box35051_13_gram84_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a49084908740a398a6956395a095706253414031)) = box35051_13_gram84_run8 := by decide +kernel

private def box35051_13_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram84_run8.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a4908490))).map Grid.toRows)
private def box35051_13_gram84_run16 : Option (Grid 11) := box35051_13_gram84_run16Rows.map Grid.ofRows
private theorem box35051_13_gram84_run16_eq : (box35051_13_gram84_run8.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a4908490)) = box35051_13_gram84_run16 := by decide +kernel

private theorem box35051_13_gram84_run : box35051_13_gram82_right.bind (run row35051Orientation.signs 24 0x32808240324082a742a7a263a49084908740a398a6956395a095706253414031a980a095609554914391809150919031) = box35051_13_gram84_run16 :=
  run_from_eq row35051Orientation.signs 8 16 0x32808240324082a742a7a263a49084908740a398a6956395a095706253414031a980a095609554914391809150919031 box35051_13_gram84_run0_eq (run_from_eq row35051Orientation.signs 8 8 0x32808240324082a742a7a263a49084908740a398a6956395a095706253414031 box35051_13_gram84_run8_eq (box35051_13_gram84_run16_eq))

def box35051_13_gram84 : Tree 11 := .close 24 0x32808240324082a742a7a263a49084908740a398a6956395a095706253414031a980a095609554914391809150919031
private theorem box35051_13_gram84_checked : box35051_13_gram84.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram82_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram84_run (by decide +kernel)

def box35051_13_gram82 : Tree 11 := .split 3 0x5296a9858593 1 9 (107111664556864) box35051_13_gram83 box35051_13_gram84
private theorem box35051_13_gram82_checked : box35051_13_gram82.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram81_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram82_run box35051_13_gram82_left_eq box35051_13_gram82_right_eq box35051_13_gram83_checked box35051_13_gram84_checked

private def box35051_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram81_right.bind (run row35051Orientation.signs 6 0x8695a9858541549154905091))).map Grid.toRows)
private def box35051_13_gram85_run0 : Option (Grid 11) := box35051_13_gram85_run0Rows.map Grid.ofRows
private theorem box35051_13_gram85_run0_eq : (box35051_13_gram81_right.bind (run row35051Orientation.signs 6 0x8695a9858541549154905091)) = box35051_13_gram85_run0 := by decide +kernel

private theorem box35051_13_gram85_run : box35051_13_gram81_right.bind (run row35051Orientation.signs 6 0x8695a9858541549154905091) = box35051_13_gram85_run0 :=
  box35051_13_gram85_run0_eq

private def box35051_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram85_run0 0 0 1 9 (107111664556864) false).map Grid.toRows)
private def box35051_13_gram85_left : Option (Grid 11) := box35051_13_gram85_leftRows.map Grid.ofRows
private theorem box35051_13_gram85_left_eq : splitChild? row35051Orientation.signs box35051_13_gram85_run0 0 0 1 9 (107111664556864) false = box35051_13_gram85_left := by decide +kernel

private def box35051_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram85_run0 0 0 1 9 (107111664556864) true).map Grid.toRows)
private def box35051_13_gram85_right : Option (Grid 11) := box35051_13_gram85_rightRows.map Grid.ofRows
private theorem box35051_13_gram85_right_eq : splitChild? row35051Orientation.signs box35051_13_gram85_run0 0 0 1 9 (107111664556864) true = box35051_13_gram85_right := by decide +kernel

private def box35051_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram85_left.bind (run row35051Orientation.signs 8 0x42a7a296a6954231a980a4802160925032506195a0956095615353914391809150919031))).map Grid.toRows)
private def box35051_13_gram86_run0 : Option (Grid 11) := box35051_13_gram86_run0Rows.map Grid.ofRows
private theorem box35051_13_gram86_run0_eq : (box35051_13_gram85_left.bind (run row35051Orientation.signs 8 0x42a7a296a6954231a980a4802160925032506195a0956095615353914391809150919031)) = box35051_13_gram86_run0 := by decide +kernel

private def box35051_13_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram86_run0.bind (run row35051Orientation.signs 8 0x42a7a296a6954231a980a4802160925032506195))).map Grid.toRows)
private def box35051_13_gram86_run8 : Option (Grid 11) := box35051_13_gram86_run8Rows.map Grid.ofRows
private theorem box35051_13_gram86_run8_eq : (box35051_13_gram86_run0.bind (run row35051Orientation.signs 8 0x42a7a296a6954231a980a4802160925032506195)) = box35051_13_gram86_run8 := by decide +kernel

private def box35051_13_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram86_run8.bind (run row35051Orientation.signs 2 0x42a7a296))).map Grid.toRows)
private def box35051_13_gram86_run16 : Option (Grid 11) := box35051_13_gram86_run16Rows.map Grid.ofRows
private theorem box35051_13_gram86_run16_eq : (box35051_13_gram86_run8.bind (run row35051Orientation.signs 2 0x42a7a296)) = box35051_13_gram86_run16 := by decide +kernel

private theorem box35051_13_gram86_run : box35051_13_gram85_left.bind (run row35051Orientation.signs 18 0x42a7a296a6954231a980a4802160925032506195a0956095615353914391809150919031) = box35051_13_gram86_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x42a7a296a6954231a980a4802160925032506195a0956095615353914391809150919031 box35051_13_gram86_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x42a7a296a6954231a980a4802160925032506195 box35051_13_gram86_run8_eq (box35051_13_gram86_run16_eq))

def box35051_13_gram86 : Tree 11 := .close 18 0x42a7a296a6954231a980a4802160925032506195a0956095615353914391809150919031
private theorem box35051_13_gram86_checked : box35051_13_gram86.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram85_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram86_run (by decide +kernel)

private def box35051_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram85_right.bind (run row35051Orientation.signs 8 0x642042a7a296a695a274428182614031a980a480216092508230619864956195a09560958493819354914391809150919031))).map Grid.toRows)
private def box35051_13_gram87_run0 : Option (Grid 11) := box35051_13_gram87_run0Rows.map Grid.ofRows
private theorem box35051_13_gram87_run0_eq : (box35051_13_gram85_right.bind (run row35051Orientation.signs 8 0x642042a7a296a695a274428182614031a980a480216092508230619864956195a09560958493819354914391809150919031)) = box35051_13_gram87_run0 := by decide +kernel

private def box35051_13_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram87_run0.bind (run row35051Orientation.signs 8 0x642042a7a296a695a274428182614031a980a480216092508230619864956195a095))).map Grid.toRows)
private def box35051_13_gram87_run8 : Option (Grid 11) := box35051_13_gram87_run8Rows.map Grid.ofRows
private theorem box35051_13_gram87_run8_eq : (box35051_13_gram87_run0.bind (run row35051Orientation.signs 8 0x642042a7a296a695a274428182614031a980a480216092508230619864956195a095)) = box35051_13_gram87_run8 := by decide +kernel

private def box35051_13_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram87_run8.bind (run row35051Orientation.signs 8 0x642042a7a296a695a274428182614031a980))).map Grid.toRows)
private def box35051_13_gram87_run16 : Option (Grid 11) := box35051_13_gram87_run16Rows.map Grid.ofRows
private theorem box35051_13_gram87_run16_eq : (box35051_13_gram87_run8.bind (run row35051Orientation.signs 8 0x642042a7a296a695a274428182614031a980)) = box35051_13_gram87_run16 := by decide +kernel

private def box35051_13_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram87_run16.bind (run row35051Orientation.signs 1 0x6420))).map Grid.toRows)
private def box35051_13_gram87_run24 : Option (Grid 11) := box35051_13_gram87_run24Rows.map Grid.ofRows
private theorem box35051_13_gram87_run24_eq : (box35051_13_gram87_run16.bind (run row35051Orientation.signs 1 0x6420)) = box35051_13_gram87_run24 := by decide +kernel

private theorem box35051_13_gram87_run : box35051_13_gram85_right.bind (run row35051Orientation.signs 25 0x642042a7a296a695a274428182614031a980a480216092508230619864956195a09560958493819354914391809150919031) = box35051_13_gram87_run24 :=
  run_from_eq row35051Orientation.signs 8 17 0x642042a7a296a695a274428182614031a980a480216092508230619864956195a09560958493819354914391809150919031 box35051_13_gram87_run0_eq (run_from_eq row35051Orientation.signs 8 9 0x642042a7a296a695a274428182614031a980a480216092508230619864956195a095 box35051_13_gram87_run8_eq (run_from_eq row35051Orientation.signs 8 1 0x642042a7a296a695a274428182614031a980 box35051_13_gram87_run16_eq (box35051_13_gram87_run24_eq)))

def box35051_13_gram87 : Tree 11 := .close 25 0x642042a7a296a695a274428182614031a980a480216092508230619864956195a09560958493819354914391809150919031
private theorem box35051_13_gram87_checked : box35051_13_gram87.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram85_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram87_run (by decide +kernel)

def box35051_13_gram85 : Tree 11 := .split 6 0x8695a9858541549154905091 1 9 (107111664556864) box35051_13_gram86 box35051_13_gram87
private theorem box35051_13_gram85_checked : box35051_13_gram85.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram81_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram85_run box35051_13_gram85_left_eq box35051_13_gram85_right_eq box35051_13_gram86_checked box35051_13_gram87_checked

def box35051_13_gram81 : Tree 11 := .split 6 0x81936093a083809140919031 5 9 (-88835589508002) box35051_13_gram82 box35051_13_gram85
private theorem box35051_13_gram81_checked : box35051_13_gram81.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram77_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram81_run box35051_13_gram81_left_eq box35051_13_gram81_right_eq box35051_13_gram82_checked box35051_13_gram85_checked

def box35051_13_gram77 : Tree 11 := .split 0 0x0 1 9 (96764533412706) box35051_13_gram78 box35051_13_gram81
private theorem box35051_13_gram77_checked : box35051_13_gram77.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram76_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram77_run box35051_13_gram77_left_eq box35051_13_gram77_right_eq box35051_13_gram78_checked box35051_13_gram81_checked

private def box35051_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram76_right.bind (run row35051Orientation.signs 8 0xa398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a083a398a395a9858593))).map Grid.toRows)
private def box35051_13_gram88_run0 : Option (Grid 11) := box35051_13_gram88_run0Rows.map Grid.ofRows
private theorem box35051_13_gram88_run0_eq : (box35051_13_gram76_right.bind (run row35051Orientation.signs 8 0xa398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a083a398a395a9858593)) = box35051_13_gram88_run0 := by decide +kernel

private def box35051_13_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram88_run0.bind (run row35051Orientation.signs 8 0xa398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a398a395a983))).map Grid.toRows)
private def box35051_13_gram88_run8 : Option (Grid 11) := box35051_13_gram88_run8Rows.map Grid.ofRows
private theorem box35051_13_gram88_run8_eq : (box35051_13_gram88_run0.bind (run row35051Orientation.signs 8 0xa398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a398a395a983)) = box35051_13_gram88_run8 := by decide +kernel

private def box35051_13_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram88_run8.bind (run row35051Orientation.signs 8 0xa398a395a983a398a395a983a398a395a983a398))).map Grid.toRows)
private def box35051_13_gram88_run16 : Option (Grid 11) := box35051_13_gram88_run16Rows.map Grid.ofRows
private theorem box35051_13_gram88_run16_eq : (box35051_13_gram88_run8.bind (run row35051Orientation.signs 8 0xa398a395a983a398a395a983a398a395a983a398)) = box35051_13_gram88_run16 := by decide +kernel

private def box35051_13_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram88_run16.bind (run row35051Orientation.signs 2 0xa398a395))).map Grid.toRows)
private def box35051_13_gram88_run24 : Option (Grid 11) := box35051_13_gram88_run24Rows.map Grid.ofRows
private theorem box35051_13_gram88_run24_eq : (box35051_13_gram88_run16.bind (run row35051Orientation.signs 2 0xa398a395)) = box35051_13_gram88_run24 := by decide +kernel

private theorem box35051_13_gram88_run : box35051_13_gram76_right.bind (run row35051Orientation.signs 26 0xa398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a083a398a395a9858593) = box35051_13_gram88_run24 :=
  run_from_eq row35051Orientation.signs 8 18 0xa398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a083a398a395a9858593 box35051_13_gram88_run0_eq (run_from_eq row35051Orientation.signs 8 10 0xa398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a398a395a983 box35051_13_gram88_run8_eq (run_from_eq row35051Orientation.signs 8 2 0xa398a395a983a398a395a983a398a395a983a398 box35051_13_gram88_run16_eq (box35051_13_gram88_run24_eq)))

private def box35051_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram88_run24 0 0 1 9 (96764533412706) false).map Grid.toRows)
private def box35051_13_gram88_left : Option (Grid 11) := box35051_13_gram88_leftRows.map Grid.ofRows
private theorem box35051_13_gram88_left_eq : splitChild? row35051Orientation.signs box35051_13_gram88_run24 0 0 1 9 (96764533412706) false = box35051_13_gram88_left := by decide +kernel

private def box35051_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram88_run24 0 0 1 9 (96764533412706) true).map Grid.toRows)
private def box35051_13_gram88_right : Option (Grid 11) := box35051_13_gram88_rightRows.map Grid.ofRows
private theorem box35051_13_gram88_right_eq : splitChild? row35051Orientation.signs box35051_13_gram88_run24 0 0 1 9 (96764533412706) true = box35051_13_gram88_right := by decide +kernel

private def box35051_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram88_left.bind (run row35051Orientation.signs 8 0x542042a7a493a2635263a65353413250a3985296a395a98140315490a1909250a095a19381935391439150919031))).map Grid.toRows)
private def box35051_13_gram89_run0 : Option (Grid 11) := box35051_13_gram89_run0Rows.map Grid.ofRows
private theorem box35051_13_gram89_run0_eq : (box35051_13_gram88_left.bind (run row35051Orientation.signs 8 0x542042a7a493a2635263a65353413250a3985296a395a98140315490a1909250a095a19381935391439150919031)) = box35051_13_gram89_run0 := by decide +kernel

private def box35051_13_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram89_run0.bind (run row35051Orientation.signs 8 0x542042a7a493a2635263a65353413250a3985296a395a98140315490a190))).map Grid.toRows)
private def box35051_13_gram89_run8 : Option (Grid 11) := box35051_13_gram89_run8Rows.map Grid.ofRows
private theorem box35051_13_gram89_run8_eq : (box35051_13_gram89_run0.bind (run row35051Orientation.signs 8 0x542042a7a493a2635263a65353413250a3985296a395a98140315490a190)) = box35051_13_gram89_run8 := by decide +kernel

private def box35051_13_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram89_run8.bind (run row35051Orientation.signs 7 0x542042a7a493a2635263a6535341))).map Grid.toRows)
private def box35051_13_gram89_run16 : Option (Grid 11) := box35051_13_gram89_run16Rows.map Grid.ofRows
private theorem box35051_13_gram89_run16_eq : (box35051_13_gram89_run8.bind (run row35051Orientation.signs 7 0x542042a7a493a2635263a6535341)) = box35051_13_gram89_run16 := by decide +kernel

private theorem box35051_13_gram89_run : box35051_13_gram88_left.bind (run row35051Orientation.signs 23 0x542042a7a493a2635263a65353413250a3985296a395a98140315490a1909250a095a19381935391439150919031) = box35051_13_gram89_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x542042a7a493a2635263a65353413250a3985296a395a98140315490a1909250a095a19381935391439150919031 box35051_13_gram89_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x542042a7a493a2635263a65353413250a3985296a395a98140315490a190 box35051_13_gram89_run8_eq (box35051_13_gram89_run16_eq))

def box35051_13_gram89 : Tree 11 := .close 23 0x542042a7a493a2635263a65353413250a3985296a395a98140315490a1909250a095a19381935391439150919031
private theorem box35051_13_gram89_checked : box35051_13_gram89.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram88_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram89_run (by decide +kernel)

private def box35051_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram88_right.bind (run row35051Orientation.signs 8 0x10636072706276a161a960a9a09571947094a193a983a65397a1a981a398a39571a4a193a981a481534184905490a398a195a985a1938091854140315490a190a398a6956195a09584938193a98354914391509140919031))).map Grid.toRows)
private def box35051_13_gram90_run0 : Option (Grid 11) := box35051_13_gram90_run0Rows.map Grid.ofRows
private theorem box35051_13_gram90_run0_eq : (box35051_13_gram88_right.bind (run row35051Orientation.signs 8 0x10636072706276a161a960a9a09571947094a193a983a65397a1a981a398a39571a4a193a981a481534184905490a398a195a985a1938091854140315490a190a398a6956195a09584938193a98354914391509140919031)) = box35051_13_gram90_run0 := by decide +kernel

private def box35051_13_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram90_run0.bind (run row35051Orientation.signs 8 0x10636072706276a161a960a9a09571947094a193a983a65397a1a981a398a39571a4a193a981a481534184905490a398a195a985a1938091854140315490a190a398a6956195a095))).map Grid.toRows)
private def box35051_13_gram90_run8 : Option (Grid 11) := box35051_13_gram90_run8Rows.map Grid.ofRows
private theorem box35051_13_gram90_run8_eq : (box35051_13_gram90_run0.bind (run row35051Orientation.signs 8 0x10636072706276a161a960a9a09571947094a193a983a65397a1a981a398a39571a4a193a981a481534184905490a398a195a985a1938091854140315490a190a398a6956195a095)) = box35051_13_gram90_run8 := by decide +kernel

private def box35051_13_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram90_run8.bind (run row35051Orientation.signs 8 0x10636072706276a161a960a9a09571947094a193a983a65397a1a981a398a39571a4a193a981a481534184905490a398a195a985a1938091))).map Grid.toRows)
private def box35051_13_gram90_run16 : Option (Grid 11) := box35051_13_gram90_run16Rows.map Grid.ofRows
private theorem box35051_13_gram90_run16_eq : (box35051_13_gram90_run8.bind (run row35051Orientation.signs 8 0x10636072706276a161a960a9a09571947094a193a983a65397a1a981a398a39571a4a193a981a481534184905490a398a195a985a1938091)) = box35051_13_gram90_run16 := by decide +kernel

private def box35051_13_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram90_run16.bind (run row35051Orientation.signs 8 0x10636072706276a161a960a9a09571947094a193a983a65397a1a981a398a39571a4a193a981a481))).map Grid.toRows)
private def box35051_13_gram90_run24 : Option (Grid 11) := box35051_13_gram90_run24Rows.map Grid.ofRows
private theorem box35051_13_gram90_run24_eq : (box35051_13_gram90_run16.bind (run row35051Orientation.signs 8 0x10636072706276a161a960a9a09571947094a193a983a65397a1a981a398a39571a4a193a981a481)) = box35051_13_gram90_run24 := by decide +kernel

private def box35051_13_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram90_run24.bind (run row35051Orientation.signs 8 0x10636072706276a161a960a9a09571947094a193a983a653))).map Grid.toRows)
private def box35051_13_gram90_run32 : Option (Grid 11) := box35051_13_gram90_run32Rows.map Grid.ofRows
private theorem box35051_13_gram90_run32_eq : (box35051_13_gram90_run24.bind (run row35051Orientation.signs 8 0x10636072706276a161a960a9a09571947094a193a983a653)) = box35051_13_gram90_run32 := by decide +kernel

private def box35051_13_gram90_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram90_run32.bind (run row35051Orientation.signs 4 0x10636072706276a1))).map Grid.toRows)
private def box35051_13_gram90_run40 : Option (Grid 11) := box35051_13_gram90_run40Rows.map Grid.ofRows
private theorem box35051_13_gram90_run40_eq : (box35051_13_gram90_run32.bind (run row35051Orientation.signs 4 0x10636072706276a1)) = box35051_13_gram90_run40 := by decide +kernel

private theorem box35051_13_gram90_run : box35051_13_gram88_right.bind (run row35051Orientation.signs 44 0x10636072706276a161a960a9a09571947094a193a983a65397a1a981a398a39571a4a193a981a481534184905490a398a195a985a1938091854140315490a190a398a6956195a09584938193a98354914391509140919031) = box35051_13_gram90_run40 :=
  run_from_eq row35051Orientation.signs 8 36 0x10636072706276a161a960a9a09571947094a193a983a65397a1a981a398a39571a4a193a981a481534184905490a398a195a985a1938091854140315490a190a398a6956195a09584938193a98354914391509140919031 box35051_13_gram90_run0_eq (run_from_eq row35051Orientation.signs 8 28 0x10636072706276a161a960a9a09571947094a193a983a65397a1a981a398a39571a4a193a981a481534184905490a398a195a985a1938091854140315490a190a398a6956195a095 box35051_13_gram90_run8_eq (run_from_eq row35051Orientation.signs 8 20 0x10636072706276a161a960a9a09571947094a193a983a65397a1a981a398a39571a4a193a981a481534184905490a398a195a985a1938091 box35051_13_gram90_run16_eq (run_from_eq row35051Orientation.signs 8 12 0x10636072706276a161a960a9a09571947094a193a983a65397a1a981a398a39571a4a193a981a481 box35051_13_gram90_run24_eq (run_from_eq row35051Orientation.signs 8 4 0x10636072706276a161a960a9a09571947094a193a983a653 box35051_13_gram90_run32_eq (box35051_13_gram90_run40_eq)))))

def box35051_13_gram90 : Tree 11 := .close 44 0x10636072706276a161a960a9a09571947094a193a983a65397a1a981a398a39571a4a193a981a481534184905490a398a195a985a1938091854140315490a190a398a6956195a09584938193a98354914391509140919031
private theorem box35051_13_gram90_checked : box35051_13_gram90.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram88_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram90_run (by decide +kernel)

def box35051_13_gram88 : Tree 11 := .split 26 0xa398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a398a395a983a083a398a395a9858593 1 9 (96764533412706) box35051_13_gram89 box35051_13_gram90
private theorem box35051_13_gram88_checked : box35051_13_gram88.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram76_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram88_run box35051_13_gram88_left_eq box35051_13_gram88_right_eq box35051_13_gram89_checked box35051_13_gram90_checked

def box35051_13_gram76 : Tree 11 := .split 0 0x0 5 9 (-76457783358415) box35051_13_gram77 box35051_13_gram88
private theorem box35051_13_gram76_checked : box35051_13_gram76.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram70_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram76_run box35051_13_gram76_left_eq box35051_13_gram76_right_eq box35051_13_gram77_checked box35051_13_gram88_checked

def box35051_13_gram70 : Tree 11 := .split 0 0x0 1 9 (76070271124390) box35051_13_gram71 box35051_13_gram76
private theorem box35051_13_gram70_checked : box35051_13_gram70.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram69_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram70_run box35051_13_gram70_left_eq box35051_13_gram70_right_eq box35051_13_gram71_checked box35051_13_gram76_checked

private def box35051_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram69_right.bind (run row35051Orientation.signs 2 0xa365a695))).map Grid.toRows)
private def box35051_13_gram91_run0 : Option (Grid 11) := box35051_13_gram91_run0Rows.map Grid.ofRows
private theorem box35051_13_gram91_run0_eq : (box35051_13_gram69_right.bind (run row35051Orientation.signs 2 0xa365a695)) = box35051_13_gram91_run0 := by decide +kernel

private theorem box35051_13_gram91_run : box35051_13_gram69_right.bind (run row35051Orientation.signs 2 0xa365a695) = box35051_13_gram91_run0 :=
  box35051_13_gram91_run0_eq

private def box35051_13_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram91_run0 0 0 1 9 (76070271124390) false).map Grid.toRows)
private def box35051_13_gram91_left : Option (Grid 11) := box35051_13_gram91_leftRows.map Grid.ofRows
private theorem box35051_13_gram91_left_eq : splitChild? row35051Orientation.signs box35051_13_gram91_run0 0 0 1 9 (76070271124390) false = box35051_13_gram91_left := by decide +kernel

private def box35051_13_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram91_run0 0 0 1 9 (76070271124390) true).map Grid.toRows)
private def box35051_13_gram91_right : Option (Grid 11) := box35051_13_gram91_rightRows.map Grid.ofRows
private theorem box35051_13_gram91_right_eq : splitChild? row35051Orientation.signs box35051_13_gram91_run0 0 0 1 9 (76070271124390) true = box35051_13_gram91_right := by decide +kernel

private def box35051_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram91_left.bind (run row35051Orientation.signs 8 0x32a77364a253763253213250213073a8a398a3955263a98164513250a1657394a9835263439132502150a39861988695a98352638541549032505210a3988193a98390535091))).map Grid.toRows)
private def box35051_13_gram92_run0 : Option (Grid 11) := box35051_13_gram92_run0Rows.map Grid.ofRows
private theorem box35051_13_gram92_run0_eq : (box35051_13_gram91_left.bind (run row35051Orientation.signs 8 0x32a77364a253763253213250213073a8a398a3955263a98164513250a1657394a9835263439132502150a39861988695a98352638541549032505210a3988193a98390535091)) = box35051_13_gram92_run0 := by decide +kernel

private def box35051_13_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram92_run0.bind (run row35051Orientation.signs 8 0x32a77364a253763253213250213073a8a398a3955263a98164513250a1657394a9835263439132502150a39861988695a98352638541))).map Grid.toRows)
private def box35051_13_gram92_run8 : Option (Grid 11) := box35051_13_gram92_run8Rows.map Grid.ofRows
private theorem box35051_13_gram92_run8_eq : (box35051_13_gram92_run0.bind (run row35051Orientation.signs 8 0x32a77364a253763253213250213073a8a398a3955263a98164513250a1657394a9835263439132502150a39861988695a98352638541)) = box35051_13_gram92_run8 := by decide +kernel

private def box35051_13_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram92_run8.bind (run row35051Orientation.signs 8 0x32a77364a253763253213250213073a8a398a3955263a98164513250a1657394a98352634391))).map Grid.toRows)
private def box35051_13_gram92_run16 : Option (Grid 11) := box35051_13_gram92_run16Rows.map Grid.ofRows
private theorem box35051_13_gram92_run16_eq : (box35051_13_gram92_run8.bind (run row35051Orientation.signs 8 0x32a77364a253763253213250213073a8a398a3955263a98164513250a1657394a98352634391)) = box35051_13_gram92_run16 := by decide +kernel

private def box35051_13_gram92_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram92_run16.bind (run row35051Orientation.signs 8 0x32a77364a253763253213250213073a8a398a3955263))).map Grid.toRows)
private def box35051_13_gram92_run24 : Option (Grid 11) := box35051_13_gram92_run24Rows.map Grid.ofRows
private theorem box35051_13_gram92_run24_eq : (box35051_13_gram92_run16.bind (run row35051Orientation.signs 8 0x32a77364a253763253213250213073a8a398a3955263)) = box35051_13_gram92_run24 := by decide +kernel

private def box35051_13_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram92_run24.bind (run row35051Orientation.signs 3 0x32a77364a253))).map Grid.toRows)
private def box35051_13_gram92_run32 : Option (Grid 11) := box35051_13_gram92_run32Rows.map Grid.ofRows
private theorem box35051_13_gram92_run32_eq : (box35051_13_gram92_run24.bind (run row35051Orientation.signs 3 0x32a77364a253)) = box35051_13_gram92_run32 := by decide +kernel

private theorem box35051_13_gram92_run : box35051_13_gram91_left.bind (run row35051Orientation.signs 35 0x32a77364a253763253213250213073a8a398a3955263a98164513250a1657394a9835263439132502150a39861988695a98352638541549032505210a3988193a98390535091) = box35051_13_gram92_run32 :=
  run_from_eq row35051Orientation.signs 8 27 0x32a77364a253763253213250213073a8a398a3955263a98164513250a1657394a9835263439132502150a39861988695a98352638541549032505210a3988193a98390535091 box35051_13_gram92_run0_eq (run_from_eq row35051Orientation.signs 8 19 0x32a77364a253763253213250213073a8a398a3955263a98164513250a1657394a9835263439132502150a39861988695a98352638541 box35051_13_gram92_run8_eq (run_from_eq row35051Orientation.signs 8 11 0x32a77364a253763253213250213073a8a398a3955263a98164513250a1657394a98352634391 box35051_13_gram92_run16_eq (run_from_eq row35051Orientation.signs 8 3 0x32a77364a253763253213250213073a8a398a3955263 box35051_13_gram92_run24_eq (box35051_13_gram92_run32_eq))))

def box35051_13_gram92 : Tree 11 := .close 35 0x32a77364a253763253213250213073a8a398a3955263a98164513250a1657394a9835263439132502150a39861988695a98352638541549032505210a3988193a98390535091
private theorem box35051_13_gram92_checked : box35051_13_gram92.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram91_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram92_run (by decide +kernel)

private def box35051_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram91_right.bind (run row35051Orientation.signs 8 0x50636072706276a161a961a5a6957194709495a391a3a193a983a653605397a1a398a395a19571a4a493a193a983a398a395a195a193a983a398a395a983a398a395a983a398a985a365956385415341403154908193439150919031))).map Grid.toRows)
private def box35051_13_gram93_run0 : Option (Grid 11) := box35051_13_gram93_run0Rows.map Grid.ofRows
private theorem box35051_13_gram93_run0_eq : (box35051_13_gram91_right.bind (run row35051Orientation.signs 8 0x50636072706276a161a961a5a6957194709495a391a3a193a983a653605397a1a398a395a19571a4a493a193a983a398a395a195a193a983a398a395a983a398a395a983a398a985a365956385415341403154908193439150919031)) = box35051_13_gram93_run0 := by decide +kernel

private def box35051_13_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram93_run0.bind (run row35051Orientation.signs 8 0x50636072706276a161a961a5a6957194709495a391a3a193a983a653605397a1a398a395a19571a4a493a193a983a398a395a195a193a983a398a395a983a398a395a983a398a985a3659563))).map Grid.toRows)
private def box35051_13_gram93_run8 : Option (Grid 11) := box35051_13_gram93_run8Rows.map Grid.ofRows
private theorem box35051_13_gram93_run8_eq : (box35051_13_gram93_run0.bind (run row35051Orientation.signs 8 0x50636072706276a161a961a5a6957194709495a391a3a193a983a653605397a1a398a395a19571a4a493a193a983a398a395a195a193a983a398a395a983a398a395a983a398a985a3659563)) = box35051_13_gram93_run8 := by decide +kernel

private def box35051_13_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram93_run8.bind (run row35051Orientation.signs 8 0x50636072706276a161a961a5a6957194709495a391a3a193a983a653605397a1a398a395a19571a4a493a193a983a398a395a195a193a983a398a395))).map Grid.toRows)
private def box35051_13_gram93_run16 : Option (Grid 11) := box35051_13_gram93_run16Rows.map Grid.ofRows
private theorem box35051_13_gram93_run16_eq : (box35051_13_gram93_run8.bind (run row35051Orientation.signs 8 0x50636072706276a161a961a5a6957194709495a391a3a193a983a653605397a1a398a395a19571a4a493a193a983a398a395a195a193a983a398a395)) = box35051_13_gram93_run16 := by decide +kernel

private def box35051_13_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram93_run16.bind (run row35051Orientation.signs 8 0x50636072706276a161a961a5a6957194709495a391a3a193a983a653605397a1a398a395a19571a4a493a193))).map Grid.toRows)
private def box35051_13_gram93_run24 : Option (Grid 11) := box35051_13_gram93_run24Rows.map Grid.ofRows
private theorem box35051_13_gram93_run24_eq : (box35051_13_gram93_run16.bind (run row35051Orientation.signs 8 0x50636072706276a161a961a5a6957194709495a391a3a193a983a653605397a1a398a395a19571a4a493a193)) = box35051_13_gram93_run24 := by decide +kernel

private def box35051_13_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram93_run24.bind (run row35051Orientation.signs 8 0x50636072706276a161a961a5a6957194709495a391a3a193a983a653))).map Grid.toRows)
private def box35051_13_gram93_run32 : Option (Grid 11) := box35051_13_gram93_run32Rows.map Grid.ofRows
private theorem box35051_13_gram93_run32_eq : (box35051_13_gram93_run24.bind (run row35051Orientation.signs 8 0x50636072706276a161a961a5a6957194709495a391a3a193a983a653)) = box35051_13_gram93_run32 := by decide +kernel

private def box35051_13_gram93_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram93_run32.bind (run row35051Orientation.signs 6 0x50636072706276a161a961a5))).map Grid.toRows)
private def box35051_13_gram93_run40 : Option (Grid 11) := box35051_13_gram93_run40Rows.map Grid.ofRows
private theorem box35051_13_gram93_run40_eq : (box35051_13_gram93_run32.bind (run row35051Orientation.signs 6 0x50636072706276a161a961a5)) = box35051_13_gram93_run40 := by decide +kernel

private theorem box35051_13_gram93_run : box35051_13_gram91_right.bind (run row35051Orientation.signs 46 0x50636072706276a161a961a5a6957194709495a391a3a193a983a653605397a1a398a395a19571a4a493a193a983a398a395a195a193a983a398a395a983a398a395a983a398a985a365956385415341403154908193439150919031) = box35051_13_gram93_run40 :=
  run_from_eq row35051Orientation.signs 8 38 0x50636072706276a161a961a5a6957194709495a391a3a193a983a653605397a1a398a395a19571a4a493a193a983a398a395a195a193a983a398a395a983a398a395a983a398a985a365956385415341403154908193439150919031 box35051_13_gram93_run0_eq (run_from_eq row35051Orientation.signs 8 30 0x50636072706276a161a961a5a6957194709495a391a3a193a983a653605397a1a398a395a19571a4a493a193a983a398a395a195a193a983a398a395a983a398a395a983a398a985a3659563 box35051_13_gram93_run8_eq (run_from_eq row35051Orientation.signs 8 22 0x50636072706276a161a961a5a6957194709495a391a3a193a983a653605397a1a398a395a19571a4a493a193a983a398a395a195a193a983a398a395 box35051_13_gram93_run16_eq (run_from_eq row35051Orientation.signs 8 14 0x50636072706276a161a961a5a6957194709495a391a3a193a983a653605397a1a398a395a19571a4a493a193 box35051_13_gram93_run24_eq (run_from_eq row35051Orientation.signs 8 6 0x50636072706276a161a961a5a6957194709495a391a3a193a983a653 box35051_13_gram93_run32_eq (box35051_13_gram93_run40_eq)))))

def box35051_13_gram93 : Tree 11 := .close 46 0x50636072706276a161a961a5a6957194709495a391a3a193a983a653605397a1a398a395a19571a4a493a193a983a398a395a195a193a983a398a395a983a398a395a983a398a985a365956385415341403154908193439150919031
private theorem box35051_13_gram93_checked : box35051_13_gram93.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram91_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram93_run (by decide +kernel)

def box35051_13_gram91 : Tree 11 := .split 2 0xa365a695 1 9 (76070271124390) box35051_13_gram92 box35051_13_gram93
private theorem box35051_13_gram91_checked : box35051_13_gram91.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram69_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram91_run box35051_13_gram91_left_eq box35051_13_gram91_right_eq box35051_13_gram92_checked box35051_13_gram93_checked

def box35051_13_gram69 : Tree 11 := .split 0 0x0 5 9 (-51702171059240) box35051_13_gram70 box35051_13_gram91
private theorem box35051_13_gram69_checked : box35051_13_gram69.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram68_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram69_run box35051_13_gram69_left_eq box35051_13_gram69_right_eq box35051_13_gram70_checked box35051_13_gram91_checked

private theorem box35051_13_gram94_run : box35051_13_gram68_right.bind (run row35051Orientation.signs 0 0x0) = box35051_13_gram68_right :=
  run_from_zero row35051Orientation.signs 0 box35051_13_gram68_right

private def box35051_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram68_right 0 0 5 9 (-51702171059240) false).map Grid.toRows)
private def box35051_13_gram94_left : Option (Grid 11) := box35051_13_gram94_leftRows.map Grid.ofRows
private theorem box35051_13_gram94_left_eq : splitChild? row35051Orientation.signs box35051_13_gram68_right 0 0 5 9 (-51702171059240) false = box35051_13_gram94_left := by decide +kernel

private def box35051_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram68_right 0 0 5 9 (-51702171059240) true).map Grid.toRows)
private def box35051_13_gram94_right : Option (Grid 11) := box35051_13_gram94_rightRows.map Grid.ofRows
private theorem box35051_13_gram94_right_eq : splitChild? row35051Orientation.signs box35051_13_gram68_right 0 0 5 9 (-51702171059240) true = box35051_13_gram94_right := by decide +kernel

private theorem box35051_13_gram95_run : box35051_13_gram94_left.bind (run row35051Orientation.signs 0 0x0) = box35051_13_gram94_left :=
  run_from_zero row35051Orientation.signs 0 box35051_13_gram94_left

private def box35051_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram94_left 0 0 1 9 (153480129204588) false).map Grid.toRows)
private def box35051_13_gram95_left : Option (Grid 11) := box35051_13_gram95_leftRows.map Grid.ofRows
private theorem box35051_13_gram95_left_eq : splitChild? row35051Orientation.signs box35051_13_gram94_left 0 0 1 9 (153480129204588) false = box35051_13_gram95_left := by decide +kernel

private def box35051_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram94_left 0 0 1 9 (153480129204588) true).map Grid.toRows)
private def box35051_13_gram95_right : Option (Grid 11) := box35051_13_gram95_rightRows.map Grid.ofRows
private theorem box35051_13_gram95_right_eq : splitChild? row35051Orientation.signs box35051_13_gram94_left 0 0 1 9 (153480129204588) true = box35051_13_gram95_right := by decide +kernel

private def box35051_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram95_left.bind (run row35051Orientation.signs 2 0x40314391))).map Grid.toRows)
private def box35051_13_gram96_run0 : Option (Grid 11) := box35051_13_gram96_run0Rows.map Grid.ofRows
private theorem box35051_13_gram96_run0_eq : (box35051_13_gram95_left.bind (run row35051Orientation.signs 2 0x40314391)) = box35051_13_gram96_run0 := by decide +kernel

private theorem box35051_13_gram96_run : box35051_13_gram95_left.bind (run row35051Orientation.signs 2 0x40314391) = box35051_13_gram96_run0 :=
  box35051_13_gram96_run0_eq

private def box35051_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram96_run0 0 0 5 9 (-76457783358415) false).map Grid.toRows)
private def box35051_13_gram96_left : Option (Grid 11) := box35051_13_gram96_leftRows.map Grid.ofRows
private theorem box35051_13_gram96_left_eq : splitChild? row35051Orientation.signs box35051_13_gram96_run0 0 0 5 9 (-76457783358415) false = box35051_13_gram96_left := by decide +kernel

private def box35051_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram96_run0 0 0 5 9 (-76457783358415) true).map Grid.toRows)
private def box35051_13_gram96_right : Option (Grid 11) := box35051_13_gram96_rightRows.map Grid.ofRows
private theorem box35051_13_gram96_right_eq : splitChild? row35051Orientation.signs box35051_13_gram96_run0 0 0 5 9 (-76457783358415) true = box35051_13_gram96_right := by decide +kernel

private theorem box35051_13_gram97_run : box35051_13_gram96_left.bind (run row35051Orientation.signs 0 0x0) = box35051_13_gram96_left :=
  run_from_zero row35051Orientation.signs 0 box35051_13_gram96_left

private def box35051_13_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram96_left 0 0 1 9 (135469462452805) false).map Grid.toRows)
private def box35051_13_gram97_left : Option (Grid 11) := box35051_13_gram97_leftRows.map Grid.ofRows
private theorem box35051_13_gram97_left_eq : splitChild? row35051Orientation.signs box35051_13_gram96_left 0 0 1 9 (135469462452805) false = box35051_13_gram97_left := by decide +kernel

private def box35051_13_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram96_left 0 0 1 9 (135469462452805) true).map Grid.toRows)
private def box35051_13_gram97_right : Option (Grid 11) := box35051_13_gram97_rightRows.map Grid.ofRows
private theorem box35051_13_gram97_right_eq : splitChild? row35051Orientation.signs box35051_13_gram96_left 0 0 1 9 (135469462452805) true = box35051_13_gram97_right := by decide +kernel

private def box35051_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram97_left.bind (run row35051Orientation.signs 8 0x84904031a08360948093645380435491439150919031))).map Grid.toRows)
private def box35051_13_gram98_run0 : Option (Grid 11) := box35051_13_gram98_run0Rows.map Grid.ofRows
private theorem box35051_13_gram98_run0_eq : (box35051_13_gram97_left.bind (run row35051Orientation.signs 8 0x84904031a08360948093645380435491439150919031)) = box35051_13_gram98_run0 := by decide +kernel

private def box35051_13_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram98_run0.bind (run row35051Orientation.signs 3 0x84904031a083))).map Grid.toRows)
private def box35051_13_gram98_run8 : Option (Grid 11) := box35051_13_gram98_run8Rows.map Grid.ofRows
private theorem box35051_13_gram98_run8_eq : (box35051_13_gram98_run0.bind (run row35051Orientation.signs 3 0x84904031a083)) = box35051_13_gram98_run8 := by decide +kernel

private theorem box35051_13_gram98_run : box35051_13_gram97_left.bind (run row35051Orientation.signs 11 0x84904031a08360948093645380435491439150919031) = box35051_13_gram98_run8 :=
  run_from_eq row35051Orientation.signs 8 3 0x84904031a08360948093645380435491439150919031 box35051_13_gram98_run0_eq (box35051_13_gram98_run8_eq)

private def box35051_13_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram98_run8 0 0 5 9 (-88835589508002) false).map Grid.toRows)
private def box35051_13_gram98_left : Option (Grid 11) := box35051_13_gram98_leftRows.map Grid.ofRows
private theorem box35051_13_gram98_left_eq : splitChild? row35051Orientation.signs box35051_13_gram98_run8 0 0 5 9 (-88835589508002) false = box35051_13_gram98_left := by decide +kernel

private def box35051_13_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram98_run8 0 0 5 9 (-88835589508002) true).map Grid.toRows)
private def box35051_13_gram98_right : Option (Grid 11) := box35051_13_gram98_rightRows.map Grid.ofRows
private theorem box35051_13_gram98_right_eq : splitChild? row35051Orientation.signs box35051_13_gram98_run8 0 0 5 9 (-88835589508002) true = box35051_13_gram98_right := by decide +kernel

private def box35051_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram98_left.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a695639570625341a490a980a0956095a985859354915091))).map Grid.toRows)
private def box35051_13_gram99_run0 : Option (Grid 11) := box35051_13_gram99_run0Rows.map Grid.ofRows
private theorem box35051_13_gram99_run0_eq : (box35051_13_gram98_left.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a695639570625341a490a980a0956095a985859354915091)) = box35051_13_gram99_run0 := by decide +kernel

private def box35051_13_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram99_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a695639570625341))).map Grid.toRows)
private def box35051_13_gram99_run8 : Option (Grid 11) := box35051_13_gram99_run8Rows.map Grid.ofRows
private theorem box35051_13_gram99_run8_eq : (box35051_13_gram99_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a695639570625341)) = box35051_13_gram99_run8 := by decide +kernel

private def box35051_13_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram99_run8.bind (run row35051Orientation.signs 4 0x32808240324082a7))).map Grid.toRows)
private def box35051_13_gram99_run16 : Option (Grid 11) := box35051_13_gram99_run16Rows.map Grid.ofRows
private theorem box35051_13_gram99_run16_eq : (box35051_13_gram99_run8.bind (run row35051Orientation.signs 4 0x32808240324082a7)) = box35051_13_gram99_run16 := by decide +kernel

private theorem box35051_13_gram99_run : box35051_13_gram98_left.bind (run row35051Orientation.signs 20 0x32808240324082a742a7a2638740a398a695639570625341a490a980a0956095a985859354915091) = box35051_13_gram99_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x32808240324082a742a7a2638740a398a695639570625341a490a980a0956095a985859354915091 box35051_13_gram99_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x32808240324082a742a7a2638740a398a695639570625341 box35051_13_gram99_run8_eq (box35051_13_gram99_run16_eq))

def box35051_13_gram99 : Tree 11 := .close 20 0x32808240324082a742a7a2638740a398a695639570625341a490a980a0956095a985859354915091
private theorem box35051_13_gram99_checked : box35051_13_gram99.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram98_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram99_run (by decide +kernel)

private def box35051_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram98_right.bind (run row35051Orientation.signs 8 0x706270a960a97695a0747062a490762075a960a975a8a097874070a9974097847062874060a9a695a0957062a980a0956095a9858593))).map Grid.toRows)
private def box35051_13_gram100_run0 : Option (Grid 11) := box35051_13_gram100_run0Rows.map Grid.ofRows
private theorem box35051_13_gram100_run0_eq : (box35051_13_gram98_right.bind (run row35051Orientation.signs 8 0x706270a960a97695a0747062a490762075a960a975a8a097874070a9974097847062874060a9a695a0957062a980a0956095a9858593)) = box35051_13_gram100_run0 := by decide +kernel

private def box35051_13_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram100_run0.bind (run row35051Orientation.signs 8 0x706270a960a97695a0747062a490762075a960a975a8a097874070a9974097847062874060a9))).map Grid.toRows)
private def box35051_13_gram100_run8 : Option (Grid 11) := box35051_13_gram100_run8Rows.map Grid.ofRows
private theorem box35051_13_gram100_run8_eq : (box35051_13_gram100_run0.bind (run row35051Orientation.signs 8 0x706270a960a97695a0747062a490762075a960a975a8a097874070a9974097847062874060a9)) = box35051_13_gram100_run8 := by decide +kernel

private def box35051_13_gram100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram100_run8.bind (run row35051Orientation.signs 8 0x706270a960a97695a0747062a490762075a960a975a8))).map Grid.toRows)
private def box35051_13_gram100_run16 : Option (Grid 11) := box35051_13_gram100_run16Rows.map Grid.ofRows
private theorem box35051_13_gram100_run16_eq : (box35051_13_gram100_run8.bind (run row35051Orientation.signs 8 0x706270a960a97695a0747062a490762075a960a975a8)) = box35051_13_gram100_run16 := by decide +kernel

private def box35051_13_gram100_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram100_run16.bind (run row35051Orientation.signs 3 0x706270a960a9))).map Grid.toRows)
private def box35051_13_gram100_run24 : Option (Grid 11) := box35051_13_gram100_run24Rows.map Grid.ofRows
private theorem box35051_13_gram100_run24_eq : (box35051_13_gram100_run16.bind (run row35051Orientation.signs 3 0x706270a960a9)) = box35051_13_gram100_run24 := by decide +kernel

private theorem box35051_13_gram100_run : box35051_13_gram98_right.bind (run row35051Orientation.signs 27 0x706270a960a97695a0747062a490762075a960a975a8a097874070a9974097847062874060a9a695a0957062a980a0956095a9858593) = box35051_13_gram100_run24 :=
  run_from_eq row35051Orientation.signs 8 19 0x706270a960a97695a0747062a490762075a960a975a8a097874070a9974097847062874060a9a695a0957062a980a0956095a9858593 box35051_13_gram100_run0_eq (run_from_eq row35051Orientation.signs 8 11 0x706270a960a97695a0747062a490762075a960a975a8a097874070a9974097847062874060a9 box35051_13_gram100_run8_eq (run_from_eq row35051Orientation.signs 8 3 0x706270a960a97695a0747062a490762075a960a975a8 box35051_13_gram100_run16_eq (box35051_13_gram100_run24_eq)))

def box35051_13_gram100 : Tree 11 := .close 27 0x706270a960a97695a0747062a490762075a960a975a8a097874070a9974097847062874060a9a695a0957062a980a0956095a9858593
private theorem box35051_13_gram100_checked : box35051_13_gram100.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram98_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram100_run (by decide +kernel)

def box35051_13_gram98 : Tree 11 := .split 11 0x84904031a08360948093645380435491439150919031 5 9 (-88835589508002) box35051_13_gram99 box35051_13_gram100
private theorem box35051_13_gram98_checked : box35051_13_gram98.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram97_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram98_run box35051_13_gram98_left_eq box35051_13_gram98_right_eq box35051_13_gram99_checked box35051_13_gram100_checked

private def box35051_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram97_right.bind (run row35051Orientation.signs 8 0x4320321042a7a29592653265a274526340819531a4908490a980526092504250215053105210a0956095a985a0656094859381936453804354915391439150919031))).map Grid.toRows)
private def box35051_13_gram101_run0 : Option (Grid 11) := box35051_13_gram101_run0Rows.map Grid.ofRows
private theorem box35051_13_gram101_run0_eq : (box35051_13_gram97_right.bind (run row35051Orientation.signs 8 0x4320321042a7a29592653265a274526340819531a4908490a980526092504250215053105210a0956095a985a0656094859381936453804354915391439150919031)) = box35051_13_gram101_run0 := by decide +kernel

private def box35051_13_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram101_run0.bind (run row35051Orientation.signs 8 0x4320321042a7a29592653265a274526340819531a4908490a980526092504250215053105210a0956095a985a06560948593))).map Grid.toRows)
private def box35051_13_gram101_run8 : Option (Grid 11) := box35051_13_gram101_run8Rows.map Grid.ofRows
private theorem box35051_13_gram101_run8_eq : (box35051_13_gram101_run0.bind (run row35051Orientation.signs 8 0x4320321042a7a29592653265a274526340819531a4908490a980526092504250215053105210a0956095a985a06560948593)) = box35051_13_gram101_run8 := by decide +kernel

private def box35051_13_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram101_run8.bind (run row35051Orientation.signs 8 0x4320321042a7a29592653265a274526340819531a4908490a9805260925042502150))).map Grid.toRows)
private def box35051_13_gram101_run16 : Option (Grid 11) := box35051_13_gram101_run16Rows.map Grid.ofRows
private theorem box35051_13_gram101_run16_eq : (box35051_13_gram101_run8.bind (run row35051Orientation.signs 8 0x4320321042a7a29592653265a274526340819531a4908490a9805260925042502150)) = box35051_13_gram101_run16 := by decide +kernel

private def box35051_13_gram101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram101_run16.bind (run row35051Orientation.signs 8 0x4320321042a7a29592653265a27452634081))).map Grid.toRows)
private def box35051_13_gram101_run24 : Option (Grid 11) := box35051_13_gram101_run24Rows.map Grid.ofRows
private theorem box35051_13_gram101_run24_eq : (box35051_13_gram101_run16.bind (run row35051Orientation.signs 8 0x4320321042a7a29592653265a27452634081)) = box35051_13_gram101_run24 := by decide +kernel

private def box35051_13_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram101_run24.bind (run row35051Orientation.signs 1 0x4320))).map Grid.toRows)
private def box35051_13_gram101_run32 : Option (Grid 11) := box35051_13_gram101_run32Rows.map Grid.ofRows
private theorem box35051_13_gram101_run32_eq : (box35051_13_gram101_run24.bind (run row35051Orientation.signs 1 0x4320)) = box35051_13_gram101_run32 := by decide +kernel

private theorem box35051_13_gram101_run : box35051_13_gram97_right.bind (run row35051Orientation.signs 33 0x4320321042a7a29592653265a274526340819531a4908490a980526092504250215053105210a0956095a985a0656094859381936453804354915391439150919031) = box35051_13_gram101_run32 :=
  run_from_eq row35051Orientation.signs 8 25 0x4320321042a7a29592653265a274526340819531a4908490a980526092504250215053105210a0956095a985a0656094859381936453804354915391439150919031 box35051_13_gram101_run0_eq (run_from_eq row35051Orientation.signs 8 17 0x4320321042a7a29592653265a274526340819531a4908490a980526092504250215053105210a0956095a985a06560948593 box35051_13_gram101_run8_eq (run_from_eq row35051Orientation.signs 8 9 0x4320321042a7a29592653265a274526340819531a4908490a9805260925042502150 box35051_13_gram101_run16_eq (run_from_eq row35051Orientation.signs 8 1 0x4320321042a7a29592653265a27452634081 box35051_13_gram101_run24_eq (box35051_13_gram101_run32_eq))))

def box35051_13_gram101 : Tree 11 := .close 33 0x4320321042a7a29592653265a274526340819531a4908490a980526092504250215053105210a0956095a985a0656094859381936453804354915391439150919031
private theorem box35051_13_gram101_checked : box35051_13_gram101.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram97_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram101_run (by decide +kernel)

def box35051_13_gram97 : Tree 11 := .split 0 0x0 1 9 (135469462452805) box35051_13_gram98 box35051_13_gram101
private theorem box35051_13_gram97_checked : box35051_13_gram97.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram96_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram97_run box35051_13_gram97_left_eq box35051_13_gram97_right_eq box35051_13_gram98_checked box35051_13_gram101_checked

private def box35051_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram96_right.bind (run row35051Orientation.signs 5 0xa083a398a395a9858593))).map Grid.toRows)
private def box35051_13_gram102_run0 : Option (Grid 11) := box35051_13_gram102_run0Rows.map Grid.ofRows
private theorem box35051_13_gram102_run0_eq : (box35051_13_gram96_right.bind (run row35051Orientation.signs 5 0xa083a398a395a9858593)) = box35051_13_gram102_run0 := by decide +kernel

private theorem box35051_13_gram102_run : box35051_13_gram96_right.bind (run row35051Orientation.signs 5 0xa083a398a395a9858593) = box35051_13_gram102_run0 :=
  box35051_13_gram102_run0_eq

private def box35051_13_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram102_run0 0 0 1 9 (135469462452805) false).map Grid.toRows)
private def box35051_13_gram102_left : Option (Grid 11) := box35051_13_gram102_leftRows.map Grid.ofRows
private theorem box35051_13_gram102_left_eq : splitChild? row35051Orientation.signs box35051_13_gram102_run0 0 0 1 9 (135469462452805) false = box35051_13_gram102_left := by decide +kernel

private def box35051_13_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram102_run0 0 0 1 9 (135469462452805) true).map Grid.toRows)
private def box35051_13_gram102_right : Option (Grid 11) := box35051_13_gram102_rightRows.map Grid.ofRows
private theorem box35051_13_gram102_right_eq : splitChild? row35051Orientation.signs box35051_13_gram102_run0 0 0 1 9 (135469462452805) true = box35051_13_gram102_right := by decide +kernel

private def box35051_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram102_left.bind (run row35051Orientation.signs 8 0x849080314031a0958193a9838043439150919031))).map Grid.toRows)
private def box35051_13_gram103_run0 : Option (Grid 11) := box35051_13_gram103_run0Rows.map Grid.ofRows
private theorem box35051_13_gram103_run0_eq : (box35051_13_gram102_left.bind (run row35051Orientation.signs 8 0x849080314031a0958193a9838043439150919031)) = box35051_13_gram103_run0 := by decide +kernel

private def box35051_13_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram103_run0.bind (run row35051Orientation.signs 2 0x84908031))).map Grid.toRows)
private def box35051_13_gram103_run8 : Option (Grid 11) := box35051_13_gram103_run8Rows.map Grid.ofRows
private theorem box35051_13_gram103_run8_eq : (box35051_13_gram103_run0.bind (run row35051Orientation.signs 2 0x84908031)) = box35051_13_gram103_run8 := by decide +kernel

private theorem box35051_13_gram103_run : box35051_13_gram102_left.bind (run row35051Orientation.signs 10 0x849080314031a0958193a9838043439150919031) = box35051_13_gram103_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x849080314031a0958193a9838043439150919031 box35051_13_gram103_run0_eq (box35051_13_gram103_run8_eq)

private def box35051_13_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram103_run8 0 0 5 9 (-64079977208828) false).map Grid.toRows)
private def box35051_13_gram103_left : Option (Grid 11) := box35051_13_gram103_leftRows.map Grid.ofRows
private theorem box35051_13_gram103_left_eq : splitChild? row35051Orientation.signs box35051_13_gram103_run8 0 0 5 9 (-64079977208828) false = box35051_13_gram103_left := by decide +kernel

private def box35051_13_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram103_run8 0 0 5 9 (-64079977208828) true).map Grid.toRows)
private def box35051_13_gram103_right : Option (Grid 11) := box35051_13_gram103_rightRows.map Grid.ofRows
private theorem box35051_13_gram103_right_eq : splitChild? row35051Orientation.signs box35051_13_gram103_run8 0 0 5 9 (-64079977208828) true = box35051_13_gram103_right := by decide +kernel

private def box35051_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram103_left.bind (run row35051Orientation.signs 8 0x706260a9a695a980a095a98042a7a095a980a480a3956195a09550915490a980))).map Grid.toRows)
private def box35051_13_gram104_run0 : Option (Grid 11) := box35051_13_gram104_run0Rows.map Grid.ofRows
private theorem box35051_13_gram104_run0_eq : (box35051_13_gram103_left.bind (run row35051Orientation.signs 8 0x706260a9a695a980a095a98042a7a095a980a480a3956195a09550915490a980)) = box35051_13_gram104_run0 := by decide +kernel

private def box35051_13_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram104_run0.bind (run row35051Orientation.signs 8 0x706260a9a695a980a095a98042a7a095))).map Grid.toRows)
private def box35051_13_gram104_run8 : Option (Grid 11) := box35051_13_gram104_run8Rows.map Grid.ofRows
private theorem box35051_13_gram104_run8_eq : (box35051_13_gram104_run0.bind (run row35051Orientation.signs 8 0x706260a9a695a980a095a98042a7a095)) = box35051_13_gram104_run8 := by decide +kernel

private theorem box35051_13_gram104_run : box35051_13_gram103_left.bind (run row35051Orientation.signs 16 0x706260a9a695a980a095a98042a7a095a980a480a3956195a09550915490a980) = box35051_13_gram104_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x706260a9a695a980a095a98042a7a095a980a480a3956195a09550915490a980 box35051_13_gram104_run0_eq (box35051_13_gram104_run8_eq)

private def box35051_13_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram104_run8 0 0 1 9 (126464129076913) false).map Grid.toRows)
private def box35051_13_gram104_left : Option (Grid 11) := box35051_13_gram104_leftRows.map Grid.ofRows
private theorem box35051_13_gram104_left_eq : splitChild? row35051Orientation.signs box35051_13_gram104_run8 0 0 1 9 (126464129076913) false = box35051_13_gram104_left := by decide +kernel

private def box35051_13_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram104_run8 0 0 1 9 (126464129076913) true).map Grid.toRows)
private def box35051_13_gram104_right : Option (Grid 11) := box35051_13_gram104_rightRows.map Grid.ofRows
private theorem box35051_13_gram104_right_eq : splitChild? row35051Orientation.signs box35051_13_gram104_run8 0 0 1 9 (126464129076913) true = box35051_13_gram104_right := by decide +kernel

private def box35051_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram104_left.bind (run row35051Orientation.signs 8 0x5420521042a721a7a2965296a695a1957184a274715442818261403187a0a4908490a190a98021609250823061988695a095609581938043859154914391809150919031))).map Grid.toRows)
private def box35051_13_gram105_run0 : Option (Grid 11) := box35051_13_gram105_run0Rows.map Grid.ofRows
private theorem box35051_13_gram105_run0_eq : (box35051_13_gram104_left.bind (run row35051Orientation.signs 8 0x5420521042a721a7a2965296a695a1957184a274715442818261403187a0a4908490a190a98021609250823061988695a095609581938043859154914391809150919031)) = box35051_13_gram105_run0 := by decide +kernel

private def box35051_13_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram105_run0.bind (run row35051Orientation.signs 8 0x5420521042a721a7a2965296a695a1957184a274715442818261403187a0a4908490a190a98021609250823061988695a0956095))).map Grid.toRows)
private def box35051_13_gram105_run8 : Option (Grid 11) := box35051_13_gram105_run8Rows.map Grid.ofRows
private theorem box35051_13_gram105_run8_eq : (box35051_13_gram105_run0.bind (run row35051Orientation.signs 8 0x5420521042a721a7a2965296a695a1957184a274715442818261403187a0a4908490a190a98021609250823061988695a0956095)) = box35051_13_gram105_run8 := by decide +kernel

private def box35051_13_gram105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram105_run8.bind (run row35051Orientation.signs 8 0x5420521042a721a7a2965296a695a1957184a274715442818261403187a0a4908490a190))).map Grid.toRows)
private def box35051_13_gram105_run16 : Option (Grid 11) := box35051_13_gram105_run16Rows.map Grid.ofRows
private theorem box35051_13_gram105_run16_eq : (box35051_13_gram105_run8.bind (run row35051Orientation.signs 8 0x5420521042a721a7a2965296a695a1957184a274715442818261403187a0a4908490a190)) = box35051_13_gram105_run16 := by decide +kernel

private def box35051_13_gram105_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram105_run16.bind (run row35051Orientation.signs 8 0x5420521042a721a7a2965296a695a1957184a274))).map Grid.toRows)
private def box35051_13_gram105_run24 : Option (Grid 11) := box35051_13_gram105_run24Rows.map Grid.ofRows
private theorem box35051_13_gram105_run24_eq : (box35051_13_gram105_run16.bind (run row35051Orientation.signs 8 0x5420521042a721a7a2965296a695a1957184a274)) = box35051_13_gram105_run24 := by decide +kernel

private def box35051_13_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram105_run24.bind (run row35051Orientation.signs 2 0x54205210))).map Grid.toRows)
private def box35051_13_gram105_run32 : Option (Grid 11) := box35051_13_gram105_run32Rows.map Grid.ofRows
private theorem box35051_13_gram105_run32_eq : (box35051_13_gram105_run24.bind (run row35051Orientation.signs 2 0x54205210)) = box35051_13_gram105_run32 := by decide +kernel

private theorem box35051_13_gram105_run : box35051_13_gram104_left.bind (run row35051Orientation.signs 34 0x5420521042a721a7a2965296a695a1957184a274715442818261403187a0a4908490a190a98021609250823061988695a095609581938043859154914391809150919031) = box35051_13_gram105_run32 :=
  run_from_eq row35051Orientation.signs 8 26 0x5420521042a721a7a2965296a695a1957184a274715442818261403187a0a4908490a190a98021609250823061988695a095609581938043859154914391809150919031 box35051_13_gram105_run0_eq (run_from_eq row35051Orientation.signs 8 18 0x5420521042a721a7a2965296a695a1957184a274715442818261403187a0a4908490a190a98021609250823061988695a0956095 box35051_13_gram105_run8_eq (run_from_eq row35051Orientation.signs 8 10 0x5420521042a721a7a2965296a695a1957184a274715442818261403187a0a4908490a190 box35051_13_gram105_run16_eq (run_from_eq row35051Orientation.signs 8 2 0x5420521042a721a7a2965296a695a1957184a274 box35051_13_gram105_run24_eq (box35051_13_gram105_run32_eq))))

def box35051_13_gram105 : Tree 11 := .close 34 0x5420521042a721a7a2965296a695a1957184a274715442818261403187a0a4908490a190a98021609250823061988695a095609581938043859154914391809150919031
private theorem box35051_13_gram105_checked : box35051_13_gram105.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram104_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram105_run (by decide +kernel)

private def box35051_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram104_right.bind (run row35051Orientation.signs 8 0x4320321042a732a773a6a695a2747354a2634281a980a480216073408230762060a9a3986198a6958695a09575a470a47062408185415341803184905490a980a4806195a0956095849381938043439150919031))).map Grid.toRows)
private def box35051_13_gram106_run0 : Option (Grid 11) := box35051_13_gram106_run0Rows.map Grid.ofRows
private theorem box35051_13_gram106_run0_eq : (box35051_13_gram104_right.bind (run row35051Orientation.signs 8 0x4320321042a732a773a6a695a2747354a2634281a980a480216073408230762060a9a3986198a6958695a09575a470a47062408185415341803184905490a980a4806195a0956095849381938043439150919031)) = box35051_13_gram106_run0 := by decide +kernel

private def box35051_13_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram106_run0.bind (run row35051Orientation.signs 8 0x4320321042a732a773a6a695a2747354a2634281a980a480216073408230762060a9a3986198a6958695a09575a470a47062408185415341803184905490a980a4806195))).map Grid.toRows)
private def box35051_13_gram106_run8 : Option (Grid 11) := box35051_13_gram106_run8Rows.map Grid.ofRows
private theorem box35051_13_gram106_run8_eq : (box35051_13_gram106_run0.bind (run row35051Orientation.signs 8 0x4320321042a732a773a6a695a2747354a2634281a980a480216073408230762060a9a3986198a6958695a09575a470a47062408185415341803184905490a980a4806195)) = box35051_13_gram106_run8 := by decide +kernel

private def box35051_13_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram106_run8.bind (run row35051Orientation.signs 8 0x4320321042a732a773a6a695a2747354a2634281a980a480216073408230762060a9a3986198a6958695a09575a470a470624081))).map Grid.toRows)
private def box35051_13_gram106_run16 : Option (Grid 11) := box35051_13_gram106_run16Rows.map Grid.ofRows
private theorem box35051_13_gram106_run16_eq : (box35051_13_gram106_run8.bind (run row35051Orientation.signs 8 0x4320321042a732a773a6a695a2747354a2634281a980a480216073408230762060a9a3986198a6958695a09575a470a470624081)) = box35051_13_gram106_run16 := by decide +kernel

private def box35051_13_gram106_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram106_run16.bind (run row35051Orientation.signs 8 0x4320321042a732a773a6a695a2747354a2634281a980a480216073408230762060a9a398))).map Grid.toRows)
private def box35051_13_gram106_run24 : Option (Grid 11) := box35051_13_gram106_run24Rows.map Grid.ofRows
private theorem box35051_13_gram106_run24_eq : (box35051_13_gram106_run16.bind (run row35051Orientation.signs 8 0x4320321042a732a773a6a695a2747354a2634281a980a480216073408230762060a9a398)) = box35051_13_gram106_run24 := by decide +kernel

private def box35051_13_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram106_run24.bind (run row35051Orientation.signs 8 0x4320321042a732a773a6a695a2747354a2634281))).map Grid.toRows)
private def box35051_13_gram106_run32 : Option (Grid 11) := box35051_13_gram106_run32Rows.map Grid.ofRows
private theorem box35051_13_gram106_run32_eq : (box35051_13_gram106_run24.bind (run row35051Orientation.signs 8 0x4320321042a732a773a6a695a2747354a2634281)) = box35051_13_gram106_run32 := by decide +kernel

private def box35051_13_gram106_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram106_run32.bind (run row35051Orientation.signs 2 0x43203210))).map Grid.toRows)
private def box35051_13_gram106_run40 : Option (Grid 11) := box35051_13_gram106_run40Rows.map Grid.ofRows
private theorem box35051_13_gram106_run40_eq : (box35051_13_gram106_run32.bind (run row35051Orientation.signs 2 0x43203210)) = box35051_13_gram106_run40 := by decide +kernel

private theorem box35051_13_gram106_run : box35051_13_gram104_right.bind (run row35051Orientation.signs 42 0x4320321042a732a773a6a695a2747354a2634281a980a480216073408230762060a9a3986198a6958695a09575a470a47062408185415341803184905490a980a4806195a0956095849381938043439150919031) = box35051_13_gram106_run40 :=
  run_from_eq row35051Orientation.signs 8 34 0x4320321042a732a773a6a695a2747354a2634281a980a480216073408230762060a9a3986198a6958695a09575a470a47062408185415341803184905490a980a4806195a0956095849381938043439150919031 box35051_13_gram106_run0_eq (run_from_eq row35051Orientation.signs 8 26 0x4320321042a732a773a6a695a2747354a2634281a980a480216073408230762060a9a3986198a6958695a09575a470a47062408185415341803184905490a980a4806195 box35051_13_gram106_run8_eq (run_from_eq row35051Orientation.signs 8 18 0x4320321042a732a773a6a695a2747354a2634281a980a480216073408230762060a9a3986198a6958695a09575a470a470624081 box35051_13_gram106_run16_eq (run_from_eq row35051Orientation.signs 8 10 0x4320321042a732a773a6a695a2747354a2634281a980a480216073408230762060a9a398 box35051_13_gram106_run24_eq (run_from_eq row35051Orientation.signs 8 2 0x4320321042a732a773a6a695a2747354a2634281 box35051_13_gram106_run32_eq (box35051_13_gram106_run40_eq)))))

def box35051_13_gram106 : Tree 11 := .close 42 0x4320321042a732a773a6a695a2747354a2634281a980a480216073408230762060a9a3986198a6958695a09575a470a47062408185415341803184905490a980a4806195a0956095849381938043439150919031
private theorem box35051_13_gram106_checked : box35051_13_gram106.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram104_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram106_run (by decide +kernel)

def box35051_13_gram104 : Tree 11 := .split 16 0x706260a9a695a980a095a98042a7a095a980a480a3956195a09550915490a980 1 9 (126464129076913) box35051_13_gram105 box35051_13_gram106
private theorem box35051_13_gram104_checked : box35051_13_gram104.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram103_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram104_run box35051_13_gram104_left_eq box35051_13_gram104_right_eq box35051_13_gram105_checked box35051_13_gram106_checked

private def box35051_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram103_right.bind (run row35051Orientation.signs 8 0x82612180824042a7a296a6958695a9838261a490925085a9a3986198829652968695a395a9858541534192506195a095549150915490))).map Grid.toRows)
private def box35051_13_gram107_run0 : Option (Grid 11) := box35051_13_gram107_run0Rows.map Grid.ofRows
private theorem box35051_13_gram107_run0_eq : (box35051_13_gram103_right.bind (run row35051Orientation.signs 8 0x82612180824042a7a296a6958695a9838261a490925085a9a3986198829652968695a395a9858541534192506195a095549150915490)) = box35051_13_gram107_run0 := by decide +kernel

private def box35051_13_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram107_run0.bind (run row35051Orientation.signs 8 0x82612180824042a7a296a6958695a9838261a490925085a9a3986198829652968695a395a985))).map Grid.toRows)
private def box35051_13_gram107_run8 : Option (Grid 11) := box35051_13_gram107_run8Rows.map Grid.ofRows
private theorem box35051_13_gram107_run8_eq : (box35051_13_gram107_run0.bind (run row35051Orientation.signs 8 0x82612180824042a7a296a6958695a9838261a490925085a9a3986198829652968695a395a985)) = box35051_13_gram107_run8 := by decide +kernel

private def box35051_13_gram107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram107_run8.bind (run row35051Orientation.signs 8 0x82612180824042a7a296a6958695a9838261a4909250))).map Grid.toRows)
private def box35051_13_gram107_run16 : Option (Grid 11) := box35051_13_gram107_run16Rows.map Grid.ofRows
private theorem box35051_13_gram107_run16_eq : (box35051_13_gram107_run8.bind (run row35051Orientation.signs 8 0x82612180824042a7a296a6958695a9838261a4909250)) = box35051_13_gram107_run16 := by decide +kernel

private def box35051_13_gram107_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram107_run16.bind (run row35051Orientation.signs 3 0x826121808240))).map Grid.toRows)
private def box35051_13_gram107_run24 : Option (Grid 11) := box35051_13_gram107_run24Rows.map Grid.ofRows
private theorem box35051_13_gram107_run24_eq : (box35051_13_gram107_run16.bind (run row35051Orientation.signs 3 0x826121808240)) = box35051_13_gram107_run24 := by decide +kernel

private theorem box35051_13_gram107_run : box35051_13_gram103_right.bind (run row35051Orientation.signs 27 0x82612180824042a7a296a6958695a9838261a490925085a9a3986198829652968695a395a9858541534192506195a095549150915490) = box35051_13_gram107_run24 :=
  run_from_eq row35051Orientation.signs 8 19 0x82612180824042a7a296a6958695a9838261a490925085a9a3986198829652968695a395a9858541534192506195a095549150915490 box35051_13_gram107_run0_eq (run_from_eq row35051Orientation.signs 8 11 0x82612180824042a7a296a6958695a9838261a490925085a9a3986198829652968695a395a985 box35051_13_gram107_run8_eq (run_from_eq row35051Orientation.signs 8 3 0x82612180824042a7a296a6958695a9838261a4909250 box35051_13_gram107_run16_eq (box35051_13_gram107_run24_eq)))

def box35051_13_gram107 : Tree 11 := .close 27 0x82612180824042a7a296a6958695a9838261a490925085a9a3986198829652968695a395a9858541534192506195a095549150915490
private theorem box35051_13_gram107_checked : box35051_13_gram107.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram103_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram107_run (by decide +kernel)

def box35051_13_gram103 : Tree 11 := .split 10 0x849080314031a0958193a9838043439150919031 5 9 (-64079977208828) box35051_13_gram104 box35051_13_gram107
private theorem box35051_13_gram103_checked : box35051_13_gram103.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram102_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram103_run box35051_13_gram103_left_eq box35051_13_gram103_right_eq box35051_13_gram104_checked box35051_13_gram107_checked

private def box35051_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram102_right.bind (run row35051Orientation.signs 8 0x706276a970a9a695a9809740a0959784706240818490a98060988695a095408180318193809150919031))).map Grid.toRows)
private def box35051_13_gram108_run0 : Option (Grid 11) := box35051_13_gram108_run0Rows.map Grid.ofRows
private theorem box35051_13_gram108_run0_eq : (box35051_13_gram102_right.bind (run row35051Orientation.signs 8 0x706276a970a9a695a9809740a0959784706240818490a98060988695a095408180318193809150919031)) = box35051_13_gram108_run0 := by decide +kernel

private def box35051_13_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram108_run0.bind (run row35051Orientation.signs 8 0x706276a970a9a695a9809740a0959784706240818490a9806098))).map Grid.toRows)
private def box35051_13_gram108_run8 : Option (Grid 11) := box35051_13_gram108_run8Rows.map Grid.ofRows
private theorem box35051_13_gram108_run8_eq : (box35051_13_gram108_run0.bind (run row35051Orientation.signs 8 0x706276a970a9a695a9809740a0959784706240818490a9806098)) = box35051_13_gram108_run8 := by decide +kernel

private def box35051_13_gram108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram108_run8.bind (run row35051Orientation.signs 5 0x706276a970a9a695a980))).map Grid.toRows)
private def box35051_13_gram108_run16 : Option (Grid 11) := box35051_13_gram108_run16Rows.map Grid.ofRows
private theorem box35051_13_gram108_run16_eq : (box35051_13_gram108_run8.bind (run row35051Orientation.signs 5 0x706276a970a9a695a980)) = box35051_13_gram108_run16 := by decide +kernel

private theorem box35051_13_gram108_run : box35051_13_gram102_right.bind (run row35051Orientation.signs 21 0x706276a970a9a695a9809740a0959784706240818490a98060988695a095408180318193809150919031) = box35051_13_gram108_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0x706276a970a9a695a9809740a0959784706240818490a98060988695a095408180318193809150919031 box35051_13_gram108_run0_eq (run_from_eq row35051Orientation.signs 8 5 0x706276a970a9a695a9809740a0959784706240818490a9806098 box35051_13_gram108_run8_eq (box35051_13_gram108_run16_eq))

def box35051_13_gram108 : Tree 11 := .close 21 0x706276a970a9a695a9809740a0959784706240818490a98060988695a095408180318193809150919031
private theorem box35051_13_gram108_checked : box35051_13_gram108.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram102_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram108_run (by decide +kernel)

def box35051_13_gram102 : Tree 11 := .split 5 0xa083a398a395a9858593 1 9 (135469462452805) box35051_13_gram103 box35051_13_gram108
private theorem box35051_13_gram102_checked : box35051_13_gram102.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram96_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram102_run box35051_13_gram102_left_eq box35051_13_gram102_right_eq box35051_13_gram103_checked box35051_13_gram108_checked

def box35051_13_gram96 : Tree 11 := .split 2 0x40314391 5 9 (-76457783358415) box35051_13_gram97 box35051_13_gram102
private theorem box35051_13_gram96_checked : box35051_13_gram96.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram95_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram96_run box35051_13_gram96_left_eq box35051_13_gram96_right_eq box35051_13_gram97_checked box35051_13_gram102_checked

private def box35051_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram95_right.bind (run row35051Orientation.signs 8 0x324042304320321042a7a274438132618490a480428021808230321082a76195a095a985859395418541543121608740a065609470625491438140819031803160318490619581939153408195318031531081938043439150919031))).map Grid.toRows)
private def box35051_13_gram109_run0 : Option (Grid 11) := box35051_13_gram109_run0Rows.map Grid.ofRows
private theorem box35051_13_gram109_run0_eq : (box35051_13_gram95_right.bind (run row35051Orientation.signs 8 0x324042304320321042a7a274438132618490a480428021808230321082a76195a095a985859395418541543121608740a065609470625491438140819031803160318490619581939153408195318031531081938043439150919031)) = box35051_13_gram109_run0 := by decide +kernel

private def box35051_13_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram109_run0.bind (run row35051Orientation.signs 8 0x324042304320321042a7a274438132618490a480428021808230321082a76195a095a985859395418541543121608740a0656094706254914381408190318031603184906195819391534081))).map Grid.toRows)
private def box35051_13_gram109_run8 : Option (Grid 11) := box35051_13_gram109_run8Rows.map Grid.ofRows
private theorem box35051_13_gram109_run8_eq : (box35051_13_gram109_run0.bind (run row35051Orientation.signs 8 0x324042304320321042a7a274438132618490a480428021808230321082a76195a095a985859395418541543121608740a0656094706254914381408190318031603184906195819391534081)) = box35051_13_gram109_run8 := by decide +kernel

private def box35051_13_gram109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram109_run8.bind (run row35051Orientation.signs 8 0x324042304320321042a7a274438132618490a480428021808230321082a76195a095a985859395418541543121608740a06560947062549143814081))).map Grid.toRows)
private def box35051_13_gram109_run16 : Option (Grid 11) := box35051_13_gram109_run16Rows.map Grid.ofRows
private theorem box35051_13_gram109_run16_eq : (box35051_13_gram109_run8.bind (run row35051Orientation.signs 8 0x324042304320321042a7a274438132618490a480428021808230321082a76195a095a985859395418541543121608740a06560947062549143814081)) = box35051_13_gram109_run16 := by decide +kernel

private def box35051_13_gram109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram109_run16.bind (run row35051Orientation.signs 8 0x324042304320321042a7a274438132618490a480428021808230321082a76195a095a9858593954185415431))).map Grid.toRows)
private def box35051_13_gram109_run24 : Option (Grid 11) := box35051_13_gram109_run24Rows.map Grid.ofRows
private theorem box35051_13_gram109_run24_eq : (box35051_13_gram109_run16.bind (run row35051Orientation.signs 8 0x324042304320321042a7a274438132618490a480428021808230321082a76195a095a9858593954185415431)) = box35051_13_gram109_run24 := by decide +kernel

private def box35051_13_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram109_run24.bind (run row35051Orientation.signs 8 0x324042304320321042a7a274438132618490a4804280218082303210))).map Grid.toRows)
private def box35051_13_gram109_run32 : Option (Grid 11) := box35051_13_gram109_run32Rows.map Grid.ofRows
private theorem box35051_13_gram109_run32_eq : (box35051_13_gram109_run24.bind (run row35051Orientation.signs 8 0x324042304320321042a7a274438132618490a4804280218082303210)) = box35051_13_gram109_run32 := by decide +kernel

private def box35051_13_gram109_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram109_run32.bind (run row35051Orientation.signs 6 0x324042304320321042a7a274))).map Grid.toRows)
private def box35051_13_gram109_run40 : Option (Grid 11) := box35051_13_gram109_run40Rows.map Grid.ofRows
private theorem box35051_13_gram109_run40_eq : (box35051_13_gram109_run32.bind (run row35051Orientation.signs 6 0x324042304320321042a7a274)) = box35051_13_gram109_run40 := by decide +kernel

private theorem box35051_13_gram109_run : box35051_13_gram95_right.bind (run row35051Orientation.signs 46 0x324042304320321042a7a274438132618490a480428021808230321082a76195a095a985859395418541543121608740a065609470625491438140819031803160318490619581939153408195318031531081938043439150919031) = box35051_13_gram109_run40 :=
  run_from_eq row35051Orientation.signs 8 38 0x324042304320321042a7a274438132618490a480428021808230321082a76195a095a985859395418541543121608740a065609470625491438140819031803160318490619581939153408195318031531081938043439150919031 box35051_13_gram109_run0_eq (run_from_eq row35051Orientation.signs 8 30 0x324042304320321042a7a274438132618490a480428021808230321082a76195a095a985859395418541543121608740a0656094706254914381408190318031603184906195819391534081 box35051_13_gram109_run8_eq (run_from_eq row35051Orientation.signs 8 22 0x324042304320321042a7a274438132618490a480428021808230321082a76195a095a985859395418541543121608740a06560947062549143814081 box35051_13_gram109_run16_eq (run_from_eq row35051Orientation.signs 8 14 0x324042304320321042a7a274438132618490a480428021808230321082a76195a095a9858593954185415431 box35051_13_gram109_run24_eq (run_from_eq row35051Orientation.signs 8 6 0x324042304320321042a7a274438132618490a4804280218082303210 box35051_13_gram109_run32_eq (box35051_13_gram109_run40_eq)))))

def box35051_13_gram109 : Tree 11 := .close 46 0x324042304320321042a7a274438132618490a480428021808230321082a76195a095a985859395418541543121608740a065609470625491438140819031803160318490619581939153408195318031531081938043439150919031
private theorem box35051_13_gram109_checked : box35051_13_gram109.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram95_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram109_run (by decide +kernel)

def box35051_13_gram95 : Tree 11 := .split 0 0x0 1 9 (153480129204588) box35051_13_gram96 box35051_13_gram109
private theorem box35051_13_gram95_checked : box35051_13_gram95.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram94_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram95_run box35051_13_gram95_left_eq box35051_13_gram95_right_eq box35051_13_gram96_checked box35051_13_gram109_checked

private theorem box35051_13_gram110_run : box35051_13_gram94_right.bind (run row35051Orientation.signs 0 0x0) = box35051_13_gram94_right :=
  run_from_zero row35051Orientation.signs 0 box35051_13_gram94_right

private def box35051_13_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram94_right 0 0 1 9 (158847320277654) false).map Grid.toRows)
private def box35051_13_gram110_left : Option (Grid 11) := box35051_13_gram110_leftRows.map Grid.ofRows
private theorem box35051_13_gram110_left_eq : splitChild? row35051Orientation.signs box35051_13_gram94_right 0 0 1 9 (158847320277654) false = box35051_13_gram110_left := by decide +kernel

private def box35051_13_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram94_right 0 0 1 9 (158847320277654) true).map Grid.toRows)
private def box35051_13_gram110_right : Option (Grid 11) := box35051_13_gram110_rightRows.map Grid.ofRows
private theorem box35051_13_gram110_right_eq : splitChild? row35051Orientation.signs box35051_13_gram94_right 0 0 1 9 (158847320277654) true = box35051_13_gram110_right := by decide +kernel

private theorem box35051_13_gram111_run : box35051_13_gram110_left.bind (run row35051Orientation.signs 0 0x0) = box35051_13_gram110_left :=
  run_from_zero row35051Orientation.signs 0 box35051_13_gram110_left

private def box35051_13_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram110_left 0 0 5 9 (-26946558760065) false).map Grid.toRows)
private def box35051_13_gram111_left : Option (Grid 11) := box35051_13_gram111_leftRows.map Grid.ofRows
private theorem box35051_13_gram111_left_eq : splitChild? row35051Orientation.signs box35051_13_gram110_left 0 0 5 9 (-26946558760065) false = box35051_13_gram111_left := by decide +kernel

private def box35051_13_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram110_left 0 0 5 9 (-26946558760065) true).map Grid.toRows)
private def box35051_13_gram111_right : Option (Grid 11) := box35051_13_gram111_rightRows.map Grid.ofRows
private theorem box35051_13_gram111_right_eq : splitChild? row35051Orientation.signs box35051_13_gram110_left 0 0 5 9 (-26946558760065) true = box35051_13_gram111_right := by decide +kernel

private def box35051_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram111_left.bind (run row35051Orientation.signs 8 0xa1938193a9834081903180318490a39891a5a095a1938193a98391a5a19380434391a0919031403191a5a1934391a39891a5a193a983a398a983a398a395a983a398a395a983a398a695a395a983a083a398a395a9858593))).map Grid.toRows)
private def box35051_13_gram112_run0 : Option (Grid 11) := box35051_13_gram112_run0Rows.map Grid.ofRows
private theorem box35051_13_gram112_run0_eq : (box35051_13_gram111_left.bind (run row35051Orientation.signs 8 0xa1938193a9834081903180318490a39891a5a095a1938193a98391a5a19380434391a0919031403191a5a1934391a39891a5a193a983a398a983a398a395a983a398a395a983a398a695a395a983a083a398a395a9858593)) = box35051_13_gram112_run0 := by decide +kernel

private def box35051_13_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram112_run0.bind (run row35051Orientation.signs 8 0xa1938193a9834081903180318490a39891a5a095a1938193a98391a5a19380434391a0919031403191a5a1934391a39891a5a193a983a398a983a398a395a983a398a395a983a398))).map Grid.toRows)
private def box35051_13_gram112_run8 : Option (Grid 11) := box35051_13_gram112_run8Rows.map Grid.ofRows
private theorem box35051_13_gram112_run8_eq : (box35051_13_gram112_run0.bind (run row35051Orientation.signs 8 0xa1938193a9834081903180318490a39891a5a095a1938193a98391a5a19380434391a0919031403191a5a1934391a39891a5a193a983a398a983a398a395a983a398a395a983a398)) = box35051_13_gram112_run8 := by decide +kernel

private def box35051_13_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram112_run8.bind (run row35051Orientation.signs 8 0xa1938193a9834081903180318490a39891a5a095a1938193a98391a5a19380434391a0919031403191a5a1934391a39891a5a193a983a398))).map Grid.toRows)
private def box35051_13_gram112_run16 : Option (Grid 11) := box35051_13_gram112_run16Rows.map Grid.ofRows
private theorem box35051_13_gram112_run16_eq : (box35051_13_gram112_run8.bind (run row35051Orientation.signs 8 0xa1938193a9834081903180318490a39891a5a095a1938193a98391a5a19380434391a0919031403191a5a1934391a39891a5a193a983a398)) = box35051_13_gram112_run16 := by decide +kernel

private def box35051_13_gram112_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram112_run16.bind (run row35051Orientation.signs 8 0xa1938193a9834081903180318490a39891a5a095a1938193a98391a5a19380434391a09190314031))).map Grid.toRows)
private def box35051_13_gram112_run24 : Option (Grid 11) := box35051_13_gram112_run24Rows.map Grid.ofRows
private theorem box35051_13_gram112_run24_eq : (box35051_13_gram112_run16.bind (run row35051Orientation.signs 8 0xa1938193a9834081903180318490a39891a5a095a1938193a98391a5a19380434391a09190314031)) = box35051_13_gram112_run24 := by decide +kernel

private def box35051_13_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram112_run24.bind (run row35051Orientation.signs 8 0xa1938193a9834081903180318490a39891a5a095a1938193))).map Grid.toRows)
private def box35051_13_gram112_run32 : Option (Grid 11) := box35051_13_gram112_run32Rows.map Grid.ofRows
private theorem box35051_13_gram112_run32_eq : (box35051_13_gram112_run24.bind (run row35051Orientation.signs 8 0xa1938193a9834081903180318490a39891a5a095a1938193)) = box35051_13_gram112_run32 := by decide +kernel

private def box35051_13_gram112_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram112_run32.bind (run row35051Orientation.signs 4 0xa1938193a9834081))).map Grid.toRows)
private def box35051_13_gram112_run40 : Option (Grid 11) := box35051_13_gram112_run40Rows.map Grid.ofRows
private theorem box35051_13_gram112_run40_eq : (box35051_13_gram112_run32.bind (run row35051Orientation.signs 4 0xa1938193a9834081)) = box35051_13_gram112_run40 := by decide +kernel

private theorem box35051_13_gram112_run : box35051_13_gram111_left.bind (run row35051Orientation.signs 44 0xa1938193a9834081903180318490a39891a5a095a1938193a98391a5a19380434391a0919031403191a5a1934391a39891a5a193a983a398a983a398a395a983a398a395a983a398a695a395a983a083a398a395a9858593) = box35051_13_gram112_run40 :=
  run_from_eq row35051Orientation.signs 8 36 0xa1938193a9834081903180318490a39891a5a095a1938193a98391a5a19380434391a0919031403191a5a1934391a39891a5a193a983a398a983a398a395a983a398a395a983a398a695a395a983a083a398a395a9858593 box35051_13_gram112_run0_eq (run_from_eq row35051Orientation.signs 8 28 0xa1938193a9834081903180318490a39891a5a095a1938193a98391a5a19380434391a0919031403191a5a1934391a39891a5a193a983a398a983a398a395a983a398a395a983a398 box35051_13_gram112_run8_eq (run_from_eq row35051Orientation.signs 8 20 0xa1938193a9834081903180318490a39891a5a095a1938193a98391a5a19380434391a0919031403191a5a1934391a39891a5a193a983a398 box35051_13_gram112_run16_eq (run_from_eq row35051Orientation.signs 8 12 0xa1938193a9834081903180318490a39891a5a095a1938193a98391a5a19380434391a09190314031 box35051_13_gram112_run24_eq (run_from_eq row35051Orientation.signs 8 4 0xa1938193a9834081903180318490a39891a5a095a1938193 box35051_13_gram112_run32_eq (box35051_13_gram112_run40_eq)))))

private def box35051_13_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram112_run40 0 0 1 9 (142573970464105) false).map Grid.toRows)
private def box35051_13_gram112_left : Option (Grid 11) := box35051_13_gram112_leftRows.map Grid.ofRows
private theorem box35051_13_gram112_left_eq : splitChild? row35051Orientation.signs box35051_13_gram112_run40 0 0 1 9 (142573970464105) false = box35051_13_gram112_left := by decide +kernel

private def box35051_13_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram112_run40 0 0 1 9 (142573970464105) true).map Grid.toRows)
private def box35051_13_gram112_right : Option (Grid 11) := box35051_13_gram112_rightRows.map Grid.ofRows
private theorem box35051_13_gram112_right_eq : splitChild? row35051Orientation.signs box35051_13_gram112_run40 0 0 1 9 (142573970464105) true = box35051_13_gram112_right := by decide +kernel

private def box35051_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram112_left.bind (run row35051Orientation.signs 8 0x8074706287a176a160a961a5a19571a48193a653a490))).map Grid.toRows)
private def box35051_13_gram113_run0 : Option (Grid 11) := box35051_13_gram113_run0Rows.map Grid.ofRows
private theorem box35051_13_gram113_run0_eq : (box35051_13_gram112_left.bind (run row35051Orientation.signs 8 0x8074706287a176a160a961a5a19571a48193a653a490)) = box35051_13_gram113_run0 := by decide +kernel

private def box35051_13_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram113_run0.bind (run row35051Orientation.signs 3 0x8074706287a1))).map Grid.toRows)
private def box35051_13_gram113_run8 : Option (Grid 11) := box35051_13_gram113_run8Rows.map Grid.ofRows
private theorem box35051_13_gram113_run8_eq : (box35051_13_gram113_run0.bind (run row35051Orientation.signs 3 0x8074706287a1)) = box35051_13_gram113_run8 := by decide +kernel

private theorem box35051_13_gram113_run : box35051_13_gram112_left.bind (run row35051Orientation.signs 11 0x8074706287a176a160a961a5a19571a48193a653a490) = box35051_13_gram113_run8 :=
  run_from_eq row35051Orientation.signs 8 3 0x8074706287a176a160a961a5a19571a48193a653a490 box35051_13_gram113_run0_eq (box35051_13_gram113_run8_eq)

def box35051_13_gram113 : Tree 11 := .close 11 0x8074706287a176a160a961a5a19571a48193a653a490
private theorem box35051_13_gram113_checked : box35051_13_gram113.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram112_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram113_run (by decide +kernel)

private def box35051_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram112_right.bind (run row35051Orientation.signs 8 0x842082a742a7a27442814081826182a0a4908490a9802160874060a970a46094a074a65364537062a0814081803184905490a480609842a761a5869570a46493a193819380434391a09143814081854190318031a49084905490))).map Grid.toRows)
private def box35051_13_gram114_run0 : Option (Grid 11) := box35051_13_gram114_run0Rows.map Grid.ofRows
private theorem box35051_13_gram114_run0_eq : (box35051_13_gram112_right.bind (run row35051Orientation.signs 8 0x842082a742a7a27442814081826182a0a4908490a9802160874060a970a46094a074a65364537062a0814081803184905490a480609842a761a5869570a46493a193819380434391a09143814081854190318031a49084905490)) = box35051_13_gram114_run0 := by decide +kernel

private def box35051_13_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram114_run0.bind (run row35051Orientation.signs 8 0x842082a742a7a27442814081826182a0a4908490a9802160874060a970a46094a074a65364537062a0814081803184905490a480609842a761a5869570a46493a193819380434391a091))).map Grid.toRows)
private def box35051_13_gram114_run8 : Option (Grid 11) := box35051_13_gram114_run8Rows.map Grid.ofRows
private theorem box35051_13_gram114_run8_eq : (box35051_13_gram114_run0.bind (run row35051Orientation.signs 8 0x842082a742a7a27442814081826182a0a4908490a9802160874060a970a46094a074a65364537062a0814081803184905490a480609842a761a5869570a46493a193819380434391a091)) = box35051_13_gram114_run8 := by decide +kernel

private def box35051_13_gram114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram114_run8.bind (run row35051Orientation.signs 8 0x842082a742a7a27442814081826182a0a4908490a9802160874060a970a46094a074a65364537062a0814081803184905490a480609842a761a5))).map Grid.toRows)
private def box35051_13_gram114_run16 : Option (Grid 11) := box35051_13_gram114_run16Rows.map Grid.ofRows
private theorem box35051_13_gram114_run16_eq : (box35051_13_gram114_run8.bind (run row35051Orientation.signs 8 0x842082a742a7a27442814081826182a0a4908490a9802160874060a970a46094a074a65364537062a0814081803184905490a480609842a761a5)) = box35051_13_gram114_run16 := by decide +kernel

private def box35051_13_gram114_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram114_run16.bind (run row35051Orientation.signs 8 0x842082a742a7a27442814081826182a0a4908490a9802160874060a970a46094a074a65364537062a081))).map Grid.toRows)
private def box35051_13_gram114_run24 : Option (Grid 11) := box35051_13_gram114_run24Rows.map Grid.ofRows
private theorem box35051_13_gram114_run24_eq : (box35051_13_gram114_run16.bind (run row35051Orientation.signs 8 0x842082a742a7a27442814081826182a0a4908490a9802160874060a970a46094a074a65364537062a081)) = box35051_13_gram114_run24 := by decide +kernel

private def box35051_13_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram114_run24.bind (run row35051Orientation.signs 8 0x842082a742a7a27442814081826182a0a4908490a98021608740))).map Grid.toRows)
private def box35051_13_gram114_run32 : Option (Grid 11) := box35051_13_gram114_run32Rows.map Grid.ofRows
private theorem box35051_13_gram114_run32_eq : (box35051_13_gram114_run24.bind (run row35051Orientation.signs 8 0x842082a742a7a27442814081826182a0a4908490a98021608740)) = box35051_13_gram114_run32 := by decide +kernel

private def box35051_13_gram114_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram114_run32.bind (run row35051Orientation.signs 5 0x842082a742a7a2744281))).map Grid.toRows)
private def box35051_13_gram114_run40 : Option (Grid 11) := box35051_13_gram114_run40Rows.map Grid.ofRows
private theorem box35051_13_gram114_run40_eq : (box35051_13_gram114_run32.bind (run row35051Orientation.signs 5 0x842082a742a7a2744281)) = box35051_13_gram114_run40 := by decide +kernel

private theorem box35051_13_gram114_run : box35051_13_gram112_right.bind (run row35051Orientation.signs 45 0x842082a742a7a27442814081826182a0a4908490a9802160874060a970a46094a074a65364537062a0814081803184905490a480609842a761a5869570a46493a193819380434391a09143814081854190318031a49084905490) = box35051_13_gram114_run40 :=
  run_from_eq row35051Orientation.signs 8 37 0x842082a742a7a27442814081826182a0a4908490a9802160874060a970a46094a074a65364537062a0814081803184905490a480609842a761a5869570a46493a193819380434391a09143814081854190318031a49084905490 box35051_13_gram114_run0_eq (run_from_eq row35051Orientation.signs 8 29 0x842082a742a7a27442814081826182a0a4908490a9802160874060a970a46094a074a65364537062a0814081803184905490a480609842a761a5869570a46493a193819380434391a091 box35051_13_gram114_run8_eq (run_from_eq row35051Orientation.signs 8 21 0x842082a742a7a27442814081826182a0a4908490a9802160874060a970a46094a074a65364537062a0814081803184905490a480609842a761a5 box35051_13_gram114_run16_eq (run_from_eq row35051Orientation.signs 8 13 0x842082a742a7a27442814081826182a0a4908490a9802160874060a970a46094a074a65364537062a081 box35051_13_gram114_run24_eq (run_from_eq row35051Orientation.signs 8 5 0x842082a742a7a27442814081826182a0a4908490a98021608740 box35051_13_gram114_run32_eq (box35051_13_gram114_run40_eq)))))

def box35051_13_gram114 : Tree 11 := .close 45 0x842082a742a7a27442814081826182a0a4908490a9802160874060a970a46094a074a65364537062a0814081803184905490a480609842a761a5869570a46493a193819380434391a09143814081854190318031a49084905490
private theorem box35051_13_gram114_checked : box35051_13_gram114.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram112_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram114_run (by decide +kernel)

def box35051_13_gram112 : Tree 11 := .split 44 0xa1938193a9834081903180318490a39891a5a095a1938193a98391a5a19380434391a0919031403191a5a1934391a39891a5a193a983a398a983a398a395a983a398a395a983a398a695a395a983a083a398a395a9858593 1 9 (142573970464105) box35051_13_gram113 box35051_13_gram114
private theorem box35051_13_gram112_checked : box35051_13_gram112.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram111_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram112_run box35051_13_gram112_left_eq box35051_13_gram112_right_eq box35051_13_gram113_checked box35051_13_gram114_checked

private def box35051_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram111_right.bind (run row35051Orientation.signs 2 0x95315396))).map Grid.toRows)
private def box35051_13_gram115_run0 : Option (Grid 11) := box35051_13_gram115_run0Rows.map Grid.ofRows
private theorem box35051_13_gram115_run0_eq : (box35051_13_gram111_right.bind (run row35051Orientation.signs 2 0x95315396)) = box35051_13_gram115_run0 := by decide +kernel

private theorem box35051_13_gram115_run : box35051_13_gram111_right.bind (run row35051Orientation.signs 2 0x95315396) = box35051_13_gram115_run0 :=
  box35051_13_gram115_run0_eq

def box35051_13_gram115 : Tree 11 := .close 2 0x95315396
private theorem box35051_13_gram115_checked : box35051_13_gram115.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram111_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram115_run (by decide +kernel)

def box35051_13_gram111 : Tree 11 := .split 0 0x0 5 9 (-26946558760065) box35051_13_gram112 box35051_13_gram115
private theorem box35051_13_gram111_checked : box35051_13_gram111.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram110_left = true :=
  Tree.checkToFrom_split_eq box35051_13_gram111_run box35051_13_gram111_left_eq box35051_13_gram111_right_eq box35051_13_gram112_checked box35051_13_gram115_checked

private def box35051_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram110_right.bind (run row35051Orientation.signs 8 0x84904081803184908193804343919031))).map Grid.toRows)
private def box35051_13_gram116_run0 : Option (Grid 11) := box35051_13_gram116_run0Rows.map Grid.ofRows
private theorem box35051_13_gram116_run0_eq : (box35051_13_gram110_right.bind (run row35051Orientation.signs 8 0x84904081803184908193804343919031)) = box35051_13_gram116_run0 := by decide +kernel

private theorem box35051_13_gram116_run : box35051_13_gram110_right.bind (run row35051Orientation.signs 8 0x84904081803184908193804343919031) = box35051_13_gram116_run0 :=
  box35051_13_gram116_run0_eq

private def box35051_13_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram116_run0 0 0 5 9 (-26946558760065) false).map Grid.toRows)
private def box35051_13_gram116_left : Option (Grid 11) := box35051_13_gram116_leftRows.map Grid.ofRows
private theorem box35051_13_gram116_left_eq : splitChild? row35051Orientation.signs box35051_13_gram116_run0 0 0 5 9 (-26946558760065) false = box35051_13_gram116_left := by decide +kernel

private def box35051_13_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_13_gram116_run0 0 0 5 9 (-26946558760065) true).map Grid.toRows)
private def box35051_13_gram116_right : Option (Grid 11) := box35051_13_gram116_rightRows.map Grid.ofRows
private theorem box35051_13_gram116_right_eq : splitChild? row35051Orientation.signs box35051_13_gram116_run0 0 0 5 9 (-26946558760065) true = box35051_13_gram116_right := by decide +kernel

private def box35051_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram116_left.bind (run row35051Orientation.signs 8 0x21a52165a274a19352634263648143818490a4804280324042a7a2748193a0934381408180318490a4804280a39882a742a791a5a1938193a093a983a083826190318740a39891a5869570a4a193a983a083a48085a9a398a395a095a983a398a395a983a08370626031a398a3956195a9858593509185415490))).map Grid.toRows)
private def box35051_13_gram117_run0 : Option (Grid 11) := box35051_13_gram117_run0Rows.map Grid.ofRows
private theorem box35051_13_gram117_run0_eq : (box35051_13_gram116_left.bind (run row35051Orientation.signs 8 0x21a52165a274a19352634263648143818490a4804280324042a7a2748193a0934381408180318490a4804280a39882a742a791a5a1938193a093a983a083826190318740a39891a5869570a4a193a983a083a48085a9a398a395a095a983a398a395a983a08370626031a398a3956195a9858593509185415490)) = box35051_13_gram117_run0 := by decide +kernel

private def box35051_13_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram117_run0.bind (run row35051Orientation.signs 8 0x21a52165a274a19352634263648143818490a4804280324042a7a2748193a0934381408180318490a4804280a39882a742a791a5a1938193a093a983a083826190318740a39891a5869570a4a193a983a083a48085a9a398a395a095a983a398a395a983a08370626031))).map Grid.toRows)
private def box35051_13_gram117_run8 : Option (Grid 11) := box35051_13_gram117_run8Rows.map Grid.ofRows
private theorem box35051_13_gram117_run8_eq : (box35051_13_gram117_run0.bind (run row35051Orientation.signs 8 0x21a52165a274a19352634263648143818490a4804280324042a7a2748193a0934381408180318490a4804280a39882a742a791a5a1938193a093a983a083826190318740a39891a5869570a4a193a983a083a48085a9a398a395a095a983a398a395a983a08370626031)) = box35051_13_gram117_run8 := by decide +kernel

private def box35051_13_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram117_run8.bind (run row35051Orientation.signs 8 0x21a52165a274a19352634263648143818490a4804280324042a7a2748193a0934381408180318490a4804280a39882a742a791a5a1938193a093a983a083826190318740a39891a5869570a4a193a983a083a48085a9a398a395))).map Grid.toRows)
private def box35051_13_gram117_run16 : Option (Grid 11) := box35051_13_gram117_run16Rows.map Grid.ofRows
private theorem box35051_13_gram117_run16_eq : (box35051_13_gram117_run8.bind (run row35051Orientation.signs 8 0x21a52165a274a19352634263648143818490a4804280324042a7a2748193a0934381408180318490a4804280a39882a742a791a5a1938193a093a983a083826190318740a39891a5869570a4a193a983a083a48085a9a398a395)) = box35051_13_gram117_run16 := by decide +kernel

private def box35051_13_gram117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram117_run16.bind (run row35051Orientation.signs 8 0x21a52165a274a19352634263648143818490a4804280324042a7a2748193a0934381408180318490a4804280a39882a742a791a5a1938193a093a983a083826190318740a39891a58695))).map Grid.toRows)
private def box35051_13_gram117_run24 : Option (Grid 11) := box35051_13_gram117_run24Rows.map Grid.ofRows
private theorem box35051_13_gram117_run24_eq : (box35051_13_gram117_run16.bind (run row35051Orientation.signs 8 0x21a52165a274a19352634263648143818490a4804280324042a7a2748193a0934381408180318490a4804280a39882a742a791a5a1938193a093a983a083826190318740a39891a58695)) = box35051_13_gram117_run24 := by decide +kernel

private def box35051_13_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram117_run24.bind (run row35051Orientation.signs 8 0x21a52165a274a19352634263648143818490a4804280324042a7a2748193a0934381408180318490a4804280a39882a742a791a5a1938193a093))).map Grid.toRows)
private def box35051_13_gram117_run32 : Option (Grid 11) := box35051_13_gram117_run32Rows.map Grid.ofRows
private theorem box35051_13_gram117_run32_eq : (box35051_13_gram117_run24.bind (run row35051Orientation.signs 8 0x21a52165a274a19352634263648143818490a4804280324042a7a2748193a0934381408180318490a4804280a39882a742a791a5a1938193a093)) = box35051_13_gram117_run32 := by decide +kernel

private def box35051_13_gram117_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram117_run32.bind (run row35051Orientation.signs 8 0x21a52165a274a19352634263648143818490a4804280324042a7a2748193a0934381408180318490a480))).map Grid.toRows)
private def box35051_13_gram117_run40 : Option (Grid 11) := box35051_13_gram117_run40Rows.map Grid.ofRows
private theorem box35051_13_gram117_run40_eq : (box35051_13_gram117_run32.bind (run row35051Orientation.signs 8 0x21a52165a274a19352634263648143818490a4804280324042a7a2748193a0934381408180318490a480)) = box35051_13_gram117_run40 := by decide +kernel

private def box35051_13_gram117_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram117_run40.bind (run row35051Orientation.signs 8 0x21a52165a274a19352634263648143818490a4804280324042a7))).map Grid.toRows)
private def box35051_13_gram117_run48 : Option (Grid 11) := box35051_13_gram117_run48Rows.map Grid.ofRows
private theorem box35051_13_gram117_run48_eq : (box35051_13_gram117_run40.bind (run row35051Orientation.signs 8 0x21a52165a274a19352634263648143818490a4804280324042a7)) = box35051_13_gram117_run48 := by decide +kernel

private def box35051_13_gram117_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram117_run48.bind (run row35051Orientation.signs 5 0x21a52165a274a1935263))).map Grid.toRows)
private def box35051_13_gram117_run56 : Option (Grid 11) := box35051_13_gram117_run56Rows.map Grid.ofRows
private theorem box35051_13_gram117_run56_eq : (box35051_13_gram117_run48.bind (run row35051Orientation.signs 5 0x21a52165a274a1935263)) = box35051_13_gram117_run56 := by decide +kernel

private theorem box35051_13_gram117_run : box35051_13_gram116_left.bind (run row35051Orientation.signs 61 0x21a52165a274a19352634263648143818490a4804280324042a7a2748193a0934381408180318490a4804280a39882a742a791a5a1938193a093a983a083826190318740a39891a5869570a4a193a983a083a48085a9a398a395a095a983a398a395a983a08370626031a398a3956195a9858593509185415490) = box35051_13_gram117_run56 :=
  run_from_eq row35051Orientation.signs 8 53 0x21a52165a274a19352634263648143818490a4804280324042a7a2748193a0934381408180318490a4804280a39882a742a791a5a1938193a093a983a083826190318740a39891a5869570a4a193a983a083a48085a9a398a395a095a983a398a395a983a08370626031a398a3956195a9858593509185415490 box35051_13_gram117_run0_eq (run_from_eq row35051Orientation.signs 8 45 0x21a52165a274a19352634263648143818490a4804280324042a7a2748193a0934381408180318490a4804280a39882a742a791a5a1938193a093a983a083826190318740a39891a5869570a4a193a983a083a48085a9a398a395a095a983a398a395a983a08370626031 box35051_13_gram117_run8_eq (run_from_eq row35051Orientation.signs 8 37 0x21a52165a274a19352634263648143818490a4804280324042a7a2748193a0934381408180318490a4804280a39882a742a791a5a1938193a093a983a083826190318740a39891a5869570a4a193a983a083a48085a9a398a395 box35051_13_gram117_run16_eq (run_from_eq row35051Orientation.signs 8 29 0x21a52165a274a19352634263648143818490a4804280324042a7a2748193a0934381408180318490a4804280a39882a742a791a5a1938193a093a983a083826190318740a39891a58695 box35051_13_gram117_run24_eq (run_from_eq row35051Orientation.signs 8 21 0x21a52165a274a19352634263648143818490a4804280324042a7a2748193a0934381408180318490a4804280a39882a742a791a5a1938193a093 box35051_13_gram117_run32_eq (run_from_eq row35051Orientation.signs 8 13 0x21a52165a274a19352634263648143818490a4804280324042a7a2748193a0934381408180318490a480 box35051_13_gram117_run40_eq (run_from_eq row35051Orientation.signs 8 5 0x21a52165a274a19352634263648143818490a4804280324042a7 box35051_13_gram117_run48_eq (box35051_13_gram117_run56_eq)))))))

def box35051_13_gram117 : Tree 11 := .close 61 0x21a52165a274a19352634263648143818490a4804280324042a7a2748193a0934381408180318490a4804280a39882a742a791a5a1938193a093a983a083826190318740a39891a5869570a4a193a983a083a48085a9a398a395a095a983a398a395a983a08370626031a398a3956195a9858593509185415490
private theorem box35051_13_gram117_checked : box35051_13_gram117.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram116_left = true :=
  Tree.checkToFrom_close_eq box35051_13_gram117_run (by decide +kernel)

private def box35051_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram116_right.bind (run row35051Orientation.signs 8 0x42a7a265a2745263a65342818261326182a0a480325021505210a398a095a98586938593956361535031509885965396a695869563956195))).map Grid.toRows)
private def box35051_13_gram118_run0 : Option (Grid 11) := box35051_13_gram118_run0Rows.map Grid.ofRows
private theorem box35051_13_gram118_run0_eq : (box35051_13_gram116_right.bind (run row35051Orientation.signs 8 0x42a7a265a2745263a65342818261326182a0a480325021505210a398a095a98586938593956361535031509885965396a695869563956195)) = box35051_13_gram118_run0 := by decide +kernel

private def box35051_13_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram118_run0.bind (run row35051Orientation.signs 8 0x42a7a265a2745263a65342818261326182a0a480325021505210a398a095a9858693859395636153))).map Grid.toRows)
private def box35051_13_gram118_run8 : Option (Grid 11) := box35051_13_gram118_run8Rows.map Grid.ofRows
private theorem box35051_13_gram118_run8_eq : (box35051_13_gram118_run0.bind (run row35051Orientation.signs 8 0x42a7a265a2745263a65342818261326182a0a480325021505210a398a095a9858693859395636153)) = box35051_13_gram118_run8 := by decide +kernel

private def box35051_13_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram118_run8.bind (run row35051Orientation.signs 8 0x42a7a265a2745263a65342818261326182a0a48032502150))).map Grid.toRows)
private def box35051_13_gram118_run16 : Option (Grid 11) := box35051_13_gram118_run16Rows.map Grid.ofRows
private theorem box35051_13_gram118_run16_eq : (box35051_13_gram118_run8.bind (run row35051Orientation.signs 8 0x42a7a265a2745263a65342818261326182a0a48032502150)) = box35051_13_gram118_run16 := by decide +kernel

private def box35051_13_gram118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_13_gram118_run16.bind (run row35051Orientation.signs 4 0x42a7a265a2745263))).map Grid.toRows)
private def box35051_13_gram118_run24 : Option (Grid 11) := box35051_13_gram118_run24Rows.map Grid.ofRows
private theorem box35051_13_gram118_run24_eq : (box35051_13_gram118_run16.bind (run row35051Orientation.signs 4 0x42a7a265a2745263)) = box35051_13_gram118_run24 := by decide +kernel

private theorem box35051_13_gram118_run : box35051_13_gram116_right.bind (run row35051Orientation.signs 28 0x42a7a265a2745263a65342818261326182a0a480325021505210a398a095a98586938593956361535031509885965396a695869563956195) = box35051_13_gram118_run24 :=
  run_from_eq row35051Orientation.signs 8 20 0x42a7a265a2745263a65342818261326182a0a480325021505210a398a095a98586938593956361535031509885965396a695869563956195 box35051_13_gram118_run0_eq (run_from_eq row35051Orientation.signs 8 12 0x42a7a265a2745263a65342818261326182a0a480325021505210a398a095a9858693859395636153 box35051_13_gram118_run8_eq (run_from_eq row35051Orientation.signs 8 4 0x42a7a265a2745263a65342818261326182a0a48032502150 box35051_13_gram118_run16_eq (box35051_13_gram118_run24_eq)))

def box35051_13_gram118 : Tree 11 := .close 28 0x42a7a265a2745263a65342818261326182a0a480325021505210a398a095a98586938593956361535031509885965396a695869563956195
private theorem box35051_13_gram118_checked : box35051_13_gram118.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram116_right = true :=
  Tree.checkToFrom_close_eq box35051_13_gram118_run (by decide +kernel)

def box35051_13_gram116 : Tree 11 := .split 8 0x84904081803184908193804343919031 5 9 (-26946558760065) box35051_13_gram117 box35051_13_gram118
private theorem box35051_13_gram116_checked : box35051_13_gram116.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram110_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram116_run box35051_13_gram116_left_eq box35051_13_gram116_right_eq box35051_13_gram117_checked box35051_13_gram118_checked

def box35051_13_gram110 : Tree 11 := .split 0 0x0 1 9 (158847320277654) box35051_13_gram111 box35051_13_gram116
private theorem box35051_13_gram110_checked : box35051_13_gram110.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram94_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram110_run box35051_13_gram110_left_eq box35051_13_gram110_right_eq box35051_13_gram111_checked box35051_13_gram116_checked

def box35051_13_gram94 : Tree 11 := .split 0 0x0 5 9 (-51702171059240) box35051_13_gram95 box35051_13_gram110
private theorem box35051_13_gram94_checked : box35051_13_gram94.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram68_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram94_run box35051_13_gram94_left_eq box35051_13_gram94_right_eq box35051_13_gram95_checked box35051_13_gram110_checked

def box35051_13_gram68 : Tree 11 := .split 0 0x0 1 9 (117458795701022) box35051_13_gram69 box35051_13_gram94
private theorem box35051_13_gram68_checked : box35051_13_gram68.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box35051_13_gram68_run box35051_13_gram68_left_eq box35051_13_gram68_right_eq box35051_13_gram69_checked box35051_13_gram94_checked

def box35051_13_gram0 : Tree 11 := .split 10 0x21303210213032102130321021303210a3989184 5 9 (-101213395657589) box35051_13_gram1 box35051_13_gram68
private theorem box35051_13_gram0_checked : box35051_13_gram0.checkToFrom row35051Orientation.signs (fun _ => false) box35051_13_start = true :=
  Tree.checkToFrom_split_eq box35051_13_gram0_run box35051_13_gram0_left_eq box35051_13_gram0_right_eq box35051_13_gram1_checked box35051_13_gram68_checked

def box35051_13 : CoherenceTree 11 := .box box35051_13_gram0

theorem box35051_13_checked : box35051_13.withAngles row35051Pattern row35051Orientation.signs row35051Cuts
    (fun _ _ => false) (199805979788291, 200235844854287) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35051Pattern) (s := row35051Orientation.signs) (cuts := row35051Cuts)
    (finish := (fun _ _ => false)) (b := (199805979788291, 200235844854287)) (t := box35051_13_gram0)
    box35051_13_start_eq box35051_13_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
