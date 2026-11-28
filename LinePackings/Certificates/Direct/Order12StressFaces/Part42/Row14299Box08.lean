module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14299 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14299_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14299Pattern row14299Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box14299_8_start : Option (Grid 12) := box14299_8_startRows.map Grid.ofRows
private theorem box14299_8_start_eq : (some (angleStart row14299Pattern row14299Cuts (207112806300908, 207482242207841))) = box14299_8_start := by decide +kernel

private def box14299_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_8_start.bind (run row14299Orientation.signs 12 0x2130321021303210a83021303210a03121303210a0932130))).map Grid.toRows)
private def box14299_8_gram0_run0 : Option (Grid 12) := box14299_8_gram0_run0Rows.map Grid.ofRows
private theorem box14299_8_gram0_run0_eq : (box14299_8_start.bind (run row14299Orientation.signs 12 0x2130321021303210a83021303210a03121303210a0932130)) = box14299_8_gram0_run0 := by decide +kernel

private theorem box14299_8_gram0_run : box14299_8_start.bind (run row14299Orientation.signs 12 0x2130321021303210a83021303210a03121303210a0932130) = box14299_8_gram0_run0 :=
  box14299_8_gram0_run0_eq

private def box14299_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_8_gram0_run0 0 0 3 11 (-96184256488652) false).map Grid.toRows)
private def box14299_8_gram0_left : Option (Grid 12) := box14299_8_gram0_leftRows.map Grid.ofRows
private theorem box14299_8_gram0_left_eq : splitChild? row14299Orientation.signs box14299_8_gram0_run0 0 0 3 11 (-96184256488652) false = box14299_8_gram0_left := by decide +kernel

private def box14299_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_8_gram0_run0 0 0 3 11 (-96184256488652) true).map Grid.toRows)
private def box14299_8_gram0_right : Option (Grid 12) := box14299_8_gram0_rightRows.map Grid.ofRows
private theorem box14299_8_gram0_right_eq : splitChild? row14299Orientation.signs box14299_8_gram0_run0 0 0 3 11 (-96184256488652) true = box14299_8_gram0_right := by decide +kernel

private def box14299_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_8_gram0_left.bind (run row14299Orientation.signs 32 0xb07343a14031b3904310a1949173b0734031b39043109783b07343a1403198b0b3904310a194b0734031b3909173b073b39043109783b07343a1403198b0b3904310b073b390b0734031b390b097a194b093b07343a1))).map Grid.toRows)
private def box14299_8_gram1_run0 : Option (Grid 12) := box14299_8_gram1_run0Rows.map Grid.ofRows
private theorem box14299_8_gram1_run0_eq : (box14299_8_gram0_left.bind (run row14299Orientation.signs 32 0xb07343a14031b3904310a1949173b0734031b39043109783b07343a1403198b0b3904310a194b0734031b3909173b073b39043109783b07343a1403198b0b3904310b073b390b0734031b390b097a194b093b07343a1)) = box14299_8_gram1_run0 := by decide +kernel

private def box14299_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_8_gram1_run0.bind (run row14299Orientation.signs 11 0xb07343a14031b3904310a1949173b0734031b3904310))).map Grid.toRows)
private def box14299_8_gram1_run32 : Option (Grid 12) := box14299_8_gram1_run32Rows.map Grid.ofRows
private theorem box14299_8_gram1_run32_eq : (box14299_8_gram1_run0.bind (run row14299Orientation.signs 11 0xb07343a14031b3904310a1949173b0734031b3904310)) = box14299_8_gram1_run32 := by decide +kernel

private theorem box14299_8_gram1_run : box14299_8_gram0_left.bind (run row14299Orientation.signs 43 0xb07343a14031b3904310a1949173b0734031b39043109783b07343a1403198b0b3904310a194b0734031b3909173b073b39043109783b07343a1403198b0b3904310b073b390b0734031b390b097a194b093b07343a1) = box14299_8_gram1_run32 :=
  run_from_eq row14299Orientation.signs 32 11 0xb07343a14031b3904310a1949173b0734031b39043109783b07343a1403198b0b3904310a194b0734031b3909173b073b39043109783b07343a1403198b0b3904310b073b390b0734031b390b097a194b093b07343a1 box14299_8_gram1_run0_eq (box14299_8_gram1_run32_eq)

private def box14299_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_8_gram1_run32 0 0 3 4 (94224688070840) false).map Grid.toRows)
private def box14299_8_gram1_left : Option (Grid 12) := box14299_8_gram1_leftRows.map Grid.ofRows
private theorem box14299_8_gram1_left_eq : splitChild? row14299Orientation.signs box14299_8_gram1_run32 0 0 3 4 (94224688070840) false = box14299_8_gram1_left := by decide +kernel

private def box14299_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_8_gram1_run32 0 0 3 4 (94224688070840) true).map Grid.toRows)
private def box14299_8_gram1_right : Option (Grid 12) := box14299_8_gram1_rightRows.map Grid.ofRows
private theorem box14299_8_gram1_right_eq : splitChild? row14299Orientation.signs box14299_8_gram1_run32 0 0 3 4 (94224688070840) true = box14299_8_gram1_right := by decide +kernel

private def box14299_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_8_gram1_left.bind (run row14299Orientation.signs 32 0x9430431040a9a07690a4a7836072a05243a1a781a5818731a180a81070b9b09772a6a076a8955184508481a351939783a54350826072a781a271873184b0b940984070b9b09772a6a895538481a39783a543a781a2718731403184b0b940984070b9b09772a6a895a394538481a39783a54343a1a781a271a7318731403184b0b940984070b972a6a895a3945394a194538481a39783b073a843a543914343a1a781a231403184b0b390a895a3945394a19453848193b073a543914343a184b0b390b94098405394a1945384b0739143403184b0b390))).map Grid.toRows)
private def box14299_8_gram2_run0 : Option (Grid 12) := box14299_8_gram2_run0Rows.map Grid.ofRows
private theorem box14299_8_gram2_run0_eq : (box14299_8_gram1_left.bind (run row14299Orientation.signs 32 0x9430431040a9a07690a4a7836072a05243a1a781a5818731a180a81070b9b09772a6a076a8955184508481a351939783a54350826072a781a271873184b0b940984070b9b09772a6a895538481a39783a543a781a2718731403184b0b940984070b9b09772a6a895a394538481a39783a54343a1a781a271a7318731403184b0b940984070b972a6a895a3945394a194538481a39783b073a843a543914343a1a781a231403184b0b390a895a3945394a19453848193b073a543914343a184b0b390b94098405394a1945384b0739143403184b0b390)) = box14299_8_gram2_run0 := by decide +kernel

private def box14299_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_8_gram2_run0.bind (run row14299Orientation.signs 32 0x9430431040a9a07690a4a7836072a05243a1a781a5818731a180a81070b9b09772a6a076a8955184508481a351939783a54350826072a781a271873184b0b940984070b9b09772a6a895538481a39783a543a781a2718731403184b0b940984070b9b09772a6a895a394538481a39783a54343a1a781a271a7318731403184b0b940984070b972a6a895a3945394a194538481a39783))).map Grid.toRows)
private def box14299_8_gram2_run32 : Option (Grid 12) := box14299_8_gram2_run32Rows.map Grid.ofRows
private theorem box14299_8_gram2_run32_eq : (box14299_8_gram2_run0.bind (run row14299Orientation.signs 32 0x9430431040a9a07690a4a7836072a05243a1a781a5818731a180a81070b9b09772a6a076a8955184508481a351939783a54350826072a781a271873184b0b940984070b9b09772a6a895538481a39783a543a781a2718731403184b0b940984070b9b09772a6a895a394538481a39783a54343a1a781a271a7318731403184b0b940984070b972a6a895a3945394a194538481a39783)) = box14299_8_gram2_run32 := by decide +kernel

private def box14299_8_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_8_gram2_run32.bind (run row14299Orientation.signs 32 0x9430431040a9a07690a4a7836072a05243a1a781a5818731a180a81070b9b09772a6a076a8955184508481a351939783a54350826072a781a271873184b0b940984070b9b09772a6a895538481a39783a543a781a271))).map Grid.toRows)
private def box14299_8_gram2_run64 : Option (Grid 12) := box14299_8_gram2_run64Rows.map Grid.ofRows
private theorem box14299_8_gram2_run64_eq : (box14299_8_gram2_run32.bind (run row14299Orientation.signs 32 0x9430431040a9a07690a4a7836072a05243a1a781a5818731a180a81070b9b09772a6a076a8955184508481a351939783a54350826072a781a271873184b0b940984070b9b09772a6a895538481a39783a543a781a271)) = box14299_8_gram2_run64 := by decide +kernel

private def box14299_8_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_8_gram2_run64.bind (run row14299Orientation.signs 11 0x9430431040a9a07690a4a7836072a05243a1a781a581))).map Grid.toRows)
private def box14299_8_gram2_run96 : Option (Grid 12) := box14299_8_gram2_run96Rows.map Grid.ofRows
private theorem box14299_8_gram2_run96_eq : (box14299_8_gram2_run64.bind (run row14299Orientation.signs 11 0x9430431040a9a07690a4a7836072a05243a1a781a581)) = box14299_8_gram2_run96 := by decide +kernel

private theorem box14299_8_gram2_run : box14299_8_gram1_left.bind (run row14299Orientation.signs 107 0x9430431040a9a07690a4a7836072a05243a1a781a5818731a180a81070b9b09772a6a076a8955184508481a351939783a54350826072a781a271873184b0b940984070b9b09772a6a895538481a39783a543a781a2718731403184b0b940984070b9b09772a6a895a394538481a39783a54343a1a781a271a7318731403184b0b940984070b972a6a895a3945394a194538481a39783b073a843a543914343a1a781a231403184b0b390a895a3945394a19453848193b073a543914343a184b0b390b94098405394a1945384b0739143403184b0b390) = box14299_8_gram2_run96 :=
  run_from_eq row14299Orientation.signs 32 75 0x9430431040a9a07690a4a7836072a05243a1a781a5818731a180a81070b9b09772a6a076a8955184508481a351939783a54350826072a781a271873184b0b940984070b9b09772a6a895538481a39783a543a781a2718731403184b0b940984070b9b09772a6a895a394538481a39783a54343a1a781a271a7318731403184b0b940984070b972a6a895a3945394a194538481a39783b073a843a543914343a1a781a231403184b0b390a895a3945394a19453848193b073a543914343a184b0b390b94098405394a1945384b0739143403184b0b390 box14299_8_gram2_run0_eq (run_from_eq row14299Orientation.signs 32 43 0x9430431040a9a07690a4a7836072a05243a1a781a5818731a180a81070b9b09772a6a076a8955184508481a351939783a54350826072a781a271873184b0b940984070b9b09772a6a895538481a39783a543a781a2718731403184b0b940984070b9b09772a6a895a394538481a39783a54343a1a781a271a7318731403184b0b940984070b972a6a895a3945394a194538481a39783 box14299_8_gram2_run32_eq (run_from_eq row14299Orientation.signs 32 11 0x9430431040a9a07690a4a7836072a05243a1a781a5818731a180a81070b9b09772a6a076a8955184508481a351939783a54350826072a781a271873184b0b940984070b9b09772a6a895538481a39783a543a781a271 box14299_8_gram2_run64_eq (box14299_8_gram2_run96_eq)))

def box14299_8_gram2 : Tree 12 := .close 107 0x9430431040a9a07690a4a7836072a05243a1a781a5818731a180a81070b9b09772a6a076a8955184508481a351939783a54350826072a781a271873184b0b940984070b9b09772a6a895538481a39783a543a781a2718731403184b0b940984070b9b09772a6a895a394538481a39783a54343a1a781a271a7318731403184b0b940984070b972a6a895a3945394a194538481a39783b073a843a543914343a1a781a231403184b0b390a895a3945394a19453848193b073a543914343a184b0b390b94098405394a1945384b0739143403184b0b390
private theorem box14299_8_gram2_checked : box14299_8_gram2.checkToFrom row14299Orientation.signs (fun _ => false) box14299_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box14299_8_gram2_run (by decide +kernel)

private def box14299_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_8_gram1_right.bind (run row14299Orientation.signs 5 0xb073b043b34043104031))).map Grid.toRows)
private def box14299_8_gram3_run0 : Option (Grid 12) := box14299_8_gram3_run0Rows.map Grid.ofRows
private theorem box14299_8_gram3_run0_eq : (box14299_8_gram1_right.bind (run row14299Orientation.signs 5 0xb073b043b34043104031)) = box14299_8_gram3_run0 := by decide +kernel

private theorem box14299_8_gram3_run : box14299_8_gram1_right.bind (run row14299Orientation.signs 5 0xb073b043b34043104031) = box14299_8_gram3_run0 :=
  box14299_8_gram3_run0_eq

def box14299_8_gram3 : Tree 12 := .close 5 0xb073b043b34043104031
private theorem box14299_8_gram3_checked : box14299_8_gram3.checkToFrom row14299Orientation.signs (fun _ => false) box14299_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box14299_8_gram3_run (by decide +kernel)

def box14299_8_gram1 : Tree 12 := .split 43 0xb07343a14031b3904310a1949173b0734031b39043109783b07343a1403198b0b3904310a194b0734031b3909173b073b39043109783b07343a1403198b0b3904310b073b390b0734031b390b097a194b093b07343a1 3 4 (94224688070840) box14299_8_gram2 box14299_8_gram3
private theorem box14299_8_gram1_checked : box14299_8_gram1.checkToFrom row14299Orientation.signs (fun _ => false) box14299_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box14299_8_gram1_run box14299_8_gram1_left_eq box14299_8_gram1_right_eq box14299_8_gram2_checked box14299_8_gram3_checked

private def box14299_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_8_gram0_right.bind (run row14299Orientation.signs 19 0x4031431043a140314310a1949173978340319840431043a140314310a19440314310403143a1))).map Grid.toRows)
private def box14299_8_gram4_run0 : Option (Grid 12) := box14299_8_gram4_run0Rows.map Grid.ofRows
private theorem box14299_8_gram4_run0_eq : (box14299_8_gram0_right.bind (run row14299Orientation.signs 19 0x4031431043a140314310a1949173978340319840431043a140314310a19440314310403143a1)) = box14299_8_gram4_run0 := by decide +kernel

private theorem box14299_8_gram4_run : box14299_8_gram0_right.bind (run row14299Orientation.signs 19 0x4031431043a140314310a1949173978340319840431043a140314310a19440314310403143a1) = box14299_8_gram4_run0 :=
  box14299_8_gram4_run0_eq

private def box14299_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_8_gram4_run0 0 0 3 4 (94230586643270) false).map Grid.toRows)
private def box14299_8_gram4_left : Option (Grid 12) := box14299_8_gram4_leftRows.map Grid.ofRows
private theorem box14299_8_gram4_left_eq : splitChild? row14299Orientation.signs box14299_8_gram4_run0 0 0 3 4 (94230586643270) false = box14299_8_gram4_left := by decide +kernel

private def box14299_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_8_gram4_run0 0 0 3 4 (94230586643270) true).map Grid.toRows)
private def box14299_8_gram4_right : Option (Grid 12) := box14299_8_gram4_rightRows.map Grid.ofRows
private theorem box14299_8_gram4_right_eq : splitChild? row14299Orientation.signs box14299_8_gram4_run0 0 0 3 4 (94230586643270) true = box14299_8_gram4_right := by decide +kernel

private def box14299_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_8_gram4_left.bind (run row14299Orientation.signs 15 0xa895a54353988193709397839840a731a2314031a394539443a1a1949143))).map Grid.toRows)
private def box14299_8_gram5_run0 : Option (Grid 12) := box14299_8_gram5_run0Rows.map Grid.ofRows
private theorem box14299_8_gram5_run0_eq : (box14299_8_gram4_left.bind (run row14299Orientation.signs 15 0xa895a54353988193709397839840a731a2314031a394539443a1a1949143)) = box14299_8_gram5_run0 := by decide +kernel

private theorem box14299_8_gram5_run : box14299_8_gram4_left.bind (run row14299Orientation.signs 15 0xa895a54353988193709397839840a731a2314031a394539443a1a1949143) = box14299_8_gram5_run0 :=
  box14299_8_gram5_run0_eq

private def box14299_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_8_gram5_run0 0 0 3 11 (-59750831675283) false).map Grid.toRows)
private def box14299_8_gram5_left : Option (Grid 12) := box14299_8_gram5_leftRows.map Grid.ofRows
private theorem box14299_8_gram5_left_eq : splitChild? row14299Orientation.signs box14299_8_gram5_run0 0 0 3 11 (-59750831675283) false = box14299_8_gram5_left := by decide +kernel

private def box14299_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_8_gram5_run0 0 0 3 11 (-59750831675283) true).map Grid.toRows)
private def box14299_8_gram5_right : Option (Grid 12) := box14299_8_gram5_rightRows.map Grid.ofRows
private theorem box14299_8_gram5_right_eq : splitChild? row14299Orientation.signs box14299_8_gram5_run0 0 0 3 11 (-59750831675283) true = box14299_8_gram5_right := by decide +kernel

private def box14299_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_8_gram5_left.bind (run row14299Orientation.signs 25 0x72a6a0766072a27172a6a27172a6a27172a6a27172a6a781a27172a6a27172a6a27172a6a27172a6a27172a687b3b073a781))).map Grid.toRows)
private def box14299_8_gram6_run0 : Option (Grid 12) := box14299_8_gram6_run0Rows.map Grid.ofRows
private theorem box14299_8_gram6_run0_eq : (box14299_8_gram5_left.bind (run row14299Orientation.signs 25 0x72a6a0766072a27172a6a27172a6a27172a6a27172a6a781a27172a6a27172a6a27172a6a27172a6a27172a687b3b073a781)) = box14299_8_gram6_run0 := by decide +kernel

private theorem box14299_8_gram6_run : box14299_8_gram5_left.bind (run row14299Orientation.signs 25 0x72a6a0766072a27172a6a27172a6a27172a6a27172a6a781a27172a6a27172a6a27172a6a27172a6a27172a687b3b073a781) = box14299_8_gram6_run0 :=
  box14299_8_gram6_run0_eq

private def box14299_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_8_gram6_run0 0 0 3 4 (75059577291582) false).map Grid.toRows)
private def box14299_8_gram6_left : Option (Grid 12) := box14299_8_gram6_leftRows.map Grid.ofRows
private theorem box14299_8_gram6_left_eq : splitChild? row14299Orientation.signs box14299_8_gram6_run0 0 0 3 4 (75059577291582) false = box14299_8_gram6_left := by decide +kernel

private def box14299_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_8_gram6_run0 0 0 3 4 (75059577291582) true).map Grid.toRows)
private def box14299_8_gram6_right : Option (Grid 12) := box14299_8_gram6_rightRows.map Grid.ofRows
private theorem box14299_8_gram6_right_eq : splitChild? row14299Orientation.signs box14299_8_gram6_run0 0 0 3 4 (75059577291582) true = box14299_8_gram6_right := by decide +kernel

private def box14299_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_8_gram6_left.bind (run row14299Orientation.signs 22 0xa0767093a7839783a843984343a1a731a03184b060bab6a7b697a895a194a783ba4398439143b043a341a830))).map Grid.toRows)
private def box14299_8_gram7_run0 : Option (Grid 12) := box14299_8_gram7_run0Rows.map Grid.ofRows
private theorem box14299_8_gram7_run0_eq : (box14299_8_gram6_left.bind (run row14299Orientation.signs 22 0xa0767093a7839783a843984343a1a731a03184b060bab6a7b697a895a194a783ba4398439143b043a341a830)) = box14299_8_gram7_run0 := by decide +kernel

private theorem box14299_8_gram7_run : box14299_8_gram6_left.bind (run row14299Orientation.signs 22 0xa0767093a7839783a843984343a1a731a03184b060bab6a7b697a895a194a783ba4398439143b043a341a830) = box14299_8_gram7_run0 :=
  box14299_8_gram7_run0_eq

def box14299_8_gram7 : Tree 12 := .close 22 0xa0767093a7839783a843984343a1a731a03184b060bab6a7b697a895a194a783ba4398439143b043a341a830
private theorem box14299_8_gram7_checked : box14299_8_gram7.checkToFrom row14299Orientation.signs (fun _ => false) box14299_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box14299_8_gram7_run (by decide +kernel)

private def box14299_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_8_gram6_right.bind (run row14299Orientation.signs 22 0x431040a9a07690a4a7836072a731a840843072a6a076a895a394a19470839843a543914380436072a2714031))).map Grid.toRows)
private def box14299_8_gram8_run0 : Option (Grid 12) := box14299_8_gram8_run0Rows.map Grid.ofRows
private theorem box14299_8_gram8_run0_eq : (box14299_8_gram6_right.bind (run row14299Orientation.signs 22 0x431040a9a07690a4a7836072a731a840843072a6a076a895a394a19470839843a543914380436072a2714031)) = box14299_8_gram8_run0 := by decide +kernel

private theorem box14299_8_gram8_run : box14299_8_gram6_right.bind (run row14299Orientation.signs 22 0x431040a9a07690a4a7836072a731a840843072a6a076a895a394a19470839843a543914380436072a2714031) = box14299_8_gram8_run0 :=
  box14299_8_gram8_run0_eq

def box14299_8_gram8 : Tree 12 := .close 22 0x431040a9a07690a4a7836072a731a840843072a6a076a895a394a19470839843a543914380436072a2714031
private theorem box14299_8_gram8_checked : box14299_8_gram8.checkToFrom row14299Orientation.signs (fun _ => false) box14299_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box14299_8_gram8_run (by decide +kernel)

def box14299_8_gram6 : Tree 12 := .split 25 0x72a6a0766072a27172a6a27172a6a27172a6a27172a6a781a27172a6a27172a6a27172a6a27172a6a27172a687b3b073a781 3 4 (75059577291582) box14299_8_gram7 box14299_8_gram8
private theorem box14299_8_gram6_checked : box14299_8_gram6.checkToFrom row14299Orientation.signs (fun _ => false) box14299_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box14299_8_gram6_run box14299_8_gram6_left_eq box14299_8_gram6_right_eq box14299_8_gram7_checked box14299_8_gram8_checked

private def box14299_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_8_gram5_right.bind (run row14299Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box14299_8_gram9_run0 : Option (Grid 12) := box14299_8_gram9_run0Rows.map Grid.ofRows
private theorem box14299_8_gram9_run0_eq : (box14299_8_gram5_right.bind (run row14299Orientation.signs 1 0x87b3)) = box14299_8_gram9_run0 := by decide +kernel

private theorem box14299_8_gram9_run : box14299_8_gram5_right.bind (run row14299Orientation.signs 1 0x87b3) = box14299_8_gram9_run0 :=
  box14299_8_gram9_run0_eq

def box14299_8_gram9 : Tree 12 := .close 1 0x87b3
private theorem box14299_8_gram9_checked : box14299_8_gram9.checkToFrom row14299Orientation.signs (fun _ => false) box14299_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box14299_8_gram9_run (by decide +kernel)

def box14299_8_gram5 : Tree 12 := .split 15 0xa895a54353988193709397839840a731a2314031a394539443a1a1949143 3 11 (-59750831675283) box14299_8_gram6 box14299_8_gram9
private theorem box14299_8_gram5_checked : box14299_8_gram5.checkToFrom row14299Orientation.signs (fun _ => false) box14299_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box14299_8_gram5_run box14299_8_gram5_left_eq box14299_8_gram5_right_eq box14299_8_gram6_checked box14299_8_gram9_checked

private def box14299_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_8_gram4_right.bind (run row14299Orientation.signs 20 0xa052a581a841a831a231a830a394a194a09451845084819398439143904340318430431040314310))).map Grid.toRows)
private def box14299_8_gram10_run0 : Option (Grid 12) := box14299_8_gram10_run0Rows.map Grid.ofRows
private theorem box14299_8_gram10_run0_eq : (box14299_8_gram4_right.bind (run row14299Orientation.signs 20 0xa052a581a841a831a231a830a394a194a09451845084819398439143904340318430431040314310)) = box14299_8_gram10_run0 := by decide +kernel

private theorem box14299_8_gram10_run : box14299_8_gram4_right.bind (run row14299Orientation.signs 20 0xa052a581a841a831a231a830a394a194a09451845084819398439143904340318430431040314310) = box14299_8_gram10_run0 :=
  box14299_8_gram10_run0_eq

def box14299_8_gram10 : Tree 12 := .close 20 0xa052a581a841a831a231a830a394a194a09451845084819398439143904340318430431040314310
private theorem box14299_8_gram10_checked : box14299_8_gram10.checkToFrom row14299Orientation.signs (fun _ => false) box14299_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box14299_8_gram10_run (by decide +kernel)

def box14299_8_gram4 : Tree 12 := .split 19 0x4031431043a140314310a1949173978340319840431043a140314310a19440314310403143a1 3 4 (94230586643270) box14299_8_gram5 box14299_8_gram10
private theorem box14299_8_gram4_checked : box14299_8_gram4.checkToFrom row14299Orientation.signs (fun _ => false) box14299_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box14299_8_gram4_run box14299_8_gram4_left_eq box14299_8_gram4_right_eq box14299_8_gram5_checked box14299_8_gram10_checked

def box14299_8_gram0 : Tree 12 := .split 12 0x2130321021303210a83021303210a03121303210a0932130 3 11 (-96184256488652) box14299_8_gram1 box14299_8_gram4
private theorem box14299_8_gram0_checked : box14299_8_gram0.checkToFrom row14299Orientation.signs (fun _ => false) box14299_8_start = true :=
  Tree.checkToFrom_split_eq box14299_8_gram0_run box14299_8_gram0_left_eq box14299_8_gram0_right_eq box14299_8_gram1_checked box14299_8_gram4_checked

def box14299_8 : CoherenceTree 12 := .box box14299_8_gram0

theorem box14299_8_checked : box14299_8.withAngles row14299Pattern row14299Orientation.signs row14299Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14299Pattern) (s := row14299Orientation.signs) (cuts := row14299Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box14299_8_gram0)
    box14299_8_start_eq box14299_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
