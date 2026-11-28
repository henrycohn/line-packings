module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14299 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14299_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14299Pattern row14299Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box14299_6_start : Option (Grid 12) := box14299_6_startRows.map Grid.ofRows
private theorem box14299_6_start_eq : (some (angleStart row14299Pattern row14299Cuts (206373934487043, 206743370393976))) = box14299_6_start := by decide +kernel

private def box14299_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_6_start.bind (run row14299Orientation.signs 7 0x21303210213032108295a0932130))).map Grid.toRows)
private def box14299_6_gram0_run0 : Option (Grid 12) := box14299_6_gram0_run0Rows.map Grid.ofRows
private theorem box14299_6_gram0_run0_eq : (box14299_6_start.bind (run row14299Orientation.signs 7 0x21303210213032108295a0932130)) = box14299_6_gram0_run0 := by decide +kernel

private theorem box14299_6_gram0_run : box14299_6_start.bind (run row14299Orientation.signs 7 0x21303210213032108295a0932130) = box14299_6_gram0_run0 :=
  box14299_6_gram0_run0_eq

private def box14299_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_6_gram0_run0 0 0 3 11 (-94605210435639) false).map Grid.toRows)
private def box14299_6_gram0_left : Option (Grid 12) := box14299_6_gram0_leftRows.map Grid.ofRows
private theorem box14299_6_gram0_left_eq : splitChild? row14299Orientation.signs box14299_6_gram0_run0 0 0 3 11 (-94605210435639) false = box14299_6_gram0_left := by decide +kernel

private def box14299_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_6_gram0_run0 0 0 3 11 (-94605210435639) true).map Grid.toRows)
private def box14299_6_gram0_right : Option (Grid 12) := box14299_6_gram0_rightRows.map Grid.ofRows
private theorem box14299_6_gram0_right_eq : splitChild? row14299Orientation.signs box14299_6_gram0_run0 0 0 3 11 (-94605210435639) true = box14299_6_gram0_right := by decide +kernel

private def box14299_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_6_gram0_left.bind (run row14299Orientation.signs 23 0xb0734031b3904310b0734031b3904310b07343a14031b3904310b07340314310b390b097a194b093b07343a14031))).map Grid.toRows)
private def box14299_6_gram1_run0 : Option (Grid 12) := box14299_6_gram1_run0Rows.map Grid.ofRows
private theorem box14299_6_gram1_run0_eq : (box14299_6_gram0_left.bind (run row14299Orientation.signs 23 0xb0734031b3904310b0734031b3904310b07343a14031b3904310b07340314310b390b097a194b093b07343a14031)) = box14299_6_gram1_run0 := by decide +kernel

private theorem box14299_6_gram1_run : box14299_6_gram0_left.bind (run row14299Orientation.signs 23 0xb0734031b3904310b0734031b3904310b07343a14031b3904310b07340314310b390b097a194b093b07343a14031) = box14299_6_gram1_run0 :=
  box14299_6_gram1_run0_eq

private def box14299_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_6_gram1_run0 0 0 3 4 (92609326784817) false).map Grid.toRows)
private def box14299_6_gram1_left : Option (Grid 12) := box14299_6_gram1_leftRows.map Grid.ofRows
private theorem box14299_6_gram1_left_eq : splitChild? row14299Orientation.signs box14299_6_gram1_run0 0 0 3 4 (92609326784817) false = box14299_6_gram1_left := by decide +kernel

private def box14299_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_6_gram1_run0 0 0 3 4 (92609326784817) true).map Grid.toRows)
private def box14299_6_gram1_right : Option (Grid 12) := box14299_6_gram1_rightRows.map Grid.ofRows
private theorem box14299_6_gram1_right_eq : splitChild? row14299Orientation.signs box14299_6_gram1_run0 0 0 3 4 (92609326784817) true = box14299_6_gram1_right := by decide +kernel

private def box14299_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_6_gram1_left.bind (run row14299Orientation.signs 32 0x94a0a076a0946072a7818731403170b9b09772a6a89590a481a39783a543a05243a1a781a281a731873140318250b940984070b954a9b097a895a394a1945384508481a3a843a5439143508243a1403184b0b94070b9b097a895a3945394a19453849783a543914343a184b0b940984070b95394a19453849783b0739143403198b084b0b390))).map Grid.toRows)
private def box14299_6_gram2_run0 : Option (Grid 12) := box14299_6_gram2_run0Rows.map Grid.ofRows
private theorem box14299_6_gram2_run0_eq : (box14299_6_gram1_left.bind (run row14299Orientation.signs 32 0x94a0a076a0946072a7818731403170b9b09772a6a89590a481a39783a543a05243a1a781a281a731873140318250b940984070b954a9b097a895a394a1945384508481a3a843a5439143508243a1403184b0b94070b9b097a895a3945394a19453849783a543914343a184b0b940984070b95394a19453849783b0739143403198b084b0b390)) = box14299_6_gram2_run0 := by decide +kernel

private def box14299_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_6_gram2_run0.bind (run row14299Orientation.signs 32 0x94a0a076a0946072a7818731403170b9b09772a6a89590a481a39783a543a05243a1a781a281a731873140318250b940984070b954a9b097a895a394a1945384508481a3a843))).map Grid.toRows)
private def box14299_6_gram2_run32 : Option (Grid 12) := box14299_6_gram2_run32Rows.map Grid.ofRows
private theorem box14299_6_gram2_run32_eq : (box14299_6_gram2_run0.bind (run row14299Orientation.signs 32 0x94a0a076a0946072a7818731403170b9b09772a6a89590a481a39783a543a05243a1a781a281a731873140318250b940984070b954a9b097a895a394a1945384508481a3a843)) = box14299_6_gram2_run32 := by decide +kernel

private def box14299_6_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_6_gram2_run32.bind (run row14299Orientation.signs 3 0x94a0a076a094))).map Grid.toRows)
private def box14299_6_gram2_run64 : Option (Grid 12) := box14299_6_gram2_run64Rows.map Grid.ofRows
private theorem box14299_6_gram2_run64_eq : (box14299_6_gram2_run32.bind (run row14299Orientation.signs 3 0x94a0a076a094)) = box14299_6_gram2_run64 := by decide +kernel

private theorem box14299_6_gram2_run : box14299_6_gram1_left.bind (run row14299Orientation.signs 67 0x94a0a076a0946072a7818731403170b9b09772a6a89590a481a39783a543a05243a1a781a281a731873140318250b940984070b954a9b097a895a394a1945384508481a3a843a5439143508243a1403184b0b94070b9b097a895a3945394a19453849783a543914343a184b0b940984070b95394a19453849783b0739143403198b084b0b390) = box14299_6_gram2_run64 :=
  run_from_eq row14299Orientation.signs 32 35 0x94a0a076a0946072a7818731403170b9b09772a6a89590a481a39783a543a05243a1a781a281a731873140318250b940984070b954a9b097a895a394a1945384508481a3a843a5439143508243a1403184b0b94070b9b097a895a3945394a19453849783a543914343a184b0b940984070b95394a19453849783b0739143403198b084b0b390 box14299_6_gram2_run0_eq (run_from_eq row14299Orientation.signs 32 3 0x94a0a076a0946072a7818731403170b9b09772a6a89590a481a39783a543a05243a1a781a281a731873140318250b940984070b954a9b097a895a394a1945384508481a3a843 box14299_6_gram2_run32_eq (box14299_6_gram2_run64_eq))

def box14299_6_gram2 : Tree 12 := .close 67 0x94a0a076a0946072a7818731403170b9b09772a6a89590a481a39783a543a05243a1a781a281a731873140318250b940984070b954a9b097a895a394a1945384508481a3a843a5439143508243a1403184b0b94070b9b097a895a3945394a19453849783a543914343a184b0b940984070b95394a19453849783b0739143403198b084b0b390
private theorem box14299_6_gram2_checked : box14299_6_gram2.checkToFrom row14299Orientation.signs (fun _ => false) box14299_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box14299_6_gram2_run (by decide +kernel)

private def box14299_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_6_gram1_right.bind (run row14299Orientation.signs 6 0xb073b0434031b34043104031))).map Grid.toRows)
private def box14299_6_gram3_run0 : Option (Grid 12) := box14299_6_gram3_run0Rows.map Grid.ofRows
private theorem box14299_6_gram3_run0_eq : (box14299_6_gram1_right.bind (run row14299Orientation.signs 6 0xb073b0434031b34043104031)) = box14299_6_gram3_run0 := by decide +kernel

private theorem box14299_6_gram3_run : box14299_6_gram1_right.bind (run row14299Orientation.signs 6 0xb073b0434031b34043104031) = box14299_6_gram3_run0 :=
  box14299_6_gram3_run0_eq

def box14299_6_gram3 : Tree 12 := .close 6 0xb073b0434031b34043104031
private theorem box14299_6_gram3_checked : box14299_6_gram3.checkToFrom row14299Orientation.signs (fun _ => false) box14299_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box14299_6_gram3_run (by decide +kernel)

def box14299_6_gram1 : Tree 12 := .split 23 0xb0734031b3904310b0734031b3904310b07343a14031b3904310b07340314310b390b097a194b093b07343a14031 3 4 (92609326784817) box14299_6_gram2 box14299_6_gram3
private theorem box14299_6_gram1_checked : box14299_6_gram1.checkToFrom row14299Orientation.signs (fun _ => false) box14299_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box14299_6_gram1_run box14299_6_gram1_left_eq box14299_6_gram1_right_eq box14299_6_gram2_checked box14299_6_gram3_checked

private def box14299_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_6_gram0_right.bind (run row14299Orientation.signs 7 0x4031431040314310403187b343a1))).map Grid.toRows)
private def box14299_6_gram4_run0 : Option (Grid 12) := box14299_6_gram4_run0Rows.map Grid.ofRows
private theorem box14299_6_gram4_run0_eq : (box14299_6_gram0_right.bind (run row14299Orientation.signs 7 0x4031431040314310403187b343a1)) = box14299_6_gram4_run0 := by decide +kernel

private theorem box14299_6_gram4_run : box14299_6_gram0_right.bind (run row14299Orientation.signs 7 0x4031431040314310403187b343a1) = box14299_6_gram4_run0 :=
  box14299_6_gram4_run0_eq

private def box14299_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_6_gram4_run0 0 0 3 4 (92609794546341) false).map Grid.toRows)
private def box14299_6_gram4_left : Option (Grid 12) := box14299_6_gram4_leftRows.map Grid.ofRows
private theorem box14299_6_gram4_left_eq : splitChild? row14299Orientation.signs box14299_6_gram4_run0 0 0 3 4 (92609794546341) false = box14299_6_gram4_left := by decide +kernel

private def box14299_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_6_gram4_run0 0 0 3 4 (92609794546341) true).map Grid.toRows)
private def box14299_6_gram4_right : Option (Grid 12) := box14299_6_gram4_rightRows.map Grid.ofRows
private theorem box14299_6_gram4_right_eq : splitChild? row14299Orientation.signs box14299_6_gram4_run0 0 0 3 4 (92609794546341) true = box14299_6_gram4_right := by decide +kernel

private def box14299_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_6_gram4_left.bind (run row14299Orientation.signs 32 0x72a6a27172a6a781a27172a681a3a781a271a83072a6a07681a36072a781a271a83072a6a076a89581a3a5436072a781a271a830539872a6a076a895709397836072a781a271984072a6a09481a370939783a781a27172a6a895a394a543a781a2714031539872a6a89543a1a781a271a7319840a830421072a6a8955394a194a094a543914343a1a781a231a03140315398a895a394a1948193a543914343a19840a8305394a194a09491434031))).map Grid.toRows)
private def box14299_6_gram5_run0 : Option (Grid 12) := box14299_6_gram5_run0Rows.map Grid.ofRows
private theorem box14299_6_gram5_run0_eq : (box14299_6_gram4_left.bind (run row14299Orientation.signs 32 0x72a6a27172a6a781a27172a681a3a781a271a83072a6a07681a36072a781a271a83072a6a076a89581a3a5436072a781a271a830539872a6a076a895709397836072a781a271984072a6a09481a370939783a781a27172a6a895a394a543a781a2714031539872a6a89543a1a781a271a7319840a830421072a6a8955394a194a094a543914343a1a781a231a03140315398a895a394a1948193a543914343a19840a8305394a194a09491434031)) = box14299_6_gram5_run0 := by decide +kernel

private def box14299_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_6_gram5_run0.bind (run row14299Orientation.signs 32 0x72a6a27172a6a781a27172a681a3a781a271a83072a6a07681a36072a781a271a83072a6a076a89581a3a5436072a781a271a830539872a6a076a895709397836072a781a271984072a6a09481a370939783a781a27172a6a895a394a543a781a2714031539872a6a89543a1a781))).map Grid.toRows)
private def box14299_6_gram5_run32 : Option (Grid 12) := box14299_6_gram5_run32Rows.map Grid.ofRows
private theorem box14299_6_gram5_run32_eq : (box14299_6_gram5_run0.bind (run row14299Orientation.signs 32 0x72a6a27172a6a781a27172a681a3a781a271a83072a6a07681a36072a781a271a83072a6a076a89581a3a5436072a781a271a830539872a6a076a895709397836072a781a271984072a6a09481a370939783a781a27172a6a895a394a543a781a2714031539872a6a89543a1a781)) = box14299_6_gram5_run32 := by decide +kernel

private def box14299_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_6_gram5_run32.bind (run row14299Orientation.signs 23 0x72a6a27172a6a781a27172a681a3a781a271a83072a6a07681a36072a781a271a83072a6a076a89581a3a5436072))).map Grid.toRows)
private def box14299_6_gram5_run64 : Option (Grid 12) := box14299_6_gram5_run64Rows.map Grid.ofRows
private theorem box14299_6_gram5_run64_eq : (box14299_6_gram5_run32.bind (run row14299Orientation.signs 23 0x72a6a27172a6a781a27172a681a3a781a271a83072a6a07681a36072a781a271a83072a6a076a89581a3a5436072)) = box14299_6_gram5_run64 := by decide +kernel

private theorem box14299_6_gram5_run : box14299_6_gram4_left.bind (run row14299Orientation.signs 87 0x72a6a27172a6a781a27172a681a3a781a271a83072a6a07681a36072a781a271a83072a6a076a89581a3a5436072a781a271a830539872a6a076a895709397836072a781a271984072a6a09481a370939783a781a27172a6a895a394a543a781a2714031539872a6a89543a1a781a271a7319840a830421072a6a8955394a194a094a543914343a1a781a231a03140315398a895a394a1948193a543914343a19840a8305394a194a09491434031) = box14299_6_gram5_run64 :=
  run_from_eq row14299Orientation.signs 32 55 0x72a6a27172a6a781a27172a681a3a781a271a83072a6a07681a36072a781a271a83072a6a076a89581a3a5436072a781a271a830539872a6a076a895709397836072a781a271984072a6a09481a370939783a781a27172a6a895a394a543a781a2714031539872a6a89543a1a781a271a7319840a830421072a6a8955394a194a094a543914343a1a781a231a03140315398a895a394a1948193a543914343a19840a8305394a194a09491434031 box14299_6_gram5_run0_eq (run_from_eq row14299Orientation.signs 32 23 0x72a6a27172a6a781a27172a681a3a781a271a83072a6a07681a36072a781a271a83072a6a076a89581a3a5436072a781a271a830539872a6a076a895709397836072a781a271984072a6a09481a370939783a781a27172a6a895a394a543a781a2714031539872a6a89543a1a781 box14299_6_gram5_run32_eq (box14299_6_gram5_run64_eq))

private def box14299_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_6_gram5_run64 0 0 3 11 (-57875905954210) false).map Grid.toRows)
private def box14299_6_gram5_left : Option (Grid 12) := box14299_6_gram5_leftRows.map Grid.ofRows
private theorem box14299_6_gram5_left_eq : splitChild? row14299Orientation.signs box14299_6_gram5_run64 0 0 3 11 (-57875905954210) false = box14299_6_gram5_left := by decide +kernel

private def box14299_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_6_gram5_run64 0 0 3 11 (-57875905954210) true).map Grid.toRows)
private def box14299_6_gram5_right : Option (Grid 12) := box14299_6_gram5_rightRows.map Grid.ofRows
private theorem box14299_6_gram5_right_eq : splitChild? row14299Orientation.signs box14299_6_gram5_run64 0 0 3 11 (-57875905954210) true = box14299_6_gram5_right := by decide +kernel

private def box14299_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_6_gram5_left.bind (run row14299Orientation.signs 32 0xa062a23121303210219772a692856072a781a23182a03240a83072a6a0764295928581a36072a781a27182a072a6a076a895a5436072a27172a65384a781a27184b072a687b3b093b073a271))).map Grid.toRows)
private def box14299_6_gram6_run0 : Option (Grid 12) := box14299_6_gram6_run0Rows.map Grid.ofRows
private theorem box14299_6_gram6_run0_eq : (box14299_6_gram5_left.bind (run row14299Orientation.signs 32 0xa062a23121303210219772a692856072a781a23182a03240a83072a6a0764295928581a36072a781a27182a072a6a076a895a5436072a27172a65384a781a27184b072a687b3b093b073a271)) = box14299_6_gram6_run0 := by decide +kernel

private def box14299_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_6_gram6_run0.bind (run row14299Orientation.signs 6 0xa062a23121303210219772a6))).map Grid.toRows)
private def box14299_6_gram6_run32 : Option (Grid 12) := box14299_6_gram6_run32Rows.map Grid.ofRows
private theorem box14299_6_gram6_run32_eq : (box14299_6_gram6_run0.bind (run row14299Orientation.signs 6 0xa062a23121303210219772a6)) = box14299_6_gram6_run32 := by decide +kernel

private theorem box14299_6_gram6_run : box14299_6_gram5_left.bind (run row14299Orientation.signs 38 0xa062a23121303210219772a692856072a781a23182a03240a83072a6a0764295928581a36072a781a27182a072a6a076a895a5436072a27172a65384a781a27184b072a687b3b093b073a271) = box14299_6_gram6_run32 :=
  run_from_eq row14299Orientation.signs 32 6 0xa062a23121303210219772a692856072a781a23182a03240a83072a6a0764295928581a36072a781a27182a072a6a076a895a5436072a27172a65384a781a27184b072a687b3b093b073a271 box14299_6_gram6_run0_eq (box14299_6_gram6_run32_eq)

def box14299_6_gram6 : Tree 12 := .close 38 0xa062a23121303210219772a692856072a781a23182a03240a83072a6a0764295928581a36072a781a27182a072a6a076a895a5436072a27172a65384a781a27184b072a687b3b093b073a271
private theorem box14299_6_gram6_checked : box14299_6_gram6.checkToFrom row14299Orientation.signs (fun _ => false) box14299_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box14299_6_gram6_run (by decide +kernel)

private def box14299_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_6_gram5_right.bind (run row14299Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box14299_6_gram7_run0 : Option (Grid 12) := box14299_6_gram7_run0Rows.map Grid.ofRows
private theorem box14299_6_gram7_run0_eq : (box14299_6_gram5_right.bind (run row14299Orientation.signs 1 0x87b3)) = box14299_6_gram7_run0 := by decide +kernel

private theorem box14299_6_gram7_run : box14299_6_gram5_right.bind (run row14299Orientation.signs 1 0x87b3) = box14299_6_gram7_run0 :=
  box14299_6_gram7_run0_eq

def box14299_6_gram7 : Tree 12 := .close 1 0x87b3
private theorem box14299_6_gram7_checked : box14299_6_gram7.checkToFrom row14299Orientation.signs (fun _ => false) box14299_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box14299_6_gram7_run (by decide +kernel)

def box14299_6_gram5 : Tree 12 := .split 87 0x72a6a27172a6a781a27172a681a3a781a271a83072a6a07681a36072a781a271a83072a6a076a89581a3a5436072a781a271a830539872a6a076a895709397836072a781a271984072a6a09481a370939783a781a27172a6a895a394a543a781a2714031539872a6a89543a1a781a271a7319840a830421072a6a8955394a194a094a543914343a1a781a231a03140315398a895a394a1948193a543914343a19840a8305394a194a09491434031 3 11 (-57875905954210) box14299_6_gram6 box14299_6_gram7
private theorem box14299_6_gram5_checked : box14299_6_gram5.checkToFrom row14299Orientation.signs (fun _ => false) box14299_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box14299_6_gram5_run box14299_6_gram5_left_eq box14299_6_gram5_right_eq box14299_6_gram6_checked box14299_6_gram7_checked

private def box14299_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_6_gram4_right.bind (run row14299Orientation.signs 32 0xa052a231a59032702150723072a6a394a194a094518450848193a7837083a84398439143904380435082a2314031a83084304310a394a194a0949143804340314310))).map Grid.toRows)
private def box14299_6_gram8_run0 : Option (Grid 12) := box14299_6_gram8_run0Rows.map Grid.ofRows
private theorem box14299_6_gram8_run0_eq : (box14299_6_gram4_right.bind (run row14299Orientation.signs 32 0xa052a231a59032702150723072a6a394a194a094518450848193a7837083a84398439143904380435082a2314031a83084304310a394a194a0949143804340314310)) = box14299_6_gram8_run0 := by decide +kernel

private def box14299_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_6_gram8_run0.bind (run row14299Orientation.signs 1 0xa052))).map Grid.toRows)
private def box14299_6_gram8_run32 : Option (Grid 12) := box14299_6_gram8_run32Rows.map Grid.ofRows
private theorem box14299_6_gram8_run32_eq : (box14299_6_gram8_run0.bind (run row14299Orientation.signs 1 0xa052)) = box14299_6_gram8_run32 := by decide +kernel

private theorem box14299_6_gram8_run : box14299_6_gram4_right.bind (run row14299Orientation.signs 33 0xa052a231a59032702150723072a6a394a194a094518450848193a7837083a84398439143904380435082a2314031a83084304310a394a194a0949143804340314310) = box14299_6_gram8_run32 :=
  run_from_eq row14299Orientation.signs 32 1 0xa052a231a59032702150723072a6a394a194a094518450848193a7837083a84398439143904380435082a2314031a83084304310a394a194a0949143804340314310 box14299_6_gram8_run0_eq (box14299_6_gram8_run32_eq)

def box14299_6_gram8 : Tree 12 := .close 33 0xa052a231a59032702150723072a6a394a194a094518450848193a7837083a84398439143904380435082a2314031a83084304310a394a194a0949143804340314310
private theorem box14299_6_gram8_checked : box14299_6_gram8.checkToFrom row14299Orientation.signs (fun _ => false) box14299_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box14299_6_gram8_run (by decide +kernel)

def box14299_6_gram4 : Tree 12 := .split 7 0x4031431040314310403187b343a1 3 4 (92609794546341) box14299_6_gram5 box14299_6_gram8
private theorem box14299_6_gram4_checked : box14299_6_gram4.checkToFrom row14299Orientation.signs (fun _ => false) box14299_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box14299_6_gram4_run box14299_6_gram4_left_eq box14299_6_gram4_right_eq box14299_6_gram5_checked box14299_6_gram8_checked

def box14299_6_gram0 : Tree 12 := .split 7 0x21303210213032108295a0932130 3 11 (-94605210435639) box14299_6_gram1 box14299_6_gram4
private theorem box14299_6_gram0_checked : box14299_6_gram0.checkToFrom row14299Orientation.signs (fun _ => false) box14299_6_start = true :=
  Tree.checkToFrom_split_eq box14299_6_gram0_run box14299_6_gram0_left_eq box14299_6_gram0_right_eq box14299_6_gram1_checked box14299_6_gram4_checked

def box14299_6 : CoherenceTree 12 := .box box14299_6_gram0

theorem box14299_6_checked : box14299_6.withAngles row14299Pattern row14299Orientation.signs row14299Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14299Pattern) (s := row14299Orientation.signs) (cuts := row14299Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box14299_6_gram0)
    box14299_6_start_eq box14299_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
