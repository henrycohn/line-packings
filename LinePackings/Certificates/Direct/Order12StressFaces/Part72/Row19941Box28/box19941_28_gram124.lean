module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_28_gram124_run : box19941_28_gram6_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram6_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram6_right

private def box19941_28_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram6_right 0 0 1 11 (51324154950001) false).map Grid.toRows)
private def box19941_28_gram124_left : Option (Grid 12) := box19941_28_gram124_leftRows.map Grid.ofRows
private theorem box19941_28_gram124_left_eq : splitChild? row19941Orientation.signs box19941_28_gram6_right 0 0 1 11 (51324154950001) false = box19941_28_gram124_left := by decide +kernel

private def box19941_28_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram6_right 0 0 1 11 (51324154950001) true).map Grid.toRows)
private def box19941_28_gram124_right : Option (Grid 12) := box19941_28_gram124_rightRows.map Grid.ofRows
private theorem box19941_28_gram124_right_eq : splitChild? row19941Orientation.signs box19941_28_gram6_right 0 0 1 11 (51324154950001) true = box19941_28_gram124_right := by decide +kernel

private def box19941_28_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram124_left.bind (run row19941Orientation.signs 4 0xa1b4b652b251b051))).map Grid.toRows)
private def box19941_28_gram125_run0 : Option (Grid 12) := box19941_28_gram125_run0Rows.map Grid.ofRows
private theorem box19941_28_gram125_run0_eq : (box19941_28_gram124_left.bind (run row19941Orientation.signs 4 0xa1b4b652b251b051)) = box19941_28_gram125_run0 := by decide +kernel

private theorem box19941_28_gram125_run : box19941_28_gram124_left.bind (run row19941Orientation.signs 4 0xa1b4b652b251b051) = box19941_28_gram125_run0 :=
  box19941_28_gram125_run0_eq

private def box19941_28_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram125_run0 0 0 3 11 (-141507325715166) false).map Grid.toRows)
private def box19941_28_gram125_left : Option (Grid 12) := box19941_28_gram125_leftRows.map Grid.ofRows
private theorem box19941_28_gram125_left_eq : splitChild? row19941Orientation.signs box19941_28_gram125_run0 0 0 3 11 (-141507325715166) false = box19941_28_gram125_left := by decide +kernel

private def box19941_28_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram125_run0 0 0 3 11 (-141507325715166) true).map Grid.toRows)
private def box19941_28_gram125_right : Option (Grid 12) := box19941_28_gram125_rightRows.map Grid.ofRows
private theorem box19941_28_gram125_right_eq : splitChild? row19941Orientation.signs box19941_28_gram125_run0 0 0 3 11 (-141507325715166) true = box19941_28_gram125_right := by decide +kernel

private def box19941_28_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram125_left.bind (run row19941Orientation.signs 10 0xb7a474b1b7a1b471b74174bab74174ba71bab731))).map Grid.toRows)
private def box19941_28_gram126_run0 : Option (Grid 12) := box19941_28_gram126_run0Rows.map Grid.ofRows
private theorem box19941_28_gram126_run0_eq : (box19941_28_gram125_left.bind (run row19941Orientation.signs 10 0xb7a474b1b7a1b471b74174bab74174ba71bab731)) = box19941_28_gram126_run0 := by decide +kernel

private theorem box19941_28_gram126_run : box19941_28_gram125_left.bind (run row19941Orientation.signs 10 0xb7a474b1b7a1b471b74174bab74174ba71bab731) = box19941_28_gram126_run0 :=
  box19941_28_gram126_run0_eq

def box19941_28_gram126 : Tree 12 := .close 10 0xb7a474b1b7a1b471b74174bab74174ba71bab731
private theorem box19941_28_gram126_checked : box19941_28_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram125_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram126_run (by decide +kernel)

private theorem box19941_28_gram127_run : box19941_28_gram125_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram125_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram125_right

private def box19941_28_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram125_right 0 0 4 11 (96415740332583) false).map Grid.toRows)
private def box19941_28_gram127_left : Option (Grid 12) := box19941_28_gram127_leftRows.map Grid.ofRows
private theorem box19941_28_gram127_left_eq : splitChild? row19941Orientation.signs box19941_28_gram125_right 0 0 4 11 (96415740332583) false = box19941_28_gram127_left := by decide +kernel

private def box19941_28_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram125_right 0 0 4 11 (96415740332583) true).map Grid.toRows)
private def box19941_28_gram127_right : Option (Grid 12) := box19941_28_gram127_rightRows.map Grid.ofRows
private theorem box19941_28_gram127_right_eq : splitChild? row19941Orientation.signs box19941_28_gram125_right 0 0 4 11 (96415740332583) true = box19941_28_gram127_right := by decide +kernel

private theorem box19941_28_gram128_run : box19941_28_gram127_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram127_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram127_left

private def box19941_28_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram127_left 0 0 1 11 (40051258604355) false).map Grid.toRows)
private def box19941_28_gram128_left : Option (Grid 12) := box19941_28_gram128_leftRows.map Grid.ofRows
private theorem box19941_28_gram128_left_eq : splitChild? row19941Orientation.signs box19941_28_gram127_left 0 0 1 11 (40051258604355) false = box19941_28_gram128_left := by decide +kernel

private def box19941_28_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram127_left 0 0 1 11 (40051258604355) true).map Grid.toRows)
private def box19941_28_gram128_right : Option (Grid 12) := box19941_28_gram128_rightRows.map Grid.ofRows
private theorem box19941_28_gram128_right_eq : splitChild? row19941Orientation.signs box19941_28_gram127_left 0 0 1 11 (40051258604355) true = box19941_28_gram128_right := by decide +kernel

private def box19941_28_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram128_left.bind (run row19941Orientation.signs 6 0x43b042b5a1b440b1b731b031))).map Grid.toRows)
private def box19941_28_gram129_run0 : Option (Grid 12) := box19941_28_gram129_run0Rows.map Grid.ofRows
private theorem box19941_28_gram129_run0_eq : (box19941_28_gram128_left.bind (run row19941Orientation.signs 6 0x43b042b5a1b440b1b731b031)) = box19941_28_gram129_run0 := by decide +kernel

private theorem box19941_28_gram129_run : box19941_28_gram128_left.bind (run row19941Orientation.signs 6 0x43b042b5a1b440b1b731b031) = box19941_28_gram129_run0 :=
  box19941_28_gram129_run0_eq

private def box19941_28_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram129_run0 0 0 3 11 (-130234429369521) false).map Grid.toRows)
private def box19941_28_gram129_left : Option (Grid 12) := box19941_28_gram129_leftRows.map Grid.ofRows
private theorem box19941_28_gram129_left_eq : splitChild? row19941Orientation.signs box19941_28_gram129_run0 0 0 3 11 (-130234429369521) false = box19941_28_gram129_left := by decide +kernel

private def box19941_28_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram129_run0 0 0 3 11 (-130234429369521) true).map Grid.toRows)
private def box19941_28_gram129_right : Option (Grid 12) := box19941_28_gram129_rightRows.map Grid.ofRows
private theorem box19941_28_gram129_right_eq : splitChild? row19941Orientation.signs box19941_28_gram129_run0 0 0 3 11 (-130234429369521) true = box19941_28_gram129_right := by decide +kernel

private def box19941_28_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram129_left.bind (run row19941Orientation.signs 6 0xb17474b1b7a174ba71bab731))).map Grid.toRows)
private def box19941_28_gram130_run0 : Option (Grid 12) := box19941_28_gram130_run0Rows.map Grid.ofRows
private theorem box19941_28_gram130_run0_eq : (box19941_28_gram129_left.bind (run row19941Orientation.signs 6 0xb17474b1b7a174ba71bab731)) = box19941_28_gram130_run0 := by decide +kernel

private theorem box19941_28_gram130_run : box19941_28_gram129_left.bind (run row19941Orientation.signs 6 0xb17474b1b7a174ba71bab731) = box19941_28_gram130_run0 :=
  box19941_28_gram130_run0_eq

def box19941_28_gram130 : Tree 12 := .close 6 0xb17474b1b7a174ba71bab731
private theorem box19941_28_gram130_checked : box19941_28_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram129_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram130_run (by decide +kernel)

private def box19941_28_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram129_right.bind (run row19941Orientation.signs 9 0x657161b071b3b07370b1b7a1b671b7a3a3b1))).map Grid.toRows)
private def box19941_28_gram131_run0 : Option (Grid 12) := box19941_28_gram131_run0Rows.map Grid.ofRows
private theorem box19941_28_gram131_run0_eq : (box19941_28_gram129_right.bind (run row19941Orientation.signs 9 0x657161b071b3b07370b1b7a1b671b7a3a3b1)) = box19941_28_gram131_run0 := by decide +kernel

private theorem box19941_28_gram131_run : box19941_28_gram129_right.bind (run row19941Orientation.signs 9 0x657161b071b3b07370b1b7a1b671b7a3a3b1) = box19941_28_gram131_run0 :=
  box19941_28_gram131_run0_eq

private def box19941_28_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram131_run0 0 0 4 11 (85142843986937) false).map Grid.toRows)
private def box19941_28_gram131_left : Option (Grid 12) := box19941_28_gram131_leftRows.map Grid.ofRows
private theorem box19941_28_gram131_left_eq : splitChild? row19941Orientation.signs box19941_28_gram131_run0 0 0 4 11 (85142843986937) false = box19941_28_gram131_left := by decide +kernel

private def box19941_28_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram131_run0 0 0 4 11 (85142843986937) true).map Grid.toRows)
private def box19941_28_gram131_right : Option (Grid 12) := box19941_28_gram131_rightRows.map Grid.ofRows
private theorem box19941_28_gram131_right_eq : splitChild? row19941Orientation.signs box19941_28_gram131_run0 0 0 4 11 (85142843986937) true = box19941_28_gram131_right := by decide +kernel

private def box19941_28_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram131_left.bind (run row19941Orientation.signs 32 0x105353625021213032102153536221303210215353622130321021535362321021535362321021535362324021304253536232404253536240b13240b073425353626532b7a13240a1b4425354b143b142b140b1))).map Grid.toRows)
private def box19941_28_gram132_run0 : Option (Grid 12) := box19941_28_gram132_run0Rows.map Grid.ofRows
private theorem box19941_28_gram132_run0_eq : (box19941_28_gram131_left.bind (run row19941Orientation.signs 32 0x105353625021213032102153536221303210215353622130321021535362321021535362321021535362324021304253536232404253536240b13240b073425353626532b7a13240a1b4425354b143b142b140b1)) = box19941_28_gram132_run0 := by decide +kernel

private def box19941_28_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram132_run0.bind (run row19941Orientation.signs 10 0x1053536250212130321021535362213032102153))).map Grid.toRows)
private def box19941_28_gram132_run32 : Option (Grid 12) := box19941_28_gram132_run32Rows.map Grid.ofRows
private theorem box19941_28_gram132_run32_eq : (box19941_28_gram132_run0.bind (run row19941Orientation.signs 10 0x1053536250212130321021535362213032102153)) = box19941_28_gram132_run32 := by decide +kernel

private theorem box19941_28_gram132_run : box19941_28_gram131_left.bind (run row19941Orientation.signs 42 0x105353625021213032102153536221303210215353622130321021535362321021535362321021535362324021304253536232404253536240b13240b073425353626532b7a13240a1b4425354b143b142b140b1) = box19941_28_gram132_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x105353625021213032102153536221303210215353622130321021535362321021535362321021535362324021304253536232404253536240b13240b073425353626532b7a13240a1b4425354b143b142b140b1 box19941_28_gram132_run0_eq (box19941_28_gram132_run32_eq)

def box19941_28_gram132 : Tree 12 := .close 42 0x105353625021213032102153536221303210215353622130321021535362321021535362321021535362324021304253536232404253536240b13240b073425353626532b7a13240a1b4425354b143b142b140b1
private theorem box19941_28_gram132_checked : box19941_28_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram131_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram132_run (by decide +kernel)

private def box19941_28_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram131_right.bind (run row19941Orientation.signs 32 0x7498849787959785976595435362653253617531321093b885b795868675637561758694b974976487b371b3215395435362615265325371b941753164302130321075ba64988675637591a4869421535362653264302130321085b784b76375215353626052653274b160b140b1b7a1b6715041753161b03240213075ba63756175a97497b387b371b3b07342535362653240b1b7a1b6717531703161b03240632075ba93b871b3b0734253536260526532a5b174b170b1b7a1b9415041324074ba71baa1b484b3425354b143b140b1))).map Grid.toRows)
private def box19941_28_gram133_run0 : Option (Grid 12) := box19941_28_gram133_run0Rows.map Grid.ofRows
private theorem box19941_28_gram133_run0_eq : (box19941_28_gram131_right.bind (run row19941Orientation.signs 32 0x7498849787959785976595435362653253617531321093b885b795868675637561758694b974976487b371b3215395435362615265325371b941753164302130321075ba64988675637591a4869421535362653264302130321085b784b76375215353626052653274b160b140b1b7a1b6715041753161b03240213075ba63756175a97497b387b371b3b07342535362653240b1b7a1b6717531703161b03240632075ba93b871b3b0734253536260526532a5b174b170b1b7a1b9415041324074ba71baa1b484b3425354b143b140b1)) = box19941_28_gram133_run0 := by decide +kernel

private def box19941_28_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram133_run0.bind (run row19941Orientation.signs 32 0x7498849787959785976595435362653253617531321093b885b795868675637561758694b974976487b371b3215395435362615265325371b941753164302130321075ba64988675637591a4869421535362653264302130321085b784b76375215353626052653274b160b140b1b7a1b6715041753161b03240213075ba63756175a97497b387b371b3b07342535362))).map Grid.toRows)
private def box19941_28_gram133_run32 : Option (Grid 12) := box19941_28_gram133_run32Rows.map Grid.ofRows
private theorem box19941_28_gram133_run32_eq : (box19941_28_gram133_run0.bind (run row19941Orientation.signs 32 0x7498849787959785976595435362653253617531321093b885b795868675637561758694b974976487b371b3215395435362615265325371b941753164302130321075ba64988675637591a4869421535362653264302130321085b784b76375215353626052653274b160b140b1b7a1b6715041753161b03240213075ba63756175a97497b387b371b3b07342535362)) = box19941_28_gram133_run32 := by decide +kernel

private def box19941_28_gram133_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram133_run32.bind (run row19941Orientation.signs 32 0x7498849787959785976595435362653253617531321093b885b795868675637561758694b974976487b371b3215395435362615265325371b941753164302130321075ba64988675637591a486942153))).map Grid.toRows)
private def box19941_28_gram133_run64 : Option (Grid 12) := box19941_28_gram133_run64Rows.map Grid.ofRows
private theorem box19941_28_gram133_run64_eq : (box19941_28_gram133_run32.bind (run row19941Orientation.signs 32 0x7498849787959785976595435362653253617531321093b885b795868675637561758694b974976487b371b3215395435362615265325371b941753164302130321075ba64988675637591a486942153)) = box19941_28_gram133_run64 := by decide +kernel

private def box19941_28_gram133_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram133_run64.bind (run row19941Orientation.signs 8 0x74988497879597859765954353626532))).map Grid.toRows)
private def box19941_28_gram133_run96 : Option (Grid 12) := box19941_28_gram133_run96Rows.map Grid.ofRows
private theorem box19941_28_gram133_run96_eq : (box19941_28_gram133_run64.bind (run row19941Orientation.signs 8 0x74988497879597859765954353626532)) = box19941_28_gram133_run96 := by decide +kernel

private theorem box19941_28_gram133_run : box19941_28_gram131_right.bind (run row19941Orientation.signs 104 0x7498849787959785976595435362653253617531321093b885b795868675637561758694b974976487b371b3215395435362615265325371b941753164302130321075ba64988675637591a4869421535362653264302130321085b784b76375215353626052653274b160b140b1b7a1b6715041753161b03240213075ba63756175a97497b387b371b3b07342535362653240b1b7a1b6717531703161b03240632075ba93b871b3b0734253536260526532a5b174b170b1b7a1b9415041324074ba71baa1b484b3425354b143b140b1) = box19941_28_gram133_run96 :=
  run_from_eq row19941Orientation.signs 32 72 0x7498849787959785976595435362653253617531321093b885b795868675637561758694b974976487b371b3215395435362615265325371b941753164302130321075ba64988675637591a4869421535362653264302130321085b784b76375215353626052653274b160b140b1b7a1b6715041753161b03240213075ba63756175a97497b387b371b3b07342535362653240b1b7a1b6717531703161b03240632075ba93b871b3b0734253536260526532a5b174b170b1b7a1b9415041324074ba71baa1b484b3425354b143b140b1 box19941_28_gram133_run0_eq (run_from_eq row19941Orientation.signs 32 40 0x7498849787959785976595435362653253617531321093b885b795868675637561758694b974976487b371b3215395435362615265325371b941753164302130321075ba64988675637591a4869421535362653264302130321085b784b76375215353626052653274b160b140b1b7a1b6715041753161b03240213075ba63756175a97497b387b371b3b07342535362 box19941_28_gram133_run32_eq (run_from_eq row19941Orientation.signs 32 8 0x7498849787959785976595435362653253617531321093b885b795868675637561758694b974976487b371b3215395435362615265325371b941753164302130321075ba64988675637591a486942153 box19941_28_gram133_run64_eq (box19941_28_gram133_run96_eq)))

def box19941_28_gram133 : Tree 12 := .close 104 0x7498849787959785976595435362653253617531321093b885b795868675637561758694b974976487b371b3215395435362615265325371b941753164302130321075ba64988675637591a4869421535362653264302130321085b784b76375215353626052653274b160b140b1b7a1b6715041753161b03240213075ba63756175a97497b387b371b3b07342535362653240b1b7a1b6717531703161b03240632075ba93b871b3b0734253536260526532a5b174b170b1b7a1b9415041324074ba71baa1b484b3425354b143b140b1
private theorem box19941_28_gram133_checked : box19941_28_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram131_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram133_run (by decide +kernel)

def box19941_28_gram131 : Tree 12 := .split 9 0x657161b071b3b07370b1b7a1b671b7a3a3b1 4 11 (85142843986937) box19941_28_gram132 box19941_28_gram133
private theorem box19941_28_gram131_checked : box19941_28_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram129_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram131_run box19941_28_gram131_left_eq box19941_28_gram131_right_eq box19941_28_gram132_checked box19941_28_gram133_checked

def box19941_28_gram129 : Tree 12 := .split 6 0x43b042b5a1b440b1b731b031 3 11 (-130234429369521) box19941_28_gram130 box19941_28_gram131
private theorem box19941_28_gram129_checked : box19941_28_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram128_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram129_run box19941_28_gram129_left_eq box19941_28_gram129_right_eq box19941_28_gram130_checked box19941_28_gram131_checked

private def box19941_28_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram128_right.bind (run row19941Orientation.signs 32 0x9563954393b8958763759765b974957485b797659574976487b36532643063756052653275b174b160b150b1b67161b06375617571b450736052653275b163b143b1b7a1b671537161b075ba43b7617575b471b450b4b07385b174b1b7a1703175ba70b4b7a474b1b7a474b1b7a4a5b174b1b6716571405174ba71baa1b495a4a5b154b1b051b731))).map Grid.toRows)
private def box19941_28_gram134_run0 : Option (Grid 12) := box19941_28_gram134_run0Rows.map Grid.ofRows
private theorem box19941_28_gram134_run0_eq : (box19941_28_gram128_right.bind (run row19941Orientation.signs 32 0x9563954393b8958763759765b974957485b797659574976487b36532643063756052653275b174b160b150b1b67161b06375617571b450736052653275b163b143b1b7a1b671537161b075ba43b7617575b471b450b4b07385b174b1b7a1703175ba70b4b7a474b1b7a474b1b7a4a5b174b1b6716571405174ba71baa1b495a4a5b154b1b051b731)) = box19941_28_gram134_run0 := by decide +kernel

private def box19941_28_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram134_run0.bind (run row19941Orientation.signs 32 0x9563954393b8958763759765b974957485b797659574976487b36532643063756052653275b174b160b150b1b67161b06375617571b450736052653275b163b143b1b7a1b6715371))).map Grid.toRows)
private def box19941_28_gram134_run32 : Option (Grid 12) := box19941_28_gram134_run32Rows.map Grid.ofRows
private theorem box19941_28_gram134_run32_eq : (box19941_28_gram134_run0.bind (run row19941Orientation.signs 32 0x9563954393b8958763759765b974957485b797659574976487b36532643063756052653275b174b160b150b1b67161b06375617571b450736052653275b163b143b1b7a1b6715371)) = box19941_28_gram134_run32 := by decide +kernel

private def box19941_28_gram134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram134_run32.bind (run row19941Orientation.signs 4 0x9563954393b89587))).map Grid.toRows)
private def box19941_28_gram134_run64 : Option (Grid 12) := box19941_28_gram134_run64Rows.map Grid.ofRows
private theorem box19941_28_gram134_run64_eq : (box19941_28_gram134_run32.bind (run row19941Orientation.signs 4 0x9563954393b89587)) = box19941_28_gram134_run64 := by decide +kernel

private theorem box19941_28_gram134_run : box19941_28_gram128_right.bind (run row19941Orientation.signs 68 0x9563954393b8958763759765b974957485b797659574976487b36532643063756052653275b174b160b150b1b67161b06375617571b450736052653275b163b143b1b7a1b671537161b075ba43b7617575b471b450b4b07385b174b1b7a1703175ba70b4b7a474b1b7a474b1b7a4a5b174b1b6716571405174ba71baa1b495a4a5b154b1b051b731) = box19941_28_gram134_run64 :=
  run_from_eq row19941Orientation.signs 32 36 0x9563954393b8958763759765b974957485b797659574976487b36532643063756052653275b174b160b150b1b67161b06375617571b450736052653275b163b143b1b7a1b671537161b075ba43b7617575b471b450b4b07385b174b1b7a1703175ba70b4b7a474b1b7a474b1b7a4a5b174b1b6716571405174ba71baa1b495a4a5b154b1b051b731 box19941_28_gram134_run0_eq (run_from_eq row19941Orientation.signs 32 4 0x9563954393b8958763759765b974957485b797659574976487b36532643063756052653275b174b160b150b1b67161b06375617571b450736052653275b163b143b1b7a1b6715371 box19941_28_gram134_run32_eq (box19941_28_gram134_run64_eq))

def box19941_28_gram134 : Tree 12 := .close 68 0x9563954393b8958763759765b974957485b797659574976487b36532643063756052653275b174b160b150b1b67161b06375617571b450736052653275b163b143b1b7a1b671537161b075ba43b7617575b471b450b4b07385b174b1b7a1703175ba70b4b7a474b1b7a474b1b7a4a5b174b1b6716571405174ba71baa1b495a4a5b154b1b051b731
private theorem box19941_28_gram134_checked : box19941_28_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram128_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram134_run (by decide +kernel)

def box19941_28_gram128 : Tree 12 := .split 0 0x0 1 11 (40051258604355) box19941_28_gram129 box19941_28_gram134
private theorem box19941_28_gram128_checked : box19941_28_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram127_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram128_run box19941_28_gram128_left_eq box19941_28_gram128_right_eq box19941_28_gram129_checked box19941_28_gram134_checked

private def box19941_28_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram127_right.bind (run row19941Orientation.signs 7 0x617571b3b7a175b371b3b7a1a1b4))).map Grid.toRows)
private def box19941_28_gram135_run0 : Option (Grid 12) := box19941_28_gram135_run0Rows.map Grid.ofRows
private theorem box19941_28_gram135_run0_eq : (box19941_28_gram127_right.bind (run row19941Orientation.signs 7 0x617571b3b7a175b371b3b7a1a1b4)) = box19941_28_gram135_run0 := by decide +kernel

private theorem box19941_28_gram135_run : box19941_28_gram127_right.bind (run row19941Orientation.signs 7 0x617571b3b7a175b371b3b7a1a1b4) = box19941_28_gram135_run0 :=
  box19941_28_gram135_run0_eq

private def box19941_28_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram135_run0 0 0 1 11 (40051258604355) false).map Grid.toRows)
private def box19941_28_gram135_left : Option (Grid 12) := box19941_28_gram135_leftRows.map Grid.ofRows
private theorem box19941_28_gram135_left_eq : splitChild? row19941Orientation.signs box19941_28_gram135_run0 0 0 1 11 (40051258604355) false = box19941_28_gram135_left := by decide +kernel

private def box19941_28_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram135_run0 0 0 1 11 (40051258604355) true).map Grid.toRows)
private def box19941_28_gram135_right : Option (Grid 12) := box19941_28_gram135_rightRows.map Grid.ofRows
private theorem box19941_28_gram135_right_eq : splitChild? row19941Orientation.signs box19941_28_gram135_run0 0 0 1 11 (40051258604355) true = box19941_28_gram135_right := by decide +kernel

private def box19941_28_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram135_left.bind (run row19941Orientation.signs 18 0x63b1b7a1b671b74161b074ba617575b4a1b471b3b07374b154b170b1b6716571b731b031))).map Grid.toRows)
private def box19941_28_gram136_run0 : Option (Grid 12) := box19941_28_gram136_run0Rows.map Grid.ofRows
private theorem box19941_28_gram136_run0_eq : (box19941_28_gram135_left.bind (run row19941Orientation.signs 18 0x63b1b7a1b671b74161b074ba617575b4a1b471b3b07374b154b170b1b6716571b731b031)) = box19941_28_gram136_run0 := by decide +kernel

private theorem box19941_28_gram136_run : box19941_28_gram135_left.bind (run row19941Orientation.signs 18 0x63b1b7a1b671b74161b074ba617575b4a1b471b3b07374b154b170b1b6716571b731b031) = box19941_28_gram136_run0 :=
  box19941_28_gram136_run0_eq

private def box19941_28_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram136_run0 0 0 3 11 (-130234429369521) false).map Grid.toRows)
private def box19941_28_gram136_left : Option (Grid 12) := box19941_28_gram136_leftRows.map Grid.ofRows
private theorem box19941_28_gram136_left_eq : splitChild? row19941Orientation.signs box19941_28_gram136_run0 0 0 3 11 (-130234429369521) false = box19941_28_gram136_left := by decide +kernel

private def box19941_28_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram136_run0 0 0 3 11 (-130234429369521) true).map Grid.toRows)
private def box19941_28_gram136_right : Option (Grid 12) := box19941_28_gram136_rightRows.map Grid.ofRows
private theorem box19941_28_gram136_right_eq : splitChild? row19941Orientation.signs box19941_28_gram136_run0 0 0 3 11 (-130234429369521) true = box19941_28_gram136_right := by decide +kernel

private def box19941_28_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram136_left.bind (run row19941Orientation.signs 1 0xb173))).map Grid.toRows)
private def box19941_28_gram137_run0 : Option (Grid 12) := box19941_28_gram137_run0Rows.map Grid.ofRows
private theorem box19941_28_gram137_run0_eq : (box19941_28_gram136_left.bind (run row19941Orientation.signs 1 0xb173)) = box19941_28_gram137_run0 := by decide +kernel

private theorem box19941_28_gram137_run : box19941_28_gram136_left.bind (run row19941Orientation.signs 1 0xb173) = box19941_28_gram137_run0 :=
  box19941_28_gram137_run0_eq

def box19941_28_gram137 : Tree 12 := .close 1 0xb173
private theorem box19941_28_gram137_checked : box19941_28_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram136_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram137_run (by decide +kernel)

private def box19941_28_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram136_right.bind (run row19941Orientation.signs 32 0x63756532637565326375605265326375653275ba85b763756532b7a1504175baa1b7637587b371b36532a5b140b1b7a1a1b7637571b3b0736532b7a1703175baa1b771b3a5b1b7a1a1b7))).map Grid.toRows)
private def box19941_28_gram138_run0 : Option (Grid 12) := box19941_28_gram138_run0Rows.map Grid.ofRows
private theorem box19941_28_gram138_run0_eq : (box19941_28_gram136_right.bind (run row19941Orientation.signs 32 0x63756532637565326375605265326375653275ba85b763756532b7a1504175baa1b7637587b371b36532a5b140b1b7a1a1b7637571b3b0736532b7a1703175baa1b771b3a5b1b7a1a1b7)) = box19941_28_gram138_run0 := by decide +kernel

private def box19941_28_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram138_run0.bind (run row19941Orientation.signs 5 0x63756532637565326375))).map Grid.toRows)
private def box19941_28_gram138_run32 : Option (Grid 12) := box19941_28_gram138_run32Rows.map Grid.ofRows
private theorem box19941_28_gram138_run32_eq : (box19941_28_gram138_run0.bind (run row19941Orientation.signs 5 0x63756532637565326375)) = box19941_28_gram138_run32 := by decide +kernel

private theorem box19941_28_gram138_run : box19941_28_gram136_right.bind (run row19941Orientation.signs 37 0x63756532637565326375605265326375653275ba85b763756532b7a1504175baa1b7637587b371b36532a5b140b1b7a1a1b7637571b3b0736532b7a1703175baa1b771b3a5b1b7a1a1b7) = box19941_28_gram138_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x63756532637565326375605265326375653275ba85b763756532b7a1504175baa1b7637587b371b36532a5b140b1b7a1a1b7637571b3b0736532b7a1703175baa1b771b3a5b1b7a1a1b7 box19941_28_gram138_run0_eq (box19941_28_gram138_run32_eq)

private def box19941_28_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram138_run32 0 0 4 11 (107688636678228) false).map Grid.toRows)
private def box19941_28_gram138_left : Option (Grid 12) := box19941_28_gram138_leftRows.map Grid.ofRows
private theorem box19941_28_gram138_left_eq : splitChild? row19941Orientation.signs box19941_28_gram138_run32 0 0 4 11 (107688636678228) false = box19941_28_gram138_left := by decide +kernel

private def box19941_28_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram138_run32 0 0 4 11 (107688636678228) true).map Grid.toRows)
private def box19941_28_gram138_right : Option (Grid 12) := box19941_28_gram138_rightRows.map Grid.ofRows
private theorem box19941_28_gram138_right_eq : splitChild? row19941Orientation.signs box19941_28_gram138_run32 0 0 4 11 (107688636678228) true = box19941_28_gram138_right := by decide +kernel

private def box19941_28_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram138_left.bind (run row19941Orientation.signs 32 0x80768675876575b4869487b36043653274b154b143b140b1b741b731b031634064303210649885b784b743b721b58675637575b487b371b3b173653274b140b1b741))).map Grid.toRows)
private def box19941_28_gram139_run0 : Option (Grid 12) := box19941_28_gram139_run0Rows.map Grid.ofRows
private theorem box19941_28_gram139_run0_eq : (box19941_28_gram138_left.bind (run row19941Orientation.signs 32 0x80768675876575b4869487b36043653274b154b143b140b1b741b731b031634064303210649885b784b743b721b58675637575b487b371b3b173653274b140b1b741)) = box19941_28_gram139_run0 := by decide +kernel

private def box19941_28_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram139_run0.bind (run row19941Orientation.signs 1 0x8076))).map Grid.toRows)
private def box19941_28_gram139_run32 : Option (Grid 12) := box19941_28_gram139_run32Rows.map Grid.ofRows
private theorem box19941_28_gram139_run32_eq : (box19941_28_gram139_run0.bind (run row19941Orientation.signs 1 0x8076)) = box19941_28_gram139_run32 := by decide +kernel

private theorem box19941_28_gram139_run : box19941_28_gram138_left.bind (run row19941Orientation.signs 33 0x80768675876575b4869487b36043653274b154b143b140b1b741b731b031634064303210649885b784b743b721b58675637575b487b371b3b173653274b140b1b741) = box19941_28_gram139_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x80768675876575b4869487b36043653274b154b143b140b1b741b731b031634064303210649885b784b743b721b58675637575b487b371b3b173653274b140b1b741 box19941_28_gram139_run0_eq (box19941_28_gram139_run32_eq)

def box19941_28_gram139 : Tree 12 := .close 33 0x80768675876575b4869487b36043653274b154b143b140b1b741b731b031634064303210649885b784b743b721b58675637575b487b371b3b173653274b140b1b741
private theorem box19941_28_gram139_checked : box19941_28_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram138_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram139_run (by decide +kernel)

private def box19941_28_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram138_right.bind (run row19941Orientation.signs 4 0x754175ba74baa5b4))).map Grid.toRows)
private def box19941_28_gram140_run0 : Option (Grid 12) := box19941_28_gram140_run0Rows.map Grid.ofRows
private theorem box19941_28_gram140_run0_eq : (box19941_28_gram138_right.bind (run row19941Orientation.signs 4 0x754175ba74baa5b4)) = box19941_28_gram140_run0 := by decide +kernel

private theorem box19941_28_gram140_run : box19941_28_gram138_right.bind (run row19941Orientation.signs 4 0x754175ba74baa5b4) = box19941_28_gram140_run0 :=
  box19941_28_gram140_run0_eq

def box19941_28_gram140 : Tree 12 := .close 4 0x754175ba74baa5b4
private theorem box19941_28_gram140_checked : box19941_28_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram138_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram140_run (by decide +kernel)

def box19941_28_gram138 : Tree 12 := .split 37 0x63756532637565326375605265326375653275ba85b763756532b7a1504175baa1b7637587b371b36532a5b140b1b7a1a1b7637571b3b0736532b7a1703175baa1b771b3a5b1b7a1a1b7 4 11 (107688636678228) box19941_28_gram139 box19941_28_gram140
private theorem box19941_28_gram138_checked : box19941_28_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram136_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram138_run box19941_28_gram138_left_eq box19941_28_gram138_right_eq box19941_28_gram139_checked box19941_28_gram140_checked

def box19941_28_gram136 : Tree 12 := .split 18 0x63b1b7a1b671b74161b074ba617575b4a1b471b3b07374b154b170b1b6716571b731b031 3 11 (-130234429369521) box19941_28_gram137 box19941_28_gram138
private theorem box19941_28_gram136_checked : box19941_28_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram135_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram136_run box19941_28_gram136_left_eq box19941_28_gram136_right_eq box19941_28_gram137_checked box19941_28_gram138_checked

private def box19941_28_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram135_right.bind (run row19941Orientation.signs 3 0x74ba74b1b731))).map Grid.toRows)
private def box19941_28_gram141_run0 : Option (Grid 12) := box19941_28_gram141_run0Rows.map Grid.ofRows
private theorem box19941_28_gram141_run0_eq : (box19941_28_gram135_right.bind (run row19941Orientation.signs 3 0x74ba74b1b731)) = box19941_28_gram141_run0 := by decide +kernel

private theorem box19941_28_gram141_run : box19941_28_gram135_right.bind (run row19941Orientation.signs 3 0x74ba74b1b731) = box19941_28_gram141_run0 :=
  box19941_28_gram141_run0_eq

def box19941_28_gram141 : Tree 12 := .close 3 0x74ba74b1b731
private theorem box19941_28_gram141_checked : box19941_28_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram135_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram141_run (by decide +kernel)

def box19941_28_gram135 : Tree 12 := .split 7 0x617571b3b7a175b371b3b7a1a1b4 1 11 (40051258604355) box19941_28_gram136 box19941_28_gram141
private theorem box19941_28_gram135_checked : box19941_28_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram127_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram135_run box19941_28_gram135_left_eq box19941_28_gram135_right_eq box19941_28_gram136_checked box19941_28_gram141_checked

def box19941_28_gram127 : Tree 12 := .split 0 0x0 4 11 (96415740332583) box19941_28_gram128 box19941_28_gram135
private theorem box19941_28_gram127_checked : box19941_28_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram125_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram127_run box19941_28_gram127_left_eq box19941_28_gram127_right_eq box19941_28_gram128_checked box19941_28_gram135_checked

def box19941_28_gram125 : Tree 12 := .split 4 0xa1b4b652b251b051 3 11 (-141507325715166) box19941_28_gram126 box19941_28_gram127
private theorem box19941_28_gram125_checked : box19941_28_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram124_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram125_run box19941_28_gram125_left_eq box19941_28_gram125_right_eq box19941_28_gram126_checked box19941_28_gram127_checked

private def box19941_28_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram124_right.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_28_gram142_run0 : Option (Grid 12) := box19941_28_gram142_run0Rows.map Grid.ofRows
private theorem box19941_28_gram142_run0_eq : (box19941_28_gram124_right.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_28_gram142_run0 := by decide +kernel

private theorem box19941_28_gram142_run : box19941_28_gram124_right.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_28_gram142_run0 :=
  box19941_28_gram142_run0_eq

private def box19941_28_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram142_run0 0 0 3 11 (-141507325715166) false).map Grid.toRows)
private def box19941_28_gram142_left : Option (Grid 12) := box19941_28_gram142_leftRows.map Grid.ofRows
private theorem box19941_28_gram142_left_eq : splitChild? row19941Orientation.signs box19941_28_gram142_run0 0 0 3 11 (-141507325715166) false = box19941_28_gram142_left := by decide +kernel

private def box19941_28_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram142_run0 0 0 3 11 (-141507325715166) true).map Grid.toRows)
private def box19941_28_gram142_right : Option (Grid 12) := box19941_28_gram142_rightRows.map Grid.ofRows
private theorem box19941_28_gram142_right_eq : splitChild? row19941Orientation.signs box19941_28_gram142_run0 0 0 3 11 (-141507325715166) true = box19941_28_gram142_right := by decide +kernel

private def box19941_28_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram142_left.bind (run row19941Orientation.signs 16 0xb031b1a7a1b4b7a474b1b471b74174ba71bab1a7a1b471b474b1b47174bab731))).map Grid.toRows)
private def box19941_28_gram143_run0 : Option (Grid 12) := box19941_28_gram143_run0Rows.map Grid.ofRows
private theorem box19941_28_gram143_run0_eq : (box19941_28_gram142_left.bind (run row19941Orientation.signs 16 0xb031b1a7a1b4b7a474b1b471b74174ba71bab1a7a1b471b474b1b47174bab731)) = box19941_28_gram143_run0 := by decide +kernel

private theorem box19941_28_gram143_run : box19941_28_gram142_left.bind (run row19941Orientation.signs 16 0xb031b1a7a1b4b7a474b1b471b74174ba71bab1a7a1b471b474b1b47174bab731) = box19941_28_gram143_run0 :=
  box19941_28_gram143_run0_eq

def box19941_28_gram143 : Tree 12 := .close 16 0xb031b1a7a1b4b7a474b1b471b74174ba71bab1a7a1b471b474b1b47174bab731
private theorem box19941_28_gram143_checked : box19941_28_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram142_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram143_run (by decide +kernel)

private theorem box19941_28_gram144_run : box19941_28_gram142_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram142_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram142_right

private def box19941_28_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram142_right 0 0 4 11 (96415740332583) false).map Grid.toRows)
private def box19941_28_gram144_left : Option (Grid 12) := box19941_28_gram144_leftRows.map Grid.ofRows
private theorem box19941_28_gram144_left_eq : splitChild? row19941Orientation.signs box19941_28_gram142_right 0 0 4 11 (96415740332583) false = box19941_28_gram144_left := by decide +kernel

private def box19941_28_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram142_right 0 0 4 11 (96415740332583) true).map Grid.toRows)
private def box19941_28_gram144_right : Option (Grid 12) := box19941_28_gram144_rightRows.map Grid.ofRows
private theorem box19941_28_gram144_right_eq : splitChild? row19941Orientation.signs box19941_28_gram142_right 0 0 4 11 (96415740332583) true = box19941_28_gram144_right := by decide +kernel

private def box19941_28_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram144_left.bind (run row19941Orientation.signs 2 0x71baa1b4))).map Grid.toRows)
private def box19941_28_gram145_run0 : Option (Grid 12) := box19941_28_gram145_run0Rows.map Grid.ofRows
private theorem box19941_28_gram145_run0_eq : (box19941_28_gram144_left.bind (run row19941Orientation.signs 2 0x71baa1b4)) = box19941_28_gram145_run0 := by decide +kernel

private theorem box19941_28_gram145_run : box19941_28_gram144_left.bind (run row19941Orientation.signs 2 0x71baa1b4) = box19941_28_gram145_run0 :=
  box19941_28_gram145_run0_eq

private def box19941_28_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram145_run0 0 0 1 11 (62597051295646) false).map Grid.toRows)
private def box19941_28_gram145_left : Option (Grid 12) := box19941_28_gram145_leftRows.map Grid.ofRows
private theorem box19941_28_gram145_left_eq : splitChild? row19941Orientation.signs box19941_28_gram145_run0 0 0 1 11 (62597051295646) false = box19941_28_gram145_left := by decide +kernel

private def box19941_28_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram145_run0 0 0 1 11 (62597051295646) true).map Grid.toRows)
private def box19941_28_gram145_right : Option (Grid 12) := box19941_28_gram145_rightRows.map Grid.ofRows
private theorem box19941_28_gram145_right_eq : splitChild? row19941Orientation.signs box19941_28_gram145_run0 0 0 1 11 (62597051295646) true = box19941_28_gram145_right := by decide +kernel

private def box19941_28_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram145_left.bind (run row19941Orientation.signs 9 0xb7a474b1b7a1b74174ba71baa1b474b1b741))).map Grid.toRows)
private def box19941_28_gram146_run0 : Option (Grid 12) := box19941_28_gram146_run0Rows.map Grid.ofRows
private theorem box19941_28_gram146_run0_eq : (box19941_28_gram145_left.bind (run row19941Orientation.signs 9 0xb7a474b1b7a1b74174ba71baa1b474b1b741)) = box19941_28_gram146_run0 := by decide +kernel

private theorem box19941_28_gram146_run : box19941_28_gram145_left.bind (run row19941Orientation.signs 9 0xb7a474b1b7a1b74174ba71baa1b474b1b741) = box19941_28_gram146_run0 :=
  box19941_28_gram146_run0_eq

def box19941_28_gram146 : Tree 12 := .close 9 0xb7a474b1b7a1b74174ba71baa1b474b1b741
private theorem box19941_28_gram146_checked : box19941_28_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram145_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram146_run (by decide +kernel)

private def box19941_28_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram145_right.bind (run row19941Orientation.signs 8 0xba71b74174ba74b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_28_gram147_run0 : Option (Grid 12) := box19941_28_gram147_run0Rows.map Grid.ofRows
private theorem box19941_28_gram147_run0_eq : (box19941_28_gram145_right.bind (run row19941Orientation.signs 8 0xba71b74174ba74b1b7a1b74174bab731)) = box19941_28_gram147_run0 := by decide +kernel

private theorem box19941_28_gram147_run : box19941_28_gram145_right.bind (run row19941Orientation.signs 8 0xba71b74174ba74b1b7a1b74174bab731) = box19941_28_gram147_run0 :=
  box19941_28_gram147_run0_eq

def box19941_28_gram147 : Tree 12 := .close 8 0xba71b74174ba74b1b7a1b74174bab731
private theorem box19941_28_gram147_checked : box19941_28_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram145_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram147_run (by decide +kernel)

def box19941_28_gram145 : Tree 12 := .split 2 0x71baa1b4 1 11 (62597051295646) box19941_28_gram146 box19941_28_gram147
private theorem box19941_28_gram145_checked : box19941_28_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram144_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram145_run box19941_28_gram145_left_eq box19941_28_gram145_right_eq box19941_28_gram146_checked box19941_28_gram147_checked

private def box19941_28_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram144_right.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174baa1b4))).map Grid.toRows)
private def box19941_28_gram148_run0 : Option (Grid 12) := box19941_28_gram148_run0Rows.map Grid.ofRows
private theorem box19941_28_gram148_run0_eq : (box19941_28_gram144_right.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174baa1b4)) = box19941_28_gram148_run0 := by decide +kernel

private theorem box19941_28_gram148_run : box19941_28_gram144_right.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174baa1b4) = box19941_28_gram148_run0 :=
  box19941_28_gram148_run0_eq

def box19941_28_gram148 : Tree 12 := .close 6 0xb7a474b1b7a1b74174baa1b4
private theorem box19941_28_gram148_checked : box19941_28_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram144_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram148_run (by decide +kernel)

def box19941_28_gram144 : Tree 12 := .split 0 0x0 4 11 (96415740332583) box19941_28_gram145 box19941_28_gram148
private theorem box19941_28_gram144_checked : box19941_28_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram142_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram144_run box19941_28_gram144_left_eq box19941_28_gram144_right_eq box19941_28_gram145_checked box19941_28_gram148_checked

def box19941_28_gram142 : Tree 12 := .split 2 0x74bab731 3 11 (-141507325715166) box19941_28_gram143 box19941_28_gram144
private theorem box19941_28_gram142_checked : box19941_28_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram124_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram142_run box19941_28_gram142_left_eq box19941_28_gram142_right_eq box19941_28_gram143_checked box19941_28_gram144_checked

def box19941_28_gram124 : Tree 12 := .split 0 0x0 1 11 (51324154950001) box19941_28_gram125 box19941_28_gram142
theorem box19941_28_gram124_checked : box19941_28_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram6_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram124_run box19941_28_gram124_left_eq box19941_28_gram124_right_eq box19941_28_gram125_checked box19941_28_gram142_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
