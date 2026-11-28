module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_25_gram408_run : box19941_25_gram407_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram407_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram407_left

private def box19941_25_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram407_left 0 0 4 11 (72498875745468) false).map Grid.toRows)
private def box19941_25_gram408_left : Option (Grid 12) := box19941_25_gram408_leftRows.map Grid.ofRows
private theorem box19941_25_gram408_left_eq : splitChild? row19941Orientation.signs box19941_25_gram407_left 0 0 4 11 (72498875745468) false = box19941_25_gram408_left := by decide +kernel

private def box19941_25_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram407_left 0 0 4 11 (72498875745468) true).map Grid.toRows)
private def box19941_25_gram408_right : Option (Grid 12) := box19941_25_gram408_rightRows.map Grid.ofRows
private theorem box19941_25_gram408_right_eq : splitChild? row19941Orientation.signs box19941_25_gram407_left 0 0 4 11 (72498875745468) true = box19941_25_gram408_right := by decide +kernel

private theorem box19941_25_gram409_run : box19941_25_gram408_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram408_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram408_left

private def box19941_25_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram408_left 0 0 1 11 (148997296511474) false).map Grid.toRows)
private def box19941_25_gram409_left : Option (Grid 12) := box19941_25_gram409_leftRows.map Grid.ofRows
private theorem box19941_25_gram409_left_eq : splitChild? row19941Orientation.signs box19941_25_gram408_left 0 0 1 11 (148997296511474) false = box19941_25_gram409_left := by decide +kernel

private def box19941_25_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram408_left 0 0 1 11 (148997296511474) true).map Grid.toRows)
private def box19941_25_gram409_right : Option (Grid 12) := box19941_25_gram409_rightRows.map Grid.ofRows
private theorem box19941_25_gram409_right_eq : splitChild? row19941Orientation.signs box19941_25_gram408_left 0 0 1 11 (148997296511474) true = box19941_25_gram409_right := by decide +kernel

private def box19941_25_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram409_left.bind (run row19941Orientation.signs 4 0x43b1b251b051b731))).map Grid.toRows)
private def box19941_25_gram410_run0 : Option (Grid 12) := box19941_25_gram410_run0Rows.map Grid.ofRows
private theorem box19941_25_gram410_run0_eq : (box19941_25_gram409_left.bind (run row19941Orientation.signs 4 0x43b1b251b051b731)) = box19941_25_gram410_run0 := by decide +kernel

private theorem box19941_25_gram410_run : box19941_25_gram409_left.bind (run row19941Orientation.signs 4 0x43b1b251b051b731) = box19941_25_gram410_run0 :=
  box19941_25_gram410_run0_eq

private def box19941_25_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram410_run0 0 0 4 11 (49816930048273) false).map Grid.toRows)
private def box19941_25_gram410_left : Option (Grid 12) := box19941_25_gram410_leftRows.map Grid.ofRows
private theorem box19941_25_gram410_left_eq : splitChild? row19941Orientation.signs box19941_25_gram410_run0 0 0 4 11 (49816930048273) false = box19941_25_gram410_left := by decide +kernel

private def box19941_25_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram410_run0 0 0 4 11 (49816930048273) true).map Grid.toRows)
private def box19941_25_gram410_right : Option (Grid 12) := box19941_25_gram410_rightRows.map Grid.ofRows
private theorem box19941_25_gram410_right_eq : splitChild? row19941Orientation.signs box19941_25_gram410_run0 0 0 4 11 (49816930048273) true = box19941_25_gram410_right := by decide +kernel

private def box19941_25_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram410_left.bind (run row19941Orientation.signs 3 0xb031b3a443b1))).map Grid.toRows)
private def box19941_25_gram411_run0 : Option (Grid 12) := box19941_25_gram411_run0Rows.map Grid.ofRows
private theorem box19941_25_gram411_run0_eq : (box19941_25_gram410_left.bind (run row19941Orientation.signs 3 0xb031b3a443b1)) = box19941_25_gram411_run0 := by decide +kernel

private theorem box19941_25_gram411_run : box19941_25_gram410_left.bind (run row19941Orientation.signs 3 0xb031b3a443b1) = box19941_25_gram411_run0 :=
  box19941_25_gram411_run0_eq

def box19941_25_gram411 : Tree 12 := .close 3 0xb031b3a443b1
private theorem box19941_25_gram411_checked : box19941_25_gram411.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram410_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram411_run (by decide +kernel)

private def box19941_25_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram410_right.bind (run row19941Orientation.signs 32 0xb265b6a365a3b2a3a263b653a653653263b063b8a5b36052b6326381b341b620612043bab6a760b450b4b671b341b041403164b0a6306320612043ba60b46052b6a7a0b450b481b3a0b36183a653b2536532b671b341b041403165206320612043ba50b4a5b3a0436052b341a341b0415041403143baa5b4a1b481b354b1b341))).map Grid.toRows)
private def box19941_25_gram412_run0 : Option (Grid 12) := box19941_25_gram412_run0Rows.map Grid.ofRows
private theorem box19941_25_gram412_run0_eq : (box19941_25_gram410_right.bind (run row19941Orientation.signs 32 0xb265b6a365a3b2a3a263b653a653653263b063b8a5b36052b6326381b341b620612043bab6a760b450b4b671b341b041403164b0a6306320612043ba60b46052b6a7a0b450b481b3a0b36183a653b2536532b671b341b041403165206320612043ba50b4a5b3a0436052b341a341b0415041403143baa5b4a1b481b354b1b341)) = box19941_25_gram412_run0 := by decide +kernel

private def box19941_25_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram412_run0.bind (run row19941Orientation.signs 32 0xb265b6a365a3b2a3a263b653a653653263b063b8a5b36052b6326381b341b620612043bab6a760b450b4b671b341b041403164b0a6306320612043ba60b46052))).map Grid.toRows)
private def box19941_25_gram412_run32 : Option (Grid 12) := box19941_25_gram412_run32Rows.map Grid.ofRows
private theorem box19941_25_gram412_run32_eq : (box19941_25_gram412_run0.bind (run row19941Orientation.signs 32 0xb265b6a365a3b2a3a263b653a653653263b063b8a5b36052b6326381b341b620612043bab6a760b450b4b671b341b041403164b0a6306320612043ba60b46052)) = box19941_25_gram412_run32 := by decide +kernel

private theorem box19941_25_gram412_run : box19941_25_gram410_right.bind (run row19941Orientation.signs 64 0xb265b6a365a3b2a3a263b653a653653263b063b8a5b36052b6326381b341b620612043bab6a760b450b4b671b341b041403164b0a6306320612043ba60b46052b6a7a0b450b481b3a0b36183a653b2536532b671b341b041403165206320612043ba50b4a5b3a0436052b341a341b0415041403143baa5b4a1b481b354b1b341) = box19941_25_gram412_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0xb265b6a365a3b2a3a263b653a653653263b063b8a5b36052b6326381b341b620612043bab6a760b450b4b671b341b041403164b0a6306320612043ba60b46052b6a7a0b450b481b3a0b36183a653b2536532b671b341b041403165206320612043ba50b4a5b3a0436052b341a341b0415041403143baa5b4a1b481b354b1b341 box19941_25_gram412_run0_eq (box19941_25_gram412_run32_eq)

def box19941_25_gram412 : Tree 12 := .close 64 0xb265b6a365a3b2a3a263b653a653653263b063b8a5b36052b6326381b341b620612043bab6a760b450b4b671b341b041403164b0a6306320612043ba60b46052b6a7a0b450b481b3a0b36183a653b2536532b671b341b041403165206320612043ba50b4a5b3a0436052b341a341b0415041403143baa5b4a1b481b354b1b341
private theorem box19941_25_gram412_checked : box19941_25_gram412.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram410_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram412_run (by decide +kernel)

def box19941_25_gram410 : Tree 12 := .split 4 0x43b1b251b051b731 4 11 (49816930048273) box19941_25_gram411 box19941_25_gram412
private theorem box19941_25_gram410_checked : box19941_25_gram410.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram409_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram410_run box19941_25_gram410_left_eq box19941_25_gram410_right_eq box19941_25_gram411_checked box19941_25_gram412_checked

private def box19941_25_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram409_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_25_gram413_run0 : Option (Grid 12) := box19941_25_gram413_run0Rows.map Grid.ofRows
private theorem box19941_25_gram413_run0_eq : (box19941_25_gram409_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_25_gram413_run0 := by decide +kernel

private theorem box19941_25_gram413_run : box19941_25_gram409_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_25_gram413_run0 :=
  box19941_25_gram413_run0_eq

def box19941_25_gram413 : Tree 12 := .close 1 0xb031
private theorem box19941_25_gram413_checked : box19941_25_gram413.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram409_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram413_run (by decide +kernel)

def box19941_25_gram409 : Tree 12 := .split 0 0x0 1 11 (148997296511474) box19941_25_gram410 box19941_25_gram413
private theorem box19941_25_gram409_checked : box19941_25_gram409.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram408_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram409_run box19941_25_gram409_left_eq box19941_25_gram409_right_eq box19941_25_gram410_checked box19941_25_gram413_checked

private def box19941_25_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram408_right.bind (run row19941Orientation.signs 2 0xb251b153))).map Grid.toRows)
private def box19941_25_gram414_run0 : Option (Grid 12) := box19941_25_gram414_run0Rows.map Grid.ofRows
private theorem box19941_25_gram414_run0_eq : (box19941_25_gram408_right.bind (run row19941Orientation.signs 2 0xb251b153)) = box19941_25_gram414_run0 := by decide +kernel

private theorem box19941_25_gram414_run : box19941_25_gram408_right.bind (run row19941Orientation.signs 2 0xb251b153) = box19941_25_gram414_run0 :=
  box19941_25_gram414_run0_eq

private def box19941_25_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram414_run0 0 0 1 11 (147352715860702) false).map Grid.toRows)
private def box19941_25_gram414_left : Option (Grid 12) := box19941_25_gram414_leftRows.map Grid.ofRows
private theorem box19941_25_gram414_left_eq : splitChild? row19941Orientation.signs box19941_25_gram414_run0 0 0 1 11 (147352715860702) false = box19941_25_gram414_left := by decide +kernel

private def box19941_25_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram414_run0 0 0 1 11 (147352715860702) true).map Grid.toRows)
private def box19941_25_gram414_right : Option (Grid 12) := box19941_25_gram414_rightRows.map Grid.ofRows
private theorem box19941_25_gram414_right_eq : splitChild? row19941Orientation.signs box19941_25_gram414_run0 0 0 1 11 (147352715860702) true = box19941_25_gram414_right := by decide +kernel

private def box19941_25_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram414_left.bind (run row19941Orientation.signs 10 0x6183b974a97481b3b34174ba43b1b051b341b731))).map Grid.toRows)
private def box19941_25_gram415_run0 : Option (Grid 12) := box19941_25_gram415_run0Rows.map Grid.ofRows
private theorem box19941_25_gram415_run0_eq : (box19941_25_gram414_left.bind (run row19941Orientation.signs 10 0x6183b974a97481b3b34174ba43b1b051b341b731)) = box19941_25_gram415_run0 := by decide +kernel

private theorem box19941_25_gram415_run : box19941_25_gram414_left.bind (run row19941Orientation.signs 10 0x6183b974a97481b3b34174ba43b1b051b341b731) = box19941_25_gram415_run0 :=
  box19941_25_gram415_run0_eq

private def box19941_25_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram415_run0 0 0 4 11 (95180821442663) false).map Grid.toRows)
private def box19941_25_gram415_left : Option (Grid 12) := box19941_25_gram415_leftRows.map Grid.ofRows
private theorem box19941_25_gram415_left_eq : splitChild? row19941Orientation.signs box19941_25_gram415_run0 0 0 4 11 (95180821442663) false = box19941_25_gram415_left := by decide +kernel

private def box19941_25_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram415_run0 0 0 4 11 (95180821442663) true).map Grid.toRows)
private def box19941_25_gram415_right : Option (Grid 12) := box19941_25_gram415_rightRows.map Grid.ofRows
private theorem box19941_25_gram415_right_eq : splitChild? row19941Orientation.signs box19941_25_gram415_run0 0 0 4 11 (95180821442663) true = box19941_25_gram415_right := by decide +kernel

private def box19941_25_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram415_left.bind (run row19941Orientation.signs 32 0x63b861b521a4a263b653a632653263b8429661b49274a263b653653264b142b19761726143ba63b8429661b5a67561b492749174a2b3b263b653653264b142b197617261b34163b8a296429661b561b4b653b253653264b192b043ba63b861b561b4b263b653a653906265329081b341a34164b063b043ba63b860b4917492b36052b63264b197816381b6719371b253615265326381b3415041b031403143ba93b8b6a7a6536152653243b1638161836152653263819041917487b3a5b381b361836152653297816381b341a34143ba91a487b381b3b34143baa5b475b4a1b454b143b1))).map Grid.toRows)
private def box19941_25_gram416_run0 : Option (Grid 12) := box19941_25_gram416_run0Rows.map Grid.ofRows
private theorem box19941_25_gram416_run0_eq : (box19941_25_gram415_left.bind (run row19941Orientation.signs 32 0x63b861b521a4a263b653a632653263b8429661b49274a263b653653264b142b19761726143ba63b8429661b5a67561b492749174a2b3b263b653653264b142b197617261b34163b8a296429661b561b4b653b253653264b192b043ba63b861b561b4b263b653a653906265329081b341a34164b063b043ba63b860b4917492b36052b63264b197816381b6719371b253615265326381b3415041b031403143ba93b8b6a7a6536152653243b1638161836152653263819041917487b3a5b381b361836152653297816381b341a34143ba91a487b381b3b34143baa5b475b4a1b454b143b1)) = box19941_25_gram416_run0 := by decide +kernel

private def box19941_25_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram416_run0.bind (run row19941Orientation.signs 32 0x63b861b521a4a263b653a632653263b8429661b49274a263b653653264b142b19761726143ba63b8429661b5a67561b492749174a2b3b263b653653264b142b197617261b34163b8a296429661b561b4b653b253653264b192b043ba63b861b561b4b263b653a653906265329081b341a34164b063b043ba63b860b4917492b36052b63264b197816381b6719371b253615265326381b3415041b031403143ba93b8b6a7))).map Grid.toRows)
private def box19941_25_gram416_run32 : Option (Grid 12) := box19941_25_gram416_run32Rows.map Grid.ofRows
private theorem box19941_25_gram416_run32_eq : (box19941_25_gram416_run0.bind (run row19941Orientation.signs 32 0x63b861b521a4a263b653a632653263b8429661b49274a263b653653264b142b19761726143ba63b8429661b5a67561b492749174a2b3b263b653653264b142b197617261b34163b8a296429661b561b4b653b253653264b192b043ba63b861b561b4b263b653a653906265329081b341a34164b063b043ba63b860b4917492b36052b63264b197816381b6719371b253615265326381b3415041b031403143ba93b8b6a7)) = box19941_25_gram416_run32 := by decide +kernel

private def box19941_25_gram416_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram416_run32.bind (run row19941Orientation.signs 32 0x63b861b521a4a263b653a632653263b8429661b49274a263b653653264b142b19761726143ba63b8429661b5a67561b492749174a2b3b263b653653264b142b197617261b34163b8a296429661b561b4b653b253653264b192b043ba63b861b561b4b263))).map Grid.toRows)
private def box19941_25_gram416_run64 : Option (Grid 12) := box19941_25_gram416_run64Rows.map Grid.ofRows
private theorem box19941_25_gram416_run64_eq : (box19941_25_gram416_run32.bind (run row19941Orientation.signs 32 0x63b861b521a4a263b653a632653263b8429661b49274a263b653653264b142b19761726143ba63b8429661b5a67561b492749174a2b3b263b653653264b142b197617261b34163b8a296429661b561b4b653b253653264b192b043ba63b861b561b4b263)) = box19941_25_gram416_run64 := by decide +kernel

private def box19941_25_gram416_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram416_run64.bind (run row19941Orientation.signs 18 0x63b861b521a4a263b653a632653263b8429661b49274a263b653653264b142b197617261))).map Grid.toRows)
private def box19941_25_gram416_run96 : Option (Grid 12) := box19941_25_gram416_run96Rows.map Grid.ofRows
private theorem box19941_25_gram416_run96_eq : (box19941_25_gram416_run64.bind (run row19941Orientation.signs 18 0x63b861b521a4a263b653a632653263b8429661b49274a263b653653264b142b197617261)) = box19941_25_gram416_run96 := by decide +kernel

private theorem box19941_25_gram416_run : box19941_25_gram415_left.bind (run row19941Orientation.signs 114 0x63b861b521a4a263b653a632653263b8429661b49274a263b653653264b142b19761726143ba63b8429661b5a67561b492749174a2b3b263b653653264b142b197617261b34163b8a296429661b561b4b653b253653264b192b043ba63b861b561b4b263b653a653906265329081b341a34164b063b043ba63b860b4917492b36052b63264b197816381b6719371b253615265326381b3415041b031403143ba93b8b6a7a6536152653243b1638161836152653263819041917487b3a5b381b361836152653297816381b341a34143ba91a487b381b3b34143baa5b475b4a1b454b143b1) = box19941_25_gram416_run96 :=
  run_from_eq row19941Orientation.signs 32 82 0x63b861b521a4a263b653a632653263b8429661b49274a263b653653264b142b19761726143ba63b8429661b5a67561b492749174a2b3b263b653653264b142b197617261b34163b8a296429661b561b4b653b253653264b192b043ba63b861b561b4b263b653a653906265329081b341a34164b063b043ba63b860b4917492b36052b63264b197816381b6719371b253615265326381b3415041b031403143ba93b8b6a7a6536152653243b1638161836152653263819041917487b3a5b381b361836152653297816381b341a34143ba91a487b381b3b34143baa5b475b4a1b454b143b1 box19941_25_gram416_run0_eq (run_from_eq row19941Orientation.signs 32 50 0x63b861b521a4a263b653a632653263b8429661b49274a263b653653264b142b19761726143ba63b8429661b5a67561b492749174a2b3b263b653653264b142b197617261b34163b8a296429661b561b4b653b253653264b192b043ba63b861b561b4b263b653a653906265329081b341a34164b063b043ba63b860b4917492b36052b63264b197816381b6719371b253615265326381b3415041b031403143ba93b8b6a7 box19941_25_gram416_run32_eq (run_from_eq row19941Orientation.signs 32 18 0x63b861b521a4a263b653a632653263b8429661b49274a263b653653264b142b19761726143ba63b8429661b5a67561b492749174a2b3b263b653653264b142b197617261b34163b8a296429661b561b4b653b253653264b192b043ba63b861b561b4b263 box19941_25_gram416_run64_eq (box19941_25_gram416_run96_eq)))

private def box19941_25_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram416_run96 0 0 1 11 (132607741500280) false).map Grid.toRows)
private def box19941_25_gram416_left : Option (Grid 12) := box19941_25_gram416_leftRows.map Grid.ofRows
private theorem box19941_25_gram416_left_eq : splitChild? row19941Orientation.signs box19941_25_gram416_run96 0 0 1 11 (132607741500280) false = box19941_25_gram416_left := by decide +kernel

private def box19941_25_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram416_run96 0 0 1 11 (132607741500280) true).map Grid.toRows)
private def box19941_25_gram416_right : Option (Grid 12) := box19941_25_gram416_rightRows.map Grid.ofRows
private theorem box19941_25_gram416_right_eq : splitChild? row19941Orientation.signs box19941_25_gram416_run96 0 0 1 11 (132607741500280) true = box19941_25_gram416_right := by decide +kernel

private def box19941_25_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram416_left.bind (run row19941Orientation.signs 26 0x6052653265b150416031403163b063ba43ba61bab6a7a675a36575b4a1b461b4a6b3a5b3b653653264b154b1b051b341b7313210))).map Grid.toRows)
private def box19941_25_gram417_run0 : Option (Grid 12) := box19941_25_gram417_run0Rows.map Grid.ofRows
private theorem box19941_25_gram417_run0_eq : (box19941_25_gram416_left.bind (run row19941Orientation.signs 26 0x6052653265b150416031403163b063ba43ba61bab6a7a675a36575b4a1b461b4a6b3a5b3b653653264b154b1b051b341b7313210)) = box19941_25_gram417_run0 := by decide +kernel

private theorem box19941_25_gram417_run : box19941_25_gram416_left.bind (run row19941Orientation.signs 26 0x6052653265b150416031403163b063ba43ba61bab6a7a675a36575b4a1b461b4a6b3a5b3b653653264b154b1b051b341b7313210) = box19941_25_gram417_run0 :=
  box19941_25_gram417_run0_eq

def box19941_25_gram417 : Tree 12 := .close 26 0x6052653265b150416031403163b063ba43ba61bab6a7a675a36575b4a1b461b4a6b3a5b3b653653264b154b1b051b341b7313210
private theorem box19941_25_gram417_checked : box19941_25_gram417.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram416_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram417_run (by decide +kernel)

private def box19941_25_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram416_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_25_gram418_run0 : Option (Grid 12) := box19941_25_gram418_run0Rows.map Grid.ofRows
private theorem box19941_25_gram418_run0_eq : (box19941_25_gram416_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_25_gram418_run0 := by decide +kernel

private theorem box19941_25_gram418_run : box19941_25_gram416_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_25_gram418_run0 :=
  box19941_25_gram418_run0_eq

def box19941_25_gram418 : Tree 12 := .close 1 0xb031
private theorem box19941_25_gram418_checked : box19941_25_gram418.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram416_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram418_run (by decide +kernel)

def box19941_25_gram416 : Tree 12 := .split 114 0x63b861b521a4a263b653a632653263b8429661b49274a263b653653264b142b19761726143ba63b8429661b5a67561b492749174a2b3b263b653653264b142b197617261b34163b8a296429661b561b4b653b253653264b192b043ba63b861b561b4b263b653a653906265329081b341a34164b063b043ba63b860b4917492b36052b63264b197816381b6719371b253615265326381b3415041b031403143ba93b8b6a7a6536152653243b1638161836152653263819041917487b3a5b381b361836152653297816381b341a34143ba91a487b381b3b34143baa5b475b4a1b454b143b1 1 11 (132607741500280) box19941_25_gram417 box19941_25_gram418
private theorem box19941_25_gram416_checked : box19941_25_gram416.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram415_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram416_run box19941_25_gram416_left_eq box19941_25_gram416_right_eq box19941_25_gram417_checked box19941_25_gram418_checked

private def box19941_25_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram415_right.bind (run row19941Orientation.signs 11 0x9081927190419174b253978191a4a97474baa1b487b3))).map Grid.toRows)
private def box19941_25_gram419_run0 : Option (Grid 12) := box19941_25_gram419_run0Rows.map Grid.ofRows
private theorem box19941_25_gram419_run0_eq : (box19941_25_gram415_right.bind (run row19941Orientation.signs 11 0x9081927190419174b253978191a4a97474baa1b487b3)) = box19941_25_gram419_run0 := by decide +kernel

private theorem box19941_25_gram419_run : box19941_25_gram415_right.bind (run row19941Orientation.signs 11 0x9081927190419174b253978191a4a97474baa1b487b3) = box19941_25_gram419_run0 :=
  box19941_25_gram419_run0_eq

private def box19941_25_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram419_run0 0 0 1 11 (132607741500280) false).map Grid.toRows)
private def box19941_25_gram419_left : Option (Grid 12) := box19941_25_gram419_leftRows.map Grid.ofRows
private theorem box19941_25_gram419_left_eq : splitChild? row19941Orientation.signs box19941_25_gram419_run0 0 0 1 11 (132607741500280) false = box19941_25_gram419_left := by decide +kernel

private def box19941_25_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram419_run0 0 0 1 11 (132607741500280) true).map Grid.toRows)
private def box19941_25_gram419_right : Option (Grid 12) := box19941_25_gram419_rightRows.map Grid.ofRows
private theorem box19941_25_gram419_right_eq : splitChild? row19941Orientation.signs box19941_25_gram419_run0 0 0 1 11 (132607741500280) true = box19941_25_gram419_right := by decide +kernel

private def box19941_25_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram419_left.bind (run row19941Orientation.signs 32 0xa19661b5a9b461b4a9749174a6b3b653653264b063b074ba63b860b36052b63250b197816381b031b690b6a764a7b974a674907487b381b3b25390626152653264b197816381b671b741b341403192b074baa3b7b6a7a674907487b34351b741403164b0612074bab6a7a1b4b974a6749062605254b143b150b1b671b051b741b031))).map Grid.toRows)
private def box19941_25_gram420_run0 : Option (Grid 12) := box19941_25_gram420_run0Rows.map Grid.ofRows
private theorem box19941_25_gram420_run0_eq : (box19941_25_gram419_left.bind (run row19941Orientation.signs 32 0xa19661b5a9b461b4a9749174a6b3b653653264b063b074ba63b860b36052b63250b197816381b031b690b6a764a7b974a674907487b381b3b25390626152653264b197816381b671b741b341403192b074baa3b7b6a7a674907487b34351b741403164b0612074bab6a7a1b4b974a6749062605254b143b150b1b671b051b741b031)) = box19941_25_gram420_run0 := by decide +kernel

private def box19941_25_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram420_run0.bind (run row19941Orientation.signs 32 0xa19661b5a9b461b4a9749174a6b3b653653264b063b074ba63b860b36052b63250b197816381b031b690b6a764a7b974a674907487b381b3b25390626152653264b1))).map Grid.toRows)
private def box19941_25_gram420_run32 : Option (Grid 12) := box19941_25_gram420_run32Rows.map Grid.ofRows
private theorem box19941_25_gram420_run32_eq : (box19941_25_gram420_run0.bind (run row19941Orientation.signs 32 0xa19661b5a9b461b4a9749174a6b3b653653264b063b074ba63b860b36052b63250b197816381b031b690b6a764a7b974a674907487b381b3b25390626152653264b1)) = box19941_25_gram420_run32 := by decide +kernel

private def box19941_25_gram420_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram420_run32.bind (run row19941Orientation.signs 1 0xa196))).map Grid.toRows)
private def box19941_25_gram420_run64 : Option (Grid 12) := box19941_25_gram420_run64Rows.map Grid.ofRows
private theorem box19941_25_gram420_run64_eq : (box19941_25_gram420_run32.bind (run row19941Orientation.signs 1 0xa196)) = box19941_25_gram420_run64 := by decide +kernel

private theorem box19941_25_gram420_run : box19941_25_gram419_left.bind (run row19941Orientation.signs 65 0xa19661b5a9b461b4a9749174a6b3b653653264b063b074ba63b860b36052b63250b197816381b031b690b6a764a7b974a674907487b381b3b25390626152653264b197816381b671b741b341403192b074baa3b7b6a7a674907487b34351b741403164b0612074bab6a7a1b4b974a6749062605254b143b150b1b671b051b741b031) = box19941_25_gram420_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0xa19661b5a9b461b4a9749174a6b3b653653264b063b074ba63b860b36052b63250b197816381b031b690b6a764a7b974a674907487b381b3b25390626152653264b197816381b671b741b341403192b074baa3b7b6a7a674907487b34351b741403164b0612074bab6a7a1b4b974a6749062605254b143b150b1b671b051b741b031 box19941_25_gram420_run0_eq (run_from_eq row19941Orientation.signs 32 1 0xa19661b5a9b461b4a9749174a6b3b653653264b063b074ba63b860b36052b63250b197816381b031b690b6a764a7b974a674907487b381b3b25390626152653264b1 box19941_25_gram420_run32_eq (box19941_25_gram420_run64_eq))

def box19941_25_gram420 : Tree 12 := .close 65 0xa19661b5a9b461b4a9749174a6b3b653653264b063b074ba63b860b36052b63250b197816381b031b690b6a764a7b974a674907487b381b3b25390626152653264b197816381b671b741b341403192b074baa3b7b6a7a674907487b34351b741403164b0612074bab6a7a1b4b974a6749062605254b143b150b1b671b051b741b031
private theorem box19941_25_gram420_checked : box19941_25_gram420.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram419_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram420_run (by decide +kernel)

private def box19941_25_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram419_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_25_gram421_run0 : Option (Grid 12) := box19941_25_gram421_run0Rows.map Grid.ofRows
private theorem box19941_25_gram421_run0_eq : (box19941_25_gram419_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_25_gram421_run0 := by decide +kernel

private theorem box19941_25_gram421_run : box19941_25_gram419_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_25_gram421_run0 :=
  box19941_25_gram421_run0_eq

def box19941_25_gram421 : Tree 12 := .close 1 0xb031
private theorem box19941_25_gram421_checked : box19941_25_gram421.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram419_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram421_run (by decide +kernel)

def box19941_25_gram419 : Tree 12 := .split 11 0x9081927190419174b253978191a4a97474baa1b487b3 1 11 (132607741500280) box19941_25_gram420 box19941_25_gram421
private theorem box19941_25_gram419_checked : box19941_25_gram419.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram415_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram419_run box19941_25_gram419_left_eq box19941_25_gram419_right_eq box19941_25_gram420_checked box19941_25_gram421_checked

def box19941_25_gram415 : Tree 12 := .split 10 0x6183b974a97481b3b34174ba43b1b051b341b731 4 11 (95180821442663) box19941_25_gram416 box19941_25_gram419
private theorem box19941_25_gram415_checked : box19941_25_gram415.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram414_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram415_run box19941_25_gram415_left_eq box19941_25_gram415_right_eq box19941_25_gram416_checked box19941_25_gram419_checked

private def box19941_25_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram414_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_25_gram422_run0 : Option (Grid 12) := box19941_25_gram422_run0Rows.map Grid.ofRows
private theorem box19941_25_gram422_run0_eq : (box19941_25_gram414_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_25_gram422_run0 := by decide +kernel

private theorem box19941_25_gram422_run : box19941_25_gram414_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_25_gram422_run0 :=
  box19941_25_gram422_run0_eq

def box19941_25_gram422 : Tree 12 := .close 1 0xb031
private theorem box19941_25_gram422_checked : box19941_25_gram422.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram414_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram422_run (by decide +kernel)

def box19941_25_gram414 : Tree 12 := .split 2 0xb251b153 1 11 (147352715860702) box19941_25_gram415 box19941_25_gram422
private theorem box19941_25_gram414_checked : box19941_25_gram414.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram408_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram414_run box19941_25_gram414_left_eq box19941_25_gram414_right_eq box19941_25_gram415_checked box19941_25_gram422_checked

def box19941_25_gram408 : Tree 12 := .split 0 0x0 4 11 (72498875745468) box19941_25_gram409 box19941_25_gram414
theorem box19941_25_gram408_checked : box19941_25_gram408.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram407_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram408_run box19941_25_gram408_left_eq box19941_25_gram408_right_eq box19941_25_gram409_checked box19941_25_gram414_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
