module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

/-! # Gram checks for row 19941 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_24_gram391_run : box19941_24_gram390_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram390_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram390_left

private def box19941_24_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram390_left 0 0 3 11 (-80196647494750) false).map Grid.toRows)
private def box19941_24_gram391_left : Option (Grid 12) := box19941_24_gram391_leftRows.map Grid.ofRows
private theorem box19941_24_gram391_left_eq : splitChild? row19941Orientation.signs box19941_24_gram390_left 0 0 3 11 (-80196647494750) false = box19941_24_gram391_left := by decide +kernel

private def box19941_24_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram390_left 0 0 3 11 (-80196647494750) true).map Grid.toRows)
private def box19941_24_gram391_right : Option (Grid 12) := box19941_24_gram391_rightRows.map Grid.ofRows
private theorem box19941_24_gram391_right_eq : splitChild? row19941Orientation.signs box19941_24_gram390_left 0 0 3 11 (-80196647494750) true = box19941_24_gram391_right := by decide +kernel

private theorem box19941_24_gram392_run : box19941_24_gram391_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram391_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram391_left

private def box19941_24_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram391_left 0 0 4 11 (72042579107136) false).map Grid.toRows)
private def box19941_24_gram392_left : Option (Grid 12) := box19941_24_gram392_leftRows.map Grid.ofRows
private theorem box19941_24_gram392_left_eq : splitChild? row19941Orientation.signs box19941_24_gram391_left 0 0 4 11 (72042579107136) false = box19941_24_gram392_left := by decide +kernel

private def box19941_24_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram391_left 0 0 4 11 (72042579107136) true).map Grid.toRows)
private def box19941_24_gram392_right : Option (Grid 12) := box19941_24_gram392_rightRows.map Grid.ofRows
private theorem box19941_24_gram392_right_eq : splitChild? row19941Orientation.signs box19941_24_gram391_left 0 0 4 11 (72042579107136) true = box19941_24_gram392_right := by decide +kernel

private def box19941_24_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram392_left.bind (run row19941Orientation.signs 2 0x423143b1))).map Grid.toRows)
private def box19941_24_gram393_run0 : Option (Grid 12) := box19941_24_gram393_run0Rows.map Grid.ofRows
private theorem box19941_24_gram393_run0_eq : (box19941_24_gram392_left.bind (run row19941Orientation.signs 2 0x423143b1)) = box19941_24_gram393_run0 := by decide +kernel

private theorem box19941_24_gram393_run : box19941_24_gram392_left.bind (run row19941Orientation.signs 2 0x423143b1) = box19941_24_gram393_run0 :=
  box19941_24_gram393_run0_eq

private def box19941_24_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram393_run0 0 0 1 11 (148922911699978) false).map Grid.toRows)
private def box19941_24_gram393_left : Option (Grid 12) := box19941_24_gram393_leftRows.map Grid.ofRows
private theorem box19941_24_gram393_left_eq : splitChild? row19941Orientation.signs box19941_24_gram393_run0 0 0 1 11 (148922911699978) false = box19941_24_gram393_left := by decide +kernel

private def box19941_24_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram393_run0 0 0 1 11 (148922911699978) true).map Grid.toRows)
private def box19941_24_gram393_right : Option (Grid 12) := box19941_24_gram393_rightRows.map Grid.ofRows
private theorem box19941_24_gram393_right_eq : splitChild? row19941Orientation.signs box19941_24_gram393_run0 0 0 1 11 (148922911699978) true = box19941_24_gram393_right := by decide +kernel

private def box19941_24_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram393_left.bind (run row19941Orientation.signs 5 0xa24343b1b251b051b731))).map Grid.toRows)
private def box19941_24_gram394_run0 : Option (Grid 12) := box19941_24_gram394_run0Rows.map Grid.ofRows
private theorem box19941_24_gram394_run0_eq : (box19941_24_gram393_left.bind (run row19941Orientation.signs 5 0xa24343b1b251b051b731)) = box19941_24_gram394_run0 := by decide +kernel

private theorem box19941_24_gram394_run : box19941_24_gram393_left.bind (run row19941Orientation.signs 5 0xa24343b1b251b051b731) = box19941_24_gram394_run0 :=
  box19941_24_gram394_run0_eq

private def box19941_24_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram394_run0 0 0 4 11 (49315370295797) false).map Grid.toRows)
private def box19941_24_gram394_left : Option (Grid 12) := box19941_24_gram394_leftRows.map Grid.ofRows
private theorem box19941_24_gram394_left_eq : splitChild? row19941Orientation.signs box19941_24_gram394_run0 0 0 4 11 (49315370295797) false = box19941_24_gram394_left := by decide +kernel

private def box19941_24_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram394_run0 0 0 4 11 (49315370295797) true).map Grid.toRows)
private def box19941_24_gram394_right : Option (Grid 12) := box19941_24_gram394_rightRows.map Grid.ofRows
private theorem box19941_24_gram394_right_eq : splitChild? row19941Orientation.signs box19941_24_gram394_run0 0 0 4 11 (49315370295797) true = box19941_24_gram394_right := by decide +kernel

private def box19941_24_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram394_left.bind (run row19941Orientation.signs 3 0xb031b3a443b1))).map Grid.toRows)
private def box19941_24_gram395_run0 : Option (Grid 12) := box19941_24_gram395_run0Rows.map Grid.ofRows
private theorem box19941_24_gram395_run0_eq : (box19941_24_gram394_left.bind (run row19941Orientation.signs 3 0xb031b3a443b1)) = box19941_24_gram395_run0 := by decide +kernel

private theorem box19941_24_gram395_run : box19941_24_gram394_left.bind (run row19941Orientation.signs 3 0xb031b3a443b1) = box19941_24_gram395_run0 :=
  box19941_24_gram395_run0_eq

def box19941_24_gram395 : Tree 12 := .close 3 0xb031b3a443b1
private theorem box19941_24_gram395_checked : box19941_24_gram395.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram394_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram395_run (by decide +kernel)

private def box19941_24_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram394_right.bind (run row19941Orientation.signs 32 0x32a632a5a365a5b3a263a653a2536532b34163b060b46052b6326381b620612043ba60b464b0b62060b450b4a5b381b3b25361536052b671b341b041403164b06320612043bab6a760b450b46052a632b671b341b041403164b06320612043bab6a750b4a653a25360526532b671b34140316520632043ba50b4a5b36052b341a341b0415041403143baa5b4a1b454b1b341))).map Grid.toRows)
private def box19941_24_gram396_run0 : Option (Grid 12) := box19941_24_gram396_run0Rows.map Grid.ofRows
private theorem box19941_24_gram396_run0_eq : (box19941_24_gram394_right.bind (run row19941Orientation.signs 32 0x32a632a5a365a5b3a263a653a2536532b34163b060b46052b6326381b620612043ba60b464b0b62060b450b4a5b381b3b25361536052b671b341b041403164b06320612043bab6a760b450b46052a632b671b341b041403164b06320612043bab6a750b4a653a25360526532b671b34140316520632043ba50b4a5b36052b341a341b0415041403143baa5b4a1b454b1b341)) = box19941_24_gram396_run0 := by decide +kernel

private def box19941_24_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram396_run0.bind (run row19941Orientation.signs 32 0x32a632a5a365a5b3a263a653a2536532b34163b060b46052b6326381b620612043ba60b464b0b62060b450b4a5b381b3b25361536052b671b341b041403164b06320612043bab6a760b450b46052a632b671))).map Grid.toRows)
private def box19941_24_gram396_run32 : Option (Grid 12) := box19941_24_gram396_run32Rows.map Grid.ofRows
private theorem box19941_24_gram396_run32_eq : (box19941_24_gram396_run0.bind (run row19941Orientation.signs 32 0x32a632a5a365a5b3a263a653a2536532b34163b060b46052b6326381b620612043ba60b464b0b62060b450b4a5b381b3b25361536052b671b341b041403164b06320612043bab6a760b450b46052a632b671)) = box19941_24_gram396_run32 := by decide +kernel

private def box19941_24_gram396_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram396_run32.bind (run row19941Orientation.signs 9 0x32a632a5a365a5b3a263a653a2536532b341))).map Grid.toRows)
private def box19941_24_gram396_run64 : Option (Grid 12) := box19941_24_gram396_run64Rows.map Grid.ofRows
private theorem box19941_24_gram396_run64_eq : (box19941_24_gram396_run32.bind (run row19941Orientation.signs 9 0x32a632a5a365a5b3a263a653a2536532b341)) = box19941_24_gram396_run64 := by decide +kernel

private theorem box19941_24_gram396_run : box19941_24_gram394_right.bind (run row19941Orientation.signs 73 0x32a632a5a365a5b3a263a653a2536532b34163b060b46052b6326381b620612043ba60b464b0b62060b450b4a5b381b3b25361536052b671b341b041403164b06320612043bab6a760b450b46052a632b671b341b041403164b06320612043bab6a750b4a653a25360526532b671b34140316520632043ba50b4a5b36052b341a341b0415041403143baa5b4a1b454b1b341) = box19941_24_gram396_run64 :=
  run_from_eq row19941Orientation.signs 32 41 0x32a632a5a365a5b3a263a653a2536532b34163b060b46052b6326381b620612043ba60b464b0b62060b450b4a5b381b3b25361536052b671b341b041403164b06320612043bab6a760b450b46052a632b671b341b041403164b06320612043bab6a750b4a653a25360526532b671b34140316520632043ba50b4a5b36052b341a341b0415041403143baa5b4a1b454b1b341 box19941_24_gram396_run0_eq (run_from_eq row19941Orientation.signs 32 9 0x32a632a5a365a5b3a263a653a2536532b34163b060b46052b6326381b620612043ba60b464b0b62060b450b4a5b381b3b25361536052b671b341b041403164b06320612043bab6a760b450b46052a632b671 box19941_24_gram396_run32_eq (box19941_24_gram396_run64_eq))

def box19941_24_gram396 : Tree 12 := .close 73 0x32a632a5a365a5b3a263a653a2536532b34163b060b46052b6326381b620612043ba60b464b0b62060b450b4a5b381b3b25361536052b671b341b041403164b06320612043bab6a760b450b46052a632b671b341b041403164b06320612043bab6a750b4a653a25360526532b671b34140316520632043ba50b4a5b36052b341a341b0415041403143baa5b4a1b454b1b341
private theorem box19941_24_gram396_checked : box19941_24_gram396.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram394_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram396_run (by decide +kernel)

def box19941_24_gram394 : Tree 12 := .split 5 0xa24343b1b251b051b731 4 11 (49315370295797) box19941_24_gram395 box19941_24_gram396
private theorem box19941_24_gram394_checked : box19941_24_gram394.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram393_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram394_run box19941_24_gram394_left_eq box19941_24_gram394_right_eq box19941_24_gram395_checked box19941_24_gram396_checked

private def box19941_24_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram393_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_24_gram397_run0 : Option (Grid 12) := box19941_24_gram397_run0Rows.map Grid.ofRows
private theorem box19941_24_gram397_run0_eq : (box19941_24_gram393_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_24_gram397_run0 := by decide +kernel

private theorem box19941_24_gram397_run : box19941_24_gram393_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_24_gram397_run0 :=
  box19941_24_gram397_run0_eq

def box19941_24_gram397 : Tree 12 := .close 1 0xb031
private theorem box19941_24_gram397_checked : box19941_24_gram397.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram393_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram397_run (by decide +kernel)

def box19941_24_gram393 : Tree 12 := .split 2 0x423143b1 1 11 (148922911699978) box19941_24_gram394 box19941_24_gram397
private theorem box19941_24_gram393_checked : box19941_24_gram393.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram392_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram393_run box19941_24_gram393_left_eq box19941_24_gram393_right_eq box19941_24_gram394_checked box19941_24_gram397_checked

private def box19941_24_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram392_right.bind (run row19941Orientation.signs 8 0xa2b5b253b341435154b1b251b153b341))).map Grid.toRows)
private def box19941_24_gram398_run0 : Option (Grid 12) := box19941_24_gram398_run0Rows.map Grid.ofRows
private theorem box19941_24_gram398_run0_eq : (box19941_24_gram392_right.bind (run row19941Orientation.signs 8 0xa2b5b253b341435154b1b251b153b341)) = box19941_24_gram398_run0 := by decide +kernel

private theorem box19941_24_gram398_run : box19941_24_gram392_right.bind (run row19941Orientation.signs 8 0xa2b5b253b341435154b1b251b153b341) = box19941_24_gram398_run0 :=
  box19941_24_gram398_run0_eq

private def box19941_24_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram398_run0 0 0 1 11 (147263229373363) false).map Grid.toRows)
private def box19941_24_gram398_left : Option (Grid 12) := box19941_24_gram398_leftRows.map Grid.ofRows
private theorem box19941_24_gram398_left_eq : splitChild? row19941Orientation.signs box19941_24_gram398_run0 0 0 1 11 (147263229373363) false = box19941_24_gram398_left := by decide +kernel

private def box19941_24_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram398_run0 0 0 1 11 (147263229373363) true).map Grid.toRows)
private def box19941_24_gram398_right : Option (Grid 12) := box19941_24_gram398_rightRows.map Grid.ofRows
private theorem box19941_24_gram398_right_eq : splitChild? row19941Orientation.signs box19941_24_gram398_run0 0 0 1 11 (147263229373363) true = box19941_24_gram398_right := by decide +kernel

private def box19941_24_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram398_left.bind (run row19941Orientation.signs 6 0x7081b341435181b354b1b731))).map Grid.toRows)
private def box19941_24_gram399_run0 : Option (Grid 12) := box19941_24_gram399_run0Rows.map Grid.ofRows
private theorem box19941_24_gram399_run0_eq : (box19941_24_gram398_left.bind (run row19941Orientation.signs 6 0x7081b341435181b354b1b731)) = box19941_24_gram399_run0 := by decide +kernel

private theorem box19941_24_gram399_run : box19941_24_gram398_left.bind (run row19941Orientation.signs 6 0x7081b341435181b354b1b731) = box19941_24_gram399_run0 :=
  box19941_24_gram399_run0_eq

private def box19941_24_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram399_run0 0 0 4 11 (94769787918475) false).map Grid.toRows)
private def box19941_24_gram399_left : Option (Grid 12) := box19941_24_gram399_leftRows.map Grid.ofRows
private theorem box19941_24_gram399_left_eq : splitChild? row19941Orientation.signs box19941_24_gram399_run0 0 0 4 11 (94769787918475) false = box19941_24_gram399_left := by decide +kernel

private def box19941_24_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram399_run0 0 0 4 11 (94769787918475) true).map Grid.toRows)
private def box19941_24_gram399_right : Option (Grid 12) := box19941_24_gram399_rightRows.map Grid.ofRows
private theorem box19941_24_gram399_right_eq : splitChild? row19941Orientation.signs box19941_24_gram399_run0 0 0 4 11 (94769787918475) true = box19941_24_gram399_right := by decide +kernel

private def box19941_24_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram399_left.bind (run row19941Orientation.signs 32 0xb6a7a6536152653263816183615265326381a5b381b3615265326381b34143ba615265326381615265326381618361526532638161526532638181b36152653263816152653263816571b341612043ba81b361836052b341a3415041403143ba81b34351b34143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_24_gram400_run0 : Option (Grid 12) := box19941_24_gram400_run0Rows.map Grid.ofRows
private theorem box19941_24_gram400_run0_eq : (box19941_24_gram399_left.bind (run row19941Orientation.signs 32 0xb6a7a6536152653263816183615265326381a5b381b3615265326381b34143ba615265326381615265326381618361526532638161526532638181b36152653263816152653263816571b341612043ba81b361836052b341a3415041403143ba81b34351b34143baa5b4a1b454b1)) = box19941_24_gram400_run0 := by decide +kernel

private def box19941_24_gram400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram400_run0.bind (run row19941Orientation.signs 23 0xb6a7a6536152653263816183615265326381a5b381b3615265326381b34143ba6152653263816152653263816183))).map Grid.toRows)
private def box19941_24_gram400_run32 : Option (Grid 12) := box19941_24_gram400_run32Rows.map Grid.ofRows
private theorem box19941_24_gram400_run32_eq : (box19941_24_gram400_run0.bind (run row19941Orientation.signs 23 0xb6a7a6536152653263816183615265326381a5b381b3615265326381b34143ba6152653263816152653263816183)) = box19941_24_gram400_run32 := by decide +kernel

private theorem box19941_24_gram400_run : box19941_24_gram399_left.bind (run row19941Orientation.signs 55 0xb6a7a6536152653263816183615265326381a5b381b3615265326381b34143ba615265326381615265326381618361526532638161526532638181b36152653263816152653263816571b341612043ba81b361836052b341a3415041403143ba81b34351b34143baa5b4a1b454b1) = box19941_24_gram400_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0xb6a7a6536152653263816183615265326381a5b381b3615265326381b34143ba615265326381615265326381618361526532638161526532638181b36152653263816152653263816571b341612043ba81b361836052b341a3415041403143ba81b34351b34143baa5b4a1b454b1 box19941_24_gram400_run0_eq (box19941_24_gram400_run32_eq)

private def box19941_24_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram400_run32 0 0 1 11 (132380113051589) false).map Grid.toRows)
private def box19941_24_gram400_left : Option (Grid 12) := box19941_24_gram400_leftRows.map Grid.ofRows
private theorem box19941_24_gram400_left_eq : splitChild? row19941Orientation.signs box19941_24_gram400_run32 0 0 1 11 (132380113051589) false = box19941_24_gram400_left := by decide +kernel

private def box19941_24_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram400_run32 0 0 1 11 (132380113051589) true).map Grid.toRows)
private def box19941_24_gram400_right : Option (Grid 12) := box19941_24_gram400_rightRows.map Grid.ofRows
private theorem box19941_24_gram400_right_eq : splitChild? row19941Orientation.signs box19941_24_gram400_run32 0 0 1 11 (132380113051589) true = box19941_24_gram400_right := by decide +kernel

private def box19941_24_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram400_left.bind (run row19941Orientation.signs 30 0xa073a043a362a632a34163b0a27660b46052b6326381b6714351b3415041b031403143baa2b372b381b361b3b2536152653254b16381b051b341b731))).map Grid.toRows)
private def box19941_24_gram401_run0 : Option (Grid 12) := box19941_24_gram401_run0Rows.map Grid.ofRows
private theorem box19941_24_gram401_run0_eq : (box19941_24_gram400_left.bind (run row19941Orientation.signs 30 0xa073a043a362a632a34163b0a27660b46052b6326381b6714351b3415041b031403143baa2b372b381b361b3b2536152653254b16381b051b341b731)) = box19941_24_gram401_run0 := by decide +kernel

private theorem box19941_24_gram401_run : box19941_24_gram400_left.bind (run row19941Orientation.signs 30 0xa073a043a362a632a34163b0a27660b46052b6326381b6714351b3415041b031403143baa2b372b381b361b3b2536152653254b16381b051b341b731) = box19941_24_gram401_run0 :=
  box19941_24_gram401_run0_eq

def box19941_24_gram401 : Tree 12 := .close 30 0xa073a043a362a632a34163b0a27660b46052b6326381b6714351b3415041b031403143baa2b372b381b361b3b2536152653254b16381b051b341b731
private theorem box19941_24_gram401_checked : box19941_24_gram401.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram400_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram401_run (by decide +kernel)

private def box19941_24_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram400_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_24_gram402_run0 : Option (Grid 12) := box19941_24_gram402_run0Rows.map Grid.ofRows
private theorem box19941_24_gram402_run0_eq : (box19941_24_gram400_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_24_gram402_run0 := by decide +kernel

private theorem box19941_24_gram402_run : box19941_24_gram400_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_24_gram402_run0 :=
  box19941_24_gram402_run0_eq

def box19941_24_gram402 : Tree 12 := .close 1 0xb031
private theorem box19941_24_gram402_checked : box19941_24_gram402.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram400_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram402_run (by decide +kernel)

def box19941_24_gram400 : Tree 12 := .split 55 0xb6a7a6536152653263816183615265326381a5b381b3615265326381b34143ba615265326381615265326381618361526532638161526532638181b36152653263816152653263816571b341612043ba81b361836052b341a3415041403143ba81b34351b34143baa5b4a1b454b1 1 11 (132380113051589) box19941_24_gram401 box19941_24_gram402
private theorem box19941_24_gram400_checked : box19941_24_gram400.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram399_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram400_run box19941_24_gram400_left_eq box19941_24_gram400_right_eq box19941_24_gram401_checked box19941_24_gram402_checked

private def box19941_24_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram399_right.bind (run row19941Orientation.signs 13 0x908192719041917491a4a974978174baa1b487b381b3b253b341))).map Grid.toRows)
private def box19941_24_gram403_run0 : Option (Grid 12) := box19941_24_gram403_run0Rows.map Grid.ofRows
private theorem box19941_24_gram403_run0_eq : (box19941_24_gram399_right.bind (run row19941Orientation.signs 13 0x908192719041917491a4a974978174baa1b487b381b3b253b341)) = box19941_24_gram403_run0 := by decide +kernel

private theorem box19941_24_gram403_run : box19941_24_gram399_right.bind (run row19941Orientation.signs 13 0x908192719041917491a4a974978174baa1b487b381b3b253b341) = box19941_24_gram403_run0 :=
  box19941_24_gram403_run0_eq

private def box19941_24_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram403_run0 0 0 1 11 (132380113051589) false).map Grid.toRows)
private def box19941_24_gram403_left : Option (Grid 12) := box19941_24_gram403_leftRows.map Grid.ofRows
private theorem box19941_24_gram403_left_eq : splitChild? row19941Orientation.signs box19941_24_gram403_run0 0 0 1 11 (132380113051589) false = box19941_24_gram403_left := by decide +kernel

private def box19941_24_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram403_run0 0 0 1 11 (132380113051589) true).map Grid.toRows)
private def box19941_24_gram403_right : Option (Grid 12) := box19941_24_gram403_rightRows.map Grid.ofRows
private theorem box19941_24_gram403_right_eq : splitChild? row19941Orientation.signs box19941_24_gram403_run0 0 0 1 11 (132380113051589) true = box19941_24_gram403_right := by decide +kernel

private def box19941_24_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram403_left.bind (run row19941Orientation.signs 32 0xa19661b5a9b461b49174a6b3b632653263b063b8a3b7b6a764a7a67460b36052b63250b1b741b03164b0b69074ba63b8b6a7b974a974a6749074b25390629781b671b741b341403164b092b074bab6a7b974a674907487b364b19781b6714351b7414031612074bab6a7a6749062605254b143b150b1b051b741b031))).map Grid.toRows)
private def box19941_24_gram404_run0 : Option (Grid 12) := box19941_24_gram404_run0Rows.map Grid.ofRows
private theorem box19941_24_gram404_run0_eq : (box19941_24_gram403_left.bind (run row19941Orientation.signs 32 0xa19661b5a9b461b49174a6b3b632653263b063b8a3b7b6a764a7a67460b36052b63250b1b741b03164b0b69074ba63b8b6a7b974a974a6749074b25390629781b671b741b341403164b092b074bab6a7b974a674907487b364b19781b6714351b7414031612074bab6a7a6749062605254b143b150b1b051b741b031)) = box19941_24_gram404_run0 := by decide +kernel

private def box19941_24_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram404_run0.bind (run row19941Orientation.signs 30 0xa19661b5a9b461b49174a6b3b632653263b063b8a3b7b6a764a7a67460b36052b63250b1b741b03164b0b69074ba63b8b6a7b974a974a6749074b253))).map Grid.toRows)
private def box19941_24_gram404_run32 : Option (Grid 12) := box19941_24_gram404_run32Rows.map Grid.ofRows
private theorem box19941_24_gram404_run32_eq : (box19941_24_gram404_run0.bind (run row19941Orientation.signs 30 0xa19661b5a9b461b49174a6b3b632653263b063b8a3b7b6a764a7a67460b36052b63250b1b741b03164b0b69074ba63b8b6a7b974a974a6749074b253)) = box19941_24_gram404_run32 := by decide +kernel

private theorem box19941_24_gram404_run : box19941_24_gram403_left.bind (run row19941Orientation.signs 62 0xa19661b5a9b461b49174a6b3b632653263b063b8a3b7b6a764a7a67460b36052b63250b1b741b03164b0b69074ba63b8b6a7b974a974a6749074b25390629781b671b741b341403164b092b074bab6a7b974a674907487b364b19781b6714351b7414031612074bab6a7a6749062605254b143b150b1b051b741b031) = box19941_24_gram404_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0xa19661b5a9b461b49174a6b3b632653263b063b8a3b7b6a764a7a67460b36052b63250b1b741b03164b0b69074ba63b8b6a7b974a974a6749074b25390629781b671b741b341403164b092b074bab6a7b974a674907487b364b19781b6714351b7414031612074bab6a7a6749062605254b143b150b1b051b741b031 box19941_24_gram404_run0_eq (box19941_24_gram404_run32_eq)

def box19941_24_gram404 : Tree 12 := .close 62 0xa19661b5a9b461b49174a6b3b632653263b063b8a3b7b6a764a7a67460b36052b63250b1b741b03164b0b69074ba63b8b6a7b974a974a6749074b25390629781b671b741b341403164b092b074bab6a7b974a674907487b364b19781b6714351b7414031612074bab6a7a6749062605254b143b150b1b051b741b031
private theorem box19941_24_gram404_checked : box19941_24_gram404.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram403_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram404_run (by decide +kernel)

private def box19941_24_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram403_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_24_gram405_run0 : Option (Grid 12) := box19941_24_gram405_run0Rows.map Grid.ofRows
private theorem box19941_24_gram405_run0_eq : (box19941_24_gram403_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_24_gram405_run0 := by decide +kernel

private theorem box19941_24_gram405_run : box19941_24_gram403_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_24_gram405_run0 :=
  box19941_24_gram405_run0_eq

def box19941_24_gram405 : Tree 12 := .close 1 0xb031
private theorem box19941_24_gram405_checked : box19941_24_gram405.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram403_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram405_run (by decide +kernel)

def box19941_24_gram403 : Tree 12 := .split 13 0x908192719041917491a4a974978174baa1b487b381b3b253b341 1 11 (132380113051589) box19941_24_gram404 box19941_24_gram405
private theorem box19941_24_gram403_checked : box19941_24_gram403.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram399_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram403_run box19941_24_gram403_left_eq box19941_24_gram403_right_eq box19941_24_gram404_checked box19941_24_gram405_checked

def box19941_24_gram399 : Tree 12 := .split 6 0x7081b341435181b354b1b731 4 11 (94769787918475) box19941_24_gram400 box19941_24_gram403
private theorem box19941_24_gram399_checked : box19941_24_gram399.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram398_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram399_run box19941_24_gram399_left_eq box19941_24_gram399_right_eq box19941_24_gram400_checked box19941_24_gram403_checked

private def box19941_24_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram398_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_24_gram406_run0 : Option (Grid 12) := box19941_24_gram406_run0Rows.map Grid.ofRows
private theorem box19941_24_gram406_run0_eq : (box19941_24_gram398_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_24_gram406_run0 := by decide +kernel

private theorem box19941_24_gram406_run : box19941_24_gram398_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_24_gram406_run0 :=
  box19941_24_gram406_run0_eq

def box19941_24_gram406 : Tree 12 := .close 1 0xb031
private theorem box19941_24_gram406_checked : box19941_24_gram406.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram398_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram406_run (by decide +kernel)

def box19941_24_gram398 : Tree 12 := .split 8 0xa2b5b253b341435154b1b251b153b341 1 11 (147263229373363) box19941_24_gram399 box19941_24_gram406
private theorem box19941_24_gram398_checked : box19941_24_gram398.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram392_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram398_run box19941_24_gram398_left_eq box19941_24_gram398_right_eq box19941_24_gram399_checked box19941_24_gram406_checked

def box19941_24_gram392 : Tree 12 := .split 0 0x0 4 11 (72042579107136) box19941_24_gram393 box19941_24_gram398
private theorem box19941_24_gram392_checked : box19941_24_gram392.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram391_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram392_run box19941_24_gram392_left_eq box19941_24_gram392_right_eq box19941_24_gram393_checked box19941_24_gram398_checked

private def box19941_24_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram391_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_24_gram407_run0 : Option (Grid 12) := box19941_24_gram407_run0Rows.map Grid.ofRows
private theorem box19941_24_gram407_run0_eq : (box19941_24_gram391_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_24_gram407_run0 := by decide +kernel

private theorem box19941_24_gram407_run : box19941_24_gram391_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_24_gram407_run0 :=
  box19941_24_gram407_run0_eq

private def box19941_24_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram407_run0 0 0 1 11 (162951414352494) false).map Grid.toRows)
private def box19941_24_gram407_left : Option (Grid 12) := box19941_24_gram407_leftRows.map Grid.ofRows
private theorem box19941_24_gram407_left_eq : splitChild? row19941Orientation.signs box19941_24_gram407_run0 0 0 1 11 (162951414352494) false = box19941_24_gram407_left := by decide +kernel

private def box19941_24_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram407_run0 0 0 1 11 (162951414352494) true).map Grid.toRows)
private def box19941_24_gram407_right : Option (Grid 12) := box19941_24_gram407_rightRows.map Grid.ofRows
private theorem box19941_24_gram407_right_eq : splitChild? row19941Orientation.signs box19941_24_gram407_run0 0 0 1 11 (162951414352494) true = box19941_24_gram407_right := by decide +kernel

private def box19941_24_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram407_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_24_gram408_run0 : Option (Grid 12) := box19941_24_gram408_run0Rows.map Grid.ofRows
private theorem box19941_24_gram408_run0_eq : (box19941_24_gram407_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_24_gram408_run0 := by decide +kernel

private theorem box19941_24_gram408_run : box19941_24_gram407_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_24_gram408_run0 :=
  box19941_24_gram408_run0_eq

private def box19941_24_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram408_run0 0 0 4 11 (72042579107136) false).map Grid.toRows)
private def box19941_24_gram408_left : Option (Grid 12) := box19941_24_gram408_leftRows.map Grid.ofRows
private theorem box19941_24_gram408_left_eq : splitChild? row19941Orientation.signs box19941_24_gram408_run0 0 0 4 11 (72042579107136) false = box19941_24_gram408_left := by decide +kernel

private def box19941_24_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram408_run0 0 0 4 11 (72042579107136) true).map Grid.toRows)
private def box19941_24_gram408_right : Option (Grid 12) := box19941_24_gram408_rightRows.map Grid.ofRows
private theorem box19941_24_gram408_right_eq : splitChild? row19941Orientation.signs box19941_24_gram408_run0 0 0 4 11 (72042579107136) true = box19941_24_gram408_right := by decide +kernel

private def box19941_24_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram408_left.bind (run row19941Orientation.signs 32 0x105353625341504140316320321054ba43ba65a7b4a5b354a5b3a653215360526532a35143515341504140316520632075ba54ba43bab4a5b754b354a5b3b7a36052a5327541a341743143b550b4b35454b3a2b3a243a341b041a5314231403143ba43b5a1b454b1))).map Grid.toRows)
private def box19941_24_gram409_run0 : Option (Grid 12) := box19941_24_gram409_run0Rows.map Grid.ofRows
private theorem box19941_24_gram409_run0_eq : (box19941_24_gram408_left.bind (run row19941Orientation.signs 32 0x105353625341504140316320321054ba43ba65a7b4a5b354a5b3a653215360526532a35143515341504140316520632075ba54ba43bab4a5b754b354a5b3b7a36052a5327541a341743143b550b4b35454b3a2b3a243a341b041a5314231403143ba43b5a1b454b1)) = box19941_24_gram409_run0 := by decide +kernel

private def box19941_24_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram409_run0.bind (run row19941Orientation.signs 20 0x105353625341504140316320321054ba43ba65a7b4a5b354a5b3a653215360526532a35143515341))).map Grid.toRows)
private def box19941_24_gram409_run32 : Option (Grid 12) := box19941_24_gram409_run32Rows.map Grid.ofRows
private theorem box19941_24_gram409_run32_eq : (box19941_24_gram409_run0.bind (run row19941Orientation.signs 20 0x105353625341504140316320321054ba43ba65a7b4a5b354a5b3a653215360526532a35143515341)) = box19941_24_gram409_run32 := by decide +kernel

private theorem box19941_24_gram409_run : box19941_24_gram408_left.bind (run row19941Orientation.signs 52 0x105353625341504140316320321054ba43ba65a7b4a5b354a5b3a653215360526532a35143515341504140316520632075ba54ba43bab4a5b754b354a5b3b7a36052a5327541a341743143b550b4b35454b3a2b3a243a341b041a5314231403143ba43b5a1b454b1) = box19941_24_gram409_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x105353625341504140316320321054ba43ba65a7b4a5b354a5b3a653215360526532a35143515341504140316520632075ba54ba43bab4a5b754b354a5b3b7a36052a5327541a341743143b550b4b35454b3a2b3a243a341b041a5314231403143ba43b5a1b454b1 box19941_24_gram409_run0_eq (box19941_24_gram409_run32_eq)

def box19941_24_gram409 : Tree 12 := .close 52 0x105353625341504140316320321054ba43ba65a7b4a5b354a5b3a653215360526532a35143515341504140316520632075ba54ba43bab4a5b754b354a5b3b7a36052a5327541a341743143b550b4b35454b3a2b3a243a341b041a5314231403143ba43b5a1b454b1
private theorem box19941_24_gram409_checked : box19941_24_gram409.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram408_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram409_run (by decide +kernel)

private def box19941_24_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram408_right.bind (run row19941Orientation.signs 2 0xa2b554b1))).map Grid.toRows)
private def box19941_24_gram410_run0 : Option (Grid 12) := box19941_24_gram410_run0Rows.map Grid.ofRows
private theorem box19941_24_gram410_run0_eq : (box19941_24_gram408_right.bind (run row19941Orientation.signs 2 0xa2b554b1)) = box19941_24_gram410_run0 := by decide +kernel

private theorem box19941_24_gram410_run : box19941_24_gram408_right.bind (run row19941Orientation.signs 2 0xa2b554b1) = box19941_24_gram410_run0 :=
  box19941_24_gram410_run0_eq

private def box19941_24_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram410_run0 0 0 3 11 (-53392404489604) false).map Grid.toRows)
private def box19941_24_gram410_left : Option (Grid 12) := box19941_24_gram410_leftRows.map Grid.ofRows
private theorem box19941_24_gram410_left_eq : splitChild? row19941Orientation.signs box19941_24_gram410_run0 0 0 3 11 (-53392404489604) false = box19941_24_gram410_left := by decide +kernel

private def box19941_24_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram410_run0 0 0 3 11 (-53392404489604) true).map Grid.toRows)
private def box19941_24_gram410_right : Option (Grid 12) := box19941_24_gram410_rightRows.map Grid.ofRows
private theorem box19941_24_gram410_right_eq : splitChild? row19941Orientation.signs box19941_24_gram410_run0 0 0 3 11 (-53392404489604) true = box19941_24_gram410_right := by decide +kernel

private def box19941_24_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram410_left.bind (run row19941Orientation.signs 1 0x81b3))).map Grid.toRows)
private def box19941_24_gram411_run0 : Option (Grid 12) := box19941_24_gram411_run0Rows.map Grid.ofRows
private theorem box19941_24_gram411_run0_eq : (box19941_24_gram410_left.bind (run row19941Orientation.signs 1 0x81b3)) = box19941_24_gram411_run0 := by decide +kernel

private theorem box19941_24_gram411_run : box19941_24_gram410_left.bind (run row19941Orientation.signs 1 0x81b3) = box19941_24_gram411_run0 :=
  box19941_24_gram411_run0_eq

private def box19941_24_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram411_run0 0 0 1 11 (140224205541154) false).map Grid.toRows)
private def box19941_24_gram411_left : Option (Grid 12) := box19941_24_gram411_leftRows.map Grid.ofRows
private theorem box19941_24_gram411_left_eq : splitChild? row19941Orientation.signs box19941_24_gram411_run0 0 0 1 11 (140224205541154) false = box19941_24_gram411_left := by decide +kernel

private def box19941_24_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram411_run0 0 0 1 11 (140224205541154) true).map Grid.toRows)
private def box19941_24_gram411_right : Option (Grid 12) := box19941_24_gram411_rightRows.map Grid.ofRows
private theorem box19941_24_gram411_right_eq : splitChild? row19941Orientation.signs box19941_24_gram411_run0 0 0 1 11 (140224205541154) true = box19941_24_gram411_right := by decide +kernel

private def box19941_24_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram411_left.bind (run row19941Orientation.signs 5 0x70817541a5b4b051b731))).map Grid.toRows)
private def box19941_24_gram412_run0 : Option (Grid 12) := box19941_24_gram412_run0Rows.map Grid.ofRows
private theorem box19941_24_gram412_run0_eq : (box19941_24_gram411_left.bind (run row19941Orientation.signs 5 0x70817541a5b4b051b731)) = box19941_24_gram412_run0 := by decide +kernel

private theorem box19941_24_gram412_run : box19941_24_gram411_left.bind (run row19941Orientation.signs 5 0x70817541a5b4b051b731) = box19941_24_gram412_run0 :=
  box19941_24_gram412_run0_eq

private def box19941_24_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram412_run0 0 0 4 11 (94769787918475) false).map Grid.toRows)
private def box19941_24_gram412_left : Option (Grid 12) := box19941_24_gram412_leftRows.map Grid.ofRows
private theorem box19941_24_gram412_left_eq : splitChild? row19941Orientation.signs box19941_24_gram412_run0 0 0 4 11 (94769787918475) false = box19941_24_gram412_left := by decide +kernel

private def box19941_24_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram412_run0 0 0 4 11 (94769787918475) true).map Grid.toRows)
private def box19941_24_gram412_right : Option (Grid 12) := box19941_24_gram412_rightRows.map Grid.ofRows
private theorem box19941_24_gram412_right_eq : splitChild? row19941Orientation.signs box19941_24_gram412_run0 0 0 4 11 (94769787918475) true = box19941_24_gram412_right := by decide +kernel

private def box19941_24_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram412_left.bind (run row19941Orientation.signs 32 0xa653a35174ba70b4a5b36532a351b730632074ba70b4a5b3605265326571b04150414031b7306320612074ba60524351a341b0415041403143b0b73043baa1b454b1))).map Grid.toRows)
private def box19941_24_gram413_run0 : Option (Grid 12) := box19941_24_gram413_run0Rows.map Grid.ofRows
private theorem box19941_24_gram413_run0_eq : (box19941_24_gram412_left.bind (run row19941Orientation.signs 32 0xa653a35174ba70b4a5b36532a351b730632074ba70b4a5b3605265326571b04150414031b7306320612074ba60524351a341b0415041403143b0b73043baa1b454b1)) = box19941_24_gram413_run0 := by decide +kernel

private def box19941_24_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram413_run0.bind (run row19941Orientation.signs 1 0xa653))).map Grid.toRows)
private def box19941_24_gram413_run32 : Option (Grid 12) := box19941_24_gram413_run32Rows.map Grid.ofRows
private theorem box19941_24_gram413_run32_eq : (box19941_24_gram413_run0.bind (run row19941Orientation.signs 1 0xa653)) = box19941_24_gram413_run32 := by decide +kernel

private theorem box19941_24_gram413_run : box19941_24_gram412_left.bind (run row19941Orientation.signs 33 0xa653a35174ba70b4a5b36532a351b730632074ba70b4a5b3605265326571b04150414031b7306320612074ba60524351a341b0415041403143b0b73043baa1b454b1) = box19941_24_gram413_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0xa653a35174ba70b4a5b36532a351b730632074ba70b4a5b3605265326571b04150414031b7306320612074ba60524351a341b0415041403143b0b73043baa1b454b1 box19941_24_gram413_run0_eq (box19941_24_gram413_run32_eq)

private def box19941_24_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram413_run32 0 0 3 11 (-66794525992177) false).map Grid.toRows)
private def box19941_24_gram413_left : Option (Grid 12) := box19941_24_gram413_leftRows.map Grid.ofRows
private theorem box19941_24_gram413_left_eq : splitChild? row19941Orientation.signs box19941_24_gram413_run32 0 0 3 11 (-66794525992177) false = box19941_24_gram413_left := by decide +kernel

private def box19941_24_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram413_run32 0 0 3 11 (-66794525992177) true).map Grid.toRows)
private def box19941_24_gram413_right : Option (Grid 12) := box19941_24_gram413_rightRows.map Grid.ofRows
private theorem box19941_24_gram413_right_eq : splitChild? row19941Orientation.signs box19941_24_gram413_run32 0 0 3 11 (-66794525992177) true = box19941_24_gram413_right := by decide +kernel

private def box19941_24_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram413_left.bind (run row19941Orientation.signs 15 0x536263526320321065a775b4a5b321535362605274ba65a775b4a5b3b730))).map Grid.toRows)
private def box19941_24_gram414_run0 : Option (Grid 12) := box19941_24_gram414_run0Rows.map Grid.ofRows
private theorem box19941_24_gram414_run0_eq : (box19941_24_gram413_left.bind (run row19941Orientation.signs 15 0x536263526320321065a775b4a5b321535362605274ba65a775b4a5b3b730)) = box19941_24_gram414_run0 := by decide +kernel

private theorem box19941_24_gram414_run : box19941_24_gram413_left.bind (run row19941Orientation.signs 15 0x536263526320321065a775b4a5b321535362605274ba65a775b4a5b3b730) = box19941_24_gram414_run0 :=
  box19941_24_gram414_run0_eq

def box19941_24_gram414 : Tree 12 := .close 15 0x536263526320321065a775b4a5b321535362605274ba65a775b4a5b3b730
private theorem box19941_24_gram414_checked : box19941_24_gram414.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram413_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram414_run (by decide +kernel)

private def box19941_24_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram413_right.bind (run row19941Orientation.signs 10 0x306263526052321065a721b575b4a5b3b7a3b253))).map Grid.toRows)
private def box19941_24_gram415_run0 : Option (Grid 12) := box19941_24_gram415_run0Rows.map Grid.ofRows
private theorem box19941_24_gram415_run0_eq : (box19941_24_gram413_right.bind (run row19941Orientation.signs 10 0x306263526052321065a721b575b4a5b3b7a3b253)) = box19941_24_gram415_run0 := by decide +kernel

private theorem box19941_24_gram415_run : box19941_24_gram413_right.bind (run row19941Orientation.signs 10 0x306263526052321065a721b575b4a5b3b7a3b253) = box19941_24_gram415_run0 :=
  box19941_24_gram415_run0_eq

def box19941_24_gram415 : Tree 12 := .close 10 0x306263526052321065a721b575b4a5b3b7a3b253
private theorem box19941_24_gram415_checked : box19941_24_gram415.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram413_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram415_run (by decide +kernel)

def box19941_24_gram413 : Tree 12 := .split 33 0xa653a35174ba70b4a5b36532a351b730632074ba70b4a5b3605265326571b04150414031b7306320612074ba60524351a341b0415041403143b0b73043baa1b454b1 3 11 (-66794525992177) box19941_24_gram414 box19941_24_gram415
private theorem box19941_24_gram413_checked : box19941_24_gram413.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram412_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram413_run box19941_24_gram413_left_eq box19941_24_gram413_right_eq box19941_24_gram414_checked box19941_24_gram415_checked

private def box19941_24_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram412_right.bind (run row19941Orientation.signs 32 0x74ba917487b39783906292b19081b741904174ba93b870b4b97491749783b74174ba93b891a4b974a974a35487b3b74174bab741403174ba4351b74174baa1b454b1b730))).map Grid.toRows)
private def box19941_24_gram416_run0 : Option (Grid 12) := box19941_24_gram416_run0Rows.map Grid.ofRows
private theorem box19941_24_gram416_run0_eq : (box19941_24_gram412_right.bind (run row19941Orientation.signs 32 0x74ba917487b39783906292b19081b741904174ba93b870b4b97491749783b74174ba93b891a4b974a974a35487b3b74174bab741403174ba4351b74174baa1b454b1b730)) = box19941_24_gram416_run0 := by decide +kernel

private def box19941_24_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram416_run0.bind (run row19941Orientation.signs 2 0x74ba9174))).map Grid.toRows)
private def box19941_24_gram416_run32 : Option (Grid 12) := box19941_24_gram416_run32Rows.map Grid.ofRows
private theorem box19941_24_gram416_run32_eq : (box19941_24_gram416_run0.bind (run row19941Orientation.signs 2 0x74ba9174)) = box19941_24_gram416_run32 := by decide +kernel

private theorem box19941_24_gram416_run : box19941_24_gram412_right.bind (run row19941Orientation.signs 34 0x74ba917487b39783906292b19081b741904174ba93b870b4b97491749783b74174ba93b891a4b974a974a35487b3b74174bab741403174ba4351b74174baa1b454b1b730) = box19941_24_gram416_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x74ba917487b39783906292b19081b741904174ba93b870b4b97491749783b74174ba93b891a4b974a974a35487b3b74174bab741403174ba4351b74174baa1b454b1b730 box19941_24_gram416_run0_eq (box19941_24_gram416_run32_eq)

private def box19941_24_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram416_run32 0 0 3 11 (-66794525992177) false).map Grid.toRows)
private def box19941_24_gram416_left : Option (Grid 12) := box19941_24_gram416_leftRows.map Grid.ofRows
private theorem box19941_24_gram416_left_eq : splitChild? row19941Orientation.signs box19941_24_gram416_run32 0 0 3 11 (-66794525992177) false = box19941_24_gram416_left := by decide +kernel

private def box19941_24_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram416_run32 0 0 3 11 (-66794525992177) true).map Grid.toRows)
private def box19941_24_gram416_right : Option (Grid 12) := box19941_24_gram416_rightRows.map Grid.ofRows
private theorem box19941_24_gram416_right_eq : splitChild? row19941Orientation.signs box19941_24_gram416_run32 0 0 3 11 (-66794525992177) true = box19941_24_gram416_right := by decide +kernel

private def box19941_24_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram416_left.bind (run row19941Orientation.signs 32 0x74ba93b886a7a375b974a6749174a8b387b3a5b39783b74184b074bab74174ba93b8a37575b4b97487b3a5b3b74174bab74174bab74174ba42b1b741403174ba43ba72b381b370b3b253b741))).map Grid.toRows)
private def box19941_24_gram417_run0 : Option (Grid 12) := box19941_24_gram417_run0Rows.map Grid.ofRows
private theorem box19941_24_gram417_run0_eq : (box19941_24_gram416_left.bind (run row19941Orientation.signs 32 0x74ba93b886a7a375b974a6749174a8b387b3a5b39783b74184b074bab74174ba93b8a37575b4b97487b3a5b3b74174bab74174bab74174ba42b1b741403174ba43ba72b381b370b3b253b741)) = box19941_24_gram417_run0 := by decide +kernel

private def box19941_24_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram417_run0.bind (run row19941Orientation.signs 6 0x74ba93b886a7a375b974a674))).map Grid.toRows)
private def box19941_24_gram417_run32 : Option (Grid 12) := box19941_24_gram417_run32Rows.map Grid.ofRows
private theorem box19941_24_gram417_run32_eq : (box19941_24_gram417_run0.bind (run row19941Orientation.signs 6 0x74ba93b886a7a375b974a674)) = box19941_24_gram417_run32 := by decide +kernel

private theorem box19941_24_gram417_run : box19941_24_gram416_left.bind (run row19941Orientation.signs 38 0x74ba93b886a7a375b974a6749174a8b387b3a5b39783b74184b074bab74174ba93b8a37575b4b97487b3a5b3b74174bab74174bab74174ba42b1b741403174ba43ba72b381b370b3b253b741) = box19941_24_gram417_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x74ba93b886a7a375b974a6749174a8b387b3a5b39783b74184b074bab74174ba93b8a37575b4b97487b3a5b3b74174bab74174bab74174ba42b1b741403174ba43ba72b381b370b3b253b741 box19941_24_gram417_run0_eq (box19941_24_gram417_run32_eq)

private def box19941_24_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram417_run32 0 0 4 11 (106133392324145) false).map Grid.toRows)
private def box19941_24_gram417_left : Option (Grid 12) := box19941_24_gram417_leftRows.map Grid.ofRows
private theorem box19941_24_gram417_left_eq : splitChild? row19941Orientation.signs box19941_24_gram417_run32 0 0 4 11 (106133392324145) false = box19941_24_gram417_left := by decide +kernel

private def box19941_24_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram417_run32 0 0 4 11 (106133392324145) true).map Grid.toRows)
private def box19941_24_gram417_right : Option (Grid 12) := box19941_24_gram417_rightRows.map Grid.ofRows
private theorem box19941_24_gram417_right_eq : splitChild? row19941Orientation.signs box19941_24_gram417_run32 0 0 4 11 (106133392324145) true = box19941_24_gram417_right := by decide +kernel

private def box19941_24_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram417_left.bind (run row19941Orientation.signs 32 0x321032ba21baa2767294a2b3a65365326391a3519740612074ba93b872964296b9749174a5b392b3615390b260529371a351b74150414031648074ba43ba93b886a76497a1b4b974a67491749074a5b392b39783b083807354b142b1879163919371b74184b06480))).map Grid.toRows)
private def box19941_24_gram418_run0 : Option (Grid 12) := box19941_24_gram418_run0Rows.map Grid.ofRows
private theorem box19941_24_gram418_run0_eq : (box19941_24_gram417_left.bind (run row19941Orientation.signs 32 0x321032ba21baa2767294a2b3a65365326391a3519740612074ba93b872964296b9749174a5b392b3615390b260529371a351b74150414031648074ba43ba93b886a76497a1b4b974a67491749074a5b392b39783b083807354b142b1879163919371b74184b06480)) = box19941_24_gram418_run0 := by decide +kernel

private def box19941_24_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram418_run0.bind (run row19941Orientation.signs 20 0x321032ba21baa2767294a2b3a65365326391a3519740612074ba93b872964296b9749174a5b392b3))).map Grid.toRows)
private def box19941_24_gram418_run32 : Option (Grid 12) := box19941_24_gram418_run32Rows.map Grid.ofRows
private theorem box19941_24_gram418_run32_eq : (box19941_24_gram418_run0.bind (run row19941Orientation.signs 20 0x321032ba21baa2767294a2b3a65365326391a3519740612074ba93b872964296b9749174a5b392b3)) = box19941_24_gram418_run32 := by decide +kernel

private theorem box19941_24_gram418_run : box19941_24_gram417_left.bind (run row19941Orientation.signs 52 0x321032ba21baa2767294a2b3a65365326391a3519740612074ba93b872964296b9749174a5b392b3615390b260529371a351b74150414031648074ba43ba93b886a76497a1b4b974a67491749074a5b392b39783b083807354b142b1879163919371b74184b06480) = box19941_24_gram418_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x321032ba21baa2767294a2b3a65365326391a3519740612074ba93b872964296b9749174a5b392b3615390b260529371a351b74150414031648074ba43ba93b886a76497a1b4b974a67491749074a5b392b39783b083807354b142b1879163919371b74184b06480 box19941_24_gram418_run0_eq (box19941_24_gram418_run32_eq)

def box19941_24_gram418 : Tree 12 := .close 52 0x321032ba21baa2767294a2b3a65365326391a3519740612074ba93b872964296b9749174a5b392b3615390b260529371a351b74150414031648074ba43ba93b886a76497a1b4b974a67491749074a5b392b39783b083807354b142b1879163919371b74184b06480
private theorem box19941_24_gram418_checked : box19941_24_gram418.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram417_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram418_run (by decide +kernel)

private def box19941_24_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram417_right.bind (run row19941Orientation.signs 22 0x42ba4296a2767294a674a2b39783648074ba93b886a77296b974a67487b392b3807387919371b74184b06480))).map Grid.toRows)
private def box19941_24_gram419_run0 : Option (Grid 12) := box19941_24_gram419_run0Rows.map Grid.ofRows
private theorem box19941_24_gram419_run0_eq : (box19941_24_gram417_right.bind (run row19941Orientation.signs 22 0x42ba4296a2767294a674a2b39783648074ba93b886a77296b974a67487b392b3807387919371b74184b06480)) = box19941_24_gram419_run0 := by decide +kernel

private theorem box19941_24_gram419_run : box19941_24_gram417_right.bind (run row19941Orientation.signs 22 0x42ba4296a2767294a674a2b39783648074ba93b886a77296b974a67487b392b3807387919371b74184b06480) = box19941_24_gram419_run0 :=
  box19941_24_gram419_run0_eq

def box19941_24_gram419 : Tree 12 := .close 22 0x42ba4296a2767294a674a2b39783648074ba93b886a77296b974a67487b392b3807387919371b74184b06480
private theorem box19941_24_gram419_checked : box19941_24_gram419.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram417_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram419_run (by decide +kernel)

def box19941_24_gram417 : Tree 12 := .split 38 0x74ba93b886a7a375b974a6749174a8b387b3a5b39783b74184b074bab74174ba93b8a37575b4b97487b3a5b3b74174bab74174bab74174ba42b1b741403174ba43ba72b381b370b3b253b741 4 11 (106133392324145) box19941_24_gram418 box19941_24_gram419
private theorem box19941_24_gram417_checked : box19941_24_gram417.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram416_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram417_run box19941_24_gram417_left_eq box19941_24_gram417_right_eq box19941_24_gram418_checked box19941_24_gram419_checked

private def box19941_24_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram416_right.bind (run row19941Orientation.signs 29 0xa2767294a2b39783a653b2535362653242b1639121306120321074ba93b8729621b5a37575b4b974917487b3a5b392b3b9839783b2539371b741))).map Grid.toRows)
private def box19941_24_gram420_run0 : Option (Grid 12) := box19941_24_gram420_run0Rows.map Grid.ofRows
private theorem box19941_24_gram420_run0_eq : (box19941_24_gram416_right.bind (run row19941Orientation.signs 29 0xa2767294a2b39783a653b2535362653242b1639121306120321074ba93b8729621b5a37575b4b974917487b3a5b392b3b9839783b2539371b741)) = box19941_24_gram420_run0 := by decide +kernel

private theorem box19941_24_gram420_run : box19941_24_gram416_right.bind (run row19941Orientation.signs 29 0xa2767294a2b39783a653b2535362653242b1639121306120321074ba93b8729621b5a37575b4b974917487b3a5b392b3b9839783b2539371b741) = box19941_24_gram420_run0 :=
  box19941_24_gram420_run0_eq

def box19941_24_gram420 : Tree 12 := .close 29 0xa2767294a2b39783a653b2535362653242b1639121306120321074ba93b8729621b5a37575b4b974917487b3a5b392b3b9839783b2539371b741
private theorem box19941_24_gram420_checked : box19941_24_gram420.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram416_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram420_run (by decide +kernel)

def box19941_24_gram416 : Tree 12 := .split 34 0x74ba917487b39783906292b19081b741904174ba93b870b4b97491749783b74174ba93b891a4b974a974a35487b3b74174bab741403174ba4351b74174baa1b454b1b730 3 11 (-66794525992177) box19941_24_gram417 box19941_24_gram420
private theorem box19941_24_gram416_checked : box19941_24_gram416.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram412_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram416_run box19941_24_gram416_left_eq box19941_24_gram416_right_eq box19941_24_gram417_checked box19941_24_gram420_checked

def box19941_24_gram412 : Tree 12 := .split 5 0x70817541a5b4b051b731 4 11 (94769787918475) box19941_24_gram413 box19941_24_gram416
private theorem box19941_24_gram412_checked : box19941_24_gram412.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram411_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram412_run box19941_24_gram412_left_eq box19941_24_gram412_right_eq box19941_24_gram413_checked box19941_24_gram416_checked

private def box19941_24_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram411_right.bind (run row19941Orientation.signs 32 0xa043a362a63263b8a276a2b3a653b63265326381b671b341b73043baa354a5b3b253615265326381b081a35481b3618361526532638170814351b34143baa5b481b354b1b051))).map Grid.toRows)
private def box19941_24_gram421_run0 : Option (Grid 12) := box19941_24_gram421_run0Rows.map Grid.ofRows
private theorem box19941_24_gram421_run0_eq : (box19941_24_gram411_right.bind (run row19941Orientation.signs 32 0xa043a362a63263b8a276a2b3a653b63265326381b671b341b73043baa354a5b3b253615265326381b081a35481b3618361526532638170814351b34143baa5b481b354b1b051)) = box19941_24_gram421_run0 := by decide +kernel

private def box19941_24_gram421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram421_run0.bind (run row19941Orientation.signs 3 0xa043a362a632))).map Grid.toRows)
private def box19941_24_gram421_run32 : Option (Grid 12) := box19941_24_gram421_run32Rows.map Grid.ofRows
private theorem box19941_24_gram421_run32_eq : (box19941_24_gram421_run0.bind (run row19941Orientation.signs 3 0xa043a362a632)) = box19941_24_gram421_run32 := by decide +kernel

private theorem box19941_24_gram421_run : box19941_24_gram411_right.bind (run row19941Orientation.signs 35 0xa043a362a63263b8a276a2b3a653b63265326381b671b341b73043baa354a5b3b253615265326381b081a35481b3618361526532638170814351b34143baa5b481b354b1b051) = box19941_24_gram421_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xa043a362a63263b8a276a2b3a653b63265326381b671b341b73043baa354a5b3b253615265326381b081a35481b3618361526532638170814351b34143baa5b481b354b1b051 box19941_24_gram421_run0_eq (box19941_24_gram421_run32_eq)

def box19941_24_gram421 : Tree 12 := .close 35 0xa043a362a63263b8a276a2b3a653b63265326381b671b341b73043baa354a5b3b253615265326381b081a35481b3618361526532638170814351b34143baa5b481b354b1b051
private theorem box19941_24_gram421_checked : box19941_24_gram421.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram411_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram421_run (by decide +kernel)

def box19941_24_gram411 : Tree 12 := .split 1 0x81b3 1 11 (140224205541154) box19941_24_gram412 box19941_24_gram421
private theorem box19941_24_gram411_checked : box19941_24_gram411.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram410_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram411_run box19941_24_gram411_left_eq box19941_24_gram411_right_eq box19941_24_gram412_checked box19941_24_gram421_checked

private def box19941_24_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram410_right.bind (run row19941Orientation.signs 13 0xb63163b0b6306130632060b26052b671b72150b4b683b083b253))).map Grid.toRows)
private def box19941_24_gram422_run0 : Option (Grid 12) := box19941_24_gram422_run0Rows.map Grid.ofRows
private theorem box19941_24_gram422_run0_eq : (box19941_24_gram410_right.bind (run row19941Orientation.signs 13 0xb63163b0b6306130632060b26052b671b72150b4b683b083b253)) = box19941_24_gram422_run0 := by decide +kernel

private theorem box19941_24_gram422_run : box19941_24_gram410_right.bind (run row19941Orientation.signs 13 0xb63163b0b6306130632060b26052b671b72150b4b683b083b253) = box19941_24_gram422_run0 :=
  box19941_24_gram422_run0_eq

def box19941_24_gram422 : Tree 12 := .close 13 0xb63163b0b6306130632060b26052b671b72150b4b683b083b253
private theorem box19941_24_gram422_checked : box19941_24_gram422.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram410_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram422_run (by decide +kernel)

def box19941_24_gram410 : Tree 12 := .split 2 0xa2b554b1 3 11 (-53392404489604) box19941_24_gram411 box19941_24_gram422
private theorem box19941_24_gram410_checked : box19941_24_gram410.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram408_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram410_run box19941_24_gram410_left_eq box19941_24_gram410_right_eq box19941_24_gram411_checked box19941_24_gram422_checked

def box19941_24_gram408 : Tree 12 := .split 1 0xb051 4 11 (72042579107136) box19941_24_gram409 box19941_24_gram410
private theorem box19941_24_gram408_checked : box19941_24_gram408.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram407_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram408_run box19941_24_gram408_left_eq box19941_24_gram408_right_eq box19941_24_gram409_checked box19941_24_gram410_checked

private def box19941_24_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram407_right.bind (run row19941Orientation.signs 16 0xb362b632b6816381b671b731b1306183b253615265326381b08181b3b351b051))).map Grid.toRows)
private def box19941_24_gram423_run0 : Option (Grid 12) := box19941_24_gram423_run0Rows.map Grid.ofRows
private theorem box19941_24_gram423_run0_eq : (box19941_24_gram407_right.bind (run row19941Orientation.signs 16 0xb362b632b6816381b671b731b1306183b253615265326381b08181b3b351b051)) = box19941_24_gram423_run0 := by decide +kernel

private theorem box19941_24_gram423_run : box19941_24_gram407_right.bind (run row19941Orientation.signs 16 0xb362b632b6816381b671b731b1306183b253615265326381b08181b3b351b051) = box19941_24_gram423_run0 :=
  box19941_24_gram423_run0_eq

def box19941_24_gram423 : Tree 12 := .close 16 0xb362b632b6816381b671b731b1306183b253615265326381b08181b3b351b051
private theorem box19941_24_gram423_checked : box19941_24_gram423.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram407_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram423_run (by decide +kernel)

def box19941_24_gram407 : Tree 12 := .split 2 0xb083b253 1 11 (162951414352494) box19941_24_gram408 box19941_24_gram423
private theorem box19941_24_gram407_checked : box19941_24_gram407.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram391_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram407_run box19941_24_gram407_left_eq box19941_24_gram407_right_eq box19941_24_gram408_checked box19941_24_gram423_checked

def box19941_24_gram391 : Tree 12 := .split 0 0x0 3 11 (-80196647494750) box19941_24_gram392 box19941_24_gram407
theorem box19941_24_gram391_checked : box19941_24_gram391.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram390_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram391_run box19941_24_gram391_left_eq box19941_24_gram391_right_eq box19941_24_gram392_checked box19941_24_gram407_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
