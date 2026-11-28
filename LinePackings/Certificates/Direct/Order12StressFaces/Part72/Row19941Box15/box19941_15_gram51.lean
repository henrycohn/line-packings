module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds

/-! # Gram checks for row 19941 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_15_gram51_run : box19941_15_gram37_right.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram37_right :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram37_right

private def box19941_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram37_right 0 0 4 11 (44820424855727) false).map Grid.toRows)
private def box19941_15_gram51_left : Option (Grid 12) := box19941_15_gram51_leftRows.map Grid.ofRows
private theorem box19941_15_gram51_left_eq : splitChild? row19941Orientation.signs box19941_15_gram37_right 0 0 4 11 (44820424855727) false = box19941_15_gram51_left := by decide +kernel

private def box19941_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram37_right 0 0 4 11 (44820424855727) true).map Grid.toRows)
private def box19941_15_gram51_right : Option (Grid 12) := box19941_15_gram51_rightRows.map Grid.ofRows
private theorem box19941_15_gram51_right_eq : splitChild? row19941Orientation.signs box19941_15_gram37_right 0 0 4 11 (44820424855727) true = box19941_15_gram51_right := by decide +kernel

private theorem box19941_15_gram52_run : box19941_15_gram51_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram51_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram51_left

private def box19941_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram51_left 0 0 1 11 (56386349537030) false).map Grid.toRows)
private def box19941_15_gram52_left : Option (Grid 12) := box19941_15_gram52_leftRows.map Grid.ofRows
private theorem box19941_15_gram52_left_eq : splitChild? row19941Orientation.signs box19941_15_gram51_left 0 0 1 11 (56386349537030) false = box19941_15_gram52_left := by decide +kernel

private def box19941_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram51_left 0 0 1 11 (56386349537030) true).map Grid.toRows)
private def box19941_15_gram52_right : Option (Grid 12) := box19941_15_gram52_rightRows.map Grid.ofRows
private theorem box19941_15_gram52_right_eq : splitChild? row19941Orientation.signs box19941_15_gram51_left 0 0 1 11 (56386349537030) true = box19941_15_gram52_right := by decide +kernel

private def box19941_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram52_left.bind (run row19941Orientation.signs 7 0x43714351b65274b154b1b251b051))).map Grid.toRows)
private def box19941_15_gram53_run0 : Option (Grid 12) := box19941_15_gram53_run0Rows.map Grid.ofRows
private theorem box19941_15_gram53_run0_eq : (box19941_15_gram52_left.bind (run row19941Orientation.signs 7 0x43714351b65274b154b1b251b051)) = box19941_15_gram53_run0 := by decide +kernel

private theorem box19941_15_gram53_run : box19941_15_gram52_left.bind (run row19941Orientation.signs 7 0x43714351b65274b154b1b251b051) = box19941_15_gram53_run0 :=
  box19941_15_gram53_run0_eq

private def box19941_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram53_run0 0 0 3 11 (-125781897624852) false).map Grid.toRows)
private def box19941_15_gram53_left : Option (Grid 12) := box19941_15_gram53_leftRows.map Grid.ofRows
private theorem box19941_15_gram53_left_eq : splitChild? row19941Orientation.signs box19941_15_gram53_run0 0 0 3 11 (-125781897624852) false = box19941_15_gram53_left := by decide +kernel

private def box19941_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram53_run0 0 0 3 11 (-125781897624852) true).map Grid.toRows)
private def box19941_15_gram53_right : Option (Grid 12) := box19941_15_gram53_rightRows.map Grid.ofRows
private theorem box19941_15_gram53_right_eq : splitChild? row19941Orientation.signs box19941_15_gram53_run0 0 0 3 11 (-125781897624852) true = box19941_15_gram53_right := by decide +kernel

private def box19941_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram53_left.bind (run row19941Orientation.signs 31 0x6520651061b460b450b4b06460526532635164b061b0b680869460526532b671635184b064b061b080b3605250b140b1b031b073708187b381b3b671b731))).map Grid.toRows)
private def box19941_15_gram54_run0 : Option (Grid 12) := box19941_15_gram54_run0Rows.map Grid.ofRows
private theorem box19941_15_gram54_run0_eq : (box19941_15_gram53_left.bind (run row19941Orientation.signs 31 0x6520651061b460b450b4b06460526532635164b061b0b680869460526532b671635184b064b061b080b3605250b140b1b031b073708187b381b3b671b731)) = box19941_15_gram54_run0 := by decide +kernel

private theorem box19941_15_gram54_run : box19941_15_gram53_left.bind (run row19941Orientation.signs 31 0x6520651061b460b450b4b06460526532635164b061b0b680869460526532b671635184b064b061b080b3605250b140b1b031b073708187b381b3b671b731) = box19941_15_gram54_run0 :=
  box19941_15_gram54_run0_eq

def box19941_15_gram54 : Tree 12 := .close 31 0x6520651061b460b450b4b06460526532635164b061b0b680869460526532b671635184b064b061b080b3605250b140b1b031b073708187b381b3b671b731
private theorem box19941_15_gram54_checked : box19941_15_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram54_run (by decide +kernel)

private def box19941_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram53_right.bind (run row19941Orientation.signs 3 0x54b3b45343b1))).map Grid.toRows)
private def box19941_15_gram55_run0 : Option (Grid 12) := box19941_15_gram55_run0Rows.map Grid.ofRows
private theorem box19941_15_gram55_run0_eq : (box19941_15_gram53_right.bind (run row19941Orientation.signs 3 0x54b3b45343b1)) = box19941_15_gram55_run0 := by decide +kernel

private theorem box19941_15_gram55_run : box19941_15_gram53_right.bind (run row19941Orientation.signs 3 0x54b3b45343b1) = box19941_15_gram55_run0 :=
  box19941_15_gram55_run0_eq

def box19941_15_gram55 : Tree 12 := .close 3 0x54b3b45343b1
private theorem box19941_15_gram55_checked : box19941_15_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram55_run (by decide +kernel)

def box19941_15_gram53 : Tree 12 := .split 7 0x43714351b65274b154b1b251b051 3 11 (-125781897624852) box19941_15_gram54 box19941_15_gram55
private theorem box19941_15_gram53_checked : box19941_15_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram52_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram53_run box19941_15_gram53_left_eq box19941_15_gram53_right_eq box19941_15_gram54_checked box19941_15_gram55_checked

private def box19941_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram52_right.bind (run row19941Orientation.signs 9 0x708187b381b3b65254b1b671b251b051b731))).map Grid.toRows)
private def box19941_15_gram56_run0 : Option (Grid 12) := box19941_15_gram56_run0Rows.map Grid.ofRows
private theorem box19941_15_gram56_run0_eq : (box19941_15_gram52_right.bind (run row19941Orientation.signs 9 0x708187b381b3b65254b1b671b251b051b731)) = box19941_15_gram56_run0 := by decide +kernel

private theorem box19941_15_gram56_run : box19941_15_gram52_right.bind (run row19941Orientation.signs 9 0x708187b381b3b65254b1b671b251b051b731) = box19941_15_gram56_run0 :=
  box19941_15_gram56_run0_eq

private def box19941_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram56_run0 0 0 3 11 (-125781897624852) false).map Grid.toRows)
private def box19941_15_gram56_left : Option (Grid 12) := box19941_15_gram56_leftRows.map Grid.ofRows
private theorem box19941_15_gram56_left_eq : splitChild? row19941Orientation.signs box19941_15_gram56_run0 0 0 3 11 (-125781897624852) false = box19941_15_gram56_left := by decide +kernel

private def box19941_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram56_run0 0 0 3 11 (-125781897624852) true).map Grid.toRows)
private def box19941_15_gram56_right : Option (Grid 12) := box19941_15_gram56_rightRows.map Grid.ofRows
private theorem box19941_15_gram56_right_eq : splitChild? row19941Orientation.signs box19941_15_gram56_run0 0 0 3 11 (-125781897624852) true = box19941_15_gram56_right := by decide +kernel

private def box19941_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram56_left.bind (run row19941Orientation.signs 18 0x653263206052653250b16520b073605270b150b171838173b073708193b887b381b3b731))).map Grid.toRows)
private def box19941_15_gram57_run0 : Option (Grid 12) := box19941_15_gram57_run0Rows.map Grid.ofRows
private theorem box19941_15_gram57_run0_eq : (box19941_15_gram56_left.bind (run row19941Orientation.signs 18 0x653263206052653250b16520b073605270b150b171838173b073708193b887b381b3b731)) = box19941_15_gram57_run0 := by decide +kernel

private theorem box19941_15_gram57_run : box19941_15_gram56_left.bind (run row19941Orientation.signs 18 0x653263206052653250b16520b073605270b150b171838173b073708193b887b381b3b731) = box19941_15_gram57_run0 :=
  box19941_15_gram57_run0_eq

private def box19941_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram57_run0 0 0 4 11 (33254500174423) false).map Grid.toRows)
private def box19941_15_gram57_left : Option (Grid 12) := box19941_15_gram57_leftRows.map Grid.ofRows
private theorem box19941_15_gram57_left_eq : splitChild? row19941Orientation.signs box19941_15_gram57_run0 0 0 4 11 (33254500174423) false = box19941_15_gram57_left := by decide +kernel

private def box19941_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram57_run0 0 0 4 11 (33254500174423) true).map Grid.toRows)
private def box19941_15_gram57_right : Option (Grid 12) := box19941_15_gram57_rightRows.map Grid.ofRows
private theorem box19941_15_gram57_right_eq : splitChild? row19941Orientation.signs box19941_15_gram57_run0 0 0 4 11 (33254500174423) true = box19941_15_gram57_right := by decide +kernel

private def box19941_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram57_left.bind (run row19941Orientation.signs 12 0xa671612060b4b67164b0612060b4b6716120a2b5a5b4a1b4))).map Grid.toRows)
private def box19941_15_gram58_run0 : Option (Grid 12) := box19941_15_gram58_run0Rows.map Grid.ofRows
private theorem box19941_15_gram58_run0_eq : (box19941_15_gram57_left.bind (run row19941Orientation.signs 12 0xa671612060b4b67164b0612060b4b6716120a2b5a5b4a1b4)) = box19941_15_gram58_run0 := by decide +kernel

private theorem box19941_15_gram58_run : box19941_15_gram57_left.bind (run row19941Orientation.signs 12 0xa671612060b4b67164b0612060b4b6716120a2b5a5b4a1b4) = box19941_15_gram58_run0 :=
  box19941_15_gram58_run0_eq

private def box19941_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram58_run0 0 0 1 11 (62169311877682) false).map Grid.toRows)
private def box19941_15_gram58_left : Option (Grid 12) := box19941_15_gram58_leftRows.map Grid.ofRows
private theorem box19941_15_gram58_left_eq : splitChild? row19941Orientation.signs box19941_15_gram58_run0 0 0 1 11 (62169311877682) false = box19941_15_gram58_left := by decide +kernel

private def box19941_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram58_run0 0 0 1 11 (62169311877682) true).map Grid.toRows)
private def box19941_15_gram58_right : Option (Grid 12) := box19941_15_gram58_rightRows.map Grid.ofRows
private theorem box19941_15_gram58_right_eq : splitChild? row19941Orientation.signs box19941_15_gram58_run0 0 0 1 11 (62169311877682) true = box19941_15_gram58_right := by decide +kernel

private def box19941_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram58_left.bind (run row19941Orientation.signs 13 0x54606540652060b4b652605254b150b140b1b671b251b051b031))).map Grid.toRows)
private def box19941_15_gram59_run0 : Option (Grid 12) := box19941_15_gram59_run0Rows.map Grid.ofRows
private theorem box19941_15_gram59_run0_eq : (box19941_15_gram58_left.bind (run row19941Orientation.signs 13 0x54606540652060b4b652605254b150b140b1b671b251b051b031)) = box19941_15_gram59_run0 := by decide +kernel

private theorem box19941_15_gram59_run : box19941_15_gram58_left.bind (run row19941Orientation.signs 13 0x54606540652060b4b652605254b150b140b1b671b251b051b031) = box19941_15_gram59_run0 :=
  box19941_15_gram59_run0_eq

def box19941_15_gram59 : Tree 12 := .close 13 0x54606540652060b4b652605254b150b140b1b671b251b051b031
private theorem box19941_15_gram59_checked : box19941_15_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram59_run (by decide +kernel)

private def box19941_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram58_right.bind (run row19941Orientation.signs 32 0x908480a3906292b184b08490b980b940b26560b491849084b054a8b380a390625062a341903184b0b680b6a7928660b486949184b654a8b3a0b382a380a3a25360526532a0b150b140b1a6714351a051a341534184b064b06320612043bab6a7a5b4a1b4a8b381b3b073605254b1a3b143b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_15_gram60_run0 : Option (Grid 12) := box19941_15_gram60_run0Rows.map Grid.ofRows
private theorem box19941_15_gram60_run0_eq : (box19941_15_gram58_right.bind (run row19941Orientation.signs 32 0x908480a3906292b184b08490b980b940b26560b491849084b054a8b380a390625062a341903184b0b680b6a7928660b486949184b654a8b3a0b382a380a3a25360526532a0b150b140b1a6714351a051a341534184b064b06320612043bab6a7a5b4a1b4a8b381b3b073605254b1a3b143b150b140b1b671b051b731)) = box19941_15_gram60_run0 := by decide +kernel

private def box19941_15_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram60_run0.bind (run row19941Orientation.signs 30 0x908480a3906292b184b08490b980b940b26560b491849084b054a8b380a390625062a341903184b0b680b6a7928660b486949184b654a8b3a0b382a3))).map Grid.toRows)
private def box19941_15_gram60_run32 : Option (Grid 12) := box19941_15_gram60_run32Rows.map Grid.ofRows
private theorem box19941_15_gram60_run32_eq : (box19941_15_gram60_run0.bind (run row19941Orientation.signs 30 0x908480a3906292b184b08490b980b940b26560b491849084b054a8b380a390625062a341903184b0b680b6a7928660b486949184b654a8b3a0b382a3)) = box19941_15_gram60_run32 := by decide +kernel

private theorem box19941_15_gram60_run : box19941_15_gram58_right.bind (run row19941Orientation.signs 62 0x908480a3906292b184b08490b980b940b26560b491849084b054a8b380a390625062a341903184b0b680b6a7928660b486949184b654a8b3a0b382a380a3a25360526532a0b150b140b1a6714351a051a341534184b064b06320612043bab6a7a5b4a1b4a8b381b3b073605254b1a3b143b150b140b1b671b051b731) = box19941_15_gram60_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x908480a3906292b184b08490b980b940b26560b491849084b054a8b380a390625062a341903184b0b680b6a7928660b486949184b654a8b3a0b382a380a3a25360526532a0b150b140b1a6714351a051a341534184b064b06320612043bab6a7a5b4a1b4a8b381b3b073605254b1a3b143b150b140b1b671b051b731 box19941_15_gram60_run0_eq (box19941_15_gram60_run32_eq)

def box19941_15_gram60 : Tree 12 := .close 62 0x908480a3906292b184b08490b980b940b26560b491849084b054a8b380a390625062a341903184b0b680b6a7928660b486949184b654a8b3a0b382a380a3a25360526532a0b150b140b1a6714351a051a341534184b064b06320612043bab6a7a5b4a1b4a8b381b3b073605254b1a3b143b150b140b1b671b051b731
private theorem box19941_15_gram60_checked : box19941_15_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram60_run (by decide +kernel)

def box19941_15_gram58 : Tree 12 := .split 12 0xa671612060b4b67164b0612060b4b6716120a2b5a5b4a1b4 1 11 (62169311877682) box19941_15_gram59 box19941_15_gram60
private theorem box19941_15_gram58_checked : box19941_15_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram57_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram58_run box19941_15_gram58_left_eq box19941_15_gram58_right_eq box19941_15_gram59_checked box19941_15_gram60_checked

private def box19941_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram57_right.bind (run row19941Orientation.signs 25 0x61b4869464b1b6a761b4b671a630612060b4a8b3b671a3416120a0b460b464b1a0b1b6714351a05184b06120a1b454b140b1))).map Grid.toRows)
private def box19941_15_gram61_run0 : Option (Grid 12) := box19941_15_gram61_run0Rows.map Grid.ofRows
private theorem box19941_15_gram61_run0_eq : (box19941_15_gram57_right.bind (run row19941Orientation.signs 25 0x61b4869464b1b6a761b4b671a630612060b4a8b3b671a3416120a0b460b464b1a0b1b6714351a05184b06120a1b454b140b1)) = box19941_15_gram61_run0 := by decide +kernel

private theorem box19941_15_gram61_run : box19941_15_gram57_right.bind (run row19941Orientation.signs 25 0x61b4869464b1b6a761b4b671a630612060b4a8b3b671a3416120a0b460b464b1a0b1b6714351a05184b06120a1b454b140b1) = box19941_15_gram61_run0 :=
  box19941_15_gram61_run0_eq

private def box19941_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram61_run0 0 0 1 11 (62169311877682) false).map Grid.toRows)
private def box19941_15_gram61_left : Option (Grid 12) := box19941_15_gram61_leftRows.map Grid.ofRows
private theorem box19941_15_gram61_left_eq : splitChild? row19941Orientation.signs box19941_15_gram61_run0 0 0 1 11 (62169311877682) false = box19941_15_gram61_left := by decide +kernel

private def box19941_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram61_run0 0 0 1 11 (62169311877682) true).map Grid.toRows)
private def box19941_15_gram61_right : Option (Grid 12) := box19941_15_gram61_rightRows.map Grid.ofRows
private theorem box19941_15_gram61_right_eq : splitChild? row19941Orientation.signs box19941_15_gram61_run0 0 0 1 11 (62169311877682) true = box19941_15_gram61_right := by decide +kernel

private def box19941_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram61_left.bind (run row19941Orientation.signs 11 0x6532635161b0b680654060b4605254b150b140b1b031))).map Grid.toRows)
private def box19941_15_gram62_run0 : Option (Grid 12) := box19941_15_gram62_run0Rows.map Grid.ofRows
private theorem box19941_15_gram62_run0_eq : (box19941_15_gram61_left.bind (run row19941Orientation.signs 11 0x6532635161b0b680654060b4605254b150b140b1b031)) = box19941_15_gram62_run0 := by decide +kernel

private theorem box19941_15_gram62_run : box19941_15_gram61_left.bind (run row19941Orientation.signs 11 0x6532635161b0b680654060b4605254b150b140b1b031) = box19941_15_gram62_run0 :=
  box19941_15_gram62_run0_eq

def box19941_15_gram62 : Tree 12 := .close 11 0x6532635161b0b680654060b4605254b150b140b1b031
private theorem box19941_15_gram62_checked : box19941_15_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram61_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram62_run (by decide +kernel)

private def box19941_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram61_right.bind (run row19941Orientation.signs 32 0x908480b3b093b983936290626052653260b140b1b6a1927197617261b06184b063b061b0b940b640b63021305310321093b821b5b26561b460b491849084b9649764b654b05480b3906250626052b051923184b064b0b6806520b6a760b486949184b054718350626052653250b140b1904184b064b0b680a6306320b6a7a1b4a0b460b48694918481b3b073605274b164b154b1a3b150b140b1b671b051b731a680))).map Grid.toRows)
private def box19941_15_gram63_run0 : Option (Grid 12) := box19941_15_gram63_run0Rows.map Grid.ofRows
private theorem box19941_15_gram63_run0_eq : (box19941_15_gram61_right.bind (run row19941Orientation.signs 32 0x908480b3b093b983936290626052653260b140b1b6a1927197617261b06184b063b061b0b940b640b63021305310321093b821b5b26561b460b491849084b9649764b654b05480b3906250626052b051923184b064b0b6806520b6a760b486949184b054718350626052653250b140b1904184b064b0b680a6306320b6a7a1b4a0b460b48694918481b3b073605274b164b154b1a3b150b140b1b671b051b731a680)) = box19941_15_gram63_run0 := by decide +kernel

private def box19941_15_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram63_run0.bind (run row19941Orientation.signs 32 0x908480b3b093b983936290626052653260b140b1b6a1927197617261b06184b063b061b0b940b640b63021305310321093b821b5b26561b460b491849084b9649764b654b05480b3906250626052b051923184b064b0b6806520b6a760b486949184))).map Grid.toRows)
private def box19941_15_gram63_run32 : Option (Grid 12) := box19941_15_gram63_run32Rows.map Grid.ofRows
private theorem box19941_15_gram63_run32_eq : (box19941_15_gram63_run0.bind (run row19941Orientation.signs 32 0x908480b3b093b983936290626052653260b140b1b6a1927197617261b06184b063b061b0b940b640b63021305310321093b821b5b26561b460b491849084b9649764b654b05480b3906250626052b051923184b064b0b6806520b6a760b486949184)) = box19941_15_gram63_run32 := by decide +kernel

private def box19941_15_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram63_run32.bind (run row19941Orientation.signs 17 0x908480b3b093b983936290626052653260b140b1b6a1927197617261b06184b063b0))).map Grid.toRows)
private def box19941_15_gram63_run64 : Option (Grid 12) := box19941_15_gram63_run64Rows.map Grid.ofRows
private theorem box19941_15_gram63_run64_eq : (box19941_15_gram63_run32.bind (run row19941Orientation.signs 17 0x908480b3b093b983936290626052653260b140b1b6a1927197617261b06184b063b0)) = box19941_15_gram63_run64 := by decide +kernel

private theorem box19941_15_gram63_run : box19941_15_gram61_right.bind (run row19941Orientation.signs 81 0x908480b3b093b983936290626052653260b140b1b6a1927197617261b06184b063b061b0b940b640b63021305310321093b821b5b26561b460b491849084b9649764b654b05480b3906250626052b051923184b064b0b6806520b6a760b486949184b054718350626052653250b140b1904184b064b0b680a6306320b6a7a1b4a0b460b48694918481b3b073605274b164b154b1a3b150b140b1b671b051b731a680) = box19941_15_gram63_run64 :=
  run_from_eq row19941Orientation.signs 32 49 0x908480b3b093b983936290626052653260b140b1b6a1927197617261b06184b063b061b0b940b640b63021305310321093b821b5b26561b460b491849084b9649764b654b05480b3906250626052b051923184b064b0b6806520b6a760b486949184b054718350626052653250b140b1904184b064b0b680a6306320b6a7a1b4a0b460b48694918481b3b073605274b164b154b1a3b150b140b1b671b051b731a680 box19941_15_gram63_run0_eq (run_from_eq row19941Orientation.signs 32 17 0x908480b3b093b983936290626052653260b140b1b6a1927197617261b06184b063b061b0b940b640b63021305310321093b821b5b26561b460b491849084b9649764b654b05480b3906250626052b051923184b064b0b6806520b6a760b486949184 box19941_15_gram63_run32_eq (box19941_15_gram63_run64_eq))

def box19941_15_gram63 : Tree 12 := .close 81 0x908480b3b093b983936290626052653260b140b1b6a1927197617261b06184b063b061b0b940b640b63021305310321093b821b5b26561b460b491849084b9649764b654b05480b3906250626052b051923184b064b0b6806520b6a760b486949184b054718350626052653250b140b1904184b064b0b680a6306320b6a7a1b4a0b460b48694918481b3b073605274b164b154b1a3b150b140b1b671b051b731a680
private theorem box19941_15_gram63_checked : box19941_15_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram61_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram63_run (by decide +kernel)

def box19941_15_gram61 : Tree 12 := .split 25 0x61b4869464b1b6a761b4b671a630612060b4a8b3b671a3416120a0b460b464b1a0b1b6714351a05184b06120a1b454b140b1 1 11 (62169311877682) box19941_15_gram62 box19941_15_gram63
private theorem box19941_15_gram61_checked : box19941_15_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram57_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram61_run box19941_15_gram61_left_eq box19941_15_gram61_right_eq box19941_15_gram62_checked box19941_15_gram63_checked

def box19941_15_gram57 : Tree 12 := .split 18 0x653263206052653250b16520b073605270b150b171838173b073708193b887b381b3b731 4 11 (33254500174423) box19941_15_gram58 box19941_15_gram61
private theorem box19941_15_gram57_checked : box19941_15_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram57_run box19941_15_gram57_left_eq box19941_15_gram57_right_eq box19941_15_gram58_checked box19941_15_gram61_checked

private def box19941_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram56_right.bind (run row19941Orientation.signs 23 0x54606540652060b454b3b6526052653243b1b671b25164b043b061b02150b7306320605270b150b140b1b031b073))).map Grid.toRows)
private def box19941_15_gram64_run0 : Option (Grid 12) := box19941_15_gram64_run0Rows.map Grid.ofRows
private theorem box19941_15_gram64_run0_eq : (box19941_15_gram56_right.bind (run row19941Orientation.signs 23 0x54606540652060b454b3b6526052653243b1b671b25164b043b061b02150b7306320605270b150b140b1b031b073)) = box19941_15_gram64_run0 := by decide +kernel

private theorem box19941_15_gram64_run : box19941_15_gram56_right.bind (run row19941Orientation.signs 23 0x54606540652060b454b3b6526052653243b1b671b25164b043b061b02150b7306320605270b150b140b1b031b073) = box19941_15_gram64_run0 :=
  box19941_15_gram64_run0_eq

def box19941_15_gram64 : Tree 12 := .close 23 0x54606540652060b454b3b6526052653243b1b671b25164b043b061b02150b7306320605270b150b140b1b031b073
private theorem box19941_15_gram64_checked : box19941_15_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram56_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram64_run (by decide +kernel)

def box19941_15_gram56 : Tree 12 := .split 9 0x708187b381b3b65254b1b671b251b051b731 3 11 (-125781897624852) box19941_15_gram57 box19941_15_gram64
private theorem box19941_15_gram56_checked : box19941_15_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram52_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram56_run box19941_15_gram56_left_eq box19941_15_gram56_right_eq box19941_15_gram57_checked box19941_15_gram64_checked

def box19941_15_gram52 : Tree 12 := .split 0 0x0 1 11 (56386349537030) box19941_15_gram53 box19941_15_gram56
private theorem box19941_15_gram52_checked : box19941_15_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram52_run box19941_15_gram52_left_eq box19941_15_gram52_right_eq box19941_15_gram53_checked box19941_15_gram56_checked

private theorem box19941_15_gram65_run : box19941_15_gram51_right.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram51_right :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram51_right

private def box19941_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram51_right 0 0 1 11 (56386349537030) false).map Grid.toRows)
private def box19941_15_gram65_left : Option (Grid 12) := box19941_15_gram65_leftRows.map Grid.ofRows
private theorem box19941_15_gram65_left_eq : splitChild? row19941Orientation.signs box19941_15_gram51_right 0 0 1 11 (56386349537030) false = box19941_15_gram65_left := by decide +kernel

private def box19941_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram51_right 0 0 1 11 (56386349537030) true).map Grid.toRows)
private def box19941_15_gram65_right : Option (Grid 12) := box19941_15_gram65_rightRows.map Grid.ofRows
private theorem box19941_15_gram65_right_eq : splitChild? row19941Orientation.signs box19941_15_gram51_right 0 0 1 11 (56386349537030) true = box19941_15_gram65_right := by decide +kernel

private def box19941_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram65_left.bind (run row19941Orientation.signs 32 0x849686b064b0b6408694605265326032b6a1b67164b061b0a6806320321086946153215360526532b67164b061b063203210215360526532b671a8b084b063205310a0b4605250b140b1b031b073a051705175baa5b1a1b4b652b251b051b731))).map Grid.toRows)
private def box19941_15_gram66_run0 : Option (Grid 12) := box19941_15_gram66_run0Rows.map Grid.ofRows
private theorem box19941_15_gram66_run0_eq : (box19941_15_gram65_left.bind (run row19941Orientation.signs 32 0x849686b064b0b6408694605265326032b6a1b67164b061b0a6806320321086946153215360526532b67164b061b063203210215360526532b671a8b084b063205310a0b4605250b140b1b031b073a051705175baa5b1a1b4b652b251b051b731)) = box19941_15_gram66_run0 := by decide +kernel

private def box19941_15_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram66_run0.bind (run row19941Orientation.signs 16 0x849686b064b0b6408694605265326032b6a1b67164b061b0a680632032108694))).map Grid.toRows)
private def box19941_15_gram66_run32 : Option (Grid 12) := box19941_15_gram66_run32Rows.map Grid.ofRows
private theorem box19941_15_gram66_run32_eq : (box19941_15_gram66_run0.bind (run row19941Orientation.signs 16 0x849686b064b0b6408694605265326032b6a1b67164b061b0a680632032108694)) = box19941_15_gram66_run32 := by decide +kernel

private theorem box19941_15_gram66_run : box19941_15_gram65_left.bind (run row19941Orientation.signs 48 0x849686b064b0b6408694605265326032b6a1b67164b061b0a6806320321086946153215360526532b67164b061b063203210215360526532b671a8b084b063205310a0b4605250b140b1b031b073a051705175baa5b1a1b4b652b251b051b731) = box19941_15_gram66_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x849686b064b0b6408694605265326032b6a1b67164b061b0a6806320321086946153215360526532b67164b061b063203210215360526532b671a8b084b063205310a0b4605250b140b1b031b073a051705175baa5b1a1b4b652b251b051b731 box19941_15_gram66_run0_eq (box19941_15_gram66_run32_eq)

def box19941_15_gram66 : Tree 12 := .close 48 0x849686b064b0b6408694605265326032b6a1b67164b061b0a6806320321086946153215360526532b67164b061b063203210215360526532b671a8b084b063205310a0b4605250b140b1b031b073a051705175baa5b1a1b4b652b251b051b731
private theorem box19941_15_gram66_checked : box19941_15_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram65_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram66_run (by decide +kernel)

private def box19941_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram65_right.bind (run row19941Orientation.signs 17 0x653265716320605270b150b1b073705175ba71baa5b4a1b4b65254b1b251b051b731))).map Grid.toRows)
private def box19941_15_gram67_run0 : Option (Grid 12) := box19941_15_gram67_run0Rows.map Grid.ofRows
private theorem box19941_15_gram67_run0_eq : (box19941_15_gram65_right.bind (run row19941Orientation.signs 17 0x653265716320605270b150b1b073705175ba71baa5b4a1b4b65254b1b251b051b731)) = box19941_15_gram67_run0 := by decide +kernel

private theorem box19941_15_gram67_run : box19941_15_gram65_right.bind (run row19941Orientation.signs 17 0x653265716320605270b150b1b073705175ba71baa5b4a1b4b65254b1b251b051b731) = box19941_15_gram67_run0 :=
  box19941_15_gram67_run0_eq

private def box19941_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram67_run0 0 0 3 11 (-125781897624852) false).map Grid.toRows)
private def box19941_15_gram67_left : Option (Grid 12) := box19941_15_gram67_leftRows.map Grid.ofRows
private theorem box19941_15_gram67_left_eq : splitChild? row19941Orientation.signs box19941_15_gram67_run0 0 0 3 11 (-125781897624852) false = box19941_15_gram67_left := by decide +kernel

private def box19941_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram67_run0 0 0 3 11 (-125781897624852) true).map Grid.toRows)
private def box19941_15_gram67_right : Option (Grid 12) := box19941_15_gram67_rightRows.map Grid.ofRows
private theorem box19941_15_gram67_right_eq : splitChild? row19941Orientation.signs box19941_15_gram67_run0 0 0 3 11 (-125781897624852) true = box19941_15_gram67_right := by decide +kernel

private def box19941_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram67_left.bind (run row19941Orientation.signs 8 0xb671605250b174ba71ba81b3b073b731))).map Grid.toRows)
private def box19941_15_gram68_run0 : Option (Grid 12) := box19941_15_gram68_run0Rows.map Grid.ofRows
private theorem box19941_15_gram68_run0_eq : (box19941_15_gram67_left.bind (run row19941Orientation.signs 8 0xb671605250b174ba71ba81b3b073b731)) = box19941_15_gram68_run0 := by decide +kernel

private theorem box19941_15_gram68_run : box19941_15_gram67_left.bind (run row19941Orientation.signs 8 0xb671605250b174ba71ba81b3b073b731) = box19941_15_gram68_run0 :=
  box19941_15_gram68_run0_eq

private def box19941_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram68_run0 0 0 4 11 (56386349537030) false).map Grid.toRows)
private def box19941_15_gram68_left : Option (Grid 12) := box19941_15_gram68_leftRows.map Grid.ofRows
private theorem box19941_15_gram68_left_eq : splitChild? row19941Orientation.signs box19941_15_gram68_run0 0 0 4 11 (56386349537030) false = box19941_15_gram68_left := by decide +kernel

private def box19941_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram68_run0 0 0 4 11 (56386349537030) true).map Grid.toRows)
private def box19941_15_gram68_right : Option (Grid 12) := box19941_15_gram68_rightRows.map Grid.ofRows
private theorem box19941_15_gram68_right_eq : splitChild? row19941Orientation.signs box19941_15_gram68_run0 0 0 4 11 (56386349537030) true = box19941_15_gram68_right := by decide +kernel

private def box19941_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram68_left.bind (run row19941Orientation.signs 32 0x809490629271976161b0726061b49764b654b054506264b1b6a161b460b4b6546152653264b1b6a1b6806370b6a761b460b48694a6536152653264b19041b6806370612060b48694918464b1a3b1b671703184b0612071baa5b4a1b461b460b474b164b154b140b1))).map Grid.toRows)
private def box19941_15_gram69_run0 : Option (Grid 12) := box19941_15_gram69_run0Rows.map Grid.ofRows
private theorem box19941_15_gram69_run0_eq : (box19941_15_gram68_left.bind (run row19941Orientation.signs 32 0x809490629271976161b0726061b49764b654b054506264b1b6a161b460b4b6546152653264b1b6a1b6806370b6a761b460b48694a6536152653264b19041b6806370612060b48694918464b1a3b1b671703184b0612071baa5b4a1b461b460b474b164b154b140b1)) = box19941_15_gram69_run0 := by decide +kernel

private def box19941_15_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram69_run0.bind (run row19941Orientation.signs 20 0x809490629271976161b0726061b49764b654b054506264b1b6a161b460b4b6546152653264b1b6a1))).map Grid.toRows)
private def box19941_15_gram69_run32 : Option (Grid 12) := box19941_15_gram69_run32Rows.map Grid.ofRows
private theorem box19941_15_gram69_run32_eq : (box19941_15_gram69_run0.bind (run row19941Orientation.signs 20 0x809490629271976161b0726061b49764b654b054506264b1b6a161b460b4b6546152653264b1b6a1)) = box19941_15_gram69_run32 := by decide +kernel

private theorem box19941_15_gram69_run : box19941_15_gram68_left.bind (run row19941Orientation.signs 52 0x809490629271976161b0726061b49764b654b054506264b1b6a161b460b4b6546152653264b1b6a1b6806370b6a761b460b48694a6536152653264b19041b6806370612060b48694918464b1a3b1b671703184b0612071baa5b4a1b461b460b474b164b154b140b1) = box19941_15_gram69_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x809490629271976161b0726061b49764b654b054506264b1b6a161b460b4b6546152653264b1b6a1b6806370b6a761b460b48694a6536152653264b19041b6806370612060b48694918464b1a3b1b671703184b0612071baa5b4a1b461b460b474b164b154b140b1 box19941_15_gram69_run0_eq (box19941_15_gram69_run32_eq)

def box19941_15_gram69 : Tree 12 := .close 52 0x809490629271976161b0726061b49764b654b054506264b1b6a161b460b4b6546152653264b1b6a1b6806370b6a761b460b48694a6536152653264b19041b6806370612060b48694918464b1a3b1b671703184b0612071baa5b4a1b461b460b474b164b154b140b1
private theorem box19941_15_gram69_checked : box19941_15_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram68_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram69_run (by decide +kernel)

private def box19941_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram68_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_15_gram70_run0 : Option (Grid 12) := box19941_15_gram70_run0Rows.map Grid.ofRows
private theorem box19941_15_gram70_run0_eq : (box19941_15_gram68_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_15_gram70_run0 := by decide +kernel

private theorem box19941_15_gram70_run : box19941_15_gram68_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_15_gram70_run0 :=
  box19941_15_gram70_run0_eq

def box19941_15_gram70 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_15_gram70_checked : box19941_15_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram68_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram70_run (by decide +kernel)

def box19941_15_gram68 : Tree 12 := .split 8 0xb671605250b174ba71ba81b3b073b731 4 11 (56386349537030) box19941_15_gram69 box19941_15_gram70
private theorem box19941_15_gram68_checked : box19941_15_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram67_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram68_run box19941_15_gram68_left_eq box19941_15_gram68_right_eq box19941_15_gram69_checked box19941_15_gram70_checked

private def box19941_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram67_right.bind (run row19941Orientation.signs 17 0x6540653060b46052653253b1b671b730613063205310605264b150b140b1b671b031))).map Grid.toRows)
private def box19941_15_gram71_run0 : Option (Grid 12) := box19941_15_gram71_run0Rows.map Grid.ofRows
private theorem box19941_15_gram71_run0_eq : (box19941_15_gram67_right.bind (run row19941Orientation.signs 17 0x6540653060b46052653253b1b671b730613063205310605264b150b140b1b671b031)) = box19941_15_gram71_run0 := by decide +kernel

private theorem box19941_15_gram71_run : box19941_15_gram67_right.bind (run row19941Orientation.signs 17 0x6540653060b46052653253b1b671b730613063205310605264b150b140b1b671b031) = box19941_15_gram71_run0 :=
  box19941_15_gram71_run0_eq

def box19941_15_gram71 : Tree 12 := .close 17 0x6540653060b46052653253b1b671b730613063205310605264b150b140b1b671b031
private theorem box19941_15_gram71_checked : box19941_15_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram67_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram71_run (by decide +kernel)

def box19941_15_gram67 : Tree 12 := .split 17 0x653265716320605270b150b1b073705175ba71baa5b4a1b4b65254b1b251b051b731 3 11 (-125781897624852) box19941_15_gram68 box19941_15_gram71
private theorem box19941_15_gram67_checked : box19941_15_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram65_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram67_run box19941_15_gram67_left_eq box19941_15_gram67_right_eq box19941_15_gram68_checked box19941_15_gram71_checked

def box19941_15_gram65 : Tree 12 := .split 0 0x0 1 11 (56386349537030) box19941_15_gram66 box19941_15_gram67
private theorem box19941_15_gram65_checked : box19941_15_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram65_run box19941_15_gram65_left_eq box19941_15_gram65_right_eq box19941_15_gram66_checked box19941_15_gram67_checked

def box19941_15_gram51 : Tree 12 := .split 0 0x0 4 11 (44820424855727) box19941_15_gram52 box19941_15_gram65
theorem box19941_15_gram51_checked : box19941_15_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram51_run box19941_15_gram51_left_eq box19941_15_gram51_right_eq box19941_15_gram52_checked box19941_15_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
