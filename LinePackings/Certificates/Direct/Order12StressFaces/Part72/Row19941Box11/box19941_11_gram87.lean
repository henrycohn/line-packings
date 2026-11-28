module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

/-! # Gram checks for row 19941 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram86_left.bind (run row19941Orientation.signs 2 0xb051b731))).map Grid.toRows)
private def box19941_11_gram87_run0 : Option (Grid 12) := box19941_11_gram87_run0Rows.map Grid.ofRows
private theorem box19941_11_gram87_run0_eq : (box19941_11_gram86_left.bind (run row19941Orientation.signs 2 0xb051b731)) = box19941_11_gram87_run0 := by decide +kernel

private theorem box19941_11_gram87_run : box19941_11_gram86_left.bind (run row19941Orientation.signs 2 0xb051b731) = box19941_11_gram87_run0 :=
  box19941_11_gram87_run0_eq

private def box19941_11_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram87_run0 0 0 4 11 (42833702452090) false).map Grid.toRows)
private def box19941_11_gram87_left : Option (Grid 12) := box19941_11_gram87_leftRows.map Grid.ofRows
private theorem box19941_11_gram87_left_eq : splitChild? row19941Orientation.signs box19941_11_gram87_run0 0 0 4 11 (42833702452090) false = box19941_11_gram87_left := by decide +kernel

private def box19941_11_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram87_run0 0 0 4 11 (42833702452090) true).map Grid.toRows)
private def box19941_11_gram87_right : Option (Grid 12) := box19941_11_gram87_rightRows.map Grid.ofRows
private theorem box19941_11_gram87_right_eq : splitChild? row19941Orientation.signs box19941_11_gram87_run0 0 0 4 11 (42833702452090) true = box19941_11_gram87_right := by decide +kernel

private def box19941_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram87_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_11_gram88_run0 : Option (Grid 12) := box19941_11_gram88_run0Rows.map Grid.ofRows
private theorem box19941_11_gram88_run0_eq : (box19941_11_gram87_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_11_gram88_run0 := by decide +kernel

private theorem box19941_11_gram88_run : box19941_11_gram87_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_11_gram88_run0 :=
  box19941_11_gram88_run0_eq

private def box19941_11_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram88_run0 0 0 3 11 (-125924476826763) false).map Grid.toRows)
private def box19941_11_gram88_left : Option (Grid 12) := box19941_11_gram88_leftRows.map Grid.ofRows
private theorem box19941_11_gram88_left_eq : splitChild? row19941Orientation.signs box19941_11_gram88_run0 0 0 3 11 (-125924476826763) false = box19941_11_gram88_left := by decide +kernel

private def box19941_11_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram88_run0 0 0 3 11 (-125924476826763) true).map Grid.toRows)
private def box19941_11_gram88_right : Option (Grid 12) := box19941_11_gram88_rightRows.map Grid.ofRows
private theorem box19941_11_gram88_right_eq : splitChild? row19941Orientation.signs box19941_11_gram88_run0 0 0 3 11 (-125924476826763) true = box19941_11_gram88_right := by decide +kernel

private def box19941_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram88_left.bind (run row19941Orientation.signs 19 0x64b0b6a7b671a6716152653263206052653250b1657171838173b073708193b887b381b3b731))).map Grid.toRows)
private def box19941_11_gram89_run0 : Option (Grid 12) := box19941_11_gram89_run0Rows.map Grid.ofRows
private theorem box19941_11_gram89_run0_eq : (box19941_11_gram88_left.bind (run row19941Orientation.signs 19 0x64b0b6a7b671a6716152653263206052653250b1657171838173b073708193b887b381b3b731)) = box19941_11_gram89_run0 := by decide +kernel

private theorem box19941_11_gram89_run : box19941_11_gram88_left.bind (run row19941Orientation.signs 19 0x64b0b6a7b671a6716152653263206052653250b1657171838173b073708193b887b381b3b731) = box19941_11_gram89_run0 :=
  box19941_11_gram89_run0_eq

private def box19941_11_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram89_run0 0 0 1 11 (77798873050951) false).map Grid.toRows)
private def box19941_11_gram89_left : Option (Grid 12) := box19941_11_gram89_leftRows.map Grid.ofRows
private theorem box19941_11_gram89_left_eq : splitChild? row19941Orientation.signs box19941_11_gram89_run0 0 0 1 11 (77798873050951) false = box19941_11_gram89_left := by decide +kernel

private def box19941_11_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram89_run0 0 0 1 11 (77798873050951) true).map Grid.toRows)
private def box19941_11_gram89_right : Option (Grid 12) := box19941_11_gram89_rightRows.map Grid.ofRows
private theorem box19941_11_gram89_right_eq : splitChild? row19941Orientation.signs box19941_11_gram89_run0 0 0 1 11 (77798873050951) true = box19941_11_gram89_right := by decide +kernel

private def box19941_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram89_left.bind (run row19941Orientation.signs 32 0x908480b390626052b051923184b093b091b08490b980b940652093b860b480949184908480b390625062b0519231903184b064b0b680b94093b8b6a760b486949184906250626052a6b1b051923184b064b0b680b9406520612060b486949184906250626052b0519231903184b064b0b6806520b6a761b460b4869491845062a671b05184b064b0b6806120b6a760b48694b6545062a671b05164b06120b6a760b45062a67164b06120b6a760b4b654a67164b06120b6a760b4b65460526532a67164b06320612060b4b65464b0b6a76052653250b140b1b671a67184b063206120a1b460b4b073b652605254b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_11_gram90_run0 : Option (Grid 12) := box19941_11_gram90_run0Rows.map Grid.ofRows
private theorem box19941_11_gram90_run0_eq : (box19941_11_gram89_left.bind (run row19941Orientation.signs 32 0x908480b390626052b051923184b093b091b08490b980b940652093b860b480949184908480b390625062b0519231903184b064b0b680b94093b8b6a760b486949184906250626052a6b1b051923184b064b0b680b9406520612060b486949184906250626052b0519231903184b064b0b6806520b6a761b460b4869491845062a671b05184b064b0b6806120b6a760b48694b6545062a671b05164b06120b6a760b45062a67164b06120b6a760b4b654a67164b06120b6a760b4b65460526532a67164b06320612060b4b65464b0b6a76052653250b140b1b671a67184b063206120a1b460b4b073b652605254b150b140b1b671b251b051b731)) = box19941_11_gram90_run0 := by decide +kernel

private def box19941_11_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram90_run0.bind (run row19941Orientation.signs 32 0x908480b390626052b051923184b093b091b08490b980b940652093b860b480949184908480b390625062b0519231903184b064b0b680b94093b8b6a760b486949184906250626052a6b1b051923184b064b0b680b9406520612060b486949184906250626052b0519231903184b064b0b6806520b6a761b460b4869491845062a671b05184b064b0b6806120b6a760b48694b6545062a671b05164b06120b6a760b45062a67164b06120b6a760b4b654a67164b06120b6a760b4))).map Grid.toRows)
private def box19941_11_gram90_run32 : Option (Grid 12) := box19941_11_gram90_run32Rows.map Grid.ofRows
private theorem box19941_11_gram90_run32_eq : (box19941_11_gram90_run0.bind (run row19941Orientation.signs 32 0x908480b390626052b051923184b093b091b08490b980b940652093b860b480949184908480b390625062b0519231903184b064b0b680b94093b8b6a760b486949184906250626052a6b1b051923184b064b0b680b9406520612060b486949184906250626052b0519231903184b064b0b6806520b6a761b460b4869491845062a671b05184b064b0b6806120b6a760b48694b6545062a671b05164b06120b6a760b45062a67164b06120b6a760b4b654a67164b06120b6a760b4)) = box19941_11_gram90_run32 := by decide +kernel

private def box19941_11_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram90_run32.bind (run row19941Orientation.signs 32 0x908480b390626052b051923184b093b091b08490b980b940652093b860b480949184908480b390625062b0519231903184b064b0b680b94093b8b6a760b486949184906250626052a6b1b051923184b064b0b680b9406520612060b486949184906250626052b0519231903184b064b0b6806520b6a761b460b4))).map Grid.toRows)
private def box19941_11_gram90_run64 : Option (Grid 12) := box19941_11_gram90_run64Rows.map Grid.ofRows
private theorem box19941_11_gram90_run64_eq : (box19941_11_gram90_run32.bind (run row19941Orientation.signs 32 0x908480b390626052b051923184b093b091b08490b980b940652093b860b480949184908480b390625062b0519231903184b064b0b680b94093b8b6a760b486949184906250626052a6b1b051923184b064b0b680b9406520612060b486949184906250626052b0519231903184b064b0b6806520b6a761b460b4)) = box19941_11_gram90_run64 := by decide +kernel

private def box19941_11_gram90_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram90_run64.bind (run row19941Orientation.signs 29 0x908480b390626052b051923184b093b091b08490b980b940652093b860b480949184908480b390625062b0519231903184b064b0b680b94093b8))).map Grid.toRows)
private def box19941_11_gram90_run96 : Option (Grid 12) := box19941_11_gram90_run96Rows.map Grid.ofRows
private theorem box19941_11_gram90_run96_eq : (box19941_11_gram90_run64.bind (run row19941Orientation.signs 29 0x908480b390626052b051923184b093b091b08490b980b940652093b860b480949184908480b390625062b0519231903184b064b0b680b94093b8)) = box19941_11_gram90_run96 := by decide +kernel

private theorem box19941_11_gram90_run : box19941_11_gram89_left.bind (run row19941Orientation.signs 125 0x908480b390626052b051923184b093b091b08490b980b940652093b860b480949184908480b390625062b0519231903184b064b0b680b94093b8b6a760b486949184906250626052a6b1b051923184b064b0b680b9406520612060b486949184906250626052b0519231903184b064b0b6806520b6a761b460b4869491845062a671b05184b064b0b6806120b6a760b48694b6545062a671b05164b06120b6a760b45062a67164b06120b6a760b4b654a67164b06120b6a760b4b65460526532a67164b06320612060b4b65464b0b6a76052653250b140b1b671a67184b063206120a1b460b4b073b652605254b150b140b1b671b251b051b731) = box19941_11_gram90_run96 :=
  run_from_eq row19941Orientation.signs 32 93 0x908480b390626052b051923184b093b091b08490b980b940652093b860b480949184908480b390625062b0519231903184b064b0b680b94093b8b6a760b486949184906250626052a6b1b051923184b064b0b680b9406520612060b486949184906250626052b0519231903184b064b0b6806520b6a761b460b4869491845062a671b05184b064b0b6806120b6a760b48694b6545062a671b05164b06120b6a760b45062a67164b06120b6a760b4b654a67164b06120b6a760b4b65460526532a67164b06320612060b4b65464b0b6a76052653250b140b1b671a67184b063206120a1b460b4b073b652605254b150b140b1b671b251b051b731 box19941_11_gram90_run0_eq (run_from_eq row19941Orientation.signs 32 61 0x908480b390626052b051923184b093b091b08490b980b940652093b860b480949184908480b390625062b0519231903184b064b0b680b94093b8b6a760b486949184906250626052a6b1b051923184b064b0b680b9406520612060b486949184906250626052b0519231903184b064b0b6806520b6a761b460b4869491845062a671b05184b064b0b6806120b6a760b48694b6545062a671b05164b06120b6a760b45062a67164b06120b6a760b4b654a67164b06120b6a760b4 box19941_11_gram90_run32_eq (run_from_eq row19941Orientation.signs 32 29 0x908480b390626052b051923184b093b091b08490b980b940652093b860b480949184908480b390625062b0519231903184b064b0b680b94093b8b6a760b486949184906250626052a6b1b051923184b064b0b680b9406520612060b486949184906250626052b0519231903184b064b0b6806520b6a761b460b4 box19941_11_gram90_run64_eq (box19941_11_gram90_run96_eq)))

def box19941_11_gram90 : Tree 12 := .close 125 0x908480b390626052b051923184b093b091b08490b980b940652093b860b480949184908480b390625062b0519231903184b064b0b680b94093b8b6a760b486949184906250626052a6b1b051923184b064b0b680b9406520612060b486949184906250626052b0519231903184b064b0b6806520b6a761b460b4869491845062a671b05184b064b0b6806120b6a760b48694b6545062a671b05164b06120b6a760b45062a67164b06120b6a760b4b654a67164b06120b6a760b4b65460526532a67164b06320612060b4b65464b0b6a76052653250b140b1b671a67184b063206120a1b460b4b073b652605254b150b140b1b671b251b051b731
private theorem box19941_11_gram90_checked : box19941_11_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram89_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram90_run (by decide +kernel)

private def box19941_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram89_right.bind (run row19941Orientation.signs 32 0x809480a39062a081927172619031403184b0618021303210a0b460b486949184a8b3718372532153605250b197814371a34175318031403184b064b0b6a7a1b487b3a1b381b371b353b143b140b1b671b731b031))).map Grid.toRows)
private def box19941_11_gram91_run0 : Option (Grid 12) := box19941_11_gram91_run0Rows.map Grid.ofRows
private theorem box19941_11_gram91_run0_eq : (box19941_11_gram89_right.bind (run row19941Orientation.signs 32 0x809480a39062a081927172619031403184b0618021303210a0b460b486949184a8b3718372532153605250b197814371a34175318031403184b064b0b6a7a1b487b3a1b381b371b353b143b140b1b671b731b031)) = box19941_11_gram91_run0 := by decide +kernel

private def box19941_11_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram91_run0.bind (run row19941Orientation.signs 10 0x809480a39062a081927172619031403184b06180))).map Grid.toRows)
private def box19941_11_gram91_run32 : Option (Grid 12) := box19941_11_gram91_run32Rows.map Grid.ofRows
private theorem box19941_11_gram91_run32_eq : (box19941_11_gram91_run0.bind (run row19941Orientation.signs 10 0x809480a39062a081927172619031403184b06180)) = box19941_11_gram91_run32 := by decide +kernel

private theorem box19941_11_gram91_run : box19941_11_gram89_right.bind (run row19941Orientation.signs 42 0x809480a39062a081927172619031403184b0618021303210a0b460b486949184a8b3718372532153605250b197814371a34175318031403184b064b0b6a7a1b487b3a1b381b371b353b143b140b1b671b731b031) = box19941_11_gram91_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x809480a39062a081927172619031403184b0618021303210a0b460b486949184a8b3718372532153605250b197814371a34175318031403184b064b0b6a7a1b487b3a1b381b371b353b143b140b1b671b731b031 box19941_11_gram91_run0_eq (box19941_11_gram91_run32_eq)

def box19941_11_gram91 : Tree 12 := .close 42 0x809480a39062a081927172619031403184b0618021303210a0b460b486949184a8b3718372532153605250b197814371a34175318031403184b064b0b6a7a1b487b3a1b381b371b353b143b140b1b671b731b031
private theorem box19941_11_gram91_checked : box19941_11_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram89_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram91_run (by decide +kernel)

def box19941_11_gram89 : Tree 12 := .split 19 0x64b0b6a7b671a6716152653263206052653250b1657171838173b073708193b887b381b3b731 1 11 (77798873050951) box19941_11_gram90 box19941_11_gram91
private theorem box19941_11_gram89_checked : box19941_11_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram88_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram89_run box19941_11_gram89_left_eq box19941_11_gram89_right_eq box19941_11_gram90_checked box19941_11_gram91_checked

private def box19941_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram88_right.bind (run row19941Orientation.signs 7 0x605250b18173b073708187b381b3))).map Grid.toRows)
private def box19941_11_gram92_run0 : Option (Grid 12) := box19941_11_gram92_run0Rows.map Grid.ofRows
private theorem box19941_11_gram92_run0_eq : (box19941_11_gram88_right.bind (run row19941Orientation.signs 7 0x605250b18173b073708187b381b3)) = box19941_11_gram92_run0 := by decide +kernel

private theorem box19941_11_gram92_run : box19941_11_gram88_right.bind (run row19941Orientation.signs 7 0x605250b18173b073708187b381b3) = box19941_11_gram92_run0 :=
  box19941_11_gram92_run0_eq

private def box19941_11_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram92_run0 0 0 1 11 (77798873050951) false).map Grid.toRows)
private def box19941_11_gram92_left : Option (Grid 12) := box19941_11_gram92_leftRows.map Grid.ofRows
private theorem box19941_11_gram92_left_eq : splitChild? row19941Orientation.signs box19941_11_gram92_run0 0 0 1 11 (77798873050951) false = box19941_11_gram92_left := by decide +kernel

private def box19941_11_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram92_run0 0 0 1 11 (77798873050951) true).map Grid.toRows)
private def box19941_11_gram92_right : Option (Grid 12) := box19941_11_gram92_rightRows.map Grid.ofRows
private theorem box19941_11_gram92_right_eq : splitChild? row19941Orientation.signs box19941_11_gram92_run0 0 0 1 11 (77798873050951) true = box19941_11_gram92_right := by decide +kernel

private def box19941_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram92_left.bind (run row19941Orientation.signs 32 0xb6a7b654a671612060b464b0b6a7b654a671612060b464b0b6a76052653250b140b1a671b680b7306320612060b48694b0736052653250b140b1b67184b064b0b7306320612060b4b0736052653250b140b1b671435164b0b7306320a1b4b073b65261526052653254b170b150b1b671b251b051b7316320))).map Grid.toRows)
private def box19941_11_gram93_run0 : Option (Grid 12) := box19941_11_gram93_run0Rows.map Grid.ofRows
private theorem box19941_11_gram93_run0_eq : (box19941_11_gram92_left.bind (run row19941Orientation.signs 32 0xb6a7b654a671612060b464b0b6a7b654a671612060b464b0b6a76052653250b140b1a671b680b7306320612060b48694b0736052653250b140b1b67184b064b0b7306320612060b4b0736052653250b140b1b671435164b0b7306320a1b4b073b65261526052653254b170b150b1b671b251b051b7316320)) = box19941_11_gram93_run0 := by decide +kernel

private def box19941_11_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram93_run0.bind (run row19941Orientation.signs 28 0xb6a7b654a671612060b464b0b6a7b654a671612060b464b0b6a76052653250b140b1a671b680b7306320612060b48694b0736052653250b1))).map Grid.toRows)
private def box19941_11_gram93_run32 : Option (Grid 12) := box19941_11_gram93_run32Rows.map Grid.ofRows
private theorem box19941_11_gram93_run32_eq : (box19941_11_gram93_run0.bind (run row19941Orientation.signs 28 0xb6a7b654a671612060b464b0b6a7b654a671612060b464b0b6a76052653250b140b1a671b680b7306320612060b48694b0736052653250b1)) = box19941_11_gram93_run32 := by decide +kernel

private theorem box19941_11_gram93_run : box19941_11_gram92_left.bind (run row19941Orientation.signs 60 0xb6a7b654a671612060b464b0b6a7b654a671612060b464b0b6a76052653250b140b1a671b680b7306320612060b48694b0736052653250b140b1b67184b064b0b7306320612060b4b0736052653250b140b1b671435164b0b7306320a1b4b073b65261526052653254b170b150b1b671b251b051b7316320) = box19941_11_gram93_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0xb6a7b654a671612060b464b0b6a7b654a671612060b464b0b6a76052653250b140b1a671b680b7306320612060b48694b0736052653250b140b1b67184b064b0b7306320612060b4b0736052653250b140b1b671435164b0b7306320a1b4b073b65261526052653254b170b150b1b671b251b051b7316320 box19941_11_gram93_run0_eq (box19941_11_gram93_run32_eq)

private def box19941_11_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram93_run32 0 0 4 11 (31178645585803) false).map Grid.toRows)
private def box19941_11_gram93_left : Option (Grid 12) := box19941_11_gram93_leftRows.map Grid.ofRows
private theorem box19941_11_gram93_left_eq : splitChild? row19941Orientation.signs box19941_11_gram93_run32 0 0 4 11 (31178645585803) false = box19941_11_gram93_left := by decide +kernel

private def box19941_11_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram93_run32 0 0 4 11 (31178645585803) true).map Grid.toRows)
private def box19941_11_gram93_right : Option (Grid 12) := box19941_11_gram93_rightRows.map Grid.ofRows
private theorem box19941_11_gram93_right_eq : splitChild? row19941Orientation.signs box19941_11_gram93_run32 0 0 4 11 (31178645585803) true = box19941_11_gram93_right := by decide +kernel

private def box19941_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram93_left.bind (run row19941Orientation.signs 24 0x809480a39062a34192319031403184b09384a8b3a0b343b1a0b14351a051a341403143baa5b4a1b460b4918454b184b0))).map Grid.toRows)
private def box19941_11_gram94_run0 : Option (Grid 12) := box19941_11_gram94_run0Rows.map Grid.ofRows
private theorem box19941_11_gram94_run0_eq : (box19941_11_gram93_left.bind (run row19941Orientation.signs 24 0x809480a39062a34192319031403184b09384a8b3a0b343b1a0b14351a051a341403143baa5b4a1b460b4918454b184b0)) = box19941_11_gram94_run0 := by decide +kernel

private theorem box19941_11_gram94_run : box19941_11_gram93_left.bind (run row19941Orientation.signs 24 0x809480a39062a34192319031403184b09384a8b3a0b343b1a0b14351a051a341403143baa5b4a1b460b4918454b184b0) = box19941_11_gram94_run0 :=
  box19941_11_gram94_run0_eq

def box19941_11_gram94 : Tree 12 := .close 24 0x809480a39062a34192319031403184b09384a8b3a0b343b1a0b14351a051a341403143baa5b4a1b460b4918454b184b0
private theorem box19941_11_gram94_checked : box19941_11_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram93_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram94_run (by decide +kernel)

private def box19941_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram93_right.bind (run row19941Orientation.signs 32 0x631060b461a4b054b6a3b063506260526532a6b1a34164b063b043b061b0b640b630b6a760b4a654b05450626052a6b164b0b6806520a5b4a1b461b460b4869454b140b184b064b0))).map Grid.toRows)
private def box19941_11_gram95_run0 : Option (Grid 12) := box19941_11_gram95_run0Rows.map Grid.ofRows
private theorem box19941_11_gram95_run0_eq : (box19941_11_gram93_right.bind (run row19941Orientation.signs 32 0x631060b461a4b054b6a3b063506260526532a6b1a34164b063b043b061b0b640b630b6a760b4a654b05450626052a6b164b0b6806520a5b4a1b461b460b4869454b140b184b064b0)) = box19941_11_gram95_run0 := by decide +kernel

private def box19941_11_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram95_run0.bind (run row19941Orientation.signs 4 0x631060b461a4b054))).map Grid.toRows)
private def box19941_11_gram95_run32 : Option (Grid 12) := box19941_11_gram95_run32Rows.map Grid.ofRows
private theorem box19941_11_gram95_run32_eq : (box19941_11_gram95_run0.bind (run row19941Orientation.signs 4 0x631060b461a4b054)) = box19941_11_gram95_run32 := by decide +kernel

private theorem box19941_11_gram95_run : box19941_11_gram93_right.bind (run row19941Orientation.signs 36 0x631060b461a4b054b6a3b063506260526532a6b1a34164b063b043b061b0b640b630b6a760b4a654b05450626052a6b164b0b6806520a5b4a1b461b460b4869454b140b184b064b0) = box19941_11_gram95_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x631060b461a4b054b6a3b063506260526532a6b1a34164b063b043b061b0b640b630b6a760b4a654b05450626052a6b164b0b6806520a5b4a1b461b460b4869454b140b184b064b0 box19941_11_gram95_run0_eq (box19941_11_gram95_run32_eq)

def box19941_11_gram95 : Tree 12 := .close 36 0x631060b461a4b054b6a3b063506260526532a6b1a34164b063b043b061b0b640b630b6a760b4a654b05450626052a6b164b0b6806520a5b4a1b461b460b4869454b140b184b064b0
private theorem box19941_11_gram95_checked : box19941_11_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram93_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram95_run (by decide +kernel)

def box19941_11_gram93 : Tree 12 := .split 60 0xb6a7b654a671612060b464b0b6a7b654a671612060b464b0b6a76052653250b140b1a671b680b7306320612060b48694b0736052653250b140b1b67184b064b0b7306320612060b4b0736052653250b140b1b671435164b0b7306320a1b4b073b65261526052653254b170b150b1b671b251b051b7316320 4 11 (31178645585803) box19941_11_gram94 box19941_11_gram95
private theorem box19941_11_gram93_checked : box19941_11_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram92_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram93_run box19941_11_gram93_left_eq box19941_11_gram93_right_eq box19941_11_gram94_checked box19941_11_gram95_checked

private def box19941_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram92_right.bind (run row19941Orientation.signs 32 0x409884968694809486b380b3b6a3b063906264b063b0b6a79265906560b49564b654a6b3605265329571954164b063b0b630b6a760b49184b6546052a632403184b064b0b68043bab6a78694a653a2536532a341403184b064b0632043bab6a76052653250b1b671a671435163206120a2b5a5b4a1b480b3b0736052653254b170b150b1b251b051b7316320))).map Grid.toRows)
private def box19941_11_gram96_run0 : Option (Grid 12) := box19941_11_gram96_run0Rows.map Grid.ofRows
private theorem box19941_11_gram96_run0_eq : (box19941_11_gram92_right.bind (run row19941Orientation.signs 32 0x409884968694809486b380b3b6a3b063906264b063b0b6a79265906560b49564b654a6b3605265329571954164b063b0b630b6a760b49184b6546052a632403184b064b0b68043bab6a78694a653a2536532a341403184b064b0632043bab6a76052653250b1b671a671435163206120a2b5a5b4a1b480b3b0736052653254b170b150b1b251b051b7316320)) = box19941_11_gram96_run0 := by decide +kernel

private def box19941_11_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram96_run0.bind (run row19941Orientation.signs 32 0x409884968694809486b380b3b6a3b063906264b063b0b6a79265906560b49564b654a6b3605265329571954164b063b0b630b6a760b49184b6546052a632403184b064b0b68043bab6a78694))).map Grid.toRows)
private def box19941_11_gram96_run32 : Option (Grid 12) := box19941_11_gram96_run32Rows.map Grid.ofRows
private theorem box19941_11_gram96_run32_eq : (box19941_11_gram96_run0.bind (run row19941Orientation.signs 32 0x409884968694809486b380b3b6a3b063906264b063b0b6a79265906560b49564b654a6b3605265329571954164b063b0b630b6a760b49184b6546052a632403184b064b0b68043bab6a78694)) = box19941_11_gram96_run32 := by decide +kernel

private def box19941_11_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram96_run32.bind (run row19941Orientation.signs 6 0x409884968694809486b380b3))).map Grid.toRows)
private def box19941_11_gram96_run64 : Option (Grid 12) := box19941_11_gram96_run64Rows.map Grid.ofRows
private theorem box19941_11_gram96_run64_eq : (box19941_11_gram96_run32.bind (run row19941Orientation.signs 6 0x409884968694809486b380b3)) = box19941_11_gram96_run64 := by decide +kernel

private theorem box19941_11_gram96_run : box19941_11_gram92_right.bind (run row19941Orientation.signs 70 0x409884968694809486b380b3b6a3b063906264b063b0b6a79265906560b49564b654a6b3605265329571954164b063b0b630b6a760b49184b6546052a632403184b064b0b68043bab6a78694a653a2536532a341403184b064b0632043bab6a76052653250b1b671a671435163206120a2b5a5b4a1b480b3b0736052653254b170b150b1b251b051b7316320) = box19941_11_gram96_run64 :=
  run_from_eq row19941Orientation.signs 32 38 0x409884968694809486b380b3b6a3b063906264b063b0b6a79265906560b49564b654a6b3605265329571954164b063b0b630b6a760b49184b6546052a632403184b064b0b68043bab6a78694a653a2536532a341403184b064b0632043bab6a76052653250b1b671a671435163206120a2b5a5b4a1b480b3b0736052653254b170b150b1b251b051b7316320 box19941_11_gram96_run0_eq (run_from_eq row19941Orientation.signs 32 6 0x409884968694809486b380b3b6a3b063906264b063b0b6a79265906560b49564b654a6b3605265329571954164b063b0b630b6a760b49184b6546052a632403184b064b0b68043bab6a78694 box19941_11_gram96_run32_eq (box19941_11_gram96_run64_eq))

def box19941_11_gram96 : Tree 12 := .close 70 0x409884968694809486b380b3b6a3b063906264b063b0b6a79265906560b49564b654a6b3605265329571954164b063b0b630b6a760b49184b6546052a632403184b064b0b68043bab6a78694a653a2536532a341403184b064b0632043bab6a76052653250b1b671a671435163206120a2b5a5b4a1b480b3b0736052653254b170b150b1b251b051b7316320
private theorem box19941_11_gram96_checked : box19941_11_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram92_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram96_run (by decide +kernel)

def box19941_11_gram92 : Tree 12 := .split 7 0x605250b18173b073708187b381b3 1 11 (77798873050951) box19941_11_gram93 box19941_11_gram96
private theorem box19941_11_gram92_checked : box19941_11_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram88_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram92_run box19941_11_gram92_left_eq box19941_11_gram92_right_eq box19941_11_gram93_checked box19941_11_gram96_checked

def box19941_11_gram88 : Tree 12 := .split 1 0xa1b4 3 11 (-125924476826763) box19941_11_gram89 box19941_11_gram92
private theorem box19941_11_gram88_checked : box19941_11_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram87_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram88_run box19941_11_gram88_left_eq box19941_11_gram88_right_eq box19941_11_gram89_checked box19941_11_gram92_checked

private def box19941_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram87_right.bind (run row19941Orientation.signs 6 0x70b474ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_11_gram97_run0 : Option (Grid 12) := box19941_11_gram97_run0Rows.map Grid.ofRows
private theorem box19941_11_gram97_run0_eq : (box19941_11_gram87_right.bind (run row19941Orientation.signs 6 0x70b474ba71baa5b4a1b454b1)) = box19941_11_gram97_run0 := by decide +kernel

private theorem box19941_11_gram97_run : box19941_11_gram87_right.bind (run row19941Orientation.signs 6 0x70b474ba71baa5b4a1b454b1) = box19941_11_gram97_run0 :=
  box19941_11_gram97_run0_eq

private def box19941_11_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram97_run0 0 0 3 11 (-125924476826763) false).map Grid.toRows)
private def box19941_11_gram97_left : Option (Grid 12) := box19941_11_gram97_leftRows.map Grid.ofRows
private theorem box19941_11_gram97_left_eq : splitChild? row19941Orientation.signs box19941_11_gram97_run0 0 0 3 11 (-125924476826763) false = box19941_11_gram97_left := by decide +kernel

private def box19941_11_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram97_run0 0 0 3 11 (-125924476826763) true).map Grid.toRows)
private def box19941_11_gram97_right : Option (Grid 12) := box19941_11_gram97_rightRows.map Grid.ofRows
private theorem box19941_11_gram97_right_eq : splitChild? row19941Orientation.signs box19941_11_gram97_run0 0 0 3 11 (-125924476826763) true = box19941_11_gram97_right := by decide +kernel

private def box19941_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram97_left.bind (run row19941Orientation.signs 30 0x61b460b4b6a7a67464b1b671612061b460b464b1b671b6a7a6536152653243b063206052653250b140b1b0737081657174ba71baa3b787b381b3b731))).map Grid.toRows)
private def box19941_11_gram98_run0 : Option (Grid 12) := box19941_11_gram98_run0Rows.map Grid.ofRows
private theorem box19941_11_gram98_run0_eq : (box19941_11_gram97_left.bind (run row19941Orientation.signs 30 0x61b460b4b6a7a67464b1b671612061b460b464b1b671b6a7a6536152653243b063206052653250b140b1b0737081657174ba71baa3b787b381b3b731)) = box19941_11_gram98_run0 := by decide +kernel

private theorem box19941_11_gram98_run : box19941_11_gram97_left.bind (run row19941Orientation.signs 30 0x61b460b4b6a7a67464b1b671612061b460b464b1b671b6a7a6536152653243b063206052653250b140b1b0737081657174ba71baa3b787b381b3b731) = box19941_11_gram98_run0 :=
  box19941_11_gram98_run0_eq

private def box19941_11_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram98_run0 0 0 1 11 (77798873050951) false).map Grid.toRows)
private def box19941_11_gram98_left : Option (Grid 12) := box19941_11_gram98_leftRows.map Grid.ofRows
private theorem box19941_11_gram98_left_eq : splitChild? row19941Orientation.signs box19941_11_gram98_run0 0 0 1 11 (77798873050951) false = box19941_11_gram98_left := by decide +kernel

private def box19941_11_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram98_run0 0 0 1 11 (77798873050951) true).map Grid.toRows)
private def box19941_11_gram98_right : Option (Grid 12) := box19941_11_gram98_rightRows.map Grid.ofRows
private theorem box19941_11_gram98_right_eq : splitChild? row19941Orientation.signs box19941_11_gram98_run0 0 0 1 11 (77798873050951) true = box19941_11_gram98_right := by decide +kernel

private def box19941_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram98_left.bind (run row19941Orientation.signs 32 0x809490629271976161b460b49764b6546532726164b0b68063706120b6a761b460b486949184a6748073605264b150b1b671703184b0612074ba71bab6a7a1b461b460b4a67487b374b164b140b1b671b051b7316120))).map Grid.toRows)
private def box19941_11_gram99_run0 : Option (Grid 12) := box19941_11_gram99_run0Rows.map Grid.ofRows
private theorem box19941_11_gram99_run0_eq : (box19941_11_gram98_left.bind (run row19941Orientation.signs 32 0x809490629271976161b460b49764b6546532726164b0b68063706120b6a761b460b486949184a6748073605264b150b1b671703184b0612074ba71bab6a7a1b461b460b4a67487b374b164b140b1b671b051b7316120)) = box19941_11_gram99_run0 := by decide +kernel

private def box19941_11_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram99_run0.bind (run row19941Orientation.signs 11 0x809490629271976161b460b49764b6546532726164b0))).map Grid.toRows)
private def box19941_11_gram99_run32 : Option (Grid 12) := box19941_11_gram99_run32Rows.map Grid.ofRows
private theorem box19941_11_gram99_run32_eq : (box19941_11_gram99_run0.bind (run row19941Orientation.signs 11 0x809490629271976161b460b49764b6546532726164b0)) = box19941_11_gram99_run32 := by decide +kernel

private theorem box19941_11_gram99_run : box19941_11_gram98_left.bind (run row19941Orientation.signs 43 0x809490629271976161b460b49764b6546532726164b0b68063706120b6a761b460b486949184a6748073605264b150b1b671703184b0612074ba71bab6a7a1b461b460b4a67487b374b164b140b1b671b051b7316120) = box19941_11_gram99_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x809490629271976161b460b49764b6546532726164b0b68063706120b6a761b460b486949184a6748073605264b150b1b671703184b0612074ba71bab6a7a1b461b460b4a67487b374b164b140b1b671b051b7316120 box19941_11_gram99_run0_eq (box19941_11_gram99_run32_eq)

def box19941_11_gram99 : Tree 12 := .close 43 0x809490629271976161b460b49764b6546532726164b0b68063706120b6a761b460b486949184a6748073605264b150b1b671703184b0612074ba71bab6a7a1b461b460b4a67487b374b164b140b1b671b051b7316120
private theorem box19941_11_gram99_checked : box19941_11_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram98_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram99_run (by decide +kernel)

private def box19941_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram98_right.bind (run row19941Orientation.signs 28 0x61b5b6a561b4a563a6536532a5b164b063b0b6303210a3b7b6a7a1b460b4b07321536052a6b164b153b150b140b1b671b341b731b0316120))).map Grid.toRows)
private def box19941_11_gram100_run0 : Option (Grid 12) := box19941_11_gram100_run0Rows.map Grid.ofRows
private theorem box19941_11_gram100_run0_eq : (box19941_11_gram98_right.bind (run row19941Orientation.signs 28 0x61b5b6a561b4a563a6536532a5b164b063b0b6303210a3b7b6a7a1b460b4b07321536052a6b164b153b150b140b1b671b341b731b0316120)) = box19941_11_gram100_run0 := by decide +kernel

private theorem box19941_11_gram100_run : box19941_11_gram98_right.bind (run row19941Orientation.signs 28 0x61b5b6a561b4a563a6536532a5b164b063b0b6303210a3b7b6a7a1b460b4b07321536052a6b164b153b150b140b1b671b341b731b0316120) = box19941_11_gram100_run0 :=
  box19941_11_gram100_run0_eq

def box19941_11_gram100 : Tree 12 := .close 28 0x61b5b6a561b4a563a6536532a5b164b063b0b6303210a3b7b6a7a1b460b4b07321536052a6b164b153b150b140b1b671b341b731b0316120
private theorem box19941_11_gram100_checked : box19941_11_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram98_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram100_run (by decide +kernel)

def box19941_11_gram98 : Tree 12 := .split 30 0x61b460b4b6a7a67464b1b671612061b460b464b1b671b6a7a6536152653243b063206052653250b140b1b0737081657174ba71baa3b787b381b3b731 1 11 (77798873050951) box19941_11_gram99 box19941_11_gram100
private theorem box19941_11_gram98_checked : box19941_11_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram97_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram98_run box19941_11_gram98_left_eq box19941_11_gram98_right_eq box19941_11_gram99_checked box19941_11_gram100_checked

private def box19941_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram97_right.bind (run row19941Orientation.signs 21 0xb073632061526052653270b150b16320b0736052653270b150b16320b07370b1b073605250b170b4b073))).map Grid.toRows)
private def box19941_11_gram101_run0 : Option (Grid 12) := box19941_11_gram101_run0Rows.map Grid.ofRows
private theorem box19941_11_gram101_run0_eq : (box19941_11_gram97_right.bind (run row19941Orientation.signs 21 0xb073632061526052653270b150b16320b0736052653270b150b16320b07370b1b073605250b170b4b073)) = box19941_11_gram101_run0 := by decide +kernel

private theorem box19941_11_gram101_run : box19941_11_gram97_right.bind (run row19941Orientation.signs 21 0xb073632061526052653270b150b16320b0736052653270b150b16320b07370b1b073605250b170b4b073) = box19941_11_gram101_run0 :=
  box19941_11_gram101_run0_eq

private def box19941_11_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram101_run0 0 0 1 11 (77798873050951) false).map Grid.toRows)
private def box19941_11_gram101_left : Option (Grid 12) := box19941_11_gram101_leftRows.map Grid.ofRows
private theorem box19941_11_gram101_left_eq : splitChild? row19941Orientation.signs box19941_11_gram101_run0 0 0 1 11 (77798873050951) false = box19941_11_gram101_left := by decide +kernel

private def box19941_11_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram101_run0 0 0 1 11 (77798873050951) true).map Grid.toRows)
private def box19941_11_gram101_right : Option (Grid 12) := box19941_11_gram101_rightRows.map Grid.ofRows
private theorem box19941_11_gram101_right_eq : splitChild? row19941Orientation.signs box19941_11_gram101_run0 0 0 1 11 (77798873050951) true = box19941_11_gram101_right := by decide +kernel

private def box19941_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram101_left.bind (run row19941Orientation.signs 32 0x10b3b063b6a1b061b05163b061b0b640b6a761b460b4b654b054506260526532a6b150b140b1b6a164b063b061b0b6806370b6a761b460b48694a6b184b064b0b6806120b6a761b460b48694b073a6536052653250b140b1b671a341703184b064b0b730632071bab6a7b073a65360526532a5b150b140b1b6714351b73063206120a1b4b073605254b1a3b170b150b1b051b731))).map Grid.toRows)
private def box19941_11_gram102_run0 : Option (Grid 12) := box19941_11_gram102_run0Rows.map Grid.ofRows
private theorem box19941_11_gram102_run0_eq : (box19941_11_gram101_left.bind (run row19941Orientation.signs 32 0x10b3b063b6a1b061b05163b061b0b640b6a761b460b4b654b054506260526532a6b150b140b1b6a164b063b061b0b6806370b6a761b460b48694a6b184b064b0b6806120b6a761b460b48694b073a6536052653250b140b1b671a341703184b064b0b730632071bab6a7b073a65360526532a5b150b140b1b6714351b73063206120a1b4b073605254b1a3b170b150b1b051b731)) = box19941_11_gram102_run0 := by decide +kernel

private def box19941_11_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram102_run0.bind (run row19941Orientation.signs 32 0x10b3b063b6a1b061b05163b061b0b640b6a761b460b4b654b054506260526532a6b150b140b1b6a164b063b061b0b6806370b6a761b460b48694a6b184b064b0b6806120b6a761b460b48694b073a65360526532))).map Grid.toRows)
private def box19941_11_gram102_run32 : Option (Grid 12) := box19941_11_gram102_run32Rows.map Grid.ofRows
private theorem box19941_11_gram102_run32_eq : (box19941_11_gram102_run0.bind (run row19941Orientation.signs 32 0x10b3b063b6a1b061b05163b061b0b640b6a761b460b4b654b054506260526532a6b150b140b1b6a164b063b061b0b6806370b6a761b460b48694a6b184b064b0b6806120b6a761b460b48694b073a65360526532)) = box19941_11_gram102_run32 := by decide +kernel

private def box19941_11_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram102_run32.bind (run row19941Orientation.signs 10 0x10b3b063b6a1b061b05163b061b0b640b6a761b4))).map Grid.toRows)
private def box19941_11_gram102_run64 : Option (Grid 12) := box19941_11_gram102_run64Rows.map Grid.ofRows
private theorem box19941_11_gram102_run64_eq : (box19941_11_gram102_run32.bind (run row19941Orientation.signs 10 0x10b3b063b6a1b061b05163b061b0b640b6a761b4)) = box19941_11_gram102_run64 := by decide +kernel

private theorem box19941_11_gram102_run : box19941_11_gram101_left.bind (run row19941Orientation.signs 74 0x10b3b063b6a1b061b05163b061b0b640b6a761b460b4b654b054506260526532a6b150b140b1b6a164b063b061b0b6806370b6a761b460b48694a6b184b064b0b6806120b6a761b460b48694b073a6536052653250b140b1b671a341703184b064b0b730632071bab6a7b073a65360526532a5b150b140b1b6714351b73063206120a1b4b073605254b1a3b170b150b1b051b731) = box19941_11_gram102_run64 :=
  run_from_eq row19941Orientation.signs 32 42 0x10b3b063b6a1b061b05163b061b0b640b6a761b460b4b654b054506260526532a6b150b140b1b6a164b063b061b0b6806370b6a761b460b48694a6b184b064b0b6806120b6a761b460b48694b073a6536052653250b140b1b671a341703184b064b0b730632071bab6a7b073a65360526532a5b150b140b1b6714351b73063206120a1b4b073605254b1a3b170b150b1b051b731 box19941_11_gram102_run0_eq (run_from_eq row19941Orientation.signs 32 10 0x10b3b063b6a1b061b05163b061b0b640b6a761b460b4b654b054506260526532a6b150b140b1b6a164b063b061b0b6806370b6a761b460b48694a6b184b064b0b6806120b6a761b460b48694b073a65360526532 box19941_11_gram102_run32_eq (box19941_11_gram102_run64_eq))

def box19941_11_gram102 : Tree 12 := .close 74 0x10b3b063b6a1b061b05163b061b0b640b6a761b460b4b654b054506260526532a6b150b140b1b6a164b063b061b0b6806370b6a761b460b48694a6b184b064b0b6806120b6a761b460b48694b073a6536052653250b140b1b671a341703184b064b0b730632071bab6a7b073a65360526532a5b150b140b1b6714351b73063206120a1b4b073605254b1a3b170b150b1b051b731
private theorem box19941_11_gram102_checked : box19941_11_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram101_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram102_run (by decide +kernel)

private def box19941_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram101_right.bind (run row19941Orientation.signs 32 0x603163b06130631061bab6a761b460b4b654a654b06361526052653264b063b0b680b6a7637560b48694a6536052653275b1a34184b064b0b6806320b6a775b486948073a65360526532a5b1a3b150b140b1435184b064b0632075ba74ba71bab6a7a1b487b380b370b3b073a6536052a5b154b1a3b170b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_11_gram103_run0 : Option (Grid 12) := box19941_11_gram103_run0Rows.map Grid.ofRows
private theorem box19941_11_gram103_run0_eq : (box19941_11_gram101_right.bind (run row19941Orientation.signs 32 0x603163b06130631061bab6a761b460b4b654a654b06361526052653264b063b0b680b6a7637560b48694a6536052653275b1a34184b064b0b6806320b6a775b486948073a65360526532a5b1a3b150b140b1435184b064b0632075ba74ba71bab6a7a1b487b380b370b3b073a6536052a5b154b1a3b170b150b140b1b671b051b731)) = box19941_11_gram103_run0 := by decide +kernel

private def box19941_11_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram103_run0.bind (run row19941Orientation.signs 32 0x603163b06130631061bab6a761b460b4b654a654b06361526052653264b063b0b680b6a7637560b48694a6536052653275b1a34184b064b0b6806320b6a775b48694))).map Grid.toRows)
private def box19941_11_gram103_run32 : Option (Grid 12) := box19941_11_gram103_run32Rows.map Grid.ofRows
private theorem box19941_11_gram103_run32_eq : (box19941_11_gram103_run0.bind (run row19941Orientation.signs 32 0x603163b06130631061bab6a761b460b4b654a654b06361526052653264b063b0b680b6a7637560b48694a6536052653275b1a34184b064b0b6806320b6a775b48694)) = box19941_11_gram103_run32 := by decide +kernel

private def box19941_11_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram103_run32.bind (run row19941Orientation.signs 1 0x6031))).map Grid.toRows)
private def box19941_11_gram103_run64 : Option (Grid 12) := box19941_11_gram103_run64Rows.map Grid.ofRows
private theorem box19941_11_gram103_run64_eq : (box19941_11_gram103_run32.bind (run row19941Orientation.signs 1 0x6031)) = box19941_11_gram103_run64 := by decide +kernel

private theorem box19941_11_gram103_run : box19941_11_gram101_right.bind (run row19941Orientation.signs 65 0x603163b06130631061bab6a761b460b4b654a654b06361526052653264b063b0b680b6a7637560b48694a6536052653275b1a34184b064b0b6806320b6a775b486948073a65360526532a5b1a3b150b140b1435184b064b0632075ba74ba71bab6a7a1b487b380b370b3b073a6536052a5b154b1a3b170b150b140b1b671b051b731) = box19941_11_gram103_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0x603163b06130631061bab6a761b460b4b654a654b06361526052653264b063b0b680b6a7637560b48694a6536052653275b1a34184b064b0b6806320b6a775b486948073a65360526532a5b1a3b150b140b1435184b064b0632075ba74ba71bab6a7a1b487b380b370b3b073a6536052a5b154b1a3b170b150b140b1b671b051b731 box19941_11_gram103_run0_eq (run_from_eq row19941Orientation.signs 32 1 0x603163b06130631061bab6a761b460b4b654a654b06361526052653264b063b0b680b6a7637560b48694a6536052653275b1a34184b064b0b6806320b6a775b48694 box19941_11_gram103_run32_eq (box19941_11_gram103_run64_eq))

def box19941_11_gram103 : Tree 12 := .close 65 0x603163b06130631061bab6a761b460b4b654a654b06361526052653264b063b0b680b6a7637560b48694a6536052653275b1a34184b064b0b6806320b6a775b486948073a65360526532a5b1a3b150b140b1435184b064b0632075ba74ba71bab6a7a1b487b380b370b3b073a6536052a5b154b1a3b170b150b140b1b671b051b731
private theorem box19941_11_gram103_checked : box19941_11_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram101_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram103_run (by decide +kernel)

def box19941_11_gram101 : Tree 12 := .split 21 0xb073632061526052653270b150b16320b0736052653270b150b16320b07370b1b073605250b170b4b073 1 11 (77798873050951) box19941_11_gram102 box19941_11_gram103
private theorem box19941_11_gram101_checked : box19941_11_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram97_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram101_run box19941_11_gram101_left_eq box19941_11_gram101_right_eq box19941_11_gram102_checked box19941_11_gram103_checked

def box19941_11_gram97 : Tree 12 := .split 6 0x70b474ba71baa5b4a1b454b1 3 11 (-125924476826763) box19941_11_gram98 box19941_11_gram101
private theorem box19941_11_gram97_checked : box19941_11_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram87_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram97_run box19941_11_gram97_left_eq box19941_11_gram97_right_eq box19941_11_gram98_checked box19941_11_gram101_checked

def box19941_11_gram87 : Tree 12 := .split 2 0xb051b731 4 11 (42833702452090) box19941_11_gram88 box19941_11_gram97
theorem box19941_11_gram87_checked : box19941_11_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram86_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram87_run box19941_11_gram87_left_eq box19941_11_gram87_right_eq box19941_11_gram88_checked box19941_11_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
