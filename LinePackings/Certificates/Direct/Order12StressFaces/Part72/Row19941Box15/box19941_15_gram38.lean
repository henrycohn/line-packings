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
private def box19941_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram37_left.bind (run row19941Orientation.signs 5 0x708193b887b381b3b731))).map Grid.toRows)
private def box19941_15_gram38_run0 : Option (Grid 12) := box19941_15_gram38_run0Rows.map Grid.ofRows
private theorem box19941_15_gram38_run0_eq : (box19941_15_gram37_left.bind (run row19941Orientation.signs 5 0x708193b887b381b3b731)) = box19941_15_gram38_run0 := by decide +kernel

private theorem box19941_15_gram38_run : box19941_15_gram37_left.bind (run row19941Orientation.signs 5 0x708193b887b381b3b731) = box19941_15_gram38_run0 :=
  box19941_15_gram38_run0_eq

private def box19941_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram38_run0 0 0 4 11 (44820424855727) false).map Grid.toRows)
private def box19941_15_gram38_left : Option (Grid 12) := box19941_15_gram38_leftRows.map Grid.ofRows
private theorem box19941_15_gram38_left_eq : splitChild? row19941Orientation.signs box19941_15_gram38_run0 0 0 4 11 (44820424855727) false = box19941_15_gram38_left := by decide +kernel

private def box19941_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram38_run0 0 0 4 11 (44820424855727) true).map Grid.toRows)
private def box19941_15_gram38_right : Option (Grid 12) := box19941_15_gram38_rightRows.map Grid.ofRows
private theorem box19941_15_gram38_right_eq : splitChild? row19941Orientation.signs box19941_15_gram38_run0 0 0 4 11 (44820424855727) true = box19941_15_gram38_right := by decide +kernel

private theorem box19941_15_gram39_run : box19941_15_gram38_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram38_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram38_left

private def box19941_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram38_left 0 0 1 11 (56386349537030) false).map Grid.toRows)
private def box19941_15_gram39_left : Option (Grid 12) := box19941_15_gram39_leftRows.map Grid.ofRows
private theorem box19941_15_gram39_left_eq : splitChild? row19941Orientation.signs box19941_15_gram38_left 0 0 1 11 (56386349537030) false = box19941_15_gram39_left := by decide +kernel

private def box19941_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram38_left 0 0 1 11 (56386349537030) true).map Grid.toRows)
private def box19941_15_gram39_right : Option (Grid 12) := box19941_15_gram39_rightRows.map Grid.ofRows
private theorem box19941_15_gram39_right_eq : splitChild? row19941Orientation.signs box19941_15_gram38_left 0 0 1 11 (56386349537030) true = box19941_15_gram39_right := by decide +kernel

private def box19941_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram39_left.bind (run row19941Orientation.signs 8 0x40b1b07370b1b073b652b251b731b031))).map Grid.toRows)
private def box19941_15_gram40_run0 : Option (Grid 12) := box19941_15_gram40_run0Rows.map Grid.ofRows
private theorem box19941_15_gram40_run0_eq : (box19941_15_gram39_left.bind (run row19941Orientation.signs 8 0x40b1b07370b1b073b652b251b731b031)) = box19941_15_gram40_run0 := by decide +kernel

private theorem box19941_15_gram40_run : box19941_15_gram39_left.bind (run row19941Orientation.signs 8 0x40b1b07370b1b073b652b251b731b031) = box19941_15_gram40_run0 :=
  box19941_15_gram40_run0_eq

private def box19941_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram40_run0 0 0 3 11 (-148913746987459) false).map Grid.toRows)
private def box19941_15_gram40_left : Option (Grid 12) := box19941_15_gram40_leftRows.map Grid.ofRows
private theorem box19941_15_gram40_left_eq : splitChild? row19941Orientation.signs box19941_15_gram40_run0 0 0 3 11 (-148913746987459) false = box19941_15_gram40_left := by decide +kernel

private def box19941_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram40_run0 0 0 3 11 (-148913746987459) true).map Grid.toRows)
private def box19941_15_gram40_right : Option (Grid 12) := box19941_15_gram40_rightRows.map Grid.ofRows
private theorem box19941_15_gram40_right_eq : splitChild? row19941Orientation.signs box19941_15_gram40_run0 0 0 3 11 (-148913746987459) true = box19941_15_gram40_right := by decide +kernel

private def box19941_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram40_left.bind (run row19941Orientation.signs 30 0x809490626052923190318031502184b02130321060b49184817321535362653240b184b02130321093b887b381b3b073215353b170b1b671b731b031))).map Grid.toRows)
private def box19941_15_gram41_run0 : Option (Grid 12) := box19941_15_gram41_run0Rows.map Grid.ofRows
private theorem box19941_15_gram41_run0_eq : (box19941_15_gram40_left.bind (run row19941Orientation.signs 30 0x809490626052923190318031502184b02130321060b49184817321535362653240b184b02130321093b887b381b3b073215353b170b1b671b731b031)) = box19941_15_gram41_run0 := by decide +kernel

private theorem box19941_15_gram41_run : box19941_15_gram40_left.bind (run row19941Orientation.signs 30 0x809490626052923190318031502184b02130321060b49184817321535362653240b184b02130321093b887b381b3b073215353b170b1b671b731b031) = box19941_15_gram41_run0 :=
  box19941_15_gram41_run0_eq

def box19941_15_gram41 : Tree 12 := .close 30 0x809490626052923190318031502184b02130321060b49184817321535362653240b184b02130321093b887b381b3b073215353b170b1b671b731b031
private theorem box19941_15_gram41_checked : box19941_15_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram41_run (by decide +kernel)

private def box19941_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram40_right.bind (run row19941Orientation.signs 24 0xb671612060b4b671612060b4b671612060b46052653250b140b1b671632071838173b073605270b150b187b381b3b073))).map Grid.toRows)
private def box19941_15_gram42_run0 : Option (Grid 12) := box19941_15_gram42_run0Rows.map Grid.ofRows
private theorem box19941_15_gram42_run0_eq : (box19941_15_gram40_right.bind (run row19941Orientation.signs 24 0xb671612060b4b671612060b4b671612060b46052653250b140b1b671632071838173b073605270b150b187b381b3b073)) = box19941_15_gram42_run0 := by decide +kernel

private theorem box19941_15_gram42_run : box19941_15_gram40_right.bind (run row19941Orientation.signs 24 0xb671612060b4b671612060b4b671612060b46052653250b140b1b671632071838173b073605270b150b187b381b3b073) = box19941_15_gram42_run0 :=
  box19941_15_gram42_run0_eq

private def box19941_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram42_run0 0 0 4 11 (33254500174423) false).map Grid.toRows)
private def box19941_15_gram42_left : Option (Grid 12) := box19941_15_gram42_leftRows.map Grid.ofRows
private theorem box19941_15_gram42_left_eq : splitChild? row19941Orientation.signs box19941_15_gram42_run0 0 0 4 11 (33254500174423) false = box19941_15_gram42_left := by decide +kernel

private def box19941_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram42_run0 0 0 4 11 (33254500174423) true).map Grid.toRows)
private def box19941_15_gram42_right : Option (Grid 12) := box19941_15_gram42_rightRows.map Grid.ofRows
private theorem box19941_15_gram42_right_eq : splitChild? row19941Orientation.signs box19941_15_gram42_run0 0 0 4 11 (33254500174423) true = box19941_15_gram42_right := by decide +kernel

private def box19941_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram42_left.bind (run row19941Orientation.signs 32 0x80318130809480b3906292b1b251b051923184b0b9402130321021b5b26560b491849084b05490625062923184b064b0b680652060b4869491845062b051903184b064b0b68060b486949184b054506264b0b68060b4869484b064b0b6808694b05184b064b05062b05160b45062b671612060b454b1))).map Grid.toRows)
private def box19941_15_gram43_run0 : Option (Grid 12) := box19941_15_gram43_run0Rows.map Grid.ofRows
private theorem box19941_15_gram43_run0_eq : (box19941_15_gram42_left.bind (run row19941Orientation.signs 32 0x80318130809480b3906292b1b251b051923184b0b9402130321021b5b26560b491849084b05490625062923184b064b0b680652060b4869491845062b051903184b064b0b68060b486949184b054506264b0b68060b4869484b064b0b6808694b05184b064b05062b05160b45062b671612060b454b1)) = box19941_15_gram43_run0 := by decide +kernel

private def box19941_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram43_run0.bind (run row19941Orientation.signs 27 0x80318130809480b3906292b1b251b051923184b0b9402130321021b5b26560b491849084b05490625062923184b064b0b680652060b4))).map Grid.toRows)
private def box19941_15_gram43_run32 : Option (Grid 12) := box19941_15_gram43_run32Rows.map Grid.ofRows
private theorem box19941_15_gram43_run32_eq : (box19941_15_gram43_run0.bind (run row19941Orientation.signs 27 0x80318130809480b3906292b1b251b051923184b0b9402130321021b5b26560b491849084b05490625062923184b064b0b680652060b4)) = box19941_15_gram43_run32 := by decide +kernel

private theorem box19941_15_gram43_run : box19941_15_gram42_left.bind (run row19941Orientation.signs 59 0x80318130809480b3906292b1b251b051923184b0b9402130321021b5b26560b491849084b05490625062923184b064b0b680652060b4869491845062b051903184b064b0b68060b486949184b054506264b0b68060b4869484b064b0b6808694b05184b064b05062b05160b45062b671612060b454b1) = box19941_15_gram43_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0x80318130809480b3906292b1b251b051923184b0b9402130321021b5b26560b491849084b05490625062923184b064b0b680652060b4869491845062b051903184b064b0b68060b486949184b054506264b0b68060b4869484b064b0b6808694b05184b064b05062b05160b45062b671612060b454b1 box19941_15_gram43_run0_eq (box19941_15_gram43_run32_eq)

def box19941_15_gram43 : Tree 12 := .close 59 0x80318130809480b3906292b1b251b051923184b0b9402130321021b5b26560b491849084b05490625062923184b064b0b680652060b4869491845062b051903184b064b0b68060b486949184b054506264b0b68060b4869484b064b0b6808694b05184b064b05062b05160b45062b671612060b454b1
private theorem box19941_15_gram43_checked : box19941_15_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram43_run (by decide +kernel)

private def box19941_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram42_right.bind (run row19941Orientation.signs 32 0x80949062927197617261612021b5b26561b460b49184976484b064b0b6806520869464b1b05184b0b680b054506261b460b4b680869464b184b0612074ba61b460b474b164b154b140b1))).map Grid.toRows)
private def box19941_15_gram44_run0 : Option (Grid 12) := box19941_15_gram44_run0Rows.map Grid.ofRows
private theorem box19941_15_gram44_run0_eq : (box19941_15_gram42_right.bind (run row19941Orientation.signs 32 0x80949062927197617261612021b5b26561b460b49184976484b064b0b6806520869464b1b05184b0b680b054506261b460b4b680869464b184b0612074ba61b460b474b164b154b140b1)) = box19941_15_gram44_run0 := by decide +kernel

private def box19941_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram44_run0.bind (run row19941Orientation.signs 5 0x80949062927197617261))).map Grid.toRows)
private def box19941_15_gram44_run32 : Option (Grid 12) := box19941_15_gram44_run32Rows.map Grid.ofRows
private theorem box19941_15_gram44_run32_eq : (box19941_15_gram44_run0.bind (run row19941Orientation.signs 5 0x80949062927197617261)) = box19941_15_gram44_run32 := by decide +kernel

private theorem box19941_15_gram44_run : box19941_15_gram42_right.bind (run row19941Orientation.signs 37 0x80949062927197617261612021b5b26561b460b49184976484b064b0b6806520869464b1b05184b0b680b054506261b460b4b680869464b184b0612074ba61b460b474b164b154b140b1) = box19941_15_gram44_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x80949062927197617261612021b5b26561b460b49184976484b064b0b6806520869464b1b05184b0b680b054506261b460b4b680869464b184b0612074ba61b460b474b164b154b140b1 box19941_15_gram44_run0_eq (box19941_15_gram44_run32_eq)

def box19941_15_gram44 : Tree 12 := .close 37 0x80949062927197617261612021b5b26561b460b49184976484b064b0b6806520869464b1b05184b0b680b054506261b460b4b680869464b184b0612074ba61b460b474b164b154b140b1
private theorem box19941_15_gram44_checked : box19941_15_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram44_run (by decide +kernel)

def box19941_15_gram42 : Tree 12 := .split 24 0xb671612060b4b671612060b4b671612060b46052653250b140b1b671632071838173b073605270b150b187b381b3b073 4 11 (33254500174423) box19941_15_gram43 box19941_15_gram44
private theorem box19941_15_gram42_checked : box19941_15_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram42_run box19941_15_gram42_left_eq box19941_15_gram42_right_eq box19941_15_gram43_checked box19941_15_gram44_checked

def box19941_15_gram40 : Tree 12 := .split 8 0x40b1b07370b1b073b652b251b731b031 3 11 (-148913746987459) box19941_15_gram41 box19941_15_gram42
private theorem box19941_15_gram40_checked : box19941_15_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram40_run box19941_15_gram40_left_eq box19941_15_gram40_right_eq box19941_15_gram41_checked box19941_15_gram42_checked

private def box19941_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram39_right.bind (run row19941Orientation.signs 32 0x60b487b381b3b073b671b34164b0612060b4605250b140b1b6714371718387b381b3b073b3414371718387b381b3b34164b043717183708187b381b365b2b65274b1b671b251b341b731b031))).map Grid.toRows)
private def box19941_15_gram45_run0 : Option (Grid 12) := box19941_15_gram45_run0Rows.map Grid.ofRows
private theorem box19941_15_gram45_run0_eq : (box19941_15_gram39_right.bind (run row19941Orientation.signs 32 0x60b487b381b3b073b671b34164b0612060b4605250b140b1b6714371718387b381b3b073b3414371718387b381b3b34164b043717183708187b381b365b2b65274b1b671b251b341b731b031)) = box19941_15_gram45_run0 := by decide +kernel

private def box19941_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram45_run0.bind (run row19941Orientation.signs 6 0x60b487b381b3b073b671b341))).map Grid.toRows)
private def box19941_15_gram45_run32 : Option (Grid 12) := box19941_15_gram45_run32Rows.map Grid.ofRows
private theorem box19941_15_gram45_run32_eq : (box19941_15_gram45_run0.bind (run row19941Orientation.signs 6 0x60b487b381b3b073b671b341)) = box19941_15_gram45_run32 := by decide +kernel

private theorem box19941_15_gram45_run : box19941_15_gram39_right.bind (run row19941Orientation.signs 38 0x60b487b381b3b073b671b34164b0612060b4605250b140b1b6714371718387b381b3b073b3414371718387b381b3b34164b043717183708187b381b365b2b65274b1b671b251b341b731b031) = box19941_15_gram45_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x60b487b381b3b073b671b34164b0612060b4605250b140b1b6714371718387b381b3b073b3414371718387b381b3b34164b043717183708187b381b365b2b65274b1b671b251b341b731b031 box19941_15_gram45_run0_eq (box19941_15_gram45_run32_eq)

private def box19941_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram45_run32 0 0 4 11 (33254500174423) false).map Grid.toRows)
private def box19941_15_gram45_left : Option (Grid 12) := box19941_15_gram45_leftRows.map Grid.ofRows
private theorem box19941_15_gram45_left_eq : splitChild? row19941Orientation.signs box19941_15_gram45_run32 0 0 4 11 (33254500174423) false = box19941_15_gram45_left := by decide +kernel

private def box19941_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram45_run32 0 0 4 11 (33254500174423) true).map Grid.toRows)
private def box19941_15_gram45_right : Option (Grid 12) := box19941_15_gram45_rightRows.map Grid.ofRows
private theorem box19941_15_gram45_right_eq : splitChild? row19941Orientation.signs box19941_15_gram45_run32 0 0 4 11 (33254500174423) true = box19941_15_gram45_right := by decide +kernel

private def box19941_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram45_left.bind (run row19941Orientation.signs 32 0x908480a3a0939062605292b1a0b150b1403184b08490b980b940a94093b8b265a9b460b4809491849084a8b381b380a38173b073906260526532a0b150b140b1b6714371b341923184b064b0b9406320612093b8b6a7a0b460b49184a8b387b381b380a371838173b07390626052a0b150b1b671a6714371b3419231403184b064b0b9406120b6a7a0b460b49184a8b387b381b37183b0739062605250b140b1b671a6714371a051b341a3419231903164b0612074ba43baa5b4a3b4a1b460b4918487b381b371838173b073605254b143b150b140b1b671b34184b064b06120))).map Grid.toRows)
private def box19941_15_gram46_run0 : Option (Grid 12) := box19941_15_gram46_run0Rows.map Grid.ofRows
private theorem box19941_15_gram46_run0_eq : (box19941_15_gram45_left.bind (run row19941Orientation.signs 32 0x908480a3a0939062605292b1a0b150b1403184b08490b980b940a94093b8b265a9b460b4809491849084a8b381b380a38173b073906260526532a0b150b140b1b6714371b341923184b064b0b9406320612093b8b6a7a0b460b49184a8b387b381b380a371838173b07390626052a0b150b1b671a6714371b3419231403184b064b0b9406120b6a7a0b460b49184a8b387b381b37183b0739062605250b140b1b671a6714371a051b341a3419231903164b0612074ba43baa5b4a3b4a1b460b4918487b381b371838173b073605254b143b150b140b1b671b34184b064b06120)) = box19941_15_gram46_run0 := by decide +kernel

private def box19941_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram46_run0.bind (run row19941Orientation.signs 32 0x908480a3a0939062605292b1a0b150b1403184b08490b980b940a94093b8b265a9b460b4809491849084a8b381b380a38173b073906260526532a0b150b140b1b6714371b341923184b064b0b9406320612093b8b6a7a0b460b49184a8b387b381b380a371838173b07390626052a0b150b1b671a6714371b3419231403184b064b0b9406120b6a7a0b460b49184a8b387b381b37183b0739062605250b140b1))).map Grid.toRows)
private def box19941_15_gram46_run32 : Option (Grid 12) := box19941_15_gram46_run32Rows.map Grid.ofRows
private theorem box19941_15_gram46_run32_eq : (box19941_15_gram46_run0.bind (run row19941Orientation.signs 32 0x908480a3a0939062605292b1a0b150b1403184b08490b980b940a94093b8b265a9b460b4809491849084a8b381b380a38173b073906260526532a0b150b140b1b6714371b341923184b064b0b9406320612093b8b6a7a0b460b49184a8b387b381b380a371838173b07390626052a0b150b1b671a6714371b3419231403184b064b0b9406120b6a7a0b460b49184a8b387b381b37183b0739062605250b140b1)) = box19941_15_gram46_run32 := by decide +kernel

private def box19941_15_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram46_run32.bind (run row19941Orientation.signs 32 0x908480a3a0939062605292b1a0b150b1403184b08490b980b940a94093b8b265a9b460b4809491849084a8b381b380a38173b073906260526532a0b150b140b1b6714371b341923184b064b0b9406320612093b8b6a7a0b460b49184a8b387b3))).map Grid.toRows)
private def box19941_15_gram46_run64 : Option (Grid 12) := box19941_15_gram46_run64Rows.map Grid.ofRows
private theorem box19941_15_gram46_run64_eq : (box19941_15_gram46_run32.bind (run row19941Orientation.signs 32 0x908480a3a0939062605292b1a0b150b1403184b08490b980b940a94093b8b265a9b460b4809491849084a8b381b380a38173b073906260526532a0b150b140b1b6714371b341923184b064b0b9406320612093b8b6a7a0b460b49184a8b387b3)) = box19941_15_gram46_run64 := by decide +kernel

private def box19941_15_gram46_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram46_run64.bind (run row19941Orientation.signs 16 0x908480a3a0939062605292b1a0b150b1403184b08490b980b940a94093b8b265))).map Grid.toRows)
private def box19941_15_gram46_run96 : Option (Grid 12) := box19941_15_gram46_run96Rows.map Grid.ofRows
private theorem box19941_15_gram46_run96_eq : (box19941_15_gram46_run64.bind (run row19941Orientation.signs 16 0x908480a3a0939062605292b1a0b150b1403184b08490b980b940a94093b8b265)) = box19941_15_gram46_run96 := by decide +kernel

private theorem box19941_15_gram46_run : box19941_15_gram45_left.bind (run row19941Orientation.signs 112 0x908480a3a0939062605292b1a0b150b1403184b08490b980b940a94093b8b265a9b460b4809491849084a8b381b380a38173b073906260526532a0b150b140b1b6714371b341923184b064b0b9406320612093b8b6a7a0b460b49184a8b387b381b380a371838173b07390626052a0b150b1b671a6714371b3419231403184b064b0b9406120b6a7a0b460b49184a8b387b381b37183b0739062605250b140b1b671a6714371a051b341a3419231903164b0612074ba43baa5b4a3b4a1b460b4918487b381b371838173b073605254b143b150b140b1b671b34184b064b06120) = box19941_15_gram46_run96 :=
  run_from_eq row19941Orientation.signs 32 80 0x908480a3a0939062605292b1a0b150b1403184b08490b980b940a94093b8b265a9b460b4809491849084a8b381b380a38173b073906260526532a0b150b140b1b6714371b341923184b064b0b9406320612093b8b6a7a0b460b49184a8b387b381b380a371838173b07390626052a0b150b1b671a6714371b3419231403184b064b0b9406120b6a7a0b460b49184a8b387b381b37183b0739062605250b140b1b671a6714371a051b341a3419231903164b0612074ba43baa5b4a3b4a1b460b4918487b381b371838173b073605254b143b150b140b1b671b34184b064b06120 box19941_15_gram46_run0_eq (run_from_eq row19941Orientation.signs 32 48 0x908480a3a0939062605292b1a0b150b1403184b08490b980b940a94093b8b265a9b460b4809491849084a8b381b380a38173b073906260526532a0b150b140b1b6714371b341923184b064b0b9406320612093b8b6a7a0b460b49184a8b387b381b380a371838173b07390626052a0b150b1b671a6714371b3419231403184b064b0b9406120b6a7a0b460b49184a8b387b381b37183b0739062605250b140b1 box19941_15_gram46_run32_eq (run_from_eq row19941Orientation.signs 32 16 0x908480a3a0939062605292b1a0b150b1403184b08490b980b940a94093b8b265a9b460b4809491849084a8b381b380a38173b073906260526532a0b150b140b1b6714371b341923184b064b0b9406320612093b8b6a7a0b460b49184a8b387b3 box19941_15_gram46_run64_eq (box19941_15_gram46_run96_eq)))

def box19941_15_gram46 : Tree 12 := .close 112 0x908480a3a0939062605292b1a0b150b1403184b08490b980b940a94093b8b265a9b460b4809491849084a8b381b380a38173b073906260526532a0b150b140b1b6714371b341923184b064b0b9406320612093b8b6a7a0b460b49184a8b387b381b380a371838173b07390626052a0b150b1b671a6714371b3419231403184b064b0b9406120b6a7a0b460b49184a8b387b381b37183b0739062605250b140b1b671a6714371a051b341a3419231903164b0612074ba43baa5b4a3b4a1b460b4918487b381b371838173b073605254b143b150b140b1b671b34184b064b06120
private theorem box19941_15_gram46_checked : box19941_15_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram45_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram46_run (by decide +kernel)

private def box19941_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram45_right.bind (run row19941Orientation.signs 24 0x80949062605250b1923184b093b8b940b0739062605250b140b1b3419231903143b060b4918481b38173b073b34184b0))).map Grid.toRows)
private def box19941_15_gram47_run0 : Option (Grid 12) := box19941_15_gram47_run0Rows.map Grid.ofRows
private theorem box19941_15_gram47_run0_eq : (box19941_15_gram45_right.bind (run row19941Orientation.signs 24 0x80949062605250b1923184b093b8b940b0739062605250b140b1b3419231903143b060b4918481b38173b073b34184b0)) = box19941_15_gram47_run0 := by decide +kernel

private theorem box19941_15_gram47_run : box19941_15_gram45_right.bind (run row19941Orientation.signs 24 0x80949062605250b1923184b093b8b940b0739062605250b140b1b3419231903143b060b4918481b38173b073b34184b0) = box19941_15_gram47_run0 :=
  box19941_15_gram47_run0_eq

def box19941_15_gram47 : Tree 12 := .close 24 0x80949062605250b1923184b093b8b940b0739062605250b140b1b3419231903143b060b4918481b38173b073b34184b0
private theorem box19941_15_gram47_checked : box19941_15_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram47_run (by decide +kernel)

def box19941_15_gram45 : Tree 12 := .split 38 0x60b487b381b3b073b671b34164b0612060b4605250b140b1b6714371718387b381b3b073b3414371718387b381b3b34164b043717183708187b381b365b2b65274b1b671b251b341b731b031 4 11 (33254500174423) box19941_15_gram46 box19941_15_gram47
private theorem box19941_15_gram45_checked : box19941_15_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram45_run box19941_15_gram45_left_eq box19941_15_gram45_right_eq box19941_15_gram46_checked box19941_15_gram47_checked

def box19941_15_gram39 : Tree 12 := .split 0 0x0 1 11 (56386349537030) box19941_15_gram40 box19941_15_gram45
private theorem box19941_15_gram39_checked : box19941_15_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram39_run box19941_15_gram39_left_eq box19941_15_gram39_right_eq box19941_15_gram40_checked box19941_15_gram45_checked

private def box19941_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram38_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_15_gram48_run0 : Option (Grid 12) := box19941_15_gram48_run0Rows.map Grid.ofRows
private theorem box19941_15_gram48_run0_eq : (box19941_15_gram38_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_15_gram48_run0 := by decide +kernel

private theorem box19941_15_gram48_run : box19941_15_gram38_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_15_gram48_run0 :=
  box19941_15_gram48_run0_eq

private def box19941_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram48_run0 0 0 1 11 (56386349537030) false).map Grid.toRows)
private def box19941_15_gram48_left : Option (Grid 12) := box19941_15_gram48_leftRows.map Grid.ofRows
private theorem box19941_15_gram48_left_eq : splitChild? row19941Orientation.signs box19941_15_gram48_run0 0 0 1 11 (56386349537030) false = box19941_15_gram48_left := by decide +kernel

private def box19941_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram48_run0 0 0 1 11 (56386349537030) true).map Grid.toRows)
private def box19941_15_gram48_right : Option (Grid 12) := box19941_15_gram48_rightRows.map Grid.ofRows
private theorem box19941_15_gram48_right_eq : splitChild? row19941Orientation.signs box19941_15_gram48_run0 0 0 1 11 (56386349537030) true = box19941_15_gram48_right := by decide +kernel

private def box19941_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram48_left.bind (run row19941Orientation.signs 19 0xb7a474b1b7a1b74174bab1a7b7a474b1b74174ba71bab7a474b1b74174baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_15_gram49_run0 : Option (Grid 12) := box19941_15_gram49_run0Rows.map Grid.ofRows
private theorem box19941_15_gram49_run0_eq : (box19941_15_gram48_left.bind (run row19941Orientation.signs 19 0xb7a474b1b7a1b74174bab1a7b7a474b1b74174ba71bab7a474b1b74174baa1b4b7a474b1b731)) = box19941_15_gram49_run0 := by decide +kernel

private theorem box19941_15_gram49_run : box19941_15_gram48_left.bind (run row19941Orientation.signs 19 0xb7a474b1b7a1b74174bab1a7b7a474b1b74174ba71bab7a474b1b74174baa1b4b7a474b1b731) = box19941_15_gram49_run0 :=
  box19941_15_gram49_run0_eq

def box19941_15_gram49 : Tree 12 := .close 19 0xb7a474b1b7a1b74174bab1a7b7a474b1b74174ba71bab7a474b1b74174baa1b4b7a474b1b731
private theorem box19941_15_gram49_checked : box19941_15_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram49_run (by decide +kernel)

private def box19941_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram48_right.bind (run row19941Orientation.signs 32 0x80949062605250b19271976184b060b49174976464b140b1b6717261b74174bab6a761b4918481b38173b07361526532a6b164b1b671b741b34184b06370612074bab6a761b460b4a674b073725364b140b1b6714371b741b341703174ba71baa1b4b073b65274b143b1b251b731b031))).map Grid.toRows)
private def box19941_15_gram50_run0 : Option (Grid 12) := box19941_15_gram50_run0Rows.map Grid.ofRows
private theorem box19941_15_gram50_run0_eq : (box19941_15_gram48_right.bind (run row19941Orientation.signs 32 0x80949062605250b19271976184b060b49174976464b140b1b6717261b74174bab6a761b4918481b38173b07361526532a6b164b1b671b741b34184b06370612074bab6a761b460b4a674b073725364b140b1b6714371b741b341703174ba71baa1b4b073b65274b143b1b251b731b031)) = box19941_15_gram50_run0 := by decide +kernel

private def box19941_15_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram50_run0.bind (run row19941Orientation.signs 24 0x80949062605250b19271976184b060b49174976464b140b1b6717261b74174bab6a761b4918481b38173b07361526532))).map Grid.toRows)
private def box19941_15_gram50_run32 : Option (Grid 12) := box19941_15_gram50_run32Rows.map Grid.ofRows
private theorem box19941_15_gram50_run32_eq : (box19941_15_gram50_run0.bind (run row19941Orientation.signs 24 0x80949062605250b19271976184b060b49174976464b140b1b6717261b74174bab6a761b4918481b38173b07361526532)) = box19941_15_gram50_run32 := by decide +kernel

private theorem box19941_15_gram50_run : box19941_15_gram48_right.bind (run row19941Orientation.signs 56 0x80949062605250b19271976184b060b49174976464b140b1b6717261b74174bab6a761b4918481b38173b07361526532a6b164b1b671b741b34184b06370612074bab6a761b460b4a674b073725364b140b1b6714371b741b341703174ba71baa1b4b073b65274b143b1b251b731b031) = box19941_15_gram50_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x80949062605250b19271976184b060b49174976464b140b1b6717261b74174bab6a761b4918481b38173b07361526532a6b164b1b671b741b34184b06370612074bab6a761b460b4a674b073725364b140b1b6714371b741b341703174ba71baa1b4b073b65274b143b1b251b731b031 box19941_15_gram50_run0_eq (box19941_15_gram50_run32_eq)

def box19941_15_gram50 : Tree 12 := .close 56 0x80949062605250b19271976184b060b49174976464b140b1b6717261b74174bab6a761b4918481b38173b07361526532a6b164b1b671b741b34184b06370612074bab6a761b460b4a674b073725364b140b1b6714371b741b341703174ba71baa1b4b073b65274b143b1b251b731b031
private theorem box19941_15_gram50_checked : box19941_15_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram50_run (by decide +kernel)

def box19941_15_gram48 : Tree 12 := .split 1 0x74ba 1 11 (56386349537030) box19941_15_gram49 box19941_15_gram50
private theorem box19941_15_gram48_checked : box19941_15_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram48_run box19941_15_gram48_left_eq box19941_15_gram48_right_eq box19941_15_gram49_checked box19941_15_gram50_checked

def box19941_15_gram38 : Tree 12 := .split 5 0x708193b887b381b3b731 4 11 (44820424855727) box19941_15_gram39 box19941_15_gram48
theorem box19941_15_gram38_checked : box19941_15_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram38_run box19941_15_gram38_left_eq box19941_15_gram38_right_eq box19941_15_gram39_checked box19941_15_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
