module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.Bounds

/-! # Gram checks for row 19941 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_14_gram37_run : box19941_14_gram11_right.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram11_right :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram11_right

private def box19941_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram11_right 0 0 3 11 (-137029133327611) false).map Grid.toRows)
private def box19941_14_gram37_left : Option (Grid 12) := box19941_14_gram37_leftRows.map Grid.ofRows
private theorem box19941_14_gram37_left_eq : splitChild? row19941Orientation.signs box19941_14_gram11_right 0 0 3 11 (-137029133327611) false = box19941_14_gram37_left := by decide +kernel

private def box19941_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram11_right 0 0 3 11 (-137029133327611) true).map Grid.toRows)
private def box19941_14_gram37_right : Option (Grid 12) := box19941_14_gram37_rightRows.map Grid.ofRows
private theorem box19941_14_gram37_right_eq : splitChild? row19941Orientation.signs box19941_14_gram11_right 0 0 3 11 (-137029133327611) true = box19941_14_gram37_right := by decide +kernel

private def box19941_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram37_left.bind (run row19941Orientation.signs 5 0x708193b887b381b3b731))).map Grid.toRows)
private def box19941_14_gram38_run0 : Option (Grid 12) := box19941_14_gram38_run0Rows.map Grid.ofRows
private theorem box19941_14_gram38_run0_eq : (box19941_14_gram37_left.bind (run row19941Orientation.signs 5 0x708193b887b381b3b731)) = box19941_14_gram38_run0 := by decide +kernel

private theorem box19941_14_gram38_run : box19941_14_gram37_left.bind (run row19941Orientation.signs 5 0x708193b887b381b3b731) = box19941_14_gram38_run0 :=
  box19941_14_gram38_run0_eq

private def box19941_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram38_run0 0 0 4 11 (44323107843746) false).map Grid.toRows)
private def box19941_14_gram38_left : Option (Grid 12) := box19941_14_gram38_leftRows.map Grid.ofRows
private theorem box19941_14_gram38_left_eq : splitChild? row19941Orientation.signs box19941_14_gram38_run0 0 0 4 11 (44323107843746) false = box19941_14_gram38_left := by decide +kernel

private def box19941_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram38_run0 0 0 4 11 (44323107843746) true).map Grid.toRows)
private def box19941_14_gram38_right : Option (Grid 12) := box19941_14_gram38_rightRows.map Grid.ofRows
private theorem box19941_14_gram38_right_eq : splitChild? row19941Orientation.signs box19941_14_gram38_run0 0 0 4 11 (44323107843746) true = box19941_14_gram38_right := by decide +kernel

private theorem box19941_14_gram39_run : box19941_14_gram38_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram38_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram38_left

private def box19941_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram38_left 0 0 1 11 (55911361029229) false).map Grid.toRows)
private def box19941_14_gram39_left : Option (Grid 12) := box19941_14_gram39_leftRows.map Grid.ofRows
private theorem box19941_14_gram39_left_eq : splitChild? row19941Orientation.signs box19941_14_gram38_left 0 0 1 11 (55911361029229) false = box19941_14_gram39_left := by decide +kernel

private def box19941_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram38_left 0 0 1 11 (55911361029229) true).map Grid.toRows)
private def box19941_14_gram39_right : Option (Grid 12) := box19941_14_gram39_rightRows.map Grid.ofRows
private theorem box19941_14_gram39_right_eq : splitChild? row19941Orientation.signs box19941_14_gram38_left 0 0 1 11 (55911361029229) true = box19941_14_gram39_right := by decide +kernel

private def box19941_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram39_left.bind (run row19941Orientation.signs 9 0x40b1b07370b16571b073b652b251b731b031))).map Grid.toRows)
private def box19941_14_gram40_run0 : Option (Grid 12) := box19941_14_gram40_run0Rows.map Grid.ofRows
private theorem box19941_14_gram40_run0_eq : (box19941_14_gram39_left.bind (run row19941Orientation.signs 9 0x40b1b07370b16571b073b652b251b731b031)) = box19941_14_gram40_run0 := by decide +kernel

private theorem box19941_14_gram40_run : box19941_14_gram39_left.bind (run row19941Orientation.signs 9 0x40b1b07370b16571b073b652b251b731b031) = box19941_14_gram40_run0 :=
  box19941_14_gram40_run0_eq

private def box19941_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram40_run0 0 0 3 11 (-148617386513094) false).map Grid.toRows)
private def box19941_14_gram40_left : Option (Grid 12) := box19941_14_gram40_leftRows.map Grid.ofRows
private theorem box19941_14_gram40_left_eq : splitChild? row19941Orientation.signs box19941_14_gram40_run0 0 0 3 11 (-148617386513094) false = box19941_14_gram40_left := by decide +kernel

private def box19941_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram40_run0 0 0 3 11 (-148617386513094) true).map Grid.toRows)
private def box19941_14_gram40_right : Option (Grid 12) := box19941_14_gram40_rightRows.map Grid.ofRows
private theorem box19941_14_gram40_right_eq : splitChild? row19941Orientation.signs box19941_14_gram40_run0 0 0 3 11 (-148617386513094) true = box19941_14_gram40_right := by decide +kernel

private def box19941_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram40_left.bind (run row19941Orientation.signs 32 0x409884968694809490626052653264b1867192318031502184b021306120321061b460b49184718381732153b652605250b140b1b671b25184b064b021306120321093b860b487b381b3b073215353b170b1b671b731b031))).map Grid.toRows)
private def box19941_14_gram41_run0 : Option (Grid 12) := box19941_14_gram41_run0Rows.map Grid.ofRows
private theorem box19941_14_gram41_run0_eq : (box19941_14_gram40_left.bind (run row19941Orientation.signs 32 0x409884968694809490626052653264b1867192318031502184b021306120321061b460b49184718381732153b652605250b140b1b671b25184b064b021306120321093b860b487b381b3b073215353b170b1b671b731b031)) = box19941_14_gram41_run0 := by decide +kernel

private def box19941_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram41_run0.bind (run row19941Orientation.signs 12 0x409884968694809490626052653264b18671923180315021))).map Grid.toRows)
private def box19941_14_gram41_run32 : Option (Grid 12) := box19941_14_gram41_run32Rows.map Grid.ofRows
private theorem box19941_14_gram41_run32_eq : (box19941_14_gram41_run0.bind (run row19941Orientation.signs 12 0x409884968694809490626052653264b18671923180315021)) = box19941_14_gram41_run32 := by decide +kernel

private theorem box19941_14_gram41_run : box19941_14_gram40_left.bind (run row19941Orientation.signs 44 0x409884968694809490626052653264b1867192318031502184b021306120321061b460b49184718381732153b652605250b140b1b671b25184b064b021306120321093b860b487b381b3b073215353b170b1b671b731b031) = box19941_14_gram41_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x409884968694809490626052653264b1867192318031502184b021306120321061b460b49184718381732153b652605250b140b1b671b25184b064b021306120321093b860b487b381b3b073215353b170b1b671b731b031 box19941_14_gram41_run0_eq (box19941_14_gram41_run32_eq)

def box19941_14_gram41 : Tree 12 := .close 44 0x409884968694809490626052653264b1867192318031502184b021306120321061b460b49184718381732153b652605250b140b1b671b25184b064b021306120321093b860b487b381b3b073215353b170b1b671b731b031
private theorem box19941_14_gram41_checked : box19941_14_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram41_run (by decide +kernel)

private def box19941_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram40_right.bind (run row19941Orientation.signs 32 0xb671612060b4b671612060b4b671612060b4b671612060b4b671612060b46052653250b140b1b6716320612060b471838173b073605270b150b1b67187b381b3b073))).map Grid.toRows)
private def box19941_14_gram42_run0 : Option (Grid 12) := box19941_14_gram42_run0Rows.map Grid.ofRows
private theorem box19941_14_gram42_run0_eq : (box19941_14_gram40_right.bind (run row19941Orientation.signs 32 0xb671612060b4b671612060b4b671612060b4b671612060b4b671612060b46052653250b140b1b6716320612060b471838173b073605270b150b1b67187b381b3b073)) = box19941_14_gram42_run0 := by decide +kernel

private def box19941_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram42_run0.bind (run row19941Orientation.signs 1 0xb671))).map Grid.toRows)
private def box19941_14_gram42_run32 : Option (Grid 12) := box19941_14_gram42_run32Rows.map Grid.ofRows
private theorem box19941_14_gram42_run32_eq : (box19941_14_gram42_run0.bind (run row19941Orientation.signs 1 0xb671)) = box19941_14_gram42_run32 := by decide +kernel

private theorem box19941_14_gram42_run : box19941_14_gram40_right.bind (run row19941Orientation.signs 33 0xb671612060b4b671612060b4b671612060b4b671612060b4b671612060b46052653250b140b1b6716320612060b471838173b073605270b150b1b67187b381b3b073) = box19941_14_gram42_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0xb671612060b4b671612060b4b671612060b4b671612060b4b671612060b46052653250b140b1b6716320612060b471838173b073605270b150b1b67187b381b3b073 box19941_14_gram42_run0_eq (box19941_14_gram42_run32_eq)

private def box19941_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram42_run32 0 0 4 11 (32734854658263) false).map Grid.toRows)
private def box19941_14_gram42_left : Option (Grid 12) := box19941_14_gram42_leftRows.map Grid.ofRows
private theorem box19941_14_gram42_left_eq : splitChild? row19941Orientation.signs box19941_14_gram42_run32 0 0 4 11 (32734854658263) false = box19941_14_gram42_left := by decide +kernel

private def box19941_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram42_run32 0 0 4 11 (32734854658263) true).map Grid.toRows)
private def box19941_14_gram42_right : Option (Grid 12) := box19941_14_gram42_rightRows.map Grid.ofRows
private theorem box19941_14_gram42_right_eq : splitChild? row19941Orientation.signs box19941_14_gram42_run32 0 0 4 11 (32734854658263) true = box19941_14_gram42_right := by decide +kernel

private def box19941_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram42_left.bind (run row19941Orientation.signs 32 0x4098809480b39062b051923184b02130321093b821b5b26560b4918480b35062b05184b064b0b680b940652060b48694b05490625062923184b064b0b68060b486949184b05184b064b0b68086945062b05184b064b060b45062b671b051612060b45062b671612060b454b1))).map Grid.toRows)
private def box19941_14_gram43_run0 : Option (Grid 12) := box19941_14_gram43_run0Rows.map Grid.ofRows
private theorem box19941_14_gram43_run0_eq : (box19941_14_gram42_left.bind (run row19941Orientation.signs 32 0x4098809480b39062b051923184b02130321093b821b5b26560b4918480b35062b05184b064b0b680b940652060b48694b05490625062923184b064b0b68060b486949184b05184b064b0b68086945062b05184b064b060b45062b671b051612060b45062b671612060b454b1)) = box19941_14_gram43_run0 := by decide +kernel

private def box19941_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram43_run0.bind (run row19941Orientation.signs 22 0x4098809480b39062b051923184b02130321093b821b5b26560b4918480b35062b05184b064b0b680b9406520))).map Grid.toRows)
private def box19941_14_gram43_run32 : Option (Grid 12) := box19941_14_gram43_run32Rows.map Grid.ofRows
private theorem box19941_14_gram43_run32_eq : (box19941_14_gram43_run0.bind (run row19941Orientation.signs 22 0x4098809480b39062b051923184b02130321093b821b5b26560b4918480b35062b05184b064b0b680b9406520)) = box19941_14_gram43_run32 := by decide +kernel

private theorem box19941_14_gram43_run : box19941_14_gram42_left.bind (run row19941Orientation.signs 54 0x4098809480b39062b051923184b02130321093b821b5b26560b4918480b35062b05184b064b0b680b940652060b48694b05490625062923184b064b0b68060b486949184b05184b064b0b68086945062b05184b064b060b45062b671b051612060b45062b671612060b454b1) = box19941_14_gram43_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x4098809480b39062b051923184b02130321093b821b5b26560b4918480b35062b05184b064b0b680b940652060b48694b05490625062923184b064b0b68060b486949184b05184b064b0b68086945062b05184b064b060b45062b671b051612060b45062b671612060b454b1 box19941_14_gram43_run0_eq (box19941_14_gram43_run32_eq)

def box19941_14_gram43 : Tree 12 := .close 54 0x4098809480b39062b051923184b02130321093b821b5b26560b4918480b35062b05184b064b0b680b940652060b48694b05490625062923184b064b0b68060b486949184b05184b064b0b68086945062b05184b064b060b45062b671b051612060b45062b671612060b454b1
private theorem box19941_14_gram43_checked : box19941_14_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram43_run (by decide +kernel)

private def box19941_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram42_right.bind (run row19941Orientation.signs 27 0x8094906292719761726161b49184976484b064b061b0b680b054506260b4b680869464b184b0612074ba61b460b474b164b154b140b1))).map Grid.toRows)
private def box19941_14_gram44_run0 : Option (Grid 12) := box19941_14_gram44_run0Rows.map Grid.ofRows
private theorem box19941_14_gram44_run0_eq : (box19941_14_gram42_right.bind (run row19941Orientation.signs 27 0x8094906292719761726161b49184976484b064b061b0b680b054506260b4b680869464b184b0612074ba61b460b474b164b154b140b1)) = box19941_14_gram44_run0 := by decide +kernel

private theorem box19941_14_gram44_run : box19941_14_gram42_right.bind (run row19941Orientation.signs 27 0x8094906292719761726161b49184976484b064b061b0b680b054506260b4b680869464b184b0612074ba61b460b474b164b154b140b1) = box19941_14_gram44_run0 :=
  box19941_14_gram44_run0_eq

def box19941_14_gram44 : Tree 12 := .close 27 0x8094906292719761726161b49184976484b064b061b0b680b054506260b4b680869464b184b0612074ba61b460b474b164b154b140b1
private theorem box19941_14_gram44_checked : box19941_14_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram44_run (by decide +kernel)

def box19941_14_gram42 : Tree 12 := .split 33 0xb671612060b4b671612060b4b671612060b4b671612060b4b671612060b46052653250b140b1b6716320612060b471838173b073605270b150b1b67187b381b3b073 4 11 (32734854658263) box19941_14_gram43 box19941_14_gram44
private theorem box19941_14_gram42_checked : box19941_14_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram42_run box19941_14_gram42_left_eq box19941_14_gram42_right_eq box19941_14_gram43_checked box19941_14_gram44_checked

def box19941_14_gram40 : Tree 12 := .split 9 0x40b1b07370b16571b073b652b251b731b031 3 11 (-148617386513094) box19941_14_gram41 box19941_14_gram42
private theorem box19941_14_gram40_checked : box19941_14_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram40_run box19941_14_gram40_left_eq box19941_14_gram40_right_eq box19941_14_gram41_checked box19941_14_gram42_checked

private def box19941_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram39_right.bind (run row19941Orientation.signs 13 0x40b143717183b073708181b365b2b652b671b251b341b731b031))).map Grid.toRows)
private def box19941_14_gram45_run0 : Option (Grid 12) := box19941_14_gram45_run0Rows.map Grid.ofRows
private theorem box19941_14_gram45_run0_eq : (box19941_14_gram39_right.bind (run row19941Orientation.signs 13 0x40b143717183b073708181b365b2b652b671b251b341b731b031)) = box19941_14_gram45_run0 := by decide +kernel

private theorem box19941_14_gram45_run : box19941_14_gram39_right.bind (run row19941Orientation.signs 13 0x40b143717183b073708181b365b2b652b671b251b341b731b031) = box19941_14_gram45_run0 :=
  box19941_14_gram45_run0_eq

private def box19941_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram45_run0 0 0 4 11 (32734854658263) false).map Grid.toRows)
private def box19941_14_gram45_left : Option (Grid 12) := box19941_14_gram45_leftRows.map Grid.ofRows
private theorem box19941_14_gram45_left_eq : splitChild? row19941Orientation.signs box19941_14_gram45_run0 0 0 4 11 (32734854658263) false = box19941_14_gram45_left := by decide +kernel

private def box19941_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram45_run0 0 0 4 11 (32734854658263) true).map Grid.toRows)
private def box19941_14_gram45_right : Option (Grid 12) := box19941_14_gram45_rightRows.map Grid.ofRows
private theorem box19941_14_gram45_right_eq : splitChild? row19941Orientation.signs box19941_14_gram45_run0 0 0 4 11 (32734854658263) true = box19941_14_gram45_right := by decide +kernel

private def box19941_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram45_left.bind (run row19941Orientation.signs 32 0x409880949062605250b140b1923193b860b4918484b064b0b9408173b0739062605250b140b1b671b341923190316120b6a760b4918487b381b38173b073b671a6714371b341403184b064b06120b6a760b487b37183b073605250b140b1b671a6714371b341612074ba43baa3b4a1b460b487b381b3b073605243b150b1b34164b0))).map Grid.toRows)
private def box19941_14_gram46_run0 : Option (Grid 12) := box19941_14_gram46_run0Rows.map Grid.ofRows
private theorem box19941_14_gram46_run0_eq : (box19941_14_gram45_left.bind (run row19941Orientation.signs 32 0x409880949062605250b140b1923193b860b4918484b064b0b9408173b0739062605250b140b1b671b341923190316120b6a760b4918487b381b38173b073b671a6714371b341403184b064b06120b6a760b487b37183b073605250b140b1b671a6714371b341612074ba43baa3b4a1b460b487b381b3b073605243b150b1b34164b0)) = box19941_14_gram46_run0 := by decide +kernel

private def box19941_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram46_run0.bind (run row19941Orientation.signs 32 0x409880949062605250b140b1923193b860b4918484b064b0b9408173b0739062605250b140b1b671b341923190316120b6a760b4918487b381b38173b073b671a671))).map Grid.toRows)
private def box19941_14_gram46_run32 : Option (Grid 12) := box19941_14_gram46_run32Rows.map Grid.ofRows
private theorem box19941_14_gram46_run32_eq : (box19941_14_gram46_run0.bind (run row19941Orientation.signs 32 0x409880949062605250b140b1923193b860b4918484b064b0b9408173b0739062605250b140b1b671b341923190316120b6a760b4918487b381b38173b073b671a671)) = box19941_14_gram46_run32 := by decide +kernel

private def box19941_14_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram46_run32.bind (run row19941Orientation.signs 1 0x4098))).map Grid.toRows)
private def box19941_14_gram46_run64 : Option (Grid 12) := box19941_14_gram46_run64Rows.map Grid.ofRows
private theorem box19941_14_gram46_run64_eq : (box19941_14_gram46_run32.bind (run row19941Orientation.signs 1 0x4098)) = box19941_14_gram46_run64 := by decide +kernel

private theorem box19941_14_gram46_run : box19941_14_gram45_left.bind (run row19941Orientation.signs 65 0x409880949062605250b140b1923193b860b4918484b064b0b9408173b0739062605250b140b1b671b341923190316120b6a760b4918487b381b38173b073b671a6714371b341403184b064b06120b6a760b487b37183b073605250b140b1b671a6714371b341612074ba43baa3b4a1b460b487b381b3b073605243b150b1b34164b0) = box19941_14_gram46_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0x409880949062605250b140b1923193b860b4918484b064b0b9408173b0739062605250b140b1b671b341923190316120b6a760b4918487b381b38173b073b671a6714371b341403184b064b06120b6a760b487b37183b073605250b140b1b671a6714371b341612074ba43baa3b4a1b460b487b381b3b073605243b150b1b34164b0 box19941_14_gram46_run0_eq (run_from_eq row19941Orientation.signs 32 1 0x409880949062605250b140b1923193b860b4918484b064b0b9408173b0739062605250b140b1b671b341923190316120b6a760b4918487b381b38173b073b671a671 box19941_14_gram46_run32_eq (box19941_14_gram46_run64_eq))

def box19941_14_gram46 : Tree 12 := .close 65 0x409880949062605250b140b1923193b860b4918484b064b0b9408173b0739062605250b140b1b671b341923190316120b6a760b4918487b381b38173b073b671a6714371b341403184b064b06120b6a760b487b37183b073605250b140b1b671a6714371b341612074ba43baa3b4a1b460b487b381b3b073605243b150b1b34164b0
private theorem box19941_14_gram46_checked : box19941_14_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram46_run (by decide +kernel)

private def box19941_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram45_right.bind (run row19941Orientation.signs 32 0x80949062605292b150b140b184b08490b980b940b26560b49184908481b38173b07390626052653250b1b671b341923184b064b043b06320612060b4918440b1b671903184b0918487b381b38173b073605264b150b140b1b34184b043b0))).map Grid.toRows)
private def box19941_14_gram47_run0 : Option (Grid 12) := box19941_14_gram47_run0Rows.map Grid.ofRows
private theorem box19941_14_gram47_run0_eq : (box19941_14_gram45_right.bind (run row19941Orientation.signs 32 0x80949062605292b150b140b184b08490b980b940b26560b49184908481b38173b07390626052653250b1b671b341923184b064b043b06320612060b4918440b1b671903184b0918487b381b38173b073605264b150b140b1b34184b043b0)) = box19941_14_gram47_run0 := by decide +kernel

private def box19941_14_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram47_run0.bind (run row19941Orientation.signs 15 0x80949062605292b150b140b184b08490b980b940b26560b49184908481b3))).map Grid.toRows)
private def box19941_14_gram47_run32 : Option (Grid 12) := box19941_14_gram47_run32Rows.map Grid.ofRows
private theorem box19941_14_gram47_run32_eq : (box19941_14_gram47_run0.bind (run row19941Orientation.signs 15 0x80949062605292b150b140b184b08490b980b940b26560b49184908481b3)) = box19941_14_gram47_run32 := by decide +kernel

private theorem box19941_14_gram47_run : box19941_14_gram45_right.bind (run row19941Orientation.signs 47 0x80949062605292b150b140b184b08490b980b940b26560b49184908481b38173b07390626052653250b1b671b341923184b064b043b06320612060b4918440b1b671903184b0918487b381b38173b073605264b150b140b1b34184b043b0) = box19941_14_gram47_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x80949062605292b150b140b184b08490b980b940b26560b49184908481b38173b07390626052653250b1b671b341923184b064b043b06320612060b4918440b1b671903184b0918487b381b38173b073605264b150b140b1b34184b043b0 box19941_14_gram47_run0_eq (box19941_14_gram47_run32_eq)

def box19941_14_gram47 : Tree 12 := .close 47 0x80949062605292b150b140b184b08490b980b940b26560b49184908481b38173b07390626052653250b1b671b341923184b064b043b06320612060b4918440b1b671903184b0918487b381b38173b073605264b150b140b1b34184b043b0
private theorem box19941_14_gram47_checked : box19941_14_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram47_run (by decide +kernel)

def box19941_14_gram45 : Tree 12 := .split 13 0x40b143717183b073708181b365b2b652b671b251b341b731b031 4 11 (32734854658263) box19941_14_gram46 box19941_14_gram47
private theorem box19941_14_gram45_checked : box19941_14_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram45_run box19941_14_gram45_left_eq box19941_14_gram45_right_eq box19941_14_gram46_checked box19941_14_gram47_checked

def box19941_14_gram39 : Tree 12 := .split 0 0x0 1 11 (55911361029229) box19941_14_gram40 box19941_14_gram45
private theorem box19941_14_gram39_checked : box19941_14_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram39_run box19941_14_gram39_left_eq box19941_14_gram39_right_eq box19941_14_gram40_checked box19941_14_gram45_checked

private def box19941_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram38_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_14_gram48_run0 : Option (Grid 12) := box19941_14_gram48_run0Rows.map Grid.ofRows
private theorem box19941_14_gram48_run0_eq : (box19941_14_gram38_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_14_gram48_run0 := by decide +kernel

private theorem box19941_14_gram48_run : box19941_14_gram38_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_14_gram48_run0 :=
  box19941_14_gram48_run0_eq

private def box19941_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram48_run0 0 0 1 11 (55911361029229) false).map Grid.toRows)
private def box19941_14_gram48_left : Option (Grid 12) := box19941_14_gram48_leftRows.map Grid.ofRows
private theorem box19941_14_gram48_left_eq : splitChild? row19941Orientation.signs box19941_14_gram48_run0 0 0 1 11 (55911361029229) false = box19941_14_gram48_left := by decide +kernel

private def box19941_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram48_run0 0 0 1 11 (55911361029229) true).map Grid.toRows)
private def box19941_14_gram48_right : Option (Grid 12) := box19941_14_gram48_rightRows.map Grid.ofRows
private theorem box19941_14_gram48_right_eq : splitChild? row19941Orientation.signs box19941_14_gram48_run0 0 0 1 11 (55911361029229) true = box19941_14_gram48_right := by decide +kernel

private def box19941_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram48_left.bind (run row19941Orientation.signs 12 0xb1a7b74174ba71bab7a474b1b74174baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_14_gram49_run0 : Option (Grid 12) := box19941_14_gram49_run0Rows.map Grid.ofRows
private theorem box19941_14_gram49_run0_eq : (box19941_14_gram48_left.bind (run row19941Orientation.signs 12 0xb1a7b74174ba71bab7a474b1b74174baa1b4b7a474b1b731)) = box19941_14_gram49_run0 := by decide +kernel

private theorem box19941_14_gram49_run : box19941_14_gram48_left.bind (run row19941Orientation.signs 12 0xb1a7b74174ba71bab7a474b1b74174baa1b4b7a474b1b731) = box19941_14_gram49_run0 :=
  box19941_14_gram49_run0_eq

def box19941_14_gram49 : Tree 12 := .close 12 0xb1a7b74174ba71bab7a474b1b74174baa1b4b7a474b1b731
private theorem box19941_14_gram49_checked : box19941_14_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram48_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram49_run (by decide +kernel)

private def box19941_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram48_right.bind (run row19941Orientation.signs 32 0x80949062605250b192719761726184b061b460b49174976464b174bab6a7918481b38173b07361526532a6b140b1b671b741b34184b06370612074ba61b460b4b07364b140b1b6714371b741703174ba71baa1b4b073b65274b143b1b251b731b031))).map Grid.toRows)
private def box19941_14_gram50_run0 : Option (Grid 12) := box19941_14_gram50_run0Rows.map Grid.ofRows
private theorem box19941_14_gram50_run0_eq : (box19941_14_gram48_right.bind (run row19941Orientation.signs 32 0x80949062605250b192719761726184b061b460b49174976464b174bab6a7918481b38173b07361526532a6b140b1b671b741b34184b06370612074ba61b460b4b07364b140b1b6714371b741703174ba71baa1b4b073b65274b143b1b251b731b031)) = box19941_14_gram50_run0 := by decide +kernel

private def box19941_14_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram50_run0.bind (run row19941Orientation.signs 17 0x80949062605250b192719761726184b061b460b49174976464b174bab6a7918481b3))).map Grid.toRows)
private def box19941_14_gram50_run32 : Option (Grid 12) := box19941_14_gram50_run32Rows.map Grid.ofRows
private theorem box19941_14_gram50_run32_eq : (box19941_14_gram50_run0.bind (run row19941Orientation.signs 17 0x80949062605250b192719761726184b061b460b49174976464b174bab6a7918481b3)) = box19941_14_gram50_run32 := by decide +kernel

private theorem box19941_14_gram50_run : box19941_14_gram48_right.bind (run row19941Orientation.signs 49 0x80949062605250b192719761726184b061b460b49174976464b174bab6a7918481b38173b07361526532a6b140b1b671b741b34184b06370612074ba61b460b4b07364b140b1b6714371b741703174ba71baa1b4b073b65274b143b1b251b731b031) = box19941_14_gram50_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x80949062605250b192719761726184b061b460b49174976464b174bab6a7918481b38173b07361526532a6b140b1b671b741b34184b06370612074ba61b460b4b07364b140b1b6714371b741703174ba71baa1b4b073b65274b143b1b251b731b031 box19941_14_gram50_run0_eq (box19941_14_gram50_run32_eq)

def box19941_14_gram50 : Tree 12 := .close 49 0x80949062605250b192719761726184b061b460b49174976464b174bab6a7918481b38173b07361526532a6b140b1b671b741b34184b06370612074ba61b460b4b07364b140b1b6714371b741703174ba71baa1b4b073b65274b143b1b251b731b031
private theorem box19941_14_gram50_checked : box19941_14_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram48_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram50_run (by decide +kernel)

def box19941_14_gram48 : Tree 12 := .split 1 0x74ba 1 11 (55911361029229) box19941_14_gram49 box19941_14_gram50
private theorem box19941_14_gram48_checked : box19941_14_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram48_run box19941_14_gram48_left_eq box19941_14_gram48_right_eq box19941_14_gram49_checked box19941_14_gram50_checked

def box19941_14_gram38 : Tree 12 := .split 5 0x708193b887b381b3b731 4 11 (44323107843746) box19941_14_gram39 box19941_14_gram48
private theorem box19941_14_gram38_checked : box19941_14_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram38_run box19941_14_gram38_left_eq box19941_14_gram38_right_eq box19941_14_gram39_checked box19941_14_gram48_checked

private theorem box19941_14_gram51_run : box19941_14_gram37_right.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram37_right :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram37_right

private def box19941_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram37_right 0 0 4 11 (44323107843746) false).map Grid.toRows)
private def box19941_14_gram51_left : Option (Grid 12) := box19941_14_gram51_leftRows.map Grid.ofRows
private theorem box19941_14_gram51_left_eq : splitChild? row19941Orientation.signs box19941_14_gram37_right 0 0 4 11 (44323107843746) false = box19941_14_gram51_left := by decide +kernel

private def box19941_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram37_right 0 0 4 11 (44323107843746) true).map Grid.toRows)
private def box19941_14_gram51_right : Option (Grid 12) := box19941_14_gram51_rightRows.map Grid.ofRows
private theorem box19941_14_gram51_right_eq : splitChild? row19941Orientation.signs box19941_14_gram37_right 0 0 4 11 (44323107843746) true = box19941_14_gram51_right := by decide +kernel

private theorem box19941_14_gram52_run : box19941_14_gram51_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram51_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram51_left

private def box19941_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram51_left 0 0 1 11 (55911361029229) false).map Grid.toRows)
private def box19941_14_gram52_left : Option (Grid 12) := box19941_14_gram52_leftRows.map Grid.ofRows
private theorem box19941_14_gram52_left_eq : splitChild? row19941Orientation.signs box19941_14_gram51_left 0 0 1 11 (55911361029229) false = box19941_14_gram52_left := by decide +kernel

private def box19941_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram51_left 0 0 1 11 (55911361029229) true).map Grid.toRows)
private def box19941_14_gram52_right : Option (Grid 12) := box19941_14_gram52_rightRows.map Grid.ofRows
private theorem box19941_14_gram52_right_eq : splitChild? row19941Orientation.signs box19941_14_gram51_left 0 0 1 11 (55911361029229) true = box19941_14_gram52_right := by decide +kernel

private def box19941_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram52_left.bind (run row19941Orientation.signs 7 0x43714351b65274b154b1b251b051))).map Grid.toRows)
private def box19941_14_gram53_run0 : Option (Grid 12) := box19941_14_gram53_run0Rows.map Grid.ofRows
private theorem box19941_14_gram53_run0_eq : (box19941_14_gram52_left.bind (run row19941Orientation.signs 7 0x43714351b65274b154b1b251b051)) = box19941_14_gram53_run0 := by decide +kernel

private theorem box19941_14_gram53_run : box19941_14_gram52_left.bind (run row19941Orientation.signs 7 0x43714351b65274b154b1b251b051) = box19941_14_gram53_run0 :=
  box19941_14_gram53_run0_eq

private def box19941_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram53_run0 0 0 3 11 (-125440880142128) false).map Grid.toRows)
private def box19941_14_gram53_left : Option (Grid 12) := box19941_14_gram53_leftRows.map Grid.ofRows
private theorem box19941_14_gram53_left_eq : splitChild? row19941Orientation.signs box19941_14_gram53_run0 0 0 3 11 (-125440880142128) false = box19941_14_gram53_left := by decide +kernel

private def box19941_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram53_run0 0 0 3 11 (-125440880142128) true).map Grid.toRows)
private def box19941_14_gram53_right : Option (Grid 12) := box19941_14_gram53_rightRows.map Grid.ofRows
private theorem box19941_14_gram53_right_eq : splitChild? row19941Orientation.signs box19941_14_gram53_run0 0 0 3 11 (-125440880142128) true = box19941_14_gram53_right := by decide +kernel

private def box19941_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram53_left.bind (run row19941Orientation.signs 32 0x9064904390626052653260b163519041923164b061b0b6802130321061b48694938491842153b6526052653243b1b671635184b064b081b061b053104310b21080b3605250b140b1b6716571b031b073708187b381b3b731))).map Grid.toRows)
private def box19941_14_gram54_run0 : Option (Grid 12) := box19941_14_gram54_run0Rows.map Grid.ofRows
private theorem box19941_14_gram54_run0_eq : (box19941_14_gram53_left.bind (run row19941Orientation.signs 32 0x9064904390626052653260b163519041923164b061b0b6802130321061b48694938491842153b6526052653243b1b671635184b064b081b061b053104310b21080b3605250b140b1b6716571b031b073708187b381b3b731)) = box19941_14_gram54_run0 := by decide +kernel

private def box19941_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram54_run0.bind (run row19941Orientation.signs 12 0x9064904390626052653260b163519041923164b061b0b680))).map Grid.toRows)
private def box19941_14_gram54_run32 : Option (Grid 12) := box19941_14_gram54_run32Rows.map Grid.ofRows
private theorem box19941_14_gram54_run32_eq : (box19941_14_gram54_run0.bind (run row19941Orientation.signs 12 0x9064904390626052653260b163519041923164b061b0b680)) = box19941_14_gram54_run32 := by decide +kernel

private theorem box19941_14_gram54_run : box19941_14_gram53_left.bind (run row19941Orientation.signs 44 0x9064904390626052653260b163519041923164b061b0b6802130321061b48694938491842153b6526052653243b1b671635184b064b081b061b053104310b21080b3605250b140b1b6716571b031b073708187b381b3b731) = box19941_14_gram54_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x9064904390626052653260b163519041923164b061b0b6802130321061b48694938491842153b6526052653243b1b671635184b064b081b061b053104310b21080b3605250b140b1b6716571b031b073708187b381b3b731 box19941_14_gram54_run0_eq (box19941_14_gram54_run32_eq)

def box19941_14_gram54 : Tree 12 := .close 44 0x9064904390626052653260b163519041923164b061b0b6802130321061b48694938491842153b6526052653243b1b671635184b064b081b061b053104310b21080b3605250b140b1b6716571b031b073708187b381b3b731
private theorem box19941_14_gram54_checked : box19941_14_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram53_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram54_run (by decide +kernel)

private def box19941_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram53_right.bind (run row19941Orientation.signs 3 0x54b3b45343b1))).map Grid.toRows)
private def box19941_14_gram55_run0 : Option (Grid 12) := box19941_14_gram55_run0Rows.map Grid.ofRows
private theorem box19941_14_gram55_run0_eq : (box19941_14_gram53_right.bind (run row19941Orientation.signs 3 0x54b3b45343b1)) = box19941_14_gram55_run0 := by decide +kernel

private theorem box19941_14_gram55_run : box19941_14_gram53_right.bind (run row19941Orientation.signs 3 0x54b3b45343b1) = box19941_14_gram55_run0 :=
  box19941_14_gram55_run0_eq

def box19941_14_gram55 : Tree 12 := .close 3 0x54b3b45343b1
private theorem box19941_14_gram55_checked : box19941_14_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram55_run (by decide +kernel)

def box19941_14_gram53 : Tree 12 := .split 7 0x43714351b65274b154b1b251b051 3 11 (-125440880142128) box19941_14_gram54 box19941_14_gram55
private theorem box19941_14_gram53_checked : box19941_14_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram52_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram53_run box19941_14_gram53_left_eq box19941_14_gram53_right_eq box19941_14_gram54_checked box19941_14_gram55_checked

private def box19941_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram52_right.bind (run row19941Orientation.signs 9 0x7081435187b381b3b65254b1b251b051b731))).map Grid.toRows)
private def box19941_14_gram56_run0 : Option (Grid 12) := box19941_14_gram56_run0Rows.map Grid.ofRows
private theorem box19941_14_gram56_run0_eq : (box19941_14_gram52_right.bind (run row19941Orientation.signs 9 0x7081435187b381b3b65254b1b251b051b731)) = box19941_14_gram56_run0 := by decide +kernel

private theorem box19941_14_gram56_run : box19941_14_gram52_right.bind (run row19941Orientation.signs 9 0x7081435187b381b3b65254b1b251b051b731) = box19941_14_gram56_run0 :=
  box19941_14_gram56_run0_eq

private def box19941_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram56_run0 0 0 3 11 (-125440880142128) false).map Grid.toRows)
private def box19941_14_gram56_left : Option (Grid 12) := box19941_14_gram56_leftRows.map Grid.ofRows
private theorem box19941_14_gram56_left_eq : splitChild? row19941Orientation.signs box19941_14_gram56_run0 0 0 3 11 (-125440880142128) false = box19941_14_gram56_left := by decide +kernel

private def box19941_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram56_run0 0 0 3 11 (-125440880142128) true).map Grid.toRows)
private def box19941_14_gram56_right : Option (Grid 12) := box19941_14_gram56_rightRows.map Grid.ofRows
private theorem box19941_14_gram56_right_eq : splitChild? row19941Orientation.signs box19941_14_gram56_run0 0 0 3 11 (-125440880142128) true = box19941_14_gram56_right := by decide +kernel

private def box19941_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram56_left.bind (run row19941Orientation.signs 24 0x6532b6716320612060b46052653250b16520b07370b150b140b171838173b07370b1708193b887b381b3b073b671b731))).map Grid.toRows)
private def box19941_14_gram57_run0 : Option (Grid 12) := box19941_14_gram57_run0Rows.map Grid.ofRows
private theorem box19941_14_gram57_run0_eq : (box19941_14_gram56_left.bind (run row19941Orientation.signs 24 0x6532b6716320612060b46052653250b16520b07370b150b140b171838173b07370b1708193b887b381b3b073b671b731)) = box19941_14_gram57_run0 := by decide +kernel

private theorem box19941_14_gram57_run : box19941_14_gram56_left.bind (run row19941Orientation.signs 24 0x6532b6716320612060b46052653250b16520b07370b150b140b171838173b07370b1708193b887b381b3b073b671b731) = box19941_14_gram57_run0 :=
  box19941_14_gram57_run0_eq

private def box19941_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram57_run0 0 0 4 11 (32734854658263) false).map Grid.toRows)
private def box19941_14_gram57_left : Option (Grid 12) := box19941_14_gram57_leftRows.map Grid.ofRows
private theorem box19941_14_gram57_left_eq : splitChild? row19941Orientation.signs box19941_14_gram57_run0 0 0 4 11 (32734854658263) false = box19941_14_gram57_left := by decide +kernel

private def box19941_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram57_run0 0 0 4 11 (32734854658263) true).map Grid.toRows)
private def box19941_14_gram57_right : Option (Grid 12) := box19941_14_gram57_rightRows.map Grid.ofRows
private theorem box19941_14_gram57_right_eq : splitChild? row19941Orientation.signs box19941_14_gram57_run0 0 0 4 11 (32734854658263) true = box19941_14_gram57_right := by decide +kernel

private def box19941_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram57_left.bind (run row19941Orientation.signs 19 0x64b0b6a7a671612060b4a8b3b671a341612060b4b67143516120a2b5a5b4a1b460b454b164b0))).map Grid.toRows)
private def box19941_14_gram58_run0 : Option (Grid 12) := box19941_14_gram58_run0Rows.map Grid.ofRows
private theorem box19941_14_gram58_run0_eq : (box19941_14_gram57_left.bind (run row19941Orientation.signs 19 0x64b0b6a7a671612060b4a8b3b671a341612060b4b67143516120a2b5a5b4a1b460b454b164b0)) = box19941_14_gram58_run0 := by decide +kernel

private theorem box19941_14_gram58_run : box19941_14_gram57_left.bind (run row19941Orientation.signs 19 0x64b0b6a7a671612060b4a8b3b671a341612060b4b67143516120a2b5a5b4a1b460b454b164b0) = box19941_14_gram58_run0 :=
  box19941_14_gram58_run0_eq

private def box19941_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram58_run0 0 0 1 11 (61705487621970) false).map Grid.toRows)
private def box19941_14_gram58_left : Option (Grid 12) := box19941_14_gram58_leftRows.map Grid.ofRows
private theorem box19941_14_gram58_left_eq : splitChild? row19941Orientation.signs box19941_14_gram58_run0 0 0 1 11 (61705487621970) false = box19941_14_gram58_left := by decide +kernel

private def box19941_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram58_run0 0 0 1 11 (61705487621970) true).map Grid.toRows)
private def box19941_14_gram58_right : Option (Grid 12) := box19941_14_gram58_rightRows.map Grid.ofRows
private theorem box19941_14_gram58_right_eq : splitChild? row19941Orientation.signs box19941_14_gram58_run0 0 0 1 11 (61705487621970) true = box19941_14_gram58_right := by decide +kernel

private def box19941_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram58_left.bind (run row19941Orientation.signs 8 0x6540652060b4605254b150b140b1b031))).map Grid.toRows)
private def box19941_14_gram59_run0 : Option (Grid 12) := box19941_14_gram59_run0Rows.map Grid.ofRows
private theorem box19941_14_gram59_run0_eq : (box19941_14_gram58_left.bind (run row19941Orientation.signs 8 0x6540652060b4605254b150b140b1b031)) = box19941_14_gram59_run0 := by decide +kernel

private theorem box19941_14_gram59_run : box19941_14_gram58_left.bind (run row19941Orientation.signs 8 0x6540652060b4605254b150b140b1b031) = box19941_14_gram59_run0 :=
  box19941_14_gram59_run0_eq

def box19941_14_gram59 : Tree 12 := .close 8 0x6540652060b4605254b150b140b1b031
private theorem box19941_14_gram59_checked : box19941_14_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram59_run (by decide +kernel)

private def box19941_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram58_right.bind (run row19941Orientation.signs 32 0x84b0849080949084b05480a390625062605240b1b051a051a341903184b0928660b486949184b654b054a8b3a0b382a3a2535062a0b150b140b14351a051a34184b064b06520b6a7a5b4a1b460b4b654b073605254b143b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_14_gram60_run0 : Option (Grid 12) := box19941_14_gram60_run0Rows.map Grid.ofRows
private theorem box19941_14_gram60_run0_eq : (box19941_14_gram58_right.bind (run row19941Orientation.signs 32 0x84b0849080949084b05480a390625062605240b1b051a051a341903184b0928660b486949184b654b054a8b3a0b382a3a2535062a0b150b140b14351a051a34184b064b06520b6a7a5b4a1b460b4b654b073605254b143b150b140b1b671b051b731)) = box19941_14_gram60_run0 := by decide +kernel

private def box19941_14_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram60_run0.bind (run row19941Orientation.signs 17 0x84b0849080949084b05480a390625062605240b1b051a051a341903184b0928660b4))).map Grid.toRows)
private def box19941_14_gram60_run32 : Option (Grid 12) := box19941_14_gram60_run32Rows.map Grid.ofRows
private theorem box19941_14_gram60_run32_eq : (box19941_14_gram60_run0.bind (run row19941Orientation.signs 17 0x84b0849080949084b05480a390625062605240b1b051a051a341903184b0928660b4)) = box19941_14_gram60_run32 := by decide +kernel

private theorem box19941_14_gram60_run : box19941_14_gram58_right.bind (run row19941Orientation.signs 49 0x84b0849080949084b05480a390625062605240b1b051a051a341903184b0928660b486949184b654b054a8b3a0b382a3a2535062a0b150b140b14351a051a34184b064b06520b6a7a5b4a1b460b4b654b073605254b143b150b140b1b671b051b731) = box19941_14_gram60_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x84b0849080949084b05480a390625062605240b1b051a051a341903184b0928660b486949184b654b054a8b3a0b382a3a2535062a0b150b140b14351a051a34184b064b06520b6a7a5b4a1b460b4b654b073605254b143b150b140b1b671b051b731 box19941_14_gram60_run0_eq (box19941_14_gram60_run32_eq)

def box19941_14_gram60 : Tree 12 := .close 49 0x84b0849080949084b05480a390625062605240b1b051a051a341903184b0928660b486949184b654b054a8b3a0b382a3a2535062a0b150b140b14351a051a34184b064b06520b6a7a5b4a1b460b4b654b073605254b143b150b140b1b671b051b731
private theorem box19941_14_gram60_checked : box19941_14_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram60_run (by decide +kernel)

def box19941_14_gram58 : Tree 12 := .split 19 0x64b0b6a7a671612060b4a8b3b671a341612060b4b67143516120a2b5a5b4a1b460b454b164b0 1 11 (61705487621970) box19941_14_gram59 box19941_14_gram60
private theorem box19941_14_gram58_checked : box19941_14_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram58_run box19941_14_gram58_left_eq box19941_14_gram58_right_eq box19941_14_gram59_checked box19941_14_gram60_checked

private def box19941_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram57_right.bind (run row19941Orientation.signs 32 0x809480b3b0739062605292b150b140b1b961b05184b061b0b680b940b730b6a79076b26561b460b4869491849084976480b3b0735062a6b1b05184b064b0b680b7306520b6a760b48694b0545062a6b164b1b6806120b6a761b460b4869464b0b680a680b6a7869464b1a6806120b6a761b460b48694a8b364b1b671a3419041a680612061b4a0b460b486949184a8b364b1a0b1b6714351a341a04184b06120a1b461b460b474b164b154b140b1))).map Grid.toRows)
private def box19941_14_gram61_run0 : Option (Grid 12) := box19941_14_gram61_run0Rows.map Grid.ofRows
private theorem box19941_14_gram61_run0_eq : (box19941_14_gram57_right.bind (run row19941Orientation.signs 32 0x809480b3b0739062605292b150b140b1b961b05184b061b0b680b940b730b6a79076b26561b460b4869491849084976480b3b0735062a6b1b05184b064b0b680b7306520b6a760b48694b0545062a6b164b1b6806120b6a761b460b4869464b0b680a680b6a7869464b1a6806120b6a761b460b48694a8b364b1b671a3419041a680612061b4a0b460b486949184a8b364b1a0b1b6714351a341a04184b06120a1b461b460b474b164b154b140b1)) = box19941_14_gram61_run0 := by decide +kernel

private def box19941_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram61_run0.bind (run row19941Orientation.signs 32 0x809480b3b0739062605292b150b140b1b961b05184b061b0b680b940b730b6a79076b26561b460b4869491849084976480b3b0735062a6b1b05184b064b0b680b7306520b6a760b48694b0545062a6b164b1b6806120b6a761b460b4869464b0b680a680b6a7869464b1a6806120))).map Grid.toRows)
private def box19941_14_gram61_run32 : Option (Grid 12) := box19941_14_gram61_run32Rows.map Grid.ofRows
private theorem box19941_14_gram61_run32_eq : (box19941_14_gram61_run0.bind (run row19941Orientation.signs 32 0x809480b3b0739062605292b150b140b1b961b05184b061b0b680b940b730b6a79076b26561b460b4869491849084976480b3b0735062a6b1b05184b064b0b680b7306520b6a760b48694b0545062a6b164b1b6806120b6a761b460b4869464b0b680a680b6a7869464b1a6806120)) = box19941_14_gram61_run32 := by decide +kernel

private def box19941_14_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram61_run32.bind (run row19941Orientation.signs 23 0x809480b3b0739062605292b150b140b1b961b05184b061b0b680b940b730b6a79076b26561b460b4869491849084))).map Grid.toRows)
private def box19941_14_gram61_run64 : Option (Grid 12) := box19941_14_gram61_run64Rows.map Grid.ofRows
private theorem box19941_14_gram61_run64_eq : (box19941_14_gram61_run32.bind (run row19941Orientation.signs 23 0x809480b3b0739062605292b150b140b1b961b05184b061b0b680b940b730b6a79076b26561b460b4869491849084)) = box19941_14_gram61_run64 := by decide +kernel

private theorem box19941_14_gram61_run : box19941_14_gram57_right.bind (run row19941Orientation.signs 87 0x809480b3b0739062605292b150b140b1b961b05184b061b0b680b940b730b6a79076b26561b460b4869491849084976480b3b0735062a6b1b05184b064b0b680b7306520b6a760b48694b0545062a6b164b1b6806120b6a761b460b4869464b0b680a680b6a7869464b1a6806120b6a761b460b48694a8b364b1b671a3419041a680612061b4a0b460b486949184a8b364b1a0b1b6714351a341a04184b06120a1b461b460b474b164b154b140b1) = box19941_14_gram61_run64 :=
  run_from_eq row19941Orientation.signs 32 55 0x809480b3b0739062605292b150b140b1b961b05184b061b0b680b940b730b6a79076b26561b460b4869491849084976480b3b0735062a6b1b05184b064b0b680b7306520b6a760b48694b0545062a6b164b1b6806120b6a761b460b4869464b0b680a680b6a7869464b1a6806120b6a761b460b48694a8b364b1b671a3419041a680612061b4a0b460b486949184a8b364b1a0b1b6714351a341a04184b06120a1b461b460b474b164b154b140b1 box19941_14_gram61_run0_eq (run_from_eq row19941Orientation.signs 32 23 0x809480b3b0739062605292b150b140b1b961b05184b061b0b680b940b730b6a79076b26561b460b4869491849084976480b3b0735062a6b1b05184b064b0b680b7306520b6a760b48694b0545062a6b164b1b6806120b6a761b460b4869464b0b680a680b6a7869464b1a6806120 box19941_14_gram61_run32_eq (box19941_14_gram61_run64_eq))

def box19941_14_gram61 : Tree 12 := .close 87 0x809480b3b0739062605292b150b140b1b961b05184b061b0b680b940b730b6a79076b26561b460b4869491849084976480b3b0735062a6b1b05184b064b0b680b7306520b6a760b48694b0545062a6b164b1b6806120b6a761b460b4869464b0b680a680b6a7869464b1a6806120b6a761b460b48694a8b364b1b671a3419041a680612061b4a0b460b486949184a8b364b1a0b1b6714351a341a04184b06120a1b461b460b474b164b154b140b1
private theorem box19941_14_gram61_checked : box19941_14_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram57_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram61_run (by decide +kernel)

def box19941_14_gram57 : Tree 12 := .split 24 0x6532b6716320612060b46052653250b16520b07370b150b140b171838173b07370b1708193b887b381b3b073b671b731 4 11 (32734854658263) box19941_14_gram58 box19941_14_gram61
private theorem box19941_14_gram57_checked : box19941_14_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram57_run box19941_14_gram57_left_eq box19941_14_gram57_right_eq box19941_14_gram58_checked box19941_14_gram61_checked

private def box19941_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram56_right.bind (run row19941Orientation.signs 8 0x51b3b15353b1b310531050b1b031b073))).map Grid.toRows)
private def box19941_14_gram62_run0 : Option (Grid 12) := box19941_14_gram62_run0Rows.map Grid.ofRows
private theorem box19941_14_gram62_run0_eq : (box19941_14_gram56_right.bind (run row19941Orientation.signs 8 0x51b3b15353b1b310531050b1b031b073)) = box19941_14_gram62_run0 := by decide +kernel

private theorem box19941_14_gram62_run : box19941_14_gram56_right.bind (run row19941Orientation.signs 8 0x51b3b15353b1b310531050b1b031b073) = box19941_14_gram62_run0 :=
  box19941_14_gram62_run0_eq

def box19941_14_gram62 : Tree 12 := .close 8 0x51b3b15353b1b310531050b1b031b073
private theorem box19941_14_gram62_checked : box19941_14_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram62_run (by decide +kernel)

def box19941_14_gram56 : Tree 12 := .split 9 0x7081435187b381b3b65254b1b251b051b731 3 11 (-125440880142128) box19941_14_gram57 box19941_14_gram62
private theorem box19941_14_gram56_checked : box19941_14_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram52_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram56_run box19941_14_gram56_left_eq box19941_14_gram56_right_eq box19941_14_gram57_checked box19941_14_gram62_checked

def box19941_14_gram52 : Tree 12 := .split 0 0x0 1 11 (55911361029229) box19941_14_gram53 box19941_14_gram56
private theorem box19941_14_gram52_checked : box19941_14_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram52_run box19941_14_gram52_left_eq box19941_14_gram52_right_eq box19941_14_gram53_checked box19941_14_gram56_checked

private theorem box19941_14_gram63_run : box19941_14_gram51_right.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram51_right :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram51_right

private def box19941_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram51_right 0 0 1 11 (55911361029229) false).map Grid.toRows)
private def box19941_14_gram63_left : Option (Grid 12) := box19941_14_gram63_leftRows.map Grid.ofRows
private theorem box19941_14_gram63_left_eq : splitChild? row19941Orientation.signs box19941_14_gram51_right 0 0 1 11 (55911361029229) false = box19941_14_gram63_left := by decide +kernel

private def box19941_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram51_right 0 0 1 11 (55911361029229) true).map Grid.toRows)
private def box19941_14_gram63_right : Option (Grid 12) := box19941_14_gram63_rightRows.map Grid.ofRows
private theorem box19941_14_gram63_right_eq : splitChild? row19941Orientation.signs box19941_14_gram51_right 0 0 1 11 (55911361029229) true = box19941_14_gram63_right := by decide +kernel

private def box19941_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram63_left.bind (run row19941Orientation.signs 32 0x8496869486b064b0b640b652605265326032b67164b061b06320b21032102153b6526052b67184b065205310b21050b140b1b031b073705175baa5b1a1b4b051b731))).map Grid.toRows)
private def box19941_14_gram64_run0 : Option (Grid 12) := box19941_14_gram64_run0Rows.map Grid.ofRows
private theorem box19941_14_gram64_run0_eq : (box19941_14_gram63_left.bind (run row19941Orientation.signs 32 0x8496869486b064b0b640b652605265326032b67164b061b06320b21032102153b6526052b67184b065205310b21050b140b1b031b073705175baa5b1a1b4b051b731)) = box19941_14_gram64_run0 := by decide +kernel

private def box19941_14_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram64_run0.bind (run row19941Orientation.signs 1 0x8496))).map Grid.toRows)
private def box19941_14_gram64_run32 : Option (Grid 12) := box19941_14_gram64_run32Rows.map Grid.ofRows
private theorem box19941_14_gram64_run32_eq : (box19941_14_gram64_run0.bind (run row19941Orientation.signs 1 0x8496)) = box19941_14_gram64_run32 := by decide +kernel

private theorem box19941_14_gram64_run : box19941_14_gram63_left.bind (run row19941Orientation.signs 33 0x8496869486b064b0b640b652605265326032b67164b061b06320b21032102153b6526052b67184b065205310b21050b140b1b031b073705175baa5b1a1b4b051b731) = box19941_14_gram64_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x8496869486b064b0b640b652605265326032b67164b061b06320b21032102153b6526052b67184b065205310b21050b140b1b031b073705175baa5b1a1b4b051b731 box19941_14_gram64_run0_eq (box19941_14_gram64_run32_eq)

def box19941_14_gram64 : Tree 12 := .close 33 0x8496869486b064b0b640b652605265326032b67164b061b06320b21032102153b6526052b67184b065205310b21050b140b1b031b073705175baa5b1a1b4b051b731
private theorem box19941_14_gram64_checked : box19941_14_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram64_run (by decide +kernel)

private def box19941_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram63_right.bind (run row19941Orientation.signs 17 0x653265716320605270b150b1b073705175ba71baa5b4a1b4b65254b1b251b051b731))).map Grid.toRows)
private def box19941_14_gram65_run0 : Option (Grid 12) := box19941_14_gram65_run0Rows.map Grid.ofRows
private theorem box19941_14_gram65_run0_eq : (box19941_14_gram63_right.bind (run row19941Orientation.signs 17 0x653265716320605270b150b1b073705175ba71baa5b4a1b4b65254b1b251b051b731)) = box19941_14_gram65_run0 := by decide +kernel

private theorem box19941_14_gram65_run : box19941_14_gram63_right.bind (run row19941Orientation.signs 17 0x653265716320605270b150b1b073705175ba71baa5b4a1b4b65254b1b251b051b731) = box19941_14_gram65_run0 :=
  box19941_14_gram65_run0_eq

private def box19941_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram65_run0 0 0 3 11 (-125440880142128) false).map Grid.toRows)
private def box19941_14_gram65_left : Option (Grid 12) := box19941_14_gram65_leftRows.map Grid.ofRows
private theorem box19941_14_gram65_left_eq : splitChild? row19941Orientation.signs box19941_14_gram65_run0 0 0 3 11 (-125440880142128) false = box19941_14_gram65_left := by decide +kernel

private def box19941_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram65_run0 0 0 3 11 (-125440880142128) true).map Grid.toRows)
private def box19941_14_gram65_right : Option (Grid 12) := box19941_14_gram65_rightRows.map Grid.ofRows
private theorem box19941_14_gram65_right_eq : splitChild? row19941Orientation.signs box19941_14_gram65_run0 0 0 3 11 (-125440880142128) true = box19941_14_gram65_right := by decide +kernel

private def box19941_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram65_left.bind (run row19941Orientation.signs 9 0xb6716120605250b174ba71ba81b3b073b731))).map Grid.toRows)
private def box19941_14_gram66_run0 : Option (Grid 12) := box19941_14_gram66_run0Rows.map Grid.ofRows
private theorem box19941_14_gram66_run0_eq : (box19941_14_gram65_left.bind (run row19941Orientation.signs 9 0xb6716120605250b174ba71ba81b3b073b731)) = box19941_14_gram66_run0 := by decide +kernel

private theorem box19941_14_gram66_run : box19941_14_gram65_left.bind (run row19941Orientation.signs 9 0xb6716120605250b174ba71ba81b3b073b731) = box19941_14_gram66_run0 :=
  box19941_14_gram66_run0_eq

private def box19941_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram66_run0 0 0 4 11 (55911361029229) false).map Grid.toRows)
private def box19941_14_gram66_left : Option (Grid 12) := box19941_14_gram66_leftRows.map Grid.ofRows
private theorem box19941_14_gram66_left_eq : splitChild? row19941Orientation.signs box19941_14_gram66_run0 0 0 4 11 (55911361029229) false = box19941_14_gram66_left := by decide +kernel

private def box19941_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram66_run0 0 0 4 11 (55911361029229) true).map Grid.toRows)
private def box19941_14_gram66_right : Option (Grid 12) := box19941_14_gram66_rightRows.map Grid.ofRows
private theorem box19941_14_gram66_right_eq : splitChild? row19941Orientation.signs box19941_14_gram66_run0 0 0 4 11 (55911361029229) true = box19941_14_gram66_right := by decide +kernel

private def box19941_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram66_left.bind (run row19941Orientation.signs 32 0x8094906292719761726161b49764b6546152653264b1b6a1637061b460b4b65461526532a6b1b680637061b460b48694918464b1b671703184b0612071baa1b461b460b474b164b154b140b1))).map Grid.toRows)
private def box19941_14_gram67_run0 : Option (Grid 12) := box19941_14_gram67_run0Rows.map Grid.ofRows
private theorem box19941_14_gram67_run0_eq : (box19941_14_gram66_left.bind (run row19941Orientation.signs 32 0x8094906292719761726161b49764b6546152653264b1b6a1637061b460b4b65461526532a6b1b680637061b460b48694918464b1b671703184b0612071baa1b461b460b474b164b154b140b1)) = box19941_14_gram67_run0 := by decide +kernel

private def box19941_14_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram67_run0.bind (run row19941Orientation.signs 6 0x8094906292719761726161b4))).map Grid.toRows)
private def box19941_14_gram67_run32 : Option (Grid 12) := box19941_14_gram67_run32Rows.map Grid.ofRows
private theorem box19941_14_gram67_run32_eq : (box19941_14_gram67_run0.bind (run row19941Orientation.signs 6 0x8094906292719761726161b4)) = box19941_14_gram67_run32 := by decide +kernel

private theorem box19941_14_gram67_run : box19941_14_gram66_left.bind (run row19941Orientation.signs 38 0x8094906292719761726161b49764b6546152653264b1b6a1637061b460b4b65461526532a6b1b680637061b460b48694918464b1b671703184b0612071baa1b461b460b474b164b154b140b1) = box19941_14_gram67_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x8094906292719761726161b49764b6546152653264b1b6a1637061b460b4b65461526532a6b1b680637061b460b48694918464b1b671703184b0612071baa1b461b460b474b164b154b140b1 box19941_14_gram67_run0_eq (box19941_14_gram67_run32_eq)

def box19941_14_gram67 : Tree 12 := .close 38 0x8094906292719761726161b49764b6546152653264b1b6a1637061b460b4b65461526532a6b1b680637061b460b48694918464b1b671703184b0612071baa1b461b460b474b164b154b140b1
private theorem box19941_14_gram67_checked : box19941_14_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram66_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram67_run (by decide +kernel)

private def box19941_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram66_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_14_gram68_run0 : Option (Grid 12) := box19941_14_gram68_run0Rows.map Grid.ofRows
private theorem box19941_14_gram68_run0_eq : (box19941_14_gram66_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_14_gram68_run0 := by decide +kernel

private theorem box19941_14_gram68_run : box19941_14_gram66_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_14_gram68_run0 :=
  box19941_14_gram68_run0_eq

def box19941_14_gram68 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_14_gram68_checked : box19941_14_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram68_run (by decide +kernel)

def box19941_14_gram66 : Tree 12 := .split 9 0xb6716120605250b174ba71ba81b3b073b731 4 11 (55911361029229) box19941_14_gram67 box19941_14_gram68
private theorem box19941_14_gram66_checked : box19941_14_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram65_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram66_run box19941_14_gram66_left_eq box19941_14_gram66_right_eq box19941_14_gram67_checked box19941_14_gram68_checked

private def box19941_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram65_right.bind (run row19941Orientation.signs 7 0x51b3b15353b1b310531050b1b031))).map Grid.toRows)
private def box19941_14_gram69_run0 : Option (Grid 12) := box19941_14_gram69_run0Rows.map Grid.ofRows
private theorem box19941_14_gram69_run0_eq : (box19941_14_gram65_right.bind (run row19941Orientation.signs 7 0x51b3b15353b1b310531050b1b031)) = box19941_14_gram69_run0 := by decide +kernel

private theorem box19941_14_gram69_run : box19941_14_gram65_right.bind (run row19941Orientation.signs 7 0x51b3b15353b1b310531050b1b031) = box19941_14_gram69_run0 :=
  box19941_14_gram69_run0_eq

def box19941_14_gram69 : Tree 12 := .close 7 0x51b3b15353b1b310531050b1b031
private theorem box19941_14_gram69_checked : box19941_14_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram69_run (by decide +kernel)

def box19941_14_gram65 : Tree 12 := .split 17 0x653265716320605270b150b1b073705175ba71baa5b4a1b4b65254b1b251b051b731 3 11 (-125440880142128) box19941_14_gram66 box19941_14_gram69
private theorem box19941_14_gram65_checked : box19941_14_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram65_run box19941_14_gram65_left_eq box19941_14_gram65_right_eq box19941_14_gram66_checked box19941_14_gram69_checked

def box19941_14_gram63 : Tree 12 := .split 0 0x0 1 11 (55911361029229) box19941_14_gram64 box19941_14_gram65
private theorem box19941_14_gram63_checked : box19941_14_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram63_run box19941_14_gram63_left_eq box19941_14_gram63_right_eq box19941_14_gram64_checked box19941_14_gram65_checked

def box19941_14_gram51 : Tree 12 := .split 0 0x0 4 11 (44323107843746) box19941_14_gram52 box19941_14_gram63
private theorem box19941_14_gram51_checked : box19941_14_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram51_run box19941_14_gram51_left_eq box19941_14_gram51_right_eq box19941_14_gram52_checked box19941_14_gram63_checked

def box19941_14_gram37 : Tree 12 := .split 0 0x0 3 11 (-137029133327611) box19941_14_gram38 box19941_14_gram51
theorem box19941_14_gram37_checked : box19941_14_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram37_run box19941_14_gram37_left_eq box19941_14_gram37_right_eq box19941_14_gram38_checked box19941_14_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
