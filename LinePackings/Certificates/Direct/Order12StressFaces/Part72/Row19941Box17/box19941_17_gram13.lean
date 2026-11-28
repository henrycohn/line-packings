module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

/-! # Gram checks for row 19941 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_17_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram12_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_17_gram13_run0 : Option (Grid 12) := box19941_17_gram13_run0Rows.map Grid.ofRows
private theorem box19941_17_gram13_run0_eq : (box19941_17_gram12_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_17_gram13_run0 := by decide +kernel

private theorem box19941_17_gram13_run : box19941_17_gram12_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_17_gram13_run0 :=
  box19941_17_gram13_run0_eq

private def box19941_17_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram13_run0 0 0 4 11 (45816331701842) false).map Grid.toRows)
private def box19941_17_gram13_left : Option (Grid 12) := box19941_17_gram13_leftRows.map Grid.ofRows
private theorem box19941_17_gram13_left_eq : splitChild? row19941Orientation.signs box19941_17_gram13_run0 0 0 4 11 (45816331701842) false = box19941_17_gram13_left := by decide +kernel

private def box19941_17_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram13_run0 0 0 4 11 (45816331701842) true).map Grid.toRows)
private def box19941_17_gram13_right : Option (Grid 12) := box19941_17_gram13_rightRows.map Grid.ofRows
private theorem box19941_17_gram13_right_eq : splitChild? row19941Orientation.signs box19941_17_gram13_run0 0 0 4 11 (45816331701842) true = box19941_17_gram13_right := by decide +kernel

private theorem box19941_17_gram14_run : box19941_17_gram13_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram13_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram13_left

private def box19941_17_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram13_left 0 0 1 11 (34295154944766) false).map Grid.toRows)
private def box19941_17_gram14_left : Option (Grid 12) := box19941_17_gram14_leftRows.map Grid.ofRows
private theorem box19941_17_gram14_left_eq : splitChild? row19941Orientation.signs box19941_17_gram13_left 0 0 1 11 (34295154944766) false = box19941_17_gram14_left := by decide +kernel

private def box19941_17_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram13_left 0 0 1 11 (34295154944766) true).map Grid.toRows)
private def box19941_17_gram14_right : Option (Grid 12) := box19941_17_gram14_rightRows.map Grid.ofRows
private theorem box19941_17_gram14_right_eq : splitChild? row19941Orientation.signs box19941_17_gram13_left 0 0 1 11 (34295154944766) true = box19941_17_gram14_right := by decide +kernel

private def box19941_17_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram14_left.bind (run row19941Orientation.signs 10 0x431040b1b031b652b05254b142b1b671b251b731))).map Grid.toRows)
private def box19941_17_gram15_run0 : Option (Grid 12) := box19941_17_gram15_run0Rows.map Grid.ofRows
private theorem box19941_17_gram15_run0_eq : (box19941_17_gram14_left.bind (run row19941Orientation.signs 10 0x431040b1b031b652b05254b142b1b671b251b731)) = box19941_17_gram15_run0 := by decide +kernel

private theorem box19941_17_gram15_run : box19941_17_gram14_left.bind (run row19941Orientation.signs 10 0x431040b1b031b652b05254b142b1b671b251b731) = box19941_17_gram15_run0 :=
  box19941_17_gram15_run0_eq

private def box19941_17_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram15_run0 0 0 3 11 (-149506922515528) false).map Grid.toRows)
private def box19941_17_gram15_left : Option (Grid 12) := box19941_17_gram15_leftRows.map Grid.ofRows
private theorem box19941_17_gram15_left_eq : splitChild? row19941Orientation.signs box19941_17_gram15_run0 0 0 3 11 (-149506922515528) false = box19941_17_gram15_left := by decide +kernel

private def box19941_17_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram15_run0 0 0 3 11 (-149506922515528) true).map Grid.toRows)
private def box19941_17_gram15_right : Option (Grid 12) := box19941_17_gram15_rightRows.map Grid.ofRows
private theorem box19941_17_gram15_right_eq : splitChild? row19941Orientation.signs box19941_17_gram15_run0 0 0 3 11 (-149506922515528) true = box19941_17_gram15_right := by decide +kernel

private def box19941_17_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram15_left.bind (run row19941Orientation.signs 30 0x8130809490626052904150212130321060b4918481b321539243653263b143b184b081b021304310321093b84253215353b143b140b1b671b731b031))).map Grid.toRows)
private def box19941_17_gram16_run0 : Option (Grid 12) := box19941_17_gram16_run0Rows.map Grid.ofRows
private theorem box19941_17_gram16_run0_eq : (box19941_17_gram15_left.bind (run row19941Orientation.signs 30 0x8130809490626052904150212130321060b4918481b321539243653263b143b184b081b021304310321093b84253215353b143b140b1b671b731b031)) = box19941_17_gram16_run0 := by decide +kernel

private theorem box19941_17_gram16_run : box19941_17_gram15_left.bind (run row19941Orientation.signs 30 0x8130809490626052904150212130321060b4918481b321539243653263b143b184b081b021304310321093b84253215353b143b140b1b671b731b031) = box19941_17_gram16_run0 :=
  box19941_17_gram16_run0_eq

def box19941_17_gram16 : Tree 12 := .close 30 0x8130809490626052904150212130321060b4918481b321539243653263b143b184b081b021304310321093b84253215353b143b140b1b671b731b031
private theorem box19941_17_gram16_checked : box19941_17_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram15_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram16_run (by decide +kernel)

private def box19941_17_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram15_right.bind (run row19941Orientation.signs 22 0xb384b48384909083906260b193b861b4b9439243b671803184b064b061b093b881b34253b94343b140b1b031))).map Grid.toRows)
private def box19941_17_gram17_run0 : Option (Grid 12) := box19941_17_gram17_run0Rows.map Grid.ofRows
private theorem box19941_17_gram17_run0_eq : (box19941_17_gram15_right.bind (run row19941Orientation.signs 22 0xb384b48384909083906260b193b861b4b9439243b671803184b064b061b093b881b34253b94343b140b1b031)) = box19941_17_gram17_run0 := by decide +kernel

private theorem box19941_17_gram17_run : box19941_17_gram15_right.bind (run row19941Orientation.signs 22 0xb384b48384909083906260b193b861b4b9439243b671803184b064b061b093b881b34253b94343b140b1b031) = box19941_17_gram17_run0 :=
  box19941_17_gram17_run0_eq

def box19941_17_gram17 : Tree 12 := .close 22 0xb384b48384909083906260b193b861b4b9439243b671803184b064b061b093b881b34253b94343b140b1b031
private theorem box19941_17_gram17_checked : box19941_17_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram15_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram17_run (by decide +kernel)

def box19941_17_gram15 : Tree 12 := .split 10 0x431040b1b031b652b05254b142b1b671b251b731 3 11 (-149506922515528) box19941_17_gram16 box19941_17_gram17
private theorem box19941_17_gram15_checked : box19941_17_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram14_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram15_run box19941_17_gram15_left_eq box19941_17_gram15_right_eq box19941_17_gram16_checked box19941_17_gram17_checked

private def box19941_17_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram14_right.bind (run row19941Orientation.signs 5 0xb65254b1b671b251b731))).map Grid.toRows)
private def box19941_17_gram18_run0 : Option (Grid 12) := box19941_17_gram18_run0Rows.map Grid.ofRows
private theorem box19941_17_gram18_run0_eq : (box19941_17_gram14_right.bind (run row19941Orientation.signs 5 0xb65254b1b671b251b731)) = box19941_17_gram18_run0 := by decide +kernel

private theorem box19941_17_gram18_run : box19941_17_gram14_right.bind (run row19941Orientation.signs 5 0xb65254b1b671b251b731) = box19941_17_gram18_run0 :=
  box19941_17_gram18_run0_eq

private def box19941_17_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram18_run0 0 0 3 11 (-149506922515528) false).map Grid.toRows)
private def box19941_17_gram18_left : Option (Grid 12) := box19941_17_gram18_leftRows.map Grid.ofRows
private theorem box19941_17_gram18_left_eq : splitChild? row19941Orientation.signs box19941_17_gram18_run0 0 0 3 11 (-149506922515528) false = box19941_17_gram18_left := by decide +kernel

private def box19941_17_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram18_run0 0 0 3 11 (-149506922515528) true).map Grid.toRows)
private def box19941_17_gram18_right : Option (Grid 12) := box19941_17_gram18_rightRows.map Grid.ofRows
private theorem box19941_17_gram18_right_eq : splitChild? row19941Orientation.signs box19941_17_gram18_run0 0 0 3 11 (-149506922515528) true = box19941_17_gram18_right := by decide +kernel

private def box19941_17_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram18_left.bind (run row19941Orientation.signs 32 0x215353622130321063b8869421535362b65264b1b671b25184b021306120321061b460b4215353626052653264b163b140b1b671502121306120321060b47183b073215370b140b12130321087b381b3b073215353b1b671b731b031))).map Grid.toRows)
private def box19941_17_gram19_run0 : Option (Grid 12) := box19941_17_gram19_run0Rows.map Grid.ofRows
private theorem box19941_17_gram19_run0_eq : (box19941_17_gram18_left.bind (run row19941Orientation.signs 32 0x215353622130321063b8869421535362b65264b1b671b25184b021306120321061b460b4215353626052653264b163b140b1b671502121306120321060b47183b073215370b140b12130321087b381b3b073215353b1b671b731b031)) = box19941_17_gram19_run0 := by decide +kernel

private def box19941_17_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram19_run0.bind (run row19941Orientation.signs 14 0x215353622130321063b8869421535362b65264b1b671b25184b02130))).map Grid.toRows)
private def box19941_17_gram19_run32 : Option (Grid 12) := box19941_17_gram19_run32Rows.map Grid.ofRows
private theorem box19941_17_gram19_run32_eq : (box19941_17_gram19_run0.bind (run row19941Orientation.signs 14 0x215353622130321063b8869421535362b65264b1b671b25184b02130)) = box19941_17_gram19_run32 := by decide +kernel

private theorem box19941_17_gram19_run : box19941_17_gram18_left.bind (run row19941Orientation.signs 46 0x215353622130321063b8869421535362b65264b1b671b25184b021306120321061b460b4215353626052653264b163b140b1b671502121306120321060b47183b073215370b140b12130321087b381b3b073215353b1b671b731b031) = box19941_17_gram19_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x215353622130321063b8869421535362b65264b1b671b25184b021306120321061b460b4215353626052653264b163b140b1b671502121306120321060b47183b073215370b140b12130321087b381b3b073215353b1b671b731b031 box19941_17_gram19_run0_eq (box19941_17_gram19_run32_eq)

def box19941_17_gram19 : Tree 12 := .close 46 0x215353622130321063b8869421535362b65264b1b671b25184b021306120321061b460b4215353626052653264b163b140b1b671502121306120321060b47183b073215370b140b12130321087b381b3b073215353b1b671b731b031
private theorem box19941_17_gram19_checked : box19941_17_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram18_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram19_run (by decide +kernel)

private def box19941_17_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram18_right.bind (run row19941Orientation.signs 19 0xb671904164b061b09184b67161b0803181b3605284b081b06520431060b450b440b1b031b073))).map Grid.toRows)
private def box19941_17_gram20_run0 : Option (Grid 12) := box19941_17_gram20_run0Rows.map Grid.ofRows
private theorem box19941_17_gram20_run0_eq : (box19941_17_gram18_right.bind (run row19941Orientation.signs 19 0xb671904164b061b09184b67161b0803181b3605284b081b06520431060b450b440b1b031b073)) = box19941_17_gram20_run0 := by decide +kernel

private theorem box19941_17_gram20_run : box19941_17_gram18_right.bind (run row19941Orientation.signs 19 0xb671904164b061b09184b67161b0803181b3605284b081b06520431060b450b440b1b031b073) = box19941_17_gram20_run0 :=
  box19941_17_gram20_run0_eq

private def box19941_17_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram20_run0 0 0 4 11 (34295154944766) false).map Grid.toRows)
private def box19941_17_gram20_left : Option (Grid 12) := box19941_17_gram20_leftRows.map Grid.ofRows
private theorem box19941_17_gram20_left_eq : splitChild? row19941Orientation.signs box19941_17_gram20_run0 0 0 4 11 (34295154944766) false = box19941_17_gram20_left := by decide +kernel

private def box19941_17_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram20_run0 0 0 4 11 (34295154944766) true).map Grid.toRows)
private def box19941_17_gram20_right : Option (Grid 12) := box19941_17_gram20_rightRows.map Grid.ofRows
private theorem box19941_17_gram20_right_eq : splitChild? row19941Orientation.signs box19941_17_gram20_run0 0 0 4 11 (34295154944766) true = box19941_17_gram20_right := by decide +kernel

private def box19941_17_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram20_left.bind (run row19941Orientation.signs 27 0x4093906260b192719761726161b0b68093b861b49084b96497646052653250b164b0b680743050b48694918474b143b140b184b064b0))).map Grid.toRows)
private def box19941_17_gram21_run0 : Option (Grid 12) := box19941_17_gram21_run0Rows.map Grid.ofRows
private theorem box19941_17_gram21_run0_eq : (box19941_17_gram20_left.bind (run row19941Orientation.signs 27 0x4093906260b192719761726161b0b68093b861b49084b96497646052653250b164b0b680743050b48694918474b143b140b184b064b0)) = box19941_17_gram21_run0 := by decide +kernel

private theorem box19941_17_gram21_run : box19941_17_gram20_left.bind (run row19941Orientation.signs 27 0x4093906260b192719761726161b0b68093b861b49084b96497646052653250b164b0b680743050b48694918474b143b140b184b064b0) = box19941_17_gram21_run0 :=
  box19941_17_gram21_run0_eq

def box19941_17_gram21 : Tree 12 := .close 27 0x4093906260b192719761726161b0b68093b861b49084b96497646052653250b164b0b680743050b48694918474b143b140b184b064b0
private theorem box19941_17_gram21_checked : box19941_17_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram20_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram21_run (by decide +kernel)

private def box19941_17_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram20_right.bind (run row19941Orientation.signs 24 0x609490849064906264b192719761726161b061b460b49764605250b164b0b68074ba60b450b486949184653274b184b0))).map Grid.toRows)
private def box19941_17_gram22_run0 : Option (Grid 12) := box19941_17_gram22_run0Rows.map Grid.ofRows
private theorem box19941_17_gram22_run0_eq : (box19941_17_gram20_right.bind (run row19941Orientation.signs 24 0x609490849064906264b192719761726161b061b460b49764605250b164b0b68074ba60b450b486949184653274b184b0)) = box19941_17_gram22_run0 := by decide +kernel

private theorem box19941_17_gram22_run : box19941_17_gram20_right.bind (run row19941Orientation.signs 24 0x609490849064906264b192719761726161b061b460b49764605250b164b0b68074ba60b450b486949184653274b184b0) = box19941_17_gram22_run0 :=
  box19941_17_gram22_run0_eq

def box19941_17_gram22 : Tree 12 := .close 24 0x609490849064906264b192719761726161b061b460b49764605250b164b0b68074ba60b450b486949184653274b184b0
private theorem box19941_17_gram22_checked : box19941_17_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram20_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram22_run (by decide +kernel)

def box19941_17_gram20 : Tree 12 := .split 19 0xb671904164b061b09184b67161b0803181b3605284b081b06520431060b450b440b1b031b073 4 11 (34295154944766) box19941_17_gram21 box19941_17_gram22
private theorem box19941_17_gram20_checked : box19941_17_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram20_run box19941_17_gram20_left_eq box19941_17_gram20_right_eq box19941_17_gram21_checked box19941_17_gram22_checked

def box19941_17_gram18 : Tree 12 := .split 5 0xb65254b1b671b251b731 3 11 (-149506922515528) box19941_17_gram19 box19941_17_gram20
private theorem box19941_17_gram18_checked : box19941_17_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram14_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram18_run box19941_17_gram18_left_eq box19941_17_gram18_right_eq box19941_17_gram19_checked box19941_17_gram20_checked

def box19941_17_gram14 : Tree 12 := .split 0 0x0 1 11 (34295154944766) box19941_17_gram15 box19941_17_gram18
private theorem box19941_17_gram14_checked : box19941_17_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram13_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram14_run box19941_17_gram14_left_eq box19941_17_gram14_right_eq box19941_17_gram15_checked box19941_17_gram18_checked

private def box19941_17_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram13_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_17_gram23_run0 : Option (Grid 12) := box19941_17_gram23_run0Rows.map Grid.ofRows
private theorem box19941_17_gram23_run0_eq : (box19941_17_gram13_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_17_gram23_run0 := by decide +kernel

private theorem box19941_17_gram23_run : box19941_17_gram13_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_17_gram23_run0 :=
  box19941_17_gram23_run0_eq

private def box19941_17_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram23_run0 0 0 1 11 (34295154944766) false).map Grid.toRows)
private def box19941_17_gram23_left : Option (Grid 12) := box19941_17_gram23_leftRows.map Grid.ofRows
private theorem box19941_17_gram23_left_eq : splitChild? row19941Orientation.signs box19941_17_gram23_run0 0 0 1 11 (34295154944766) false = box19941_17_gram23_left := by decide +kernel

private def box19941_17_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram23_run0 0 0 1 11 (34295154944766) true).map Grid.toRows)
private def box19941_17_gram23_right : Option (Grid 12) := box19941_17_gram23_rightRows.map Grid.ofRows
private theorem box19941_17_gram23_right_eq : splitChild? row19941Orientation.signs box19941_17_gram23_run0 0 0 1 11 (34295154944766) true = box19941_17_gram23_right := by decide +kernel

private def box19941_17_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram23_left.bind (run row19941Orientation.signs 32 0x614343626152653263b142b14361b261b6416541649884964276867561b486946152653264b1b6716498849686756375869461536152653264b1b671649886756375869461536152653264b1b67163756152653285b184b06375617581737253653263b143b140b1437161b075ba87b3b073a5b174b170b1b7a1b67171baa1b4b7a4b652b05274b154b1b251b731b031))).map Grid.toRows)
private def box19941_17_gram24_run0 : Option (Grid 12) := box19941_17_gram24_run0Rows.map Grid.ofRows
private theorem box19941_17_gram24_run0_eq : (box19941_17_gram23_left.bind (run row19941Orientation.signs 32 0x614343626152653263b142b14361b261b6416541649884964276867561b486946152653264b1b6716498849686756375869461536152653264b1b671649886756375869461536152653264b1b67163756152653285b184b06375617581737253653263b143b140b1437161b075ba87b3b073a5b174b170b1b7a1b67171baa1b4b7a4b652b05274b154b1b251b731b031)) = box19941_17_gram24_run0 := by decide +kernel

private def box19941_17_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram24_run0.bind (run row19941Orientation.signs 32 0x614343626152653263b142b14361b261b6416541649884964276867561b486946152653264b1b6716498849686756375869461536152653264b1b671649886756375869461536152653264b1b6716375))).map Grid.toRows)
private def box19941_17_gram24_run32 : Option (Grid 12) := box19941_17_gram24_run32Rows.map Grid.ofRows
private theorem box19941_17_gram24_run32_eq : (box19941_17_gram24_run0.bind (run row19941Orientation.signs 32 0x614343626152653263b142b14361b261b6416541649884964276867561b486946152653264b1b6716498849686756375869461536152653264b1b671649886756375869461536152653264b1b6716375)) = box19941_17_gram24_run32 := by decide +kernel

private def box19941_17_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram24_run32.bind (run row19941Orientation.signs 8 0x614343626152653263b142b14361b261))).map Grid.toRows)
private def box19941_17_gram24_run64 : Option (Grid 12) := box19941_17_gram24_run64Rows.map Grid.ofRows
private theorem box19941_17_gram24_run64_eq : (box19941_17_gram24_run32.bind (run row19941Orientation.signs 8 0x614343626152653263b142b14361b261)) = box19941_17_gram24_run64 := by decide +kernel

private theorem box19941_17_gram24_run : box19941_17_gram23_left.bind (run row19941Orientation.signs 72 0x614343626152653263b142b14361b261b6416541649884964276867561b486946152653264b1b6716498849686756375869461536152653264b1b671649886756375869461536152653264b1b67163756152653285b184b06375617581737253653263b143b140b1437161b075ba87b3b073a5b174b170b1b7a1b67171baa1b4b7a4b652b05274b154b1b251b731b031) = box19941_17_gram24_run64 :=
  run_from_eq row19941Orientation.signs 32 40 0x614343626152653263b142b14361b261b6416541649884964276867561b486946152653264b1b6716498849686756375869461536152653264b1b671649886756375869461536152653264b1b67163756152653285b184b06375617581737253653263b143b140b1437161b075ba87b3b073a5b174b170b1b7a1b67171baa1b4b7a4b652b05274b154b1b251b731b031 box19941_17_gram24_run0_eq (run_from_eq row19941Orientation.signs 32 8 0x614343626152653263b142b14361b261b6416541649884964276867561b486946152653264b1b6716498849686756375869461536152653264b1b671649886756375869461536152653264b1b6716375 box19941_17_gram24_run32_eq (box19941_17_gram24_run64_eq))

def box19941_17_gram24 : Tree 12 := .close 72 0x614343626152653263b142b14361b261b6416541649884964276867561b486946152653264b1b6716498849686756375869461536152653264b1b671649886756375869461536152653264b1b67163756152653285b184b06375617581737253653263b143b140b1437161b075ba87b3b073a5b174b170b1b7a1b67171baa1b4b7a4b652b05274b154b1b251b731b031
private theorem box19941_17_gram24_checked : box19941_17_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram23_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram24_run (by decide +kernel)

private def box19941_17_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram23_right.bind (run row19941Orientation.signs 32 0x6340649884968675647563758694607487b36052653285b174b160b150b140b1b7a1b67184b064b081b061b075ba43b7637561b450b4a174b0736052653275b174b164b140b1b7a1b6715071637075bab7a4b0736152653274b17031637074ba71bab7a474b1703174ba71bab7a4a5b174b174ba71baa1b4b65254b143b1b251b731b031))).map Grid.toRows)
private def box19941_17_gram25_run0 : Option (Grid 12) := box19941_17_gram25_run0Rows.map Grid.ofRows
private theorem box19941_17_gram25_run0_eq : (box19941_17_gram23_right.bind (run row19941Orientation.signs 32 0x6340649884968675647563758694607487b36052653285b174b160b150b140b1b7a1b67184b064b081b061b075ba43b7637561b450b4a174b0736052653275b174b164b140b1b7a1b6715071637075bab7a4b0736152653274b17031637074ba71bab7a474b1703174ba71bab7a4a5b174b174ba71baa1b4b65254b143b1b251b731b031)) = box19941_17_gram25_run0 := by decide +kernel

private def box19941_17_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram25_run0.bind (run row19941Orientation.signs 32 0x6340649884968675647563758694607487b36052653285b174b160b150b140b1b7a1b67184b064b081b061b075ba43b7637561b450b4a174b0736052653275b174b164b1))).map Grid.toRows)
private def box19941_17_gram25_run32 : Option (Grid 12) := box19941_17_gram25_run32Rows.map Grid.ofRows
private theorem box19941_17_gram25_run32_eq : (box19941_17_gram25_run0.bind (run row19941Orientation.signs 32 0x6340649884968675647563758694607487b36052653285b174b160b150b140b1b7a1b67184b064b081b061b075ba43b7637561b450b4a174b0736052653275b174b164b1)) = box19941_17_gram25_run32 := by decide +kernel

private def box19941_17_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram25_run32.bind (run row19941Orientation.signs 2 0x63406498))).map Grid.toRows)
private def box19941_17_gram25_run64 : Option (Grid 12) := box19941_17_gram25_run64Rows.map Grid.ofRows
private theorem box19941_17_gram25_run64_eq : (box19941_17_gram25_run32.bind (run row19941Orientation.signs 2 0x63406498)) = box19941_17_gram25_run64 := by decide +kernel

private theorem box19941_17_gram25_run : box19941_17_gram23_right.bind (run row19941Orientation.signs 66 0x6340649884968675647563758694607487b36052653285b174b160b150b140b1b7a1b67184b064b081b061b075ba43b7637561b450b4a174b0736052653275b174b164b140b1b7a1b6715071637075bab7a4b0736152653274b17031637074ba71bab7a474b1703174ba71bab7a4a5b174b174ba71baa1b4b65254b143b1b251b731b031) = box19941_17_gram25_run64 :=
  run_from_eq row19941Orientation.signs 32 34 0x6340649884968675647563758694607487b36052653285b174b160b150b140b1b7a1b67184b064b081b061b075ba43b7637561b450b4a174b0736052653275b174b164b140b1b7a1b6715071637075bab7a4b0736152653274b17031637074ba71bab7a474b1703174ba71bab7a4a5b174b174ba71baa1b4b65254b143b1b251b731b031 box19941_17_gram25_run0_eq (run_from_eq row19941Orientation.signs 32 2 0x6340649884968675647563758694607487b36052653285b174b160b150b140b1b7a1b67184b064b081b061b075ba43b7637561b450b4a174b0736052653275b174b164b1 box19941_17_gram25_run32_eq (box19941_17_gram25_run64_eq))

def box19941_17_gram25 : Tree 12 := .close 66 0x6340649884968675647563758694607487b36052653285b174b160b150b140b1b7a1b67184b064b081b061b075ba43b7637561b450b4a174b0736052653275b174b164b140b1b7a1b6715071637075bab7a4b0736152653274b17031637074ba71bab7a474b1703174ba71bab7a4a5b174b174ba71baa1b4b65254b143b1b251b731b031
private theorem box19941_17_gram25_checked : box19941_17_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram23_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram25_run (by decide +kernel)

def box19941_17_gram23 : Tree 12 := .split 1 0x74ba 1 11 (34295154944766) box19941_17_gram24 box19941_17_gram25
private theorem box19941_17_gram23_checked : box19941_17_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram13_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram23_run box19941_17_gram23_left_eq box19941_17_gram23_right_eq box19941_17_gram24_checked box19941_17_gram25_checked

def box19941_17_gram13 : Tree 12 := .split 1 0xb731 4 11 (45816331701842) box19941_17_gram14 box19941_17_gram23
theorem box19941_17_gram13_checked : box19941_17_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram12_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram13_run box19941_17_gram13_left_eq box19941_17_gram13_right_eq box19941_17_gram14_checked box19941_17_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
